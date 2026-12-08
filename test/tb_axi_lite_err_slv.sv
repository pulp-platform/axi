// Copyright (c) 2014-2018 ETH Zurich, University of Bologna
//
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License.  You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.
//
// Authors:
// - Fabian Schuiki <fschuiki@iis.ee.ethz.ch>
// - Wolfgang Roenninger <wroennin@iis.ee.ethz.ch>
// - Andreas Kurth <akurth@iis.ee.ethz.ch>


`include "axi/assign.svh"
`include "axi/typedef.svh"

module axi_lite_err_slv_test_case #(
  parameter int DataWidth = 32,
  parameter bit UseInterface = 0,
  parameter axi_pkg::resp_t Expected = axi_pkg::RESP_DECERR
)(output bit done_o);
  timeunit 1ns;
  timeprecision 1ps;

  typedef logic [31:0] addr_t;
  typedef logic [DataWidth-1:0] data_t;
  typedef logic [DataWidth/8-1:0] strb_t;
  `AXI_LITE_TYPEDEF_ALL(lite, addr_t, data_t, strb_t)

  localparam data_t ExpectedData = UseInterface ? data_t'(64'h7f01_42ab_89cd_9ecc) : '0;
  bit clk = 0, rst_n = 0;
  always #5ns clk = ~clk;
  lite_req_t req;
  lite_resp_t rsp;

  if (UseInterface) begin : gen_intf
    AXI_LITE #(.AXI_ADDR_WIDTH(32), .AXI_DATA_WIDTH(DataWidth)) bus ();
    `AXI_LITE_ASSIGN_FROM_REQ(bus, req)
    `AXI_LITE_ASSIGN_TO_RESP(rsp, bus)
    axi_lite_err_slv_intf #(
      .AXI_ADDR_WIDTH(32), .AXI_DATA_WIDTH(DataWidth), .RESP(Expected),
      .RESP_DATA(ExpectedData)
    ) dut (.clk_i(clk), .rst_ni(rst_n), .slv(bus));
  end else begin : gen_struct
    axi_lite_err_slv #(.req_lite_t(lite_req_t), .resp_lite_t(lite_resp_t)) dut (
      .clk_i(clk), .rst_ni(rst_n), .slv_req_i(req), .slv_resp_o(rsp)
    );
  end

  task automatic check_responses(bit expect_b, bit expect_r);
    if (rsp.b_valid !== expect_b || rsp.r_valid !== expect_r)
      $fatal(1, "width %0d B/R valid=%b/%b expected %b/%b",
             DataWidth, rsp.b_valid, rsp.r_valid, expect_b, expect_r);
    if (expect_b && rsp.b.resp !== Expected)
      $fatal(1, "width %0d wrong B error response", DataWidth);
    if (expect_r && (rsp.r.resp !== Expected || rsp.r.data !== ExpectedData))
      $fatal(1, "width %0d wrong R error response/data", DataWidth);
  endtask

  task automatic send_aw();
    @(negedge clk);
    req.aw = '{addr: 32'h00008400, prot: '0};
    req.aw_valid = 1;
    do @(posedge clk); while (!rsp.aw_ready);
    @(negedge clk);
    req.aw_valid = 0;
  endtask

  task automatic send_w();
    @(negedge clk);
    req.w = '{data: '1, strb: '1};
    req.w_valid = 1;
    do @(posedge clk); while (!rsp.w_ready);
    @(negedge clk);
    req.w_valid = 0;
  endtask

  task automatic send_ar();
    @(negedge clk);
    req.ar = '{addr: 32'h00008500, prot: '0};
    req.ar_valid = 1;
    do @(posedge clk); while (!rsp.ar_ready);
    @(negedge clk);
    req.ar_valid = 0;
  endtask

  task automatic drain(bit take_b, bit take_r);
    @(negedge clk);
    req.b_ready = take_b;
    req.r_ready = take_r;
    @(posedge clk);
    check_responses(take_b, take_r);
    @(negedge clk);
    req.b_ready = 0;
    req.r_ready = 0;
    check_responses(0, 0);
  endtask

  initial begin
    req = '0;
    done_o = 0;
    repeat (3) @(negedge clk);
    rst_n = 1;

    // AW-before-W and B only after both sides handshake.
    send_aw();
    repeat (3) begin
      @(posedge clk);
      check_responses(0, 0);
    end
    send_w();
    repeat (3) begin
      @(posedge clk);
      check_responses(1, 0);
    end
    drain(1, 0);

    // W-before-AW must also work; no response to W alone.
    send_w();
    repeat (3) begin
      @(posedge clk);
      check_responses(0, 0);
    end
    send_aw();
    drain(1, 0);

    // Concurrent complete write and read; both R and B independently stall.
    @(negedge clk);
    req.aw_valid = 1;
    req.w_valid = 1;
    req.ar_valid = 1;
    @(posedge clk);
    if (!(rsp.aw_ready && rsp.w_ready && rsp.ar_ready))
      $fatal(1, "idle endpoint rejected concurrent channels");
    @(negedge clk);
    req.aw_valid = 0;
    req.w_valid = 0;
    req.ar_valid = 0;
    repeat (10) begin
      @(posedge clk);
      check_responses(1, 1);
      if (rsp.aw_ready || rsp.w_ready || rsp.ar_ready)
        $fatal(1, "full buffers must not accept additional requests");
    end
    drain(1, 1);

    // Mid-cycle reset discards a partial AW and a stalled R response.
    send_aw();
    send_ar();
    check_responses(0, 1);
    #2ns;
    rst_n = 0;
    #1ns;
    check_responses(0, 0);
    repeat (2) @(negedge clk);
    rst_n = 1;
    send_w();
    check_responses(0, 0);
    send_aw();
    drain(1, 0);
    send_ar();
    drain(0, 1);

    $display("PASS: AXI4-Lite error endpoint width=%0d response=%b interface=%b",
             DataWidth, Expected, UseInterface);
    done_o = 1;
  end
endmodule

module tb_axi_lite_err_slv;
  timeunit 1ns;
  timeprecision 1ps;
  wire struct_done, intf_done;
  axi_lite_err_slv_test_case i_struct (.done_o(struct_done));
  axi_lite_err_slv_test_case #(
    .DataWidth(64), .UseInterface(1), .Expected(axi_pkg::RESP_SLVERR)
  ) i_intf (.done_o(intf_done));

  initial begin
    wait (struct_done && intf_done);
    $finish;
  end

  initial begin
    #10us;
    $fatal(1, "AXI4-Lite error endpoint timed out");
  end
endmodule
