// Copyright 2022 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License.  You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.
//

`include "axi/typedef.svh"

module tb_axi_lite_from_mem_ordering;
  timeunit 1ns;
  timeprecision 1ps;

  typedef logic [31:0] addr_t;
  typedef logic [31:0] data_t;
  typedef logic [3:0] strb_t;
  `AXI_LITE_TYPEDEF_ALL(lite, addr_t, data_t, strb_t)

  bit clk = 0, rst_n = 0;
  always #5ns clk = ~clk;
  lite_req_t  axi_req;
  lite_resp_t axi_rsp;
  logic mem_req, mem_we, mem_gnt, mem_valid, mem_error;
  logic [15:0] mem_addr;
  data_t mem_wdata, mem_rdata;
  strb_t mem_strb;
  int unsigned aw_count, ar_count, w_count, grants, responses;

  axi_lite_from_mem #(
    .MemAddrWidth(16), .AxiAddrWidth(32), .DataWidth(32),
    .MaxRequests(2), .AxiProt(3'b101), .axi_req_t(lite_req_t), .axi_rsp_t(lite_resp_t)
  ) dut (
    .clk_i(clk), .rst_ni(rst_n), .mem_req_i(mem_req), .mem_addr_i(mem_addr),
    .mem_we_i(mem_we), .mem_wdata_i(mem_wdata), .mem_be_i(mem_strb), .mem_gnt_o(mem_gnt),
    .mem_rsp_valid_o(mem_valid), .mem_rsp_rdata_o(mem_rdata), .mem_rsp_error_o(mem_error),
    .axi_req_o(axi_req), .axi_rsp_i(axi_rsp)
  );

  always @(posedge clk) if (rst_n) begin
    if (axi_req.aw_valid && axi_rsp.aw_ready) begin
      if (axi_req.aw.addr !== addr_t'(mem_addr) || axi_req.aw.prot !== 3'b101)
        $fatal(1, "AW address/protection mismatch");
      aw_count++;
    end
    if (axi_req.w_valid && axi_rsp.w_ready) begin
      if (axi_req.w.data !== mem_wdata || axi_req.w.strb !== mem_strb)
        $fatal(1, "W data/strobe mismatch");
      w_count++;
    end
    if (axi_req.ar_valid && axi_rsp.ar_ready) begin
      if (axi_req.ar.addr !== addr_t'(mem_addr) || axi_req.ar.prot !== 3'b101)
        $fatal(1, "AR address/protection mismatch");
      ar_count++;
    end
    if (mem_gnt) grants++;
    if (mem_valid) responses++;
  end

  task automatic expect_rsp(bit valid, bit error, data_t data, bit read_channel);
    if (mem_valid !== valid) $fatal(1, "unexpected memory response VALID");
    if (valid && mem_error !== error) $fatal(1, "unexpected memory response error");
    if (valid && read_channel && mem_rdata !== data) $fatal(1, "unexpected read data");
  endtask

  initial begin
    mem_req = 0;
    mem_we = 0;
    mem_addr = '0;
    mem_wdata = '0;
    mem_strb = '0;
    axi_rsp = '0;
    repeat (2) @(negedge clk);
    rst_n = 1;

    // Write: AW first, hold W pending for three edges with unchanged payload.
    mem_req = 1;
    mem_we = 1;
    mem_addr = 16'hff24;
    mem_wdata = 32'habc0_019e;
    mem_strb = 4'b0101;
    axi_rsp.aw_ready = 1;
    @(posedge clk);
    if (!axi_req.aw_valid || !axi_req.w_valid || mem_gnt) $fatal(1, "premature write grant");
    repeat (3) begin
      @(posedge clk);
      if (axi_req.aw_valid || !axi_req.w_valid || mem_gnt ||
          axi_req.w.data !== mem_wdata || axi_req.w.strb !== mem_strb)
        $fatal(1, "write resent AW or lost stalled W");
    end
    @(negedge clk);
    axi_rsp.w_ready = 1;
    @(posedge clk);
    if (!mem_gnt) $fatal(1, "grant missing at second write-channel handshake");

    // Read can be granted while the write is still awaiting B.
    @(negedge clk);
    mem_we = 0;
    mem_addr = 16'h0084;
    axi_rsp.ar_ready = 1;
    @(posedge clk);
    if (!mem_gnt || !axi_req.ar_valid) $fatal(1, "second in-flight request not accepted");

    // A newer R waits ahead of B. A third request is blocked by the full FIFO.
    @(negedge clk);
    mem_addr = 16'h0094;
    axi_rsp.r_valid = 1;
    axi_rsp.r = '{resp: axi_pkg::RESP_OKAY, data: 32'h0a1b2c3d};
    repeat (3) begin
      @(posedge clk);
      if (axi_req.r_ready || !axi_req.b_ready || mem_gnt || axi_req.ar_valid)
        $fatal(1, "response order or request limit violated");
      expect_rsp(0, 0, '0, 0);
    end
    @(negedge clk);
    axi_rsp.b_valid = 1;
    axi_rsp.b.resp = axi_pkg::RESP_SLVERR;
    @(posedge clk);
    expect_rsp(1, 1, '0, 0);
    if (axi_req.r_ready || mem_gnt) $fatal(1, "older B must retire alone while full");

    @(negedge clk);
    axi_rsp.b_valid = 0;
    @(posedge clk);
    if (!axi_req.r_ready || !mem_gnt) $fatal(1, "FIFO failed to resume read traffic");
    expect_rsp(1, 0, 32'h0a1b2c3d, 1);

    @(negedge clk);
    mem_req = 0;
    axi_rsp.r = '{resp: axi_pkg::RESP_DECERR, data: 32'hf00dffff};
    @(posedge clk);
    expect_rsp(1, 1, 32'hf00dffff, 1);

    // Second write: W first, then AW; no extra transaction or response.
    @(negedge clk);
    axi_rsp.r_valid = 0;
    axi_rsp.aw_ready = 0;
    mem_req = 1;
    mem_we = 1;
    mem_addr = 16'h0100;
    mem_wdata = 32'h11223344;
    mem_strb = '1;
    @(posedge clk);
    if (!axi_req.w_valid || !axi_req.aw_valid || mem_gnt) $fatal(1, "unexpected W-first grant");
    @(negedge clk);
    axi_rsp.aw_ready = 1;
    @(posedge clk);
    if (!mem_gnt || !axi_req.aw_valid || axi_req.w_valid) $fatal(1, "W replay on delayed AW");
    @(negedge clk);
    mem_req = 0;
    axi_rsp.b_valid = 1;
    axi_rsp.b.resp = axi_pkg::RESP_OKAY;
    @(posedge clk);
    expect_rsp(1, 0, '0, 0);
    @(negedge clk);
    axi_rsp.b_valid = 0;
    @(posedge clk);
    expect_rsp(0, 0, '0, 0);
    if (axi_req.b_ready || axi_req.r_ready ||
        aw_count != 2 || w_count != 2 || ar_count != 2 || grants != 4 || responses != 4)
      $fatal(1, "unexpected count AW=%0d W=%0d AR=%0d grants=%0d responses=%0d",
             aw_count, w_count, ar_count, grants, responses);
    $display("PASS: AW=%0d W=%0d AR=%0d grants=%0d responses=%0d",
             aw_count, w_count, ar_count, grants, responses);
    $finish;
  end

  initial begin
    #5us;
    $fatal(1, "axi_lite_from_mem ordering regression timed out");
  end
endmodule
