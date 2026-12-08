// Copyright (c) 2020 ETH Zurich and University of Bologna
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License.  You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.
//

// Directed AXI-Lite mailbox regression for a full R response spill register.
`include "axi/typedef.svh"

module tb_axi_lite_mailbox_r_backpressure;
  timeunit 1ns;
  timeprecision 1ps;

  typedef logic [31:0] addr_t;
  typedef logic [31:0] data_t;
  typedef logic [3:0] strb_t;
  `AXI_LITE_TYPEDEF_ALL(lite, addr_t, data_t, strb_t)

  localparam addr_t MboxWrite = 0;
  localparam addr_t MboxRead  = 4;
  localparam addr_t Error     = 12;
  localparam data_t WriteRegisterReadback = 32'hfeedc0de;
  localparam data_t EmptyMailboxData = 32'hfeeddead;
  localparam addr_t [1:0] Base = {32'h2000, 32'h1000};

  bit clk = 0;
  bit rst_n = 0;
  always #5ns clk = ~clk;
  lite_req_t  [1:0] req;
  lite_resp_t [1:0] rsp;

  axi_lite_mailbox #(
    .MailboxDepth(4), .AxiAddrWidth(32), .AxiDataWidth(32),
    .req_lite_t(lite_req_t), .resp_lite_t(lite_resp_t)
  ) dut (
    .clk_i(clk), .rst_ni(rst_n), .slv_reqs_i(req),
    .slv_resps_o(rsp), .irq_o(), .base_addr_i(Base)
  );

  task automatic reset_bus();
    @(negedge clk);
    req = '0;
    rst_n = 1'b0;
    repeat (3) @(negedge clk);
    rst_n = 1'b1;
  endtask

  task automatic check_response(int port, data_t data, axi_pkg::resp_t status);
    if (!rsp[port].r_valid || rsp[port].r.resp !== status || rsp[port].r.data !== data)
      $fatal(1, "port %0d R: got valid=%b resp=%b data=%08x, expected resp=%b data=%08x",
             port, rsp[port].r_valid, rsp[port].r.resp, rsp[port].r.data, status, data);
  endtask

  task automatic write_word(int port, data_t data);
    @(negedge clk);
    req[port].aw.addr = Base[port] + MboxWrite;
    req[port].aw_valid = 1;
    req[port].w = '{data: data, strb: '1};
    req[port].w_valid = 1;
    req[port].b_ready = 1;
    do @(posedge clk); while (!rsp[port].aw_ready || !rsp[port].w_ready);
    @(negedge clk);
    req[port].aw_valid = 0;
    req[port].w_valid = 0;
    do @(posedge clk); while (!rsp[port].b_valid);
    if (rsp[port].b.resp !== axi_pkg::RESP_OKAY)
      $fatal(1, "port %0d: unexpected B response %b", port, rsp[port].b.resp);
  endtask

  task automatic send_read(int port, addr_t offset);
    @(negedge clk);
    req[port].ar.addr = Base[port] + offset;
    req[port].ar_valid = 1;
    do @(posedge clk); while (!rsp[port].ar_ready);
    @(negedge clk);
    req[port].ar_valid = 0;
  endtask

  task automatic read_one(int port, addr_t offset, data_t data, axi_pkg::resp_t status);
    @(negedge clk);
    req[port].r_ready = 1;
    send_read(port, offset);
    do @(posedge clk); while (!rsp[port].r_valid);
    check_response(port, data, status);
  endtask

  // Fill both entries first. Hold a third AR valid for ten cycles during
  // which neither AR nor R can handshake, then check all three responses.
  task automatic read_three_stalled(
    int port, addr_t first, addr_t second, addr_t third,
    data_t expected_first, data_t expected_second, data_t expected_third
  );
    int received;
    bit accepted_third;
    @(negedge clk);
    req[port].r_ready = 0;
    send_read(port, first);
    send_read(port, second);
    req[port].ar.addr = Base[port] + third;
    req[port].ar_valid = 1;
    repeat (10) begin
      @(posedge clk);
      if (rsp[port].ar_ready) $fatal(1, "third AR accepted while both R entries full");
      check_response(port, expected_first, axi_pkg::RESP_OKAY);
    end
    @(negedge clk);
    req[port].r_ready = 1;
    received = 0;
    accepted_third = 0;
    while (received != 3) begin
      @(posedge clk);
      if (req[port].ar_valid && rsp[port].ar_ready) begin
        if (accepted_third) $fatal(1, "third AR accepted twice");
        accepted_third = 1;
      end
      if (rsp[port].r_valid) begin
        case (received)
          0: check_response(port, expected_first, axi_pkg::RESP_OKAY);
          1: check_response(port, expected_second, axi_pkg::RESP_OKAY);
          2: check_response(port, expected_third, axi_pkg::RESP_OKAY);
          default: $fatal(1, "unexpected extra R response");
        endcase
        received++;
      end
      @(negedge clk);
      if (accepted_third) req[port].ar_valid = 0;
    end
    if (!accepted_third) $fatal(1, "third R had no matching AR handshake");
    repeat (2) begin
      @(posedge clk);
      if (rsp[port].r_valid) $fatal(1, "unexpected extra R response");
    end
  endtask

  task automatic check_fifo(int reader, bit stall);
    reset_bus();
    write_word(1-reader, 32'h10203040);
    write_word(1-reader, 32'h50607080);
    write_word(1-reader, 32'h90a0b0c0);
    if (stall)
      read_three_stalled(reader, MboxRead, MboxRead, MboxRead,
                         32'h10203040, 32'h50607080, 32'h90a0b0c0);
    else begin
      read_one(reader, MboxRead, 32'h10203040, axi_pkg::RESP_OKAY);
      read_one(reader, MboxRead, 32'h50607080, axi_pkg::RESP_OKAY);
      read_one(reader, MboxRead, 32'h90a0b0c0, axi_pkg::RESP_OKAY);
    end
    // No false READ_ERR; an actual empty read subsequently sets READ_ERR.
    read_one(reader, Error, 0, axi_pkg::RESP_OKAY);
    read_one(reader, MboxRead, EmptyMailboxData, axi_pkg::RESP_SLVERR);
    read_one(reader, Error, 1, axi_pkg::RESP_OKAY);
    read_one(reader, Error, 0, axi_pkg::RESP_OKAY);
  endtask

  task automatic check_clear(int reader);
    reset_bus();
    read_one(reader, MboxRead, EmptyMailboxData, axi_pkg::RESP_SLVERR);
    read_three_stalled(reader, MboxWrite, MboxWrite, Error,
                       WriteRegisterReadback, WriteRegisterReadback, 1);
    read_one(reader, Error, 0, axi_pkg::RESP_OKAY);
  endtask

  initial begin
    bit run_selected;
    run_selected = $test$plusargs("control") || $test$plusargs("fifo") ||
                   $test$plusargs("clear");
    for (int reader = 0; reader < 2; reader++) begin
      if (!run_selected || $test$plusargs("control")) check_fifo(reader, 0);
      if (!run_selected || $test$plusargs("fifo")) check_fifo(reader, 1);
      if (!run_selected || $test$plusargs("clear")) check_clear(reader);
    end
    $display("PASS: selected AXI-Lite mailbox response scenarios (both ports)");
    $finish;
  end
  initial begin
    #20us;
    $fatal(1, "Timed out waiting for AXI-Lite handshakes");
  end
endmodule
