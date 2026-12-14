// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

`include "axi/typedef.svh"

/// Check write response aggregation across banks and beats, including empty strobes.
module tb_axi_to_detailed_mem #(
  parameter bit TbHideStrb = 1'b0,
  parameter bit TbSpillB   = 1'b0
);
  typedef logic [31:0] addr_t;
  typedef logic [31:0] data_t;
  typedef logic [3:0]  strb_t;
  typedef logic [1:0]  id_t;
  typedef logic        user_t;
  `AXI_TYPEDEF_ALL(axi, addr_t, id_t, data_t, strb_t, user_t)

  logic clk = 1'b0;
  logic rst_n;
  axi_req_t req;
  axi_resp_t resp;
  logic [1:0] mem_req, mem_rvalid, mem_exokay, mem_err;

  always #5ns clk = ~clk;

  // Each bank grants immediately and responds one cycle later. Hold its response
  // code constant throughout a burst and use WSTRB to select the participating banks.
  always_ff @(posedge clk) begin
    mem_rvalid <= rst_n ? mem_req : '0;
  end

  axi_to_detailed_mem #(
    .axi_req_t  ( axi_req_t     ),
    .axi_resp_t ( axi_resp_t    ),
    .AddrWidth  ( $bits(addr_t) ),
    .DataWidth  ( $bits(data_t) ),
    .IdWidth    ( $bits(id_t)   ),
    .NumBanks   ( 2             ),
    .HideStrb   ( TbHideStrb    ),
    .SpillB     ( TbSpillB      )
  ) dut (
    .clk_i        ( clk        ),
    .rst_ni       ( rst_n      ),
    .busy_o       (            ),
    .axi_req_i    ( req        ),
    .axi_resp_o   ( resp       ),
    .mem_req_o    ( mem_req    ),
    .mem_gnt_i    ( '1         ),
    .mem_addr_o   (            ),
    .mem_wdata_o  (            ),
    .mem_strb_o   (            ),
    .mem_atop_o   (            ),
    .mem_lock_o   (            ),
    .mem_we_o     (            ),
    .mem_id_o     (            ),
    .mem_user_o   (            ),
    .mem_cache_o  (            ),
    .mem_prot_o   (            ),
    .mem_qos_o    (            ),
    .mem_region_o (            ),
    .mem_rvalid_i ( mem_rvalid ),
    .mem_rdata_i  ( '0         ),
    .mem_err_i    ( mem_err    ),
    .mem_exokay_i ( mem_exokay )
  );

  // Complete the matching exclusive read before issuing a locked write.
  task automatic exclusive_read();
    mem_exokay = '1;
    mem_err = '0;
    req.ar.id = req.aw.id;
    req.ar.addr = req.aw.addr;
    req.ar.lock = 1'b1;
    req.ar.len = req.aw.len;
    req.ar.size = req.aw.size;
    req.ar.burst = req.aw.burst;
    req.ar_valid = 1'b1;
    do @(posedge clk); while (!resp.ar_ready);
    @(negedge clk);
    req.ar_valid = 1'b0;
    for (int i = 0; i <= int'(req.ar.len); i++) begin
      do @(posedge clk); while (!resp.r_valid);
      if (resp.r.id !== req.ar.id || resp.r.resp !== axi_pkg::RESP_EXOKAY ||
          resp.r.last !== (i == int'(req.ar.len))) begin
        $fatal(1, "Unexpected exclusive read response on beat %0d", i);
      end
    end
    @(negedge clk);
  endtask

  task automatic check_write(
    input bit locked,
    input strb_t strobes[$],
    input logic [1:0] exokay,
    input logic [1:0] err,
    input axi_pkg::resp_t expected
  );
    axi_b_chan_t stalled_b;

    @(negedge clk);
    req.aw.id++;
    req.aw.lock = locked;
    req.aw.len = axi_pkg::len_t'(strobes.size() - 1);
    req.aw.size = 3'd2;
    req.aw.burst = axi_pkg::BURST_INCR;
    if (locked) begin
      exclusive_read();
    end

    mem_exokay = exokay;
    mem_err = err;
    fork
      begin
        req.aw_valid = 1'b1;
        do @(posedge clk); while (!resp.aw_ready);
        @(negedge clk);
        req.aw_valid = 1'b0;
      end
      begin
        req.w_valid = 1'b1;
        foreach (strobes[i]) begin
          req.w.strb = strobes[i];
          req.w.last = (i == strobes.size() - 1);
          do @(posedge clk); while (!resp.w_ready);
          if (resp.b_valid) begin
            $fatal(1, "B response before WLAST handshake");
          end
          @(negedge clk);
        end
        req.w_valid = 1'b0;
      end
    join

    // Check the first response and hold off BREADY for two more cycles.
    do @(posedge clk); while (!resp.b_valid);
    stalled_b = resp.b;
    if (resp.b.id !== req.aw.id || resp.b.resp !== expected) begin
      $fatal(1, "WSTRB=%p lock=%b expected BID=%h BRESP=%b, got BID=%h BRESP=%b",
             strobes, locked, req.aw.id, expected, resp.b.id, resp.b.resp);
    end
    for (int i = 0; i < 3; i++) begin
      @(negedge clk);
      req.b_ready = (i == 2);
      @(posedge clk);
      if (resp.b_valid !== 1'b1 || resp.b !== stalled_b) begin
        $fatal(1, "B response changed under backpressure");
      end
    end
    @(negedge clk);
    req.b_ready = 1'b0;
    @(posedge clk);
    if (resp.b_valid) begin
      $fatal(1, "Duplicate B response");
    end
  endtask

  initial begin
    req = '0;
    req.r_ready = 1'b1;
    mem_exokay = '0;
    mem_err = '0;
    rst_n = 1'b0;
    repeat (3) @(negedge clk);
    rst_n = 1'b1;

    // No participating bank can confirm an exclusive write.
    check_write(1'b1, '{4'h0},                   2'b00, 2'b00, axi_pkg::RESP_OKAY);
    check_write(1'b1, '{4'h0, 4'h0},             2'b11, 2'b11, axi_pkg::RESP_OKAY);
    // Empty beats are neutral, including a trailing empty beat under B backpressure.
    check_write(1'b1, '{4'h0, 4'h8},             2'b10, 2'b01, axi_pkg::RESP_EXOKAY);
    check_write(1'b1, '{4'h1, 4'h0},             2'b01, 2'b10, axi_pkg::RESP_EXOKAY);
    check_write(1'b1, '{4'h1, 4'h0, 4'h4, 4'h0}, 2'b11, 2'b00, axi_pkg::RESP_EXOKAY);
    // A previous nonempty burst must not affect an empty one.
    check_write(1'b1, '{4'h0},                   2'b11, 2'b00, axi_pkg::RESP_OKAY);
    // All strobed banks must confirm. An error on any strobed beat takes priority.
    check_write(1'b1, '{4'hf},                   2'b01, 2'b00, axi_pkg::RESP_OKAY);
    check_write(1'b1, '{4'h2, 4'h8},             2'b10, 2'b00, axi_pkg::RESP_OKAY);
    check_write(1'b1, '{4'h2, 4'h8},             2'b11, 2'b01, axi_pkg::RESP_SLVERR);
    check_write(1'b1, '{4'hf},                   2'b11, 2'b00, axi_pkg::RESP_EXOKAY);
    check_write(1'b0, '{4'hf},                   2'b11, 2'b00, axi_pkg::RESP_OKAY);
    $display("Passed write response checks (HideStrb=%b, SpillB=%b)", TbHideStrb, TbSpillB);
    $finish;
  end

  initial begin
    repeat (500) @(posedge clk);
    $fatal(1, "Timeout waiting for AXI write response checks");
  end
endmodule
