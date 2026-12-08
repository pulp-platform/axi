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

/// Terminates an unmapped AXI4-Lite target with an error response.
/// Read and write channels operate independently. Each response is held until accepted.
module axi_lite_err_slv #(
  parameter int unsigned AxiDataWidth = 32,
  parameter type req_lite_t = logic,
  parameter type resp_lite_t = logic,
  parameter axi_pkg::resp_t Resp = axi_pkg::RESP_DECERR,
  parameter logic [AxiDataWidth-1:0] RespData = '0
) (
  input  logic clk_i,
  input  logic rst_ni,
  input  req_lite_t  slv_req_i,
  output resp_lite_t slv_resp_o
);
  logic aw_pending_q, w_pending_q, r_pending_q;
  logic aw_ready, w_ready, ar_ready, b_valid, r_valid;

  // Buffer one AW and one W independently, including W-before-AW.
  // READY and VALID depend only on registered state and reset.
  assign aw_ready = rst_ni && !aw_pending_q;
  assign w_ready  = rst_ni && !w_pending_q;
  assign ar_ready = rst_ni && !r_pending_q;
  assign b_valid  = rst_ni && aw_pending_q && w_pending_q;
  assign r_valid  = rst_ni && r_pending_q;

  assign slv_resp_o = '{
    aw_ready: aw_ready,
    w_ready:  w_ready,
    b:        '{resp: Resp},
    b_valid:  b_valid,
    ar_ready: ar_ready,
    r:        '{data: RespData, resp: Resp},
    r_valid:  r_valid
  };

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      aw_pending_q <= 1'b0;
      w_pending_q  <= 1'b0;
      r_pending_q  <= 1'b0;
    end else begin
      if (b_valid && slv_req_i.b_ready) begin
        aw_pending_q <= 1'b0;
        w_pending_q  <= 1'b0;
      end else begin
        if (aw_ready && slv_req_i.aw_valid) aw_pending_q <= 1'b1;
        if (w_ready && slv_req_i.w_valid)   w_pending_q  <= 1'b1;
      end
      if (r_valid && slv_req_i.r_ready)        r_pending_q <= 1'b0;
      else if (ar_ready && slv_req_i.ar_valid) r_pending_q <= 1'b1;
    end
  end

  // pragma translate_off
  initial begin
    assert (Resp == axi_pkg::RESP_DECERR || Resp == axi_pkg::RESP_SLVERR)
      else $fatal(1, "AXI4-Lite error endpoint requires DECERR or SLVERR");
  end
  // pragma translate_on
endmodule

/// Interface wrapper for the AXI4-Lite error slave.
module axi_lite_err_slv_intf #(
  parameter int unsigned AXI_ADDR_WIDTH = 32,
  parameter int unsigned AXI_DATA_WIDTH = 32,
  parameter axi_pkg::resp_t RESP = axi_pkg::RESP_DECERR,
  parameter logic [AXI_DATA_WIDTH-1:0] RESP_DATA = '0
) (
  input logic clk_i,
  input logic rst_ni,
  AXI_LITE.Slave slv
);
  typedef logic [AXI_ADDR_WIDTH-1:0] addr_t;
  typedef logic [AXI_DATA_WIDTH-1:0] data_t;
  typedef logic [AXI_DATA_WIDTH/8-1:0] strb_t;
  `AXI_LITE_TYPEDEF_ALL_CT(lite, req_lite_t, resp_lite_t, addr_t, data_t, strb_t)

  req_lite_t req;
  resp_lite_t resp;

  `AXI_LITE_ASSIGN_TO_REQ(req, slv)
  `AXI_LITE_ASSIGN_FROM_RESP(slv, resp)

  axi_lite_err_slv #(
    .AxiDataWidth ( AXI_DATA_WIDTH ),
    .req_lite_t   ( req_lite_t      ),
    .resp_lite_t  ( resp_lite_t     ),
    .Resp         ( RESP           ),
    .RespData     ( RESP_DATA      )
  ) i_err (
    .clk_i,
    .rst_ni,
    .slv_req_i  ( req  ),
    .slv_resp_o ( resp )
  );

  // pragma translate_off
  initial begin
    assert (AXI_ADDR_WIDTH == slv.AXI_ADDR_WIDTH)
      else $fatal(1, "AXI4-Lite address width mismatch");
    assert (AXI_DATA_WIDTH == slv.AXI_DATA_WIDTH)
      else $fatal(1, "AXI4-Lite data width mismatch");
  end
  // pragma translate_on
endmodule
