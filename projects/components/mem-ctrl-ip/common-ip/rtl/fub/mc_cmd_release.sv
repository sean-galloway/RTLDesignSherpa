// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_cmd_release
// Purpose: The scheduler plane's command release line: the in-order command
//          FIFO between the pick and the DFI command path, the CMD_DELAY
//          release (a token per command, matured CMD_DELAY cycles after its
//          push, so a write's data leads its command to the DFI), and the
//          FAST_RD_RELEASE bypass (commands skip the delay while no write is
//          in the line). Moved out of mc_scheduler_plane unchanged
//          (memory-controllers BUG-009) so the release can be proved on its
//          own; FAST_REARM_SPAN adds the span re-arm (see g_span).
// Parameters:
//   - CMD_W:           command word width (the plane's packed command)
//   - CMD_FIFO_DEPTH:  command FIFO depth
//   - CMD_DELAY:       pick-to-DFI release delay, aclk cycles (0 = none)
//   - FAST_RD_RELEASE: build the zero-delay bypass (runtime enable fast_rd_en_i)
//   - FAST_REARM_SPAN: build the span re-arm (runtime select
//                      fast_rearm_span_i; 0 / unselected = the idle-run rule,
//                      bit-identical to the plane before BUG-009)
// Notes:
//   - head_op_i / head_act2_i / head_pre2_i are the FIFO head's command(s),
//     decoded by the parent from cmd_data_o (the span rule reads them on a pop).
//   - Timing CSRs are static during traffic (host-written at init).
// Documentation: projects/components/mem-ctrl-ip/common-ip/docs/common_mas (the scheduler plane chapter)
`timescale 1ns / 1ps
`include "reset_defs.svh"

module mc_cmd_release
    import mc_common_pkg::*;
#(
    parameter int CMD_W           = 32,
    parameter int CMD_FIFO_DEPTH  = 16,
    parameter int CMD_DELAY       = 6,
    parameter bit FAST_RD_RELEASE = 1'b0,
    parameter bit FAST_REARM_SPAN = 1'b0
)(
    input  logic             aclk,
    input  logic             aresetn,
    // from the pick
    input  logic             push_valid_i,
    output logic             push_ready_o,
    input  logic [CMD_W-1:0] push_data_i,
    input  dram_op_e         push_op_i,
    // to the DFI command path
    output logic             cmd_valid_o,
    input  logic             cmd_ready_i,
    output logic [CMD_W-1:0] cmd_data_o,
    output logic             head_valid_o,      // the FIFO holds a command
    input  dram_op_e         head_op_i,         // the head's command (decoded by the parent)
    input  logic             head_act2_i,       // ... and its DUAL_ISSUE lane ACT / PRE
    input  logic             head_pre2_i,
    output logic             push_fast_o,       // this cycle's push is zero-delay (debug / formal)
    // control
    input  logic             init_done_i,
    input  logic             fast_rd_en_i,
    input  logic             fast_rearm_span_i,
    input  logic             hold_i,            // the pick keeps the bus quiet (LPDDR2 ZQ hold)
    // timing CSRs (MC cycles)
    input  logic [15:0]      t_rfc_i,
    input  logic [7:0]       t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i, t_faw_i,
    input  logic [7:0]       t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i, t_ccd_l_i, t_ccd_s_i, t_rrd_l_i, t_rrd_s_i,
    input  logic [7:0]       t_rp_ap_rd_i, t_rp_ap_wr_i, t_rfc_pb_i,
    input  logic [15:0]      t_zqcs_i
);

    logic w_cmd_rd_valid, w_cmd_pop;
    logic [$clog2(CMD_FIFO_DEPTH+1)-1:0] w_cmd_fifo_count;   // entries, for the token-balance check below
    gaxi_fifo_sync #(.DATA_WIDTH(CMD_W), .DEPTH(CMD_FIFO_DEPTH)) u_cmd_fifo (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (push_valid_i),
        .wr_ready   (push_ready_o),
        .wr_data    (push_data_i),
        .rd_ready   (w_cmd_pop),
        .count      (w_cmd_fifo_count),
        .rd_valid   (w_cmd_rd_valid),
        .rd_data    (cmd_data_o)
    );

    // ---- fixed-delay release (CMD_DELAY) ------------------------------------
    // Every command leaves CMD_DELAY cycles after the pick fires it, so a WR's
    // data (drained from the write CAM ~5 + BURST_WORDS cycles after commit)
    // reaches the DFI ahead of its command. A uniform shift keeps the pick's
    // fire-time JEDEC spacing exactly. Reads pay the lead without needing it.
    //
    // FAST_RD_RELEASE: a command may skip the delay (release on push) while
    // r_fast is set. r_fast is SET only after the line has been empty (no push,
    // FIFO empty, no token in the shift) for CMD_DELAY + S_MAX cycles, S_MAX the
    // largest programmed spacing: every command already sent has reached the
    // DFI and every constraint it started has expired in DRAM time, so a
    // zero-delay command cannot land inside one. It is CLEARED by a WR push,
    // and that WR takes the full delay: raising the delay only widens gaps,
    // and from that WR on the stream is the uniform-delay stream, so nothing
    // after it is later than without this option. Tokens never overtake: in
    // fast mode the shift register is empty and every token matures on push.
    // fast_rd_en_i gates the SET and forces a CLEAR, so dropping it mid-traffic
    // only returns the stream to the uniform delay; with it held low r_fast
    // never sets and the stream is the uniform-delay stream.
    localparam int TOKW = $clog2(CMD_FIFO_DEPTH + 1);
    logic            w_cmd_push, w_tok_mature, w_fast_now, w_tok_in;
    logic [1:0]      w_tok_matured;   // tokens maturing THIS cycle: 0, 1 or 2 (see g_cmd_delay)
    logic [TOKW-1:0] r_tok_cnt;
    assign w_cmd_push = push_valid_i && push_ready_o;
    generate if (CMD_DELAY > 0) begin : g_cmd_delay
        logic [CMD_DELAY-1:0] r_tok_shift;
        assign w_tok_in = w_cmd_push && !w_fast_now;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) r_tok_shift <= '0;
            else if (CMD_DELAY > 1)     r_tok_shift <= {r_tok_shift[CMD_DELAY-2:0], w_tok_in};
            else                        r_tok_shift <= CMD_DELAY'(w_tok_in);
        )
        // Two tokens can mature in ONE cycle: the shift's output (a slow push
        // from CMD_DELAY cycles ago) and a fast push now. They were ORed here,
        // and the lost token left one command in the FIFO with no token for
        // the rest of the run: every command after it was released only by
        // the NEXT command's push, so a REF with nothing behind it waited for
        // the ACT that followed and the two left one cycle apart (pumice
        // BUG-033, 2026-11-07: board ILA, r_tok_cnt reading 0 through whole
        // bursts where a healthy run reads 1). Count them separately; the
        // consumer takes at most one per cycle through r_tok_cnt.
        assign w_tok_mature  = r_tok_shift[CMD_DELAY-1] || (w_cmd_push && w_fast_now);
        assign w_tok_matured = 2'(r_tok_shift[CMD_DELAY-1]) + 2'(w_cmd_push && w_fast_now);

        if (FAST_RD_RELEASE) begin : g_fast
            // S_MAX + CMD_DELAY from the (static, host-written) timing CSRs,
            // by a SERIAL SCAN (memory-controllers MC-007, ISSUE-001 row 8,
            // 2026-11-07): one CSR per cycle through a 16:1 mux and one
            // compare, the pass result latched every 16 cycles. The earlier
            // form was a two-stage 16-input max tree (~180 LUT / 98 FF) for
            // a value that never changes during traffic; before that, a
            // one-cycle tree was a 17-level CSR path at 100 MHz. The lag
            // (at most 32 cycles after a CSR write) is invisible: r_gm resets
            // to all-ones (never fast) until the first pass completes.
            // The self-close's tRP_AP_RD / tRP_AP_WR are not scanned: a legal
            // set has each at most tRC - tRAS (the close's ACT distance is
            // tRC), so tRC bounds them.
            logic [15:0] w_tv [16];
            logic [3:0]  r_scan_idx;
            logic [15:0] r_scan_max, r_gm;
            logic [16:0] r_smax, r_idle;
            logic        r_fast, w_line_empty;
            assign w_tv = '{t_rfc_i, 16'(t_rcd_i), 16'(t_rp_i), 16'(t_ras_i),
                            16'(t_rc_i), 16'(t_wr_i), 16'(t_rtp_i), 16'(t_faw_i),
                            16'(t_rrd_i), 16'(t_wtr_i), 16'(t_rtw_i), 16'(t_ccd_i),
                            16'(t_ccd_l_i), 16'(t_ccd_s_i), 16'(t_rrd_l_i), 16'(t_rrd_s_i)};
            logic [15:0] w_scan_cur, w_scan_nxt;
            assign w_scan_cur = w_tv[r_scan_idx];
            assign w_scan_nxt = (r_scan_idx == 4'd0) ? w_scan_cur
                              : ((w_scan_cur > r_scan_max) ? w_scan_cur : r_scan_max);
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn)) begin
                    r_scan_idx <= '0; r_scan_max <= '0; r_gm <= '1;
                end else begin
                    r_scan_idx <= r_scan_idx + 4'd1;
                    r_scan_max <= w_scan_nxt;
                    if (r_scan_idx == 4'd15) r_gm <= w_scan_nxt;
                end
            )
            logic [15:0] w_gm;
            assign w_gm = r_gm;
            assign w_line_empty = !w_cmd_push && !w_cmd_rd_valid && (r_tok_shift == '0);
            // w_arm: the span rule's re-arm (g_span below); 0 unless built and
            // selected, which leaves the idle-run rule exactly as it was
            logic w_arm, w_span_sel;
            // A ZQ hold is timed at the pick from its MRW's grant, and the MRW
            // may have left here CMD_DELAY cycles later: a zero-delay command
            // straight after the hold would shorten it on the wire
            // (memory-controllers ISSUE-023). No re-arm from the hold until
            // CMD_DELAY cycles after it.
            logic [$clog2(CMD_DELAY+1)-1:0] r_hold_tail;
            logic                           w_hold_blk;
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn))   r_hold_tail <= '0;
                else if (hold_i)              r_hold_tail <= $bits(r_hold_tail)'(CMD_DELAY);
                else if (r_hold_tail != '0)   r_hold_tail <= r_hold_tail - 1'b1;
            )
            assign w_hold_blk = hold_i || (r_hold_tail != '0);
            assign w_fast_now   = (r_fast || w_arm) && !(w_cmd_push && is_write_op(push_op_i));
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn)) begin
                    r_smax <= '1; r_idle <= '0; r_fast <= 1'b0;
                end else begin
                    r_smax <= 17'(w_gm) + 17'(CMD_DELAY);
                    r_idle <= w_line_empty ? ((r_idle == '1) ? r_idle : r_idle + 17'd1) : '0;
                    if (!fast_rd_en_i || (w_cmd_push && is_write_op(push_op_i)))
                        r_fast <= 1'b0;
                    // SET only on an idle cycle. r_idle crossing r_smax says
                    // the line WAS empty for r_smax cycles; a push in this very
                    // cycle is a slow push whose token enters the shift, and
                    // fast mode one cycle later would put that slow token in
                    // flight beside fast pushes -- the state "the shift is
                    // empty in fast mode" above assumes away, and the one that
                    // let the ORed maturity drop a token (pumice BUG-033).
                    else if (w_span_sel ? w_arm : (init_done_i && (r_idle >= r_smax) && w_line_empty && !w_hold_blk))
                        r_fast <= 1'b1;
                end
            )

            // ---- span re-arm (FAST_REARM_SPAN; memory-controllers BUG-009) ----
            // The idle-run rule above re-arms only after the line has been
            // empty for the LARGEST timing CSR + CMD_DELAY: tRFC-class, so a
            // stream of single reads spaced closer than that after a write
            // phase never re-arms, and each slow read keeps the next idle run
            // short (basalt TASK-005 on gabbro: fast 36 % -> 9 % of a run).
            //
            // What a zero-delay command Y must respect is the spacing JEDEC
            // requires from each EARLIER delayed command X, measured from the
            // cycle X reached the DFI (its pop -- later than fire + CMD_DELAY
            // when the DFI path holds it). The pick enforced that spacing at
            // fire time, so it is only at risk across the delayed->zero-delay
            // seam. A write is never zero-delay (its push clears r_fast and it
            // takes the full delay), so only spacings INTO a non-write command
            // count. span(X) = the longest of those that X starts:
            //   ACT       tRCD, tRAS, tRC, tRRD(_L/_S), tFAW, and the
            //             auto-precharge close it bounds: tRAS + tRP_AP_*
            //   RD        tRTP, tCCD(_L/_S);   RDA: also tRTP + tRP_AP_RD
            //   WR        tWTR, tWR, tCCD(_L/_S);   WRA: also tWR + tRP_AP_WR
            //   PRE/PREA  tRP;   REF/REFpb tRFC, tRFCpb;   ZQCS tZQCS
            //   anything else (MRS, ZQCL, SREF*, DPD, MPC): every term above,
            //             the old scan and CMD_DELAY + 1 -- never earlier
            //             than the idle-run rule would have re-armed.
            // A DUAL_ISSUE word's lane ACT / PRE adds its span (head_act2_i /
            // head_pre2_i). r_wait counts down the longest span still open;
            // the release re-arms on a cycle when it is zero AND the line
            // holds nothing (FIFO empty, no token in the shift, no pop still
            // being folded in), and that cycle's own push is already
            // zero-delay. So a delayed token never travels beside zero-delay
            // ones -- the state pumice BUG-033's "empty in the set cycle"
            // guard protects -- by construction, at no cost: the push the
            // idle-run rule would have turned away is the first fast one.
            // Proved in formal/mc_common/mc_cmd_release.
            if (FAST_REARM_SPAN) begin : g_span
                function automatic logic [16:0] f_mx(input logic [16:0] a, input logic [16:0] b);
                    return (a > b) ? a : b;
                endfunction
                logic [16:0] r_sp_act, r_sp_rd, r_sp_rda, r_sp_wr, r_sp_wra, r_sp_pre, r_sp_ref, r_sp_zq, r_sp_oth;
                logic [16:0] w_ccd, w_ap_max, w_sp_act, w_sp_rd, w_sp_rda, w_sp_wr, w_sp_wra, w_sp_ref, w_sp_all;
                assign w_ccd    = f_mx(17'(t_ccd_i), f_mx(17'(t_ccd_l_i), 17'(t_ccd_s_i)));
                assign w_ap_max = f_mx(17'(t_rp_ap_rd_i), 17'(t_rp_ap_wr_i));
                assign w_sp_act = f_mx(f_mx(f_mx(17'(t_rcd_i), 17'(t_ras_i)), f_mx(17'(t_rc_i), 17'(t_faw_i))),
                                       f_mx(f_mx(17'(t_rrd_i), f_mx(17'(t_rrd_l_i), 17'(t_rrd_s_i))),
                                            17'(t_ras_i) + w_ap_max));
                assign w_sp_rd  = f_mx(17'(t_rtp_i), w_ccd);
                assign w_sp_rda = f_mx(w_sp_rd, 17'(t_rtp_i) + 17'(t_rp_ap_rd_i));
                assign w_sp_wr  = f_mx(f_mx(17'(t_wtr_i), 17'(t_wr_i)), w_ccd);
                assign w_sp_wra = f_mx(w_sp_wr, 17'(t_wr_i) + 17'(t_rp_ap_wr_i));
                assign w_sp_ref = f_mx(17'(t_rfc_i), 17'(t_rfc_pb_i));
                assign w_sp_all = f_mx(f_mx(f_mx(w_sp_act, w_sp_rda), f_mx(w_sp_wra, w_sp_ref)),
                                       f_mx(f_mx(17'(t_rp_i), 17'(t_zqcs_i)), 17'(r_gm)));
                // the spans come from host-written CSRs that do not move
                // during traffic: registered, off every live path
                `ALWAYS_FF_RST(aclk, aresetn,
                    if (`RST_ASSERTED(aresetn)) begin
                        r_sp_act <= '1; r_sp_rd <= '1; r_sp_rda <= '1; r_sp_wr <= '1; r_sp_wra <= '1;
                        r_sp_pre <= '1; r_sp_ref <= '1; r_sp_zq <= '1; r_sp_oth <= '1;
                    end else begin
                        r_sp_act <= w_sp_act;  r_sp_rd  <= w_sp_rd;  r_sp_rda <= w_sp_rda;
                        r_sp_wr  <= w_sp_wr;   r_sp_wra <= w_sp_wra; r_sp_pre <= 17'(t_rp_i);
                        r_sp_ref <= w_sp_ref;  r_sp_zq  <= 17'(t_zqcs_i);
                        r_sp_oth <= ((w_sp_all >= 17'h1FFFF - 17'(CMD_DELAY + 1)) ? 17'h1FFFF
                                                                                    : w_sp_all + 17'(CMD_DELAY + 1));
                    end
                )
                // the popped word's span, from the head the DFI takes this cycle
                logic [16:0] w_pop_span, w_op_span;
                always_comb begin
                    case (head_op_i)
                        OP_NOP:            w_op_span = '0;
                        OP_ACT:            w_op_span = r_sp_act;
                        OP_RD:             w_op_span = r_sp_rd;
                        OP_RDA:            w_op_span = r_sp_rda;
                        OP_WR:             w_op_span = r_sp_wr;
                        OP_WRA:            w_op_span = r_sp_wra;
                        OP_PRE, OP_PREA:   w_op_span = r_sp_pre;
                        OP_REF, OP_REFPB:  w_op_span = r_sp_ref;
                        OP_ZQCS:           w_op_span = r_sp_zq;
                        default:           w_op_span = r_sp_oth;
                    endcase
                end
                assign w_pop_span = f_mx(w_op_span, f_mx(head_act2_i ? r_sp_act : '0, head_pre2_i ? r_sp_pre : '0));
                // fold the pop in one cycle later (the pop is a DFI-path
                // signal; the span mux and compare stay off it); the re-arm
                // waits that cycle out through r_pop_d
                logic        r_pop_d, r_wait_z;
                logic [16:0] r_pop_span, r_wait, w_wait_nxt, w_wait_dec;
                assign w_wait_dec = (r_wait != '0) ? (r_wait - 17'd1) : '0;
                assign w_wait_nxt = r_pop_d ? f_mx(w_wait_dec, r_pop_span) : w_wait_dec;
                `ALWAYS_FF_RST(aclk, aresetn,
                    if (`RST_ASSERTED(aresetn)) begin
                        r_pop_d <= 1'b0; r_pop_span <= '0; r_wait <= '0; r_wait_z <= 1'b1;
                    end else begin
                        r_pop_d    <= w_cmd_pop;
                        r_pop_span <= w_pop_span;
                        r_wait     <= w_wait_nxt;
                        r_wait_z   <= (w_wait_nxt == '0);
                    end
                )
                assign w_span_sel = fast_rearm_span_i;
                assign w_arm = w_span_sel && fast_rd_en_i && init_done_i && r_wait_z && !r_pop_d
                            && !w_cmd_rd_valid && (r_tok_shift == '0) && !w_hold_blk;
            end else begin : g_no_span
                assign w_span_sel = 1'b0;
                assign w_arm      = 1'b0;
                wire _unused_span = &{1'b0, fast_rearm_span_i, head_op_i, head_act2_i, head_pre2_i,
                                      t_rp_ap_rd_i, t_rp_ap_wr_i, t_rfc_pb_i, t_zqcs_i};
            end
        end else begin : g_no_fast
            assign w_fast_now = 1'b0;
            wire _unused_fast = &{1'b0, fast_rd_en_i, fast_rearm_span_i, hold_i, head_op_i, head_act2_i, head_pre2_i,
                                  init_done_i, push_op_i,
                                  t_rfc_i, t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i, t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i, t_ccd_l_i, t_ccd_s_i, t_rrd_l_i, t_rrd_s_i, t_rp_ap_rd_i, t_rp_ap_wr_i, t_rfc_pb_i, t_zqcs_i};
        end
    end else begin : g_cmd_nodelay
        assign w_fast_now   = 1'b0;
        wire _unused_fast = &{1'b0, fast_rd_en_i, fast_rearm_span_i, hold_i, head_op_i, head_act2_i, head_pre2_i,
                              init_done_i, push_op_i,
                              t_rfc_i, t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i, t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i, t_ccd_l_i, t_ccd_s_i, t_rrd_l_i, t_rrd_s_i, t_rp_ap_rd_i, t_rp_ap_wr_i, t_rfc_pb_i, t_zqcs_i};
        assign w_tok_in      = 1'b0;
        assign w_tok_mature  = w_cmd_push;
        assign w_tok_matured = 2'(w_cmd_push);
    end endgenerate

    assign cmd_valid_o = w_cmd_rd_valid && ((r_tok_cnt != '0) || w_tok_mature);
    assign w_cmd_pop   = cmd_valid_o && cmd_ready_i;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_tok_cnt <= '0;
        else r_tok_cnt <= r_tok_cnt + TOKW'(w_tok_matured)
                                    - (w_cmd_pop    ? TOKW'(1) : TOKW'(0));
    )

    // Token balance: every entry in the FIFO owns exactly one token, pending
    // in r_tok_cnt or travelling in the shift. An entry without a token is the
    // pumice BUG-033 orphan (released only by the NEXT push's token, so every
    // command leaves a push late and a REF waits for the ACT behind it). The
    // count is sim-visible like the DFI planes' hold counters; a non-zero
    // total is an accounting defect, whatever the data check says.
`ifdef VERILATOR
    logic [31:0] r_tok_orphan_cycles;
    logic [TOKW-1:0] w_tok_pending;
    generate if (CMD_DELAY > 0) begin : g_tok_bal
        assign w_tok_pending = r_tok_cnt + TOKW'($countones(g_cmd_delay.r_tok_shift));
    end else begin : g_tok_bal_nodelay
        assign w_tok_pending = r_tok_cnt;
    end endgenerate
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_tok_orphan_cycles <= '0;
        else if (TOKW'(w_cmd_fifo_count) != w_tok_pending) r_tok_orphan_cycles <= r_tok_orphan_cycles + 1;
    )
    final $display("MC_SCHEDULER_PLANE: command FIFO entries != pending release tokens for %0d cycles (0 = balanced)",
                   r_tok_orphan_cycles);
`endif

    assign head_valid_o = w_cmd_rd_valid;
    assign push_fast_o  = w_cmd_push && w_fast_now;

endmodule : mc_cmd_release
