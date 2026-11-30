#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_gyrfalcon_contracts_kmaps
# Purpose: Build gyrfalcon_signal_contracts.xlsx: interface contracts and the
#          decision tables of the built RTL (riscv-ip/gyrfalcon-rv32ima
#          TASK-002).  Method: vault/handbook/design/signal-contracts-and-kmaps.md.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/docs/gyrfalcon_mas/
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29
"""gyrfalcon signal contracts and decision tables.

Every decision is a Python mirror of the verbatim RTL expression, quoted
with its file:line and registered in CITES; verify_citations() fails the run
if the RTL moved under a quote.  Decision tables are the three-part form:
the term list, the invariants (each checked to exclude at least one and not
every combination), and the table, ILLEGAL rows naming the invariant that
removes them.  Small dense decisions also get a K-map with the derived
minimal cover compared against the RTL's sum of products.

Covers gyrfalcon-owned logic only; the shared blocks (decode, ALU, CSR file)
are common-rv32i's workbook.

Run:  source env_python; python3 projects/components/riscv-ip/gyrfalcon-rv32ima/docs/gen_gyrfalcon_contracts_kmaps.py
"""

import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "gyrfalcon_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl                                                  # noqa: E402

from kmaps.citations import verify_citations                     # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet          # noqa: E402

A = "projects/components/riscv-ip/gyrfalcon-rv32ima/rtl"
CORE = f"{A}/top/gyrfalcon_core.sv"
LSU = f"{A}/fub/gyrfalcon_lsu.sv"
REN = f"{A}/fub/gyrfalcon_rename.sv"
RS = f"{A}/fub/gyrfalcon_rs.sv"
ROB = f"{A}/fub/gyrfalcon_rob.sv"

# (path, line, snippet): each quoted expression, checked on every run.
CITES = [
    (CORE, 260, "assign w_fb_rem   = w_fb_cnt - (2'(w_fire[0]) + 2'(w_fire[1]));"),
    (CORE, 263, "assign w_f_avail  = r_pc[2] ? 2'd1 : 2'd2;"),
    (CORE, 264, "assign w_fb_take  = (w_fb_rem == 2'd2) ? 2'd0 :"),
    (CORE, 265, "(w_fb_rem == 2'd1) ? 2'd1 : w_f_avail;"),
    (CORE, 363, "assign d_serial[s] = (d_ser[s] != SER_NONE) || d_ecall_brk[s];"),
    (CORE, 368, "assign d_has_rd[s] = d_rd_wen[s] && (d_rd[s] != 5'd0) && !d_exc[s];"),
    (CORE, 369, "assign d_to_alu[s] = !d_exc[s] && !d_serial[s] && !d_mem[s] && !d_fence[s];"),
    (CORE, 371, "assign d_jal_ok[s]     = d_jump[s] && !d_exc[s] && (d_jal_target[s][1:0] == 2'b00);"),
    (CORE, 476, "assign w_s0_alu0 = d_to_alu[0] && !d_m[0] && !alu0_full &&"),
    (CORE, 477, "(alu1_full || (alu0_free >= alu1_free));"),
    (CORE, 478, "assign w_s0_alu1 = d_to_alu[0] && !w_s0_alu0 && !alu1_full;"),
    (CORE, 479, "assign w_f0 = alu0_free - (AEW+1)'(w_s0_alu0);"),
    (CORE, 480, "assign w_f1 = alu1_free - (AEW+1)'(w_s0_alu1);"),
    (CORE, 481, "assign w_s1_alu0 = d_to_alu[1] && !d_m[1] && (w_f0 != '0) &&"),
    (CORE, 482, "((w_f1 == '0) || (w_f0 >= w_f1));"),
    (CORE, 483, "assign w_s1_alu1 = d_to_alu[1] && !w_s1_alu0 && (w_f1 != '0);"),
    (CORE, 488, "assign w_stall0   = (rob_free == '0) ||"),
    (CORE, 489, "(d_has_rd[0] && (rn_free_cnt == '0)) ||"),
    (CORE, 490, "(d_to_alu[0] && !w_s0_alu0 && !w_s0_alu1) ||"),
    (CORE, 491, "(d_mem[0] && ls_full) ||"),
    (CORE, 492, "(d_mem[0] && d_we[0] && sq_full) ||"),
    (CORE, 493, "(d_serial[0] && !rob_empty) ||"),
    (CORE, 494, "r_ser_busy;"),
    (CORE, 495, "assign w_stall1   = (rob_free < (RW+1)'(2)) ||"),
    (CORE, 496, "(d_has_rd[1] &&"),
    (CORE, 497, "(rn_free_cnt < (RW+1)'(1) + (RW+1)'(d_has_rd[0]))) ||"),
    (CORE, 498, "(d_to_alu[1] && !w_s1_alu0 && !w_s1_alu1) ||"),
    (CORE, 499, "(d_mem[1] && (d_mem[0] || ls_full)) ||"),
    (CORE, 500, "(d_mem[1] && d_we[1] && sq_full) ||"),
    (CORE, 501, "d_serial[1] || d_serial[0] || d_jump[0];"),
    (CORE, 502, "assign w_fire0 = r_fb_v[0] && !w_stall0 && !w_flush;"),
    (CORE, 503, "assign w_fire1 = (DISPATCH_W == 2) && w_fire0 && r_fb_v[1] && !w_stall1;"),
    (CORE, 508, "assign w_jal_redirect = (w_fire0 && d_jal_ok[0]) || (w_fire1 && d_jal_ok[1]);"),
    (CORE, 531, "assign w_ls_slot  = !d_mem[0];"),
    (CORE, 547, "assign cm_alloc = {c1_commit && (hx_rd[1] != 5'd0), c_commit && (hx_rd[0] != 5'd0)};"),
    (CORE, 750, ".sel_en        (!w_hold),"),
    (CORE, 774, "assign w_mdu_free = mdu_idle &&"),
    (CORE, 775, "!(r_x_valid && r_x_pay.m_op && (!MUL_DSP || r_x_pay.funct3[2]));"),
    (CORE, 780, "if (u == 0)                         w_elig[e] = 1'b1;"),
    (CORE, 781, "else if (!p.m_op)                   w_elig[e] = !lsu_cdb1_claim;"),
    (CORE, 782, "else if (MUL_DSP && !p.funct3[2])   w_elig[e] = 1'b1;"),
    (CORE, 783, "else                                w_elig[e] = w_mdu_free;"),
    (CORE, 786, "assign w_hold = (u == 0) && r_x_valid && m_out_v;"),
    (CORE, 840, "assign w_taken    = (r_x_pay.branch && w_cond) || r_x_pay.jump || r_x_pay.jalr;"),
    (CORE, 844, "assign w_misalign = w_taken && w_target[1];"),
    (CORE, 855, "assign o_mispredict = !r_x_pay.jump && (w_next_pc != w_pc4);"),
    (CORE, 918, "assign mdu_take = mdu_done && !r_m2_valid;"),
    (CORE, 951, "assign m_out_v  = r_m2_valid || mdu_done;"),
    (CORE, 1069, ".sq_commit        ({1'b0, c_commit && h_is_store} + {1'b0, c1_commit && hx_is_store[1]}),"),
    (CORE, 1131, "assign hc_wen    = (hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0);"),
    (CORE, 1139, "assign hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)));"),
    (CORE, 1148, "assign c_irq      = h_valid && csr_irq_pending;"),
    (CORE, 1150, "assign c_exc      = h_valid && !c_irq &&"),
    (CORE, 1151, "((h_done && (h_exc != EXC_NONE)) || hc_ill);"),
    (CORE, 1152, "assign c_ser_go   = h_valid && !c_irq && !c_exc && (h_ser != SER_NONE) &&"),
    (CORE, 1153, "((h_ser != SER_FENCEI) || sq_drained);"),
    (CORE, 1154, "assign c_fence_go = h_valid && !c_irq && !c_exc && h_done && h_fence && sq_drained;"),
    (CORE, 1155, "assign c_normal   = h_valid && !c_irq && !c_exc && h_done && !h_fence &&"),
    (CORE, 1156, "(h_ser == SER_NONE);"),
    (CORE, 1158, "assign c_trap   = c_irq || c_exc;"),
    (CORE, 1159, "assign c_commit = c_ser_go || c_fence_go || c_normal;"),
    (CORE, 1160, "assign c_retire = c_trap || c_commit;"),
    (CORE, 1165, "assign c1_commit = (COMMIT_W == 2) && c_normal && !h_mispredict &&"),
    (CORE, 1166, "hx_valid[1] && hx_done[1] && (hx_exc[1] == EXC_NONE) &&"),
    (CORE, 1167, "!hx_fence[1] && (hx_ser[1] == SER_NONE) && !hx_mispredict[1];"),
    (CORE, 1168, "assign c_mret   = c_ser_go && (h_ser == SER_MRET);"),
    (CORE, 1169, "assign c_fencei = c_ser_go && (h_ser == SER_FENCEI);"),
    (CORE, 1172, "assign w_flush = c_trap || c_mret || c_fencei || (c_normal && h_mispredict);"),
    (CORE, 1211, "assign w_irq_block = c_mret || (r_mret_shadow && !c_retire);"),
    (CORE, 1254, "assign cdb_v[0]    = c_csr_wb || (m_out_v ? m_has_rd : g_alu[0].o_wen);"),
    (CORE, 1257, "assign cdb_v[1]    = g_alu[1].o_wen || cb_wen;"),
    (LSU, 141, "assign sq_drained = (r_sq_cmt == r_sq_head);"),
    (LSU, 164, "if ((ds < sq_dist(ls_ent_sq[e], r_sq_head)) && !r_sq_addr_v[s]) ok = 1'b0;"),
    (LSU, 166, "ls_elig[e] = ls_ent_valid[e] && (ls_ent_store[e] || (ok && !r_wait[e]));"),
    (LSU, 213, "(r_sq_addr[s] == w_addr[31:2]) && |(r_sq_strb[s] & w_strb) &&"),
    (LSU, 223, "assign w_a_load    = r_a_valid & ~r_a_store;"),
    (LSU, 224, "assign w_ld_fault  = w_a_load & w_mis;"),
    (LSU, 225, "assign w_ld_fwd    = w_a_load & ~w_mis & w_hit &"),
    (LSU, 226, "((r_sq_strb[w_hit_slot] & w_strb) == w_strb);"),
    (LSU, 227, "assign w_ld_replay = w_a_load & ~w_mis & w_hit & ~w_ld_fwd;"),
    (LSU, 228, "assign w_ld_mem    = w_a_load & ~w_mis & ~w_hit;"),
    (LSU, 230, "assign cdb1_claim = w_a_load;"),
    (LSU, 233, "assign ca_valid = r_a_valid & (r_a_store | w_mis) & ~flush;"),
    (LSU, 240, "assign rs_dealloc_valid = r_a_valid & ~w_ld_replay;"),
    (LSU, 279, "assign w_drain = ~w_a_load & (r_sq_head != r_sq_cmt);"),
    (LSU, 310, "r_sq_cmt <= r_sq_cmt + (SW+1)'(sq_commit);"),
    (REN, 105, "return (v[0] && (t[0] == p)) || (v[1] && (t[1] == p));"),
    (REN, 109, "assign w_head1   = r_head + (FW+1)'(has_rd[0]);"),
    (REN, 112, "assign free_cnt  = r_tail - r_head;"),
    (REN, 116, "assign w_byp1 = {has_rd[0] && (rd[0] == rs1[1]), 1'b0};"),
    (REN, 118, "assign w_bypd = {has_rd[0] && (rd[0] == rd[1]),  1'b0};"),
    (REN, 127, "rdy1[s]   = !w_byp1[s] && (~r_busy[m1] | on_cdb(m1, cdb_valid, cdb_tag));"),
    (REN, 129, "pd_old[s] = w_bypd[s] ? pd_new[0] : r_spec_map[rd[s]];"),
    (RS, 112, "w_hit1[e][c] = cdb_valid[c] && (cdb_tag[c] == r_ps1[e]) && !r_rdy1[e];"),
    (RS, 115, "w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] &&"),
    (RS, 116, "(r_rdy1[e] || (|w_hit1[e])) &&"),
    (RS, 117, "(r_rdy2[e] || (|w_hit2[e]));"),
    (RS, 134, "sel_valid = sel_valid && sel_en;"),
    (RS, 166, "assign w_ins_idx[1] = ins_valid[0] ? w_free1 : w_free0;"),
    (ROB, 153, "assign free_cnt     = (RW+1)'(ROB_ENTRIES) - w_count;"),
    (ROB, 230, "assign head_valid[0] = (w_count != '0);"),
    (ROB, 231, "assign head_valid[1] = (w_count > (RW+1)'(1));"),
]

STATUS = ("Stage-3 RTL (riscv-ip/gyrfalcon-rv32ima TASK-001 stage 3: dual issue and dual commit). "
          "Later stages add rows; a planned structure has no sheet until it is RTL.")


# ---------------------------------------------------------------------------
# The three-part decision table
# ---------------------------------------------------------------------------
def decision_table(km, name, source, terms, invariants, outputs, note=""):
    """terms: [(name, verbatim RTL, cite)].  invariants: [(id, text, cite,
    pred(env) -> True when the combination is possible)].  outputs:
    [(name, fn(env) -> value)].  Every combination of the terms is a row; a
    row an invariant forbids is ILLEGAL(id).  Each invariant must remove at
    least one row and not all of them, or the run fails."""
    names = [t[0] for t in terms]
    km.table(f"{name}: terms", source, ["term", "definition (verbatim RTL)", "cite"],
             [list(t) for t in terms])
    rows, legal = [], 0
    removed = {inv[0]: 0 for inv in invariants}
    for bits in itertools.product((0, 1), repeat=len(names)):
        env = dict(zip(names, bits))
        bad = [inv[0] for inv in invariants if not inv[3](env)]
        for b in bad:
            removed[b] += 1
        if bad:
            rows.append(list(bits) + ["ILLEGAL " + ",".join(bad)] + ["-"] * len(outputs))
        else:
            legal += 1
            rows.append(list(bits) + ["legal"] + [int(f(env)) if isinstance(f(env), bool) else f(env)
                                                  for _, f in outputs])
    total = 2 ** len(names)
    for iid, n in removed.items():
        if n == 0 or n == total:
            raise SystemExit(f"{name}: invariant {iid} removes {n} of {total} rows "
                             f"(vacuous or inverted)")
    if invariants:
        km.table(f"{name}: invariants", source, ["#", "invariant", "cite", "rows removed"],
                 [[i[0], i[1], i[2], removed[i[0]]] for i in invariants])
    km.table(f"{name}: decision table ({legal} legal of {total})", source,
             names + ["legal"] + [o[0] for o in outputs], rows, note)


# ---------------------------------------------------------------------------
# Contract sheets
# ---------------------------------------------------------------------------
def build_core_contract(wb):
    rows = [
        ("Fetch", "imem_addr", "32", "out", "r_pc",
         "The PC register; changes only on a cycle with mem_wait = 0. Word aligned except after a "
         "misaligned target (which traps at the ROB head before anything fetched there commits).",
         "imem_addr is stable while mem_wait = 1", ""),
        ("Fetch", "imem_rdata", "64", "in", "memory",
         "The 8-byte-aligned pair holding imem_addr in the same cycle (combinational read, the cacheless "
         "contract): [31:0] offset 0, [63:32] offset 4. From offset 4 the core takes one instruction.",
         "-", "Stage 5: the I$ pair, with a stall"),
        ("Data", "dmem_req", "1", "out", "gyrfalcon_lsu",
         "One request a cycle: the load in stage A that misses the store buffer, else the drain of the "
         "oldest committed store. Gated by mem_wait (0 while it is high).",
         "dmem_req && mem_wait never", ""),
        ("Data", "dmem_wstrb", "4", "out", "gyrfalcon_lsu",
         "Nonzero only on a drain. A drained entry is a committed store; a wrong-path or trapped "
         "store never drains.",
         "writes + committed-in-buffer == retired stores at the stop (checked by GyrfalconTB on every run)",
         "The out-of-order replacement for peregrine's 'every request retires': a load may read on a wrong path"),
        ("Data", "dmem_addr / dmem_wdata", "32 / 32", "out", "gyrfalcon_lsu",
         "Word address; lane-aligned data with the strobes.", "-", ""),
        ("Data", "dmem_rdata", "32", "in", "memory",
         "The word for the previous cycle's request (registered read); held while no request is taken.",
         "-", ""),
        ("Hold", "mem_wait", "1", "in", "memory",
         "1: every register in the core holds this cycle (adv = 0), and no request or retire happens.",
         "rvfi_valid && mem_wait never", ""),
        ("Interrupts", "irq_software / irq_timer / irq_external", "1 each", "in", "platform",
         "Levels. Sampled by rv32_csr into a registered decision; taken on the ROB head instruction.",
         "an interrupt never retires an empty ROB", "Untested until the stage-5 interrupt suite"),
        ("RVFI", "rvfi_valid", "COMMIT_W", "out", "commit",
         "Per slot (slot 0 the older): an instruction leaves (commit or trap) this cycle, mem_wait = 0. "
         "Slot 1 retires only with slot 0, and only a plain commit (no trap, fence, serializing kind or "
         "mispredict).",
         "rvfi_valid[1] implies rvfi_valid[0]; rvfi_order[1] == rvfi_order[0] + 1", ""),
        ("RVFI", "rvfi_trap / rvfi_trap_cause", "per slot", "out", "commit",
         "The head trapped (exception, or interrupted); the mcause written. Slot 0 only.",
         "trap beat: rvfi_rd_addr == 0, no memory mask, next beat at rvfi_pc_wdata", ""),
        ("RVFI", "rvfi_rd_addr / rvfi_rd_wdata", "5 / 32", "out", "commit",
         "rd and its value (PRF read at commit; the CSR's old value for a CSR op); 0 for none or a trap.",
         "rd_addr == 0 implies rd_wdata == 0", ""),
        ("RVFI", "rvfi_mem_*", "-", "out", "commit",
         "Committed load / store: word address, byte mask, the word read, lane-aligned store data.",
         "-", ""),
        ("RVFI", "rvfi_rob_idx / rvfi_iss_seq / rvfi_dsp_lat", "per slot RW / 16 / 16", "out", "commit",
         "ROB index; issue sequence number (station selects in order, ALU0 / ALU1 / LS within a cycle); "
         "dispatch-to-commit cycles (G19).", "rvfi_rob_idx[1] == rvfi_rob_idx[0] + 1", ""),
        ("RVFI", "rvfi_bp_*", "-", "out", "commit",
         "Predictor observation: always not-taken until stage 4; rvfi_bp_mispredict marks a committed "
         "branch / JALR that flushed.", "-", ""),
    ]
    contract_sheet(wb, "C_core_ports", "gyrfalcon_core ports",
                   "Contracts at the core boundary. " + STATUS, rows)


def build_internal_contract(wb):
    rows = [
        ("CDB", "cdb_v[0] / cdb_tag[0] / cdb_data[0]", "1 / PW / 32", "-", "head CSR unit | M unit | ALU0",
         "A result: writes the PRF and clears the busy bit at the edge; wakes station entries and the "
         "dispatching instructions this cycle. Priority CSR, multiplier, divider, ALU0 (which holds).",
         "c_csr_wb never with an M result or ALU0 (a serializing instruction runs alone)", ""),
        ("CDB", "cdb_v[1] / cdb_tag[1] / cdb_data[1]", "1 / PW / 32", "-", "ALU1 | LSU stage B",
         "As CDB0.", "ALU1 valid and cb_wen never together: ALU1's select is off while a load is in A "
         "(cdb1_claim)", "The LSU first (G11); the M unit is on CDB0 (stage 2)"),
        ("CDB", "tags vs data", "-", "-", "-",
         "cdb_v and cdb_tag come from registers (execute register, B register); cdb_data is late "
         "(ALU output, aligned load word) and goes only to the PRF and the operand muxes.",
         "select never depends on cdb_data", "The wakeup/select timing argument"),
        ("Completion", "cmp_valid[0..2] / cmp_idx", "3 / 3 x RW", "-", "ALU0; ALU1 or LSU B; LSU A",
         "Marks a ROB entry done with its exception, next PC (ALU ports), memory fields and operand "
         "values.", "the three indices differ in a cycle", ""),
        ("Station", "ins_valid[1:0] / ins_rdy1 / ins_rdy2", "-", "in", "dispatch",
         "Two insert ports with the sources' readiness (not busy, or on a CDB this cycle). Port 0 takes "
         "the lowest free entry, port 1 the next.",
         "an unused source is p0 and ready; inserts <= free_count; LS port 1 is 0", ""),
        ("Station", "sel_valid / sel_byp1 / sel_byp2", "-", "out", "station",
         "Oldest ready entry; bypass one-hot names the CDB carrying a source woken this cycle.",
         "sel_byp is one-hot or zero", ""),
        ("Station (LS)", "dealloc / replay", "-", "in", "gyrfalcon_lsu",
         "A's verdict on the entry it holds: done (dealloc) or back to waiting (replay, partial overlap).",
         "exactly one of dealloc / replay for each entry that reaches A, unless flushed", ""),
        ("Rename", "alloc[1:0] / pd_new[1:0]", "2 / 2 x PW", "in / out", "dispatch",
         "Pops the free list per slot for an rd other than x0; slot 1 takes the entry after slot 0's. "
         "Slot 1's sources and old mapping see slot 0's rd (intra-pair bypass).",
         "alloc[1] implies the slot-0 dispatch; allocations <= free_cnt (dispatch stalls)", ""),
        ("Rename", "commit_alloc[1:0] / commit_pd_old", "2 / 2 x PW", "in", "commit",
         "Pushes the old mappings in order, advances the committed head, writes the committed map "
         "(slot 1 last).",
         "free-list conservation: [chead, tail) always holds ROB_ENTRIES registers", "Targeted formal, planned"),
        ("Store buffer", "sq_alloc / sq_commit / drain", "1 / 2 / -", "-", "dispatch / commit / LSU",
         "Program-order allocation (one a cycle: one memory op per dispatch pair); commit pointer, "
         "advanced by 0..2; in-order drain of committed entries, one a cycle.",
         "head <= cmt <= tail (with wrap)", ""),
    ]
    contract_sheet(wb, "C_internal", "gyrfalcon internal interfaces",
                   "Contracts between the core's blocks. " + STATUS, rows)


# ---------------------------------------------------------------------------
# Decision sheets
# ---------------------------------------------------------------------------
def build_dispatch(wb):
    km = new_kmap_sheet(wb, "D_dispatch", widths=(34, 12, 12, 12, 12, 12, 12, 12))
    km.sheet_intro("Dispatch: fetch buffer, stall, fire, steering (two slots)", [STATUS])
    decision_table(
        km, "Fetch take (w_fb_take)", f"{CORE}:260-265",
        [("rem2", "w_fb_rem == 2: both buffer slots stay", f"{CORE}:264"),
         ("rem1", "w_fb_rem == 1: one stays (moved to slot 0)", f"{CORE}:265"),
         ("off4", "r_pc[2]: the PC is at offset 4 of its pair", f"{CORE}:263")],
        [("I1", "the buffer keeps two or one or none, not two and one", f"{CORE}:260",
          lambda e: not (e["rem2"] and e["rem1"]))],
        [("w_fb_take", lambda e: 0 if e["rem2"] else 1 if e["rem1"] else (1 if e["off4"] else 2)),
         ("pc_step", lambda e: 4 * (0 if e["rem2"] else 1 if e["rem1"] else (1 if e["off4"] else 2)))],
        "Fetch fills what the buffer does not keep, from the pair: a pair that dispatched only its "
        "first slot keeps the second (no refetch). Redirects (flush, JAL) empty the buffer instead.")
    decision_table(
        km, "w_stall0 (slot 0)", f"{CORE}:488-494",
        [("rob_none", "rob_free == 0", f"{ROB}:153"),
         ("need_preg", "d_has_rd[0] && rn_free_cnt == 0", f"{CORE}:489"),
         ("no_station", "d_to_alu[0] && !w_s0_alu0 && !w_s0_alu1", f"{CORE}:490"),
         ("ls_blocked", "(d_mem[0] && ls_full) || (d_mem[0] && d_we[0] && sq_full)", f"{CORE}:491-492"),
         ("ser_wait", "(d_serial[0] && !rob_empty) || r_ser_busy", f"{CORE}:493-494")],
        [("I1", "no free register only with the ROB full (sizing invariant, NUM_PREGS = 32 + "
          "ROB_ENTRIES): need_preg implies rob_none", f"{REN}:112",
          lambda e: not (e["need_preg"] and not e["rob_none"])),
         ("I2", "an instruction is at most one of: an ALU op, a memory op, a serializing instruction "
          "(d_to_alu excludes d_mem and d_serial): no_station and ls_blocked never together",
          f"{CORE}:369", lambda e: not (e["no_station"] and e["ls_blocked"]))],
        [("w_stall0", lambda e: any(e.values()))],
        "Any legal 1 stalls slot 0 (and so slot 1). Rows with need_preg = 1 and rob_none = 0 are "
        "ILLEGAL(I1); the rename suite counts both together.")
    km.kmap("w_fire0", f"{CORE}:502",
            "w_fire0 = r_fb_v[0] && !w_stall0 && !w_flush",
            [("fb_v0", "the buffer's slot 0 holds an instruction", f"{CORE}:502"),
             ("w_stall0", "the OR above", f"{CORE}:488"),
             ("w_flush", "commit flushes this cycle", f"{CORE}:1172")],
            lambda v, st, f: int(v and not st and not f),
            "EXACTLY ONE 1-cell (valid, no stall, no flush). A 1 under w_flush would dispatch an "
            "instruction the flush is discarding.",
            depends_only_on="these three; every structural limit is folded into w_stall0.",
            rtl_sop="fb_v0 & !w_stall0 & !w_flush")
    decision_table(
        km, "w_fire1 (slot 1 beside slot 0)", f"{CORE}:495-503",
        [("fire0", "w_fire0", f"{CORE}:502"),
         ("fb_v1", "r_fb_v[1]: the buffer holds a second instruction", f"{CORE}:503"),
         ("pair_rule", "d_serial[1] || d_serial[0] || d_jump[0]", f"{CORE}:501"),
         ("mem_pair", "d_mem[1] && d_mem[0] (one LS insert a cycle)", f"{CORE}:499"),
         ("res1", "the other w_stall1 terms: ROB < 2 free, registers for both, slot-1 station room, "
          "LS / store buffer full", f"{CORE}:495-500")],
        [],
        [("w_fire1", lambda e: e["fire0"] and e["fb_v1"] and not e["pair_rule"]
          and not e["mem_pair"] and not e["res1"])],
        "One legal 1 row. DISPATCH_W = 1 ties w_fire1 to 0. Slot 1 never dispatches alone: the "
        "buffer keeps it, and it becomes slot 0 next cycle.")
    decision_table(
        km, "Slot-0 steering (w_s0_alu0 / w_s0_alu1)", f"{CORE}:476-478",
        [("d_to_alu", "!d_exc && !d_serial && !d_mem && !d_fence", f"{CORE}:369"),
         ("d_m", "rv32i_decode.m_op (an M op: ALU1's station only)", f"{CORE}:476"),
         ("alu0_full", "g_alu[0].w_full", f"{CORE}:476"),
         ("alu1_full", "g_alu[1].w_full", f"{CORE}:477"),
         ("ge", "alu0_free >= alu1_free", f"{CORE}:477")],
        [("I1", "a full station has 0 free entries: alu0_full and not alu1_full implies !ge", f"{CORE}:477",
          lambda e: not (e["alu0_full"] and not e["alu1_full"] and e["ge"])),
         ("I2", "alu1_full and not alu0_full implies ge", f"{CORE}:477",
          lambda e: not (e["alu1_full"] and not e["alu0_full"] and not e["ge"])),
         ("I3", "an M op is an ALU-class instruction (not exception, serializing, memory or fence): "
          "d_m implies d_to_alu", f"{CORE}:369",
          lambda e: not (e["d_m"] and not e["d_to_alu"]))],
        [("w_s0_alu0", lambda e: e["d_to_alu"] and not e["d_m"] and not e["alu0_full"]
          and (e["alu1_full"] or e["ge"])),
         ("w_s0_alu1", lambda e: (e["d_to_alu"]
                                  and not (e["d_to_alu"] and not e["d_m"] and not e["alu0_full"]
                                           and (e["alu1_full"] or e["ge"]))
                                  and not e["alu1_full"]))],
        "Never both 1. An M op goes to ALU1 or nowhere (then slot 0 stalls). Both 0 with an ALU op "
        "only when both stations are full.")
    decision_table(
        km, "Slot-1 steering (w_s1_alu0 / w_s1_alu1)", f"{CORE}:479-483",
        [("d_to_alu1", "d_to_alu[1]", f"{CORE}:369"),
         ("d_m1", "d_m[1]", f"{CORE}:481"),
         ("f0z", "w_f0 == 0: ALU0 has no entry left after slot 0's choice", f"{CORE}:479"),
         ("f1z", "w_f1 == 0: ALU1 likewise", f"{CORE}:480"),
         ("ge1", "w_f0 >= w_f1", f"{CORE}:482")],
        [("I1", "f0z and not f1z implies !ge1 (0 < w_f1)", f"{CORE}:482",
          lambda e: not (e["f0z"] and not e["f1z"] and e["ge1"])),
         ("I2", "f1z implies ge1 (w_f0 >= 0)", f"{CORE}:482",
          lambda e: not (e["f1z"] and not e["ge1"])),
         ("I3", "d_m1 implies d_to_alu1", f"{CORE}:369",
          lambda e: not (e["d_m1"] and not e["d_to_alu1"]))],
        [("w_s1_alu0", lambda e: e["d_to_alu1"] and not e["d_m1"] and not e["f0z"]
          and (e["f1z"] or e["ge1"])),
         ("w_s1_alu1", lambda e: e["d_to_alu1"]
          and not (e["d_to_alu1"] and not e["d_m1"] and not e["f0z"] and (e["f1z"] or e["ge1"]))
          and not e["f1z"])],
        "The slot-0 rule on the counts slot 0 leaves. Both slots in one station uses its second "
        "insert port (gyrfalcon_rs port 1 takes the next free entry). Both 0 with an ALU op: no room "
        "left for slot 1, which waits in the buffer.")


def build_commit(wb):
    km = new_kmap_sheet(wb, "D_commit", widths=(30, 10, 10, 10, 10, 10, 10, 10, 12, 10, 10))
    km.sheet_intro("Commit at the ROB head", [STATUS,
                   "One instruction a cycle. Priority: interrupt > exception > the head's own commit."])
    decision_table(
        km, "Commit outcome", f"{CORE}:1148-1172",
        [("h_valid", "ROB not empty", f"{ROB}:230"),
         ("irq", "csr_irq_pending (registered)", f"{CORE}:1148"),
         ("exc", "(h_done && (h_exc != EXC_NONE)) || hc_ill", f"{CORE}:1151"),
         ("ser", "h_ser != SER_NONE", f"{CORE}:1152"),
         ("fence", "h_fence", f"{CORE}:1154"),
         ("done", "h_done", f"{CORE}:1155"),
         ("drained", "sq_drained (committed stores all in memory); for a serializing head only "
          "fence.i reads it, mapped here as 'fence.i waits'", f"{LSU}:141")],
        [("I1", "ser and fence are different instructions: never both", f"{CORE}:1154",
          lambda e: not (e["ser"] and e["fence"])),
         ("I2", "a fence completes at dispatch: fence implies done", f"{CORE}:1154",
          lambda e: not (e["fence"] and not e["done"])),
         ("I3", "a serializing head (CSR op, mret, fence.i; ecall / ebreak carry SER_NONE) is never done: "
          "it executes at the head (alloc_done = d_exc || d_fence); its exc can only be hc_ill",
          f"{CORE}:1151", lambda e: not (e["ser"] and e["done"])),
         ("I4", "an empty ROB has no head state: !h_valid forces the rest to 0 in this table",
          f"{ROB}:230", lambda e: e["h_valid"] or not any(v for k, v in e.items() if k != "h_valid"))],
        [("c_irq", lambda e: e["h_valid"] and e["irq"]),
         ("c_exc", lambda e: e["h_valid"] and not e["irq"] and e["exc"]),
         ("c_ser_go(fence.i)", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["ser"]
          and e["drained"]),
         ("c_fence_go", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["done"]
          and e["fence"] and e["drained"]),
         ("c_normal", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["done"]
          and not e["fence"] and not e["ser"])],
        "At most one output is 1 on every legal row. The serializing column is drawn for fence.i (the "
        "only one that reads drained); a CSR op or mret goes whenever ser = 1 and no irq / exc.")
    km.kmap("w_flush", f"{CORE}:1172",
            "w_flush = c_trap || c_mret || c_fencei || (c_normal && h_mispredict)",
            [("c_trap", "c_irq || c_exc", f"{CORE}:1158"),
             ("c_redir_ser", "c_mret || c_fencei (a serializing commit that redirects)", f"{CORE}:1168-1169"),
             ("c_normal", "the head's normal commit", f"{CORE}:1155"),
             ("h_mispredict", "the head's mispredict bit", f"{CORE}:1172")],
            lambda t, s, n, m: (None if (t and (s or n)) or (s and n) else int(t or s or (n and m))),
            "c_trap, c_redir_ser and c_normal are mutually exclusive (X where two are 1). The flush is "
            "every trap, every mret / fence.i, and a normal commit only with the mispredict bit.",
            depends_only_on="these four; the redirect target is a separate mux (w_redirect_pc).",
            rtl_sop="c_trap | c_redir_ser | c_normal & h_mispredict",
            relations=[("c_trap excludes the head's commit (c_ser_go and c_normal require !c_irq && !c_exc)",
                        lambda t, s, n, m: not (t and (s or n)), f"{CORE}:1152-1155"),
                       ("a head is serializing or normal, never both",
                        lambda t, s, n, m: not (s and n), f"{CORE}:1155-1156")])
    km.kmap("c1_commit (the second commit slot)", f"{CORE}:1165-1167",
            "c1_commit = (COMMIT_W == 2) && c_normal && !h_mispredict && hx_valid[1] && hx_done[1] && "
            "(hx_exc[1] == EXC_NONE) && !hx_fence[1] && (hx_ser[1] == SER_NONE) && !hx_mispredict[1]",
            [("c_normal", "slot 0 commits normally", f"{CORE}:1155"),
             ("h_mis", "h_mispredict: slot 0 flushes", f"{CORE}:1165"),
             ("ready1", "hx_valid[1] && hx_done[1]: the entry behind the head is complete", f"{CORE}:1166"),
             ("plain1", "no exception, fence, serializing kind or mispredict in slot 1", f"{CORE}:1166-1167")],
            lambda n, m, r, p: int(n and not m and r and p),
            "EXACTLY ONE 1-cell. Slot 1 never commits with a slot-0 trap, serializing commit, fence or "
            "flush, so recovery and rv32_csr stay single-slot (owner decision 2026-11-29).",
            depends_only_on="these four (and COMMIT_W = 2).",
            rtl_sop="c_normal & !h_mis & ready1 & plain1")
    km.kmap("w_irq_block (mret progress rule)", f"{CORE}:1211",
            "w_irq_block = c_mret || (r_mret_shadow && !c_retire)",
            [("c_mret", "an mret commits", f"{CORE}:1168"),
             ("r_mret_shadow", "w_irq_block last cycle", f"{CORE}:1211"),
             ("c_retire", "the head leaves", f"{CORE}:1160")],
            lambda m, s, r: None if (m and not r) else int(m or (s and not r)),
            "Holds the interrupt decision low from an mret until the next instruction leaves the head. "
            "X where c_mret without c_retire (an mret commit is a retire).",
            rtl_sop="c_mret | r_mret_shadow & !c_retire",
            relations=[("c_mret implies c_retire", lambda m, s, r: not (m and not r), f"{CORE}:1159-1168")])
    km.kmap("hc_ill (head CSR unit)", f"{CORE}:1139",
            "hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)))",
            [("hc_is_csr", "h_valid && h_ser == SER_CSR", f"{CORE}:1139"),
             ("hc_exists", "rv32_csr.r_exists", f"{CORE}:1139"),
             ("hc_wen", "(hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0)", f"{CORE}:1131"),
             ("ro", "hc_addr[11:10] == 2'b11 (read-only range)", f"{CORE}:1139")],
            lambda c, x, w, r: int(c and (not x or (w and r))),
            "Illegal when the CSR is missing, or when the op writes a read-only CSR. A read of a "
            "read-only CSR (csrrs with rs1 = x0) is legal.",
            rtl_sop="hc_is_csr & !hc_exists | hc_is_csr & hc_wen & ro")


def build_lsu(wb):
    km = new_kmap_sheet(wb, "D_lsu", widths=(30, 10, 10, 10, 10, 12, 12, 12, 12, 12))
    km.sheet_intro("LSU: load outcome in stage A, eligibility, the data port", [STATUS])
    decision_table(
        km, "Load outcome in stage A", f"{LSU}:223-228",
        [("a_load", "r_a_valid & ~r_a_store", f"{LSU}:223"),
         ("mis", "w_mis (half: offset bit 0; word: offset != 0)", f"{LSU}:224"),
         ("hit", "w_hit: an older entry with its address overlaps the load's bytes", f"{LSU}:213"),
         ("cover", "(r_sq_strb[w_hit_slot] & w_strb) == w_strb", f"{LSU}:226")],
        [("I1", "cover is defined only for a hit: !hit rows are drawn with cover = 0", f"{LSU}:226",
          lambda e: e["hit"] or not e["cover"])],
        [("w_ld_fault", lambda e: e["a_load"] and e["mis"]),
         ("w_ld_fwd", lambda e: e["a_load"] and not e["mis"] and e["hit"] and e["cover"]),
         ("w_ld_replay", lambda e: e["a_load"] and not e["mis"] and e["hit"] and not e["cover"]),
         ("w_ld_mem", lambda e: e["a_load"] and not e["mis"] and not e["hit"]),
         ("cdb1_claim", lambda e: e["a_load"])],
        "With a_load = 1 exactly one of fault / fwd / replay / mem is 1 on every legal row. cdb1_claim "
        "is a_load regardless of the outcome (an ALU1 slot is lost on a fault or replay).")
    km.kmap("ls_elig[e] (conservative disambiguation)", f"{LSU}:166",
            "ls_elig[e] = ls_ent_valid[e] && (ls_ent_store[e] || (ok && !r_wait[e]))",
            [("valid", "ls_ent_valid[e]", f"{LSU}:166"),
             ("store", "ls_ent_store[e]", f"{LSU}:166"),
             ("ok", "every buffer entry older than the load's tail snapshot has its address", f"{LSU}:164"),
             ("wait", "r_wait[e]: replayed, waiting for a drain", f"{LSU}:166")],
            lambda v, s, o, w: int(v and (s or (o and not w))),
            "A store is always eligible (its operands are the station's business). A load needs every "
            "older store address known and no pending replay wait.",
            rtl_sop="valid & store | valid & ok & !wait")
    km.kmap("w_drain", f"{LSU}:279",
            "w_drain = ~w_a_load & (r_sq_head != r_sq_cmt)",
            [("w_a_load", "a load holds stage A (registered fact)", f"{LSU}:223"),
             ("committed", "r_sq_head != r_sq_cmt: a committed entry waits", f"{LSU}:279")],
            lambda a, c: int(not a and c),
            "The drain takes the port only when stage A holds no load; decided off the A register so it "
            "is early. One 1-cell.",
            rtl_sop="!w_a_load & committed")


def build_stations(wb):
    km = new_kmap_sheet(wb, "D_stations", widths=(30, 10, 10, 10, 10, 10, 10, 10))
    km.sheet_intro("Reservation stations and rename readiness", [STATUS])
    km.kmap("w_ready[e]", f"{RS}:115-117",
            "w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] && (r_rdy1[e] || (|w_hit1[e])) && "
            "(r_rdy2[e] || (|w_hit2[e]))",
            [("valid", "r_valid[e]", f"{RS}:115"),
             ("issued", "r_issued[e] (KEEP stations only)", f"{RS}:115"),
             ("elig", "elig[e] (all 1 on the ALU stations)", f"{RS}:115"),
             ("src1", "r_rdy1[e] || |w_hit1[e]: ready, or on a CDB now", f"{RS}:116"),
             ("src2", "r_rdy2[e] || |w_hit2[e]", f"{RS}:117")],
            lambda v, i, el, a, b: int(v and not i and el and a and b),
            "One 1-cell. sel_valid is the OR over entries, then ANDed with sel_en.",
            rtl_sop="valid & !issued & elig & src1 & src2")
    km.kmap("ALU1 entry eligibility w_elig[e]", f"{CORE}:781-783",
            "!p.m_op ? !lsu_cdb1_claim : (MUL_DSP && !p.funct3[2]) ? 1 : w_mdu_free",
            [("m_op", "p.m_op: the entry is an M op", f"{CORE}:781"),
             ("pipe", "MUL_DSP && !p.funct3[2]: a multiply for the pipelined multiplier", f"{CORE}:782"),
             ("claim", "lsu_cdb1_claim: a load drives CDB1 next cycle", f"{LSU}:230"),
             ("mdu_free", "w_mdu_free: rv32_mdu idle and not about to start", f"{CORE}:774-775")],
            lambda m, pp, c, f: int((not c) if not m else (1 if pp else f)),
            "An ALU op yields to a load (LSU first, G11); an M op ignores CDB1 (its result is on CDB0); "
            "a multiply is always eligible; a divider op waits for the free divider. No X cells: "
            "pipe is 1 for many ALU ops too (funct3[2] = 0), it is simply not read for them.",
            rtl_sop="!m_op & !claim | m_op & pipe | m_op & mdu_free")
    km.kmap("rdy1[s] at dispatch (gyrfalcon_rename)", f"{REN}:127",
            "rdy1[s] = !w_byp1[s] && (~r_busy[m1] | on_cdb(m1, cdb_valid, cdb_tag))",
            [("byp", "w_byp1[s]: slot 1's rs1 is slot 0's rd (intra-pair)", f"{REN}:116"),
             ("busy", "r_busy[m1] (m1 = the map's register for rs1)", f"{REN}:127"),
             ("on_cdb", "m1 is on CDB0 or CDB1 this cycle", f"{REN}:105")],
            lambda y, b, c: None if (c and not b) else int(not y and (not b or c)),
            "Ready unless the source comes from slot 0 of the same pair (not even dispatched), or is "
            "busy and not being written now. X where on_cdb with not busy: a register is broadcast "
            "only by its producer, while busy. byp is 0 for slot 0.",
            rtl_sop="!byp & !busy | !byp & on_cdb",
            relations=[("a CDB writes only a busy register", lambda y, b, c: not (c and not b), f"{REN}:127")])
    decision_table(
        km, "Intra-pair rename (slot 1)", f"{REN}:109-129",
        [("has_rd0", "has_rd[0]: slot 0 allocates", f"{REN}:109"),
         ("rs_eq", "rd[0] == rs1[1] (or rs2[1])", f"{REN}:116"),
         ("rd_eq", "rd[0] == rd[1]", f"{REN}:118")],
        [],
        [("ps from slot 0", lambda e: bool(e["has_rd0"] and e["rs_eq"])),
         ("pd_old from slot 0", lambda e: bool(e["has_rd0"] and e["rd_eq"])),
         ("pd_new[1] = fl[head+1]", lambda e: bool(e["has_rd0"]))],
        "Slot 1 sees slot 0's rename without waiting for the map write. With has_rd0 = 0 (rd = x0, "
        "or an exception) slot 0 neither pops nor bypasses, and slot 1 pops fl[head].")


def build_munit(wb):
    km = new_kmap_sheet(wb, "D_munit", widths=(30, 10, 10, 10, 10, 10, 10, 12, 12))
    km.sheet_intro("The M unit on CDB0 (stage 2)", [STATUS])
    km.kmap("w_hold (ALU0 yields CDB0)", f"{CORE}:786",
            "w_hold = (u == 0) && r_x_valid && m_out_v",
            [("u0", "the instance is ALU0", f"{CORE}:786"),
             ("x_valid", "r_x_valid: the execute register holds an op", f"{CORE}:786"),
             ("m_out_v", "r_m2_valid || mdu_done", f"{CORE}:951")],
            lambda u, v, m: int(u and v and m),
            "One 1-cell: ALU0 with an op while an M result has CDB0. It keeps its register and its "
            "station selects nothing (sel_en = !w_hold). ALU1 never holds.",
            rtl_sop="u0 & x_valid & m_out_v")
    km.kmap("mdu_take (the divider's result leaves)", f"{CORE}:918",
            "mdu_take = mdu_done && !r_m2_valid",
            [("done", "mdu_done: the divider holds a result", f"{CORE}:918"),
             ("m2", "r_m2_valid: a product this cycle", f"{CORE}:918")],
            lambda d, m: int(d and not m),
            "The multiplier has CDB0 first (it cannot hold: one product a cycle); the divider's "
            "result waits in done. m_basic.s test 3 sweeps the two into the same cycle.",
            rtl_sop="done & !m2")
    decision_table(
        km, "CDB0 source", f"{CORE}:1254-1256",
        [("csr_wb", "c_csr_wb: the head CSR op writes rd", f"{CORE}:1254"),
         ("m2", "r_m2_valid", f"{CORE}:951"),
         ("done", "mdu_done", f"{CORE}:951"),
         ("alu0", "g_alu[0].r_x_valid", f"{CORE}:786")],
        [("I1", "a CSR op runs alone in the ROB (G17): when it writes back no M op is in flight",
          f"{CORE}:1254", lambda e: not (e["csr_wb"] and (e["m2"] or e["done"]))),
         ("I2", "and no ALU0 op either", f"{CORE}:1254",
          lambda e: not (e["csr_wb"] and e["alu0"]))],
        [("source", lambda e: "csr" if e["csr_wb"] else "mul" if e["m2"] else
          "div" if e["done"] else "alu0" if e["alu0"] else "-"),
         ("alu0_holds", lambda e: bool(e["alu0"] and (e["m2"] or e["done"]))),
         ("div_waits", lambda e: bool(e["done"] and e["m2"]))],
        "Priority csr > mul > div > alu0. A loser keeps its result: the divider in done, ALU0 in its "
        "execute register (w_hold). Loads never appear here: they are CDB1's.")


def build_alu(wb):
    km = new_kmap_sheet(wb, "D_alu", widths=(30, 10, 10, 10, 10, 10, 10, 10))
    km.sheet_intro("ALU execute: misalignment and mispredict", [STATUS])
    km.kmap("o_mispredict", f"{CORE}:855",
            "o_mispredict = !r_x_pay.jump && (w_next_pc != w_pc4)",
            [("jump", "JAL (fetched at its target at dispatch)", f"{CORE}:855"),
             ("taken", "w_taken: branch condition, JAL or JALR", f"{CORE}:840"),
             ("tgt_is_pc4", "w_target == PC + 4", f"{CORE}:855")],
            lambda j, t, p: int(not j and t and not p),
            "Predict-not-taken (stage 1): any taken branch or JALR whose target is not the fall-through "
            "mispredicts; a JAL never does (its ROB next PC is already the target).",
            rtl_sop="!jump & taken & !tgt_is_pc4")
    km.kmap("w_misalign", f"{CORE}:844",
            "w_misalign = w_taken && w_target[1]",
            [("taken", "w_taken", f"{CORE}:840"), ("tgt1", "w_target[1]", f"{CORE}:844")],
            lambda t, b: int(t and b),
            "IALIGN only on a taken transfer: a not-taken branch to a misaligned target is legal.",
            rtl_sop="taken & tgt1")


def _fix_timestamps(path, stamp):
    """Rewrite the saved workbook with a fixed modified time and fixed zip
    entry times, so a rerun on unchanged RTL is byte-identical."""
    import re
    import zipfile
    with zipfile.ZipFile(path) as zin:
        entries = [(i, zin.read(i.filename)) for i in zin.infolist()]
    iso = stamp.strftime("%Y-%m-%dT%H:%M:%SZ").encode()
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as zout:
        for info, data in entries:
            if info.filename == "docProps/core.xml":
                data = re.sub(rb"(<dcterms:modified[^>]*>)[^<]*(</dcterms:modified>)",
                              rb"\g<1>" + iso + rb"\g<2>", data)
            zi = zipfile.ZipInfo(info.filename, date_time=stamp.timetuple()[:6])
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = info.external_attr
            zout.writestr(zi, data)


def main():
    verify_citations(CITES, REPO)
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]
    build_core_contract(wb)
    build_internal_contract(wb)
    build_dispatch(wb)
    build_commit(wb)
    build_lsu(wb)
    build_stations(wb)
    build_munit(wb)
    build_alu(wb)
    # Byte-stable output.  openpyxl stamps dcterms:modified with the time of
    # the save whatever wb.properties says, and zip entries carry the write
    # time, so both are rewritten after the save.
    import datetime
    stamp = datetime.datetime(2026, 11, 29)
    wb.properties.created = stamp
    wb.properties.modified = stamp
    wb.save(XLSX)
    _fix_timestamps(XLSX, stamp)
    print(f"wrote {XLSX} ({len(CITES)} citations)")
    for name in wb.sheetnames:
        print(" ", name)


if __name__ == "__main__":
    main()
