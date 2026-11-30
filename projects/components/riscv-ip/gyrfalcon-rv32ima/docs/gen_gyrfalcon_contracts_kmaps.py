#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_gyrfalcon_contracts_kmaps
# Purpose: Build gyrfalcon_signal_contracts.xlsx: interface contracts and the
#          decision tables of the stage-1 RTL (riscv-ip/gyrfalcon-rv32ima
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
    (CORE, 309, "assign d_serial = (d_ser != SER_NONE) || d_ecall_brk;"),
    (CORE, 314, "assign d_has_rd = d_rd_wen && (d_rd != 5'd0) && !d_exc;"),
    (CORE, 315, "assign d_to_alu = !d_exc && !d_serial && !d_mem && !d_fence;"),
    (CORE, 383, "assign w_to_alu0 = d_to_alu && !d_m && !alu0_full &&"),
    (CORE, 384, "(alu1_full || (alu0_free >= alu1_free));"),
    (CORE, 385, "assign w_to_alu1 = d_to_alu && !w_to_alu0 && !alu1_full;"),
    (CORE, 387, "assign w_dsp_stall = rob_full ||"),
    (CORE, 388, "(d_has_rd && rn_free_empty) ||"),
    (CORE, 389, "(d_to_alu && !d_m && alu0_full && alu1_full) ||"),
    (CORE, 390, "(d_m && alu1_full) ||"),
    (CORE, 391, "(d_mem && ls_full) ||"),
    (CORE, 392, "(d_mem && d_we && sq_full) ||"),
    (CORE, 393, "(d_serial && !rob_empty) ||"),
    (CORE, 394, "r_ser_busy;"),
    (CORE, 395, "assign w_dsp_fire     = r_f_valid && !w_dsp_stall && !w_flush;"),
    (CORE, 396, "assign w_jal_redirect = w_dsp_fire && d_jump && !d_exc && (w_jal_target[1:0] == 2'b00);"),
    (CORE, 595, ".sel_en        (!w_hold),"),
    (CORE, 619, "assign w_mdu_free = mdu_idle &&"),
    (CORE, 620, "!(r_x_valid && r_x_pay.m_op && (!MUL_DSP || r_x_pay.funct3[2]));"),
    (CORE, 625, "if (u == 0)                         w_elig[e] = 1'b1;"),
    (CORE, 626, "else if (!p.m_op)                   w_elig[e] = !lsu_cdb1_claim;"),
    (CORE, 627, "else if (MUL_DSP && !p.funct3[2])   w_elig[e] = 1'b1;"),
    (CORE, 628, "else                                w_elig[e] = w_mdu_free;"),
    (CORE, 631, "assign w_hold = (u == 0) && r_x_valid && m_out_v;"),
    (CORE, 763, "assign mdu_take = mdu_done && !r_m2_valid;"),
    (CORE, 796, "assign m_out_v  = r_m2_valid || mdu_done;"),
    (CORE, 685, "assign w_taken    = (r_x_pay.branch && w_cond) || r_x_pay.jump || r_x_pay.jalr;"),
    (CORE, 689, "assign w_misalign = w_taken && w_target[1];"),
    (CORE, 700, "assign o_mispredict = !r_x_pay.jump && (w_next_pc != w_pc4);"),
    (CORE, 959, "assign hc_wen    = (hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0);"),
    (CORE, 967, "assign hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)));"),
    (CORE, 976, "assign c_irq      = h_valid && csr_irq_pending;"),
    (CORE, 978, "assign c_exc      = h_valid && !c_irq &&"),
    (CORE, 979, "((h_done && (h_exc != EXC_NONE)) || hc_ill);"),
    (CORE, 980, "assign c_ser_go   = h_valid && !c_irq && !c_exc && (h_ser != SER_NONE) &&"),
    (CORE, 981, "((h_ser != SER_FENCEI) || sq_drained);"),
    (CORE, 982, "assign c_fence_go = h_valid && !c_irq && !c_exc && h_done && h_fence && sq_drained;"),
    (CORE, 983, "assign c_normal   = h_valid && !c_irq && !c_exc && h_done && !h_fence &&"),
    (CORE, 984, "(h_ser == SER_NONE);"),
    (CORE, 986, "assign c_trap   = c_irq || c_exc;"),
    (CORE, 987, "assign c_commit = c_ser_go || c_fence_go || c_normal;"),
    (CORE, 989, "assign c_mret   = c_ser_go && (h_ser == SER_MRET);"),
    (CORE, 990, "assign c_fencei = c_ser_go && (h_ser == SER_FENCEI);"),
    (CORE, 993, "assign w_flush = c_trap || c_mret || c_fencei || (c_normal && h_mispredict);"),
    (CORE, 1032, "assign w_irq_block = c_mret || (r_mret_shadow && !c_retire);"),
    (CORE, 1075, "assign cdb_v[0]    = c_csr_wb || (m_out_v ? m_has_rd : g_alu[0].o_wen);"),
    (CORE, 1078, "assign cdb_v[1]    = g_alu[1].o_wen || cb_wen;"),
    (LSU, 140, "assign sq_drained = (r_sq_cmt == r_sq_head);"),
    (LSU, 163, "if ((ds < sq_dist(ls_ent_sq[e], r_sq_head)) && !r_sq_addr_v[s]) ok = 1'b0;"),
    (LSU, 165, "ls_elig[e] = ls_ent_valid[e] && (ls_ent_store[e] || (ok && !r_wait[e]));"),
    (LSU, 212, "(r_sq_addr[s] == w_addr[31:2]) && |(r_sq_strb[s] & w_strb) &&"),
    (LSU, 222, "assign w_a_load    = r_a_valid & ~r_a_store;"),
    (LSU, 223, "assign w_ld_fault  = w_a_load & w_mis;"),
    (LSU, 224, "assign w_ld_fwd    = w_a_load & ~w_mis & w_hit &"),
    (LSU, 225, "((r_sq_strb[w_hit_slot] & w_strb) == w_strb);"),
    (LSU, 226, "assign w_ld_replay = w_a_load & ~w_mis & w_hit & ~w_ld_fwd;"),
    (LSU, 227, "assign w_ld_mem    = w_a_load & ~w_mis & ~w_hit;"),
    (LSU, 229, "assign cdb1_claim = w_a_load;"),
    (LSU, 232, "assign ca_valid = r_a_valid & (r_a_store | w_mis) & ~flush;"),
    (LSU, 239, "assign rs_dealloc_valid = r_a_valid & ~w_ld_replay;"),
    (LSU, 278, "assign w_drain = ~w_a_load & (r_sq_head != r_sq_cmt);"),
    (REN, 99, "assign rdy1   = ~r_busy[ps1] | on_cdb(ps1, cdb_valid, cdb_tag);"),
    (REN, 103, "assign free_empty = (r_head == r_tail);"),
    (RS, 108, "w_hit1[e][c] = cdb_valid[c] && (cdb_tag[c] == r_ps1[e]) && !r_rdy1[e];"),
    (RS, 111, "w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] &&"),
    (RS, 112, "(r_rdy1[e] || (|w_hit1[e])) &&"),
    (RS, 130, "sel_valid = sel_valid && sel_en;"),
    (ROB, 131, "assign full      = (r_head[RW-1:0] == r_tail[RW-1:0]) && (r_head[RW] != r_tail[RW]);"),
]

STATUS = ("Stage-2 RTL (riscv-ip/gyrfalcon-rv32ima TASK-001 stage 2: the M unit). "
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
        ("Fetch", "imem_rdata", "32", "in", "memory",
         "The word at imem_addr in the same cycle (combinational read, the cacheless contract).",
         "-", "Stage 5: the I$ pair, with a stall"),
        ("Data", "dmem_req", "1", "out", "gyrfalcon_lsu",
         "One request a cycle: the load in stage A that misses the store buffer, else the drain of the "
         "oldest committed store. Gated by mem_wait (0 while it is high).",
         "dmem_req && mem_wait never", ""),
        ("Data", "dmem_wstrb", "4", "out", "gyrfalcon_lsu",
         "Nonzero only on a drain. A drained entry is a committed store; a wrong-path or trapped "
         "store never drains.",
         "count(dmem_req && dmem_wstrb != 0) == retired stores (checked by GyrfalconTB on every run)",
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
        ("RVFI", "rvfi_valid", "1", "out", "commit",
         "The head leaves (commit or trap) this cycle, mem_wait = 0. One a cycle in stage 1.",
         "rvfi_order increments by one per beat", ""),
        ("RVFI", "rvfi_trap / rvfi_trap_cause", "1 / 32", "out", "commit",
         "The head trapped (exception, or interrupted); the mcause written.",
         "trap beat: rvfi_rd_addr == 0, no memory mask, next beat at rvfi_pc_wdata", ""),
        ("RVFI", "rvfi_rd_addr / rvfi_rd_wdata", "5 / 32", "out", "commit",
         "rd and its value (PRF read at commit; the CSR's old value for a CSR op); 0 for none or a trap.",
         "rd_addr == 0 implies rd_wdata == 0", ""),
        ("RVFI", "rvfi_mem_*", "-", "out", "commit",
         "Committed load / store: word address, byte mask, the word read, lane-aligned store data.",
         "-", ""),
        ("RVFI", "rvfi_rob_idx", "RW", "out", "commit",
         "ROB index of the retiring instruction (G19).", "-", "Stage 3 adds issue order and latency"),
        ("RVFI", "rvfi_bp_*", "-", "out", "commit",
         "Predictor observation: always not-taken until stage 4; rvfi_bp_mispredict marks a committed "
         "branch / JALR that flushed.", "-", ""),
    ]
    contract_sheet(wb, "C_core_ports", "gyrfalcon_core ports",
                   "Contracts at the core boundary. " + STATUS, rows)


def build_internal_contract(wb):
    rows = [
        ("CDB", "cdb_v[0] / cdb_tag[0] / cdb_data[0]", "1 / PW / 32", "-", "ALU0 | head CSR unit",
         "A result: writes the PRF and clears the busy bit at the edge; wakes station entries and the "
         "dispatching instruction this cycle.",
         "ALU0 valid and c_csr_wb never together (a serializing instruction runs alone)", ""),
        ("CDB", "cdb_v[1] / cdb_tag[1] / cdb_data[1]", "1 / PW / 32", "-", "ALU1 | LSU stage B",
         "As CDB0.", "ALU1 valid and cb_wen never together: ALU1's select is off while a load is in A "
         "(cdb1_claim)", "Stage 2: the M unit joins, the LSU first"),
        ("CDB", "tags vs data", "-", "-", "-",
         "cdb_v and cdb_tag come from registers (execute register, B register); cdb_data is late "
         "(ALU output, aligned load word) and goes only to the PRF and the operand muxes.",
         "select never depends on cdb_data", "The wakeup/select timing argument"),
        ("Completion", "cmp_valid[0..2] / cmp_idx", "3 / 3 x RW", "-", "ALU0; ALU1 or LSU B; LSU A",
         "Marks a ROB entry done with its exception, next PC (ALU ports), memory fields and operand "
         "values.", "the three indices differ in a cycle", ""),
        ("Station", "ins_valid / ins_rdy1 / ins_rdy2", "-", "in", "dispatch",
         "Insert with the sources' readiness (not busy, or on a CDB this cycle).",
         "an unused source is p0 and ready", ""),
        ("Station", "sel_valid / sel_byp1 / sel_byp2", "-", "out", "station",
         "Oldest ready entry; bypass one-hot names the CDB carrying a source woken this cycle.",
         "sel_byp is one-hot or zero", ""),
        ("Station (LS)", "dealloc / replay", "-", "in", "gyrfalcon_lsu",
         "A's verdict on the entry it holds: done (dealloc) or back to waiting (replay, partial overlap).",
         "exactly one of dealloc / replay for each entry that reaches A, unless flushed", ""),
        ("Rename", "alloc / pd_new", "1 / PW", "in / out", "dispatch",
         "Pops the free list at dispatch for an rd other than x0.", "never with free_empty (dispatch stalls)", ""),
        ("Rename", "commit_alloc / commit_pd_old", "1 / PW", "in", "commit",
         "Pushes the old mapping, advances the committed head, writes the committed map.",
         "free-list conservation: [chead, tail) always holds ROB_ENTRIES registers", "Targeted formal, planned"),
        ("Store buffer", "sq_alloc / sq_commit / drain", "-", "-", "dispatch / commit / LSU",
         "Program-order allocation; commit pointer; in-order drain of committed entries.",
         "head <= cmt <= tail (with wrap)", ""),
    ]
    contract_sheet(wb, "C_internal", "gyrfalcon internal interfaces",
                   "Contracts between the core's blocks. " + STATUS, rows)


# ---------------------------------------------------------------------------
# Decision sheets
# ---------------------------------------------------------------------------
def build_dispatch(wb):
    km = new_kmap_sheet(wb, "D_dispatch", widths=(34, 12, 12, 12, 12, 12, 12, 12))
    km.sheet_intro("Dispatch: stall, fire, steering", [STATUS])
    decision_table(
        km, "w_dsp_stall", f"{CORE}:387-394",
        [("rob_full", "gyrfalcon_rob.full", f"{ROB}:131"),
         ("need_preg", "d_has_rd && rn_free_empty", f"{CORE}:388"),
         ("alu_full", "(d_to_alu && !d_m && alu0_full && alu1_full) || (d_m && alu1_full)",
          f"{CORE}:389-390"),
         ("ls_blocked", "(d_mem && ls_full) || (d_mem && d_we && sq_full)", f"{CORE}:391-392"),
         ("ser_wait", "(d_serial && !rob_empty) || r_ser_busy", f"{CORE}:393-394")],
        [("I1", "the free list is empty only when the ROB is full (sizing invariant, NUM_PREGS = 32 + "
          "ROB_ENTRIES): need_preg implies rob_full", f"{REN}:103",
          lambda e: not (e["need_preg"] and not e["rob_full"])),
         ("I2", "an instruction is at most one of: an ALU op, a memory op, a serializing instruction "
          "(d_to_alu excludes d_mem and d_serial): at most one of alu_full / ls_blocked / ser_wait's "
          "first half; r_ser_busy alone may join any", f"{CORE}:315",
          lambda e: not (e["alu_full"] and e["ls_blocked"]))],
        [("w_dsp_stall", lambda e: any(e.values()))],
        "Any legal 1 stalls. Rows with need_preg = 1 and rob_full = 0 are ILLEGAL(I1): if the TB ever saw "
        "one, the sizing invariant is broken (the rename suite counts rob_full && free_empty together).")
    km.kmap("w_dsp_fire", f"{CORE}:395",
            "w_dsp_fire = r_f_valid && !w_dsp_stall && !w_flush",
            [("r_f_valid", "fetch register holds an instruction", f"{CORE}:395"),
             ("w_dsp_stall", "the OR above", f"{CORE}:387"),
             ("w_flush", "commit flushes this cycle", f"{CORE}:993")],
            lambda v, s, f: int(v and not s and not f),
            "EXACTLY ONE 1-cell (valid, no stall, no flush). A 1 under w_flush would dispatch an "
            "instruction the flush is discarding.",
            depends_only_on="these three; every structural limit is folded into w_dsp_stall.",
            rtl_sop="r_f_valid & !w_dsp_stall & !w_flush")
    decision_table(
        km, "ALU station steering (w_to_alu0 / w_to_alu1)", f"{CORE}:383-385",
        [("d_to_alu", "!d_exc && !d_serial && !d_mem && !d_fence", f"{CORE}:315"),
         ("d_m", "rv32i_decode.m_op (an M op: ALU1's station only)", f"{CORE}:383"),
         ("alu0_full", "g_alu[0].w_full", f"{CORE}:383"),
         ("alu1_full", "g_alu[1].w_full", f"{CORE}:384"),
         ("ge", "alu0_free >= alu1_free", f"{CORE}:384")],
        [("I1", "a full station has 0 free entries: alu0_full and not alu1_full implies !ge", f"{CORE}:384",
          lambda e: not (e["alu0_full"] and not e["alu1_full"] and e["ge"])),
         ("I2", "alu1_full and not alu0_full implies ge", f"{CORE}:384",
          lambda e: not (e["alu1_full"] and not e["alu0_full"] and not e["ge"])),
         ("I3", "an M op is an ALU-class instruction (not exception, serializing, memory or fence): "
          "d_m implies d_to_alu", f"{CORE}:315",
          lambda e: not (e["d_m"] and not e["d_to_alu"]))],
        [("w_to_alu0", lambda e: e["d_to_alu"] and not e["d_m"] and not e["alu0_full"]
          and (e["alu1_full"] or e["ge"])),
         ("w_to_alu1", lambda e: (e["d_to_alu"]
                                  and not (e["d_to_alu"] and not e["d_m"] and not e["alu0_full"]
                                           and (e["alu1_full"] or e["ge"]))
                                  and not e["alu1_full"]))],
        "Never both 1. An M op goes to ALU1 or nowhere (d_m && alu1_full stalls dispatch). Both 0 "
        "with an ALU op only when both stations are full (then w_dsp_stall).")


def build_commit(wb):
    km = new_kmap_sheet(wb, "D_commit", widths=(30, 10, 10, 10, 10, 10, 10, 10, 12, 10, 10))
    km.sheet_intro("Commit at the ROB head", [STATUS,
                   "One instruction a cycle. Priority: interrupt > exception > the head's own commit."])
    decision_table(
        km, "Commit outcome", f"{CORE}:976-993",
        [("h_valid", "ROB not empty", f"{ROB}:131"),
         ("irq", "csr_irq_pending (registered)", f"{CORE}:976"),
         ("exc", "(h_done && (h_exc != EXC_NONE)) || hc_ill", f"{CORE}:979"),
         ("ser", "h_ser != SER_NONE", f"{CORE}:980"),
         ("fence", "h_fence", f"{CORE}:982"),
         ("done", "h_done", f"{CORE}:983"),
         ("drained", "sq_drained (committed stores all in memory); for a serializing head only "
          "fence.i reads it, mapped here as 'fence.i waits'", f"{LSU}:140")],
        [("I1", "ser and fence are different instructions: never both", f"{CORE}:982",
          lambda e: not (e["ser"] and e["fence"])),
         ("I2", "a fence completes at dispatch: fence implies done", f"{CORE}:982",
          lambda e: not (e["fence"] and not e["done"])),
         ("I3", "a serializing head (CSR op, mret, fence.i; ecall / ebreak carry SER_NONE) is never done: "
          "it executes at the head (alloc_done = d_exc || d_fence); its exc can only be hc_ill",
          f"{CORE}:979", lambda e: not (e["ser"] and e["done"])),
         ("I4", "an empty ROB has no head state: !h_valid forces the rest to 0 in this table",
          f"{ROB}:131", lambda e: e["h_valid"] or not any(v for k, v in e.items() if k != "h_valid"))],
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
    km.kmap("w_flush", f"{CORE}:993",
            "w_flush = c_trap || c_mret || c_fencei || (c_normal && h_mispredict)",
            [("c_trap", "c_irq || c_exc", f"{CORE}:986"),
             ("c_redir_ser", "c_mret || c_fencei (a serializing commit that redirects)", f"{CORE}:989-990"),
             ("c_normal", "the head's normal commit", f"{CORE}:983"),
             ("h_mispredict", "the head's mispredict bit", f"{CORE}:993")],
            lambda t, s, n, m: (None if (t and (s or n)) or (s and n) else int(t or s or (n and m))),
            "c_trap, c_redir_ser and c_normal are mutually exclusive (X where two are 1). The flush is "
            "every trap, every mret / fence.i, and a normal commit only with the mispredict bit.",
            depends_only_on="these four; the redirect target is a separate mux (w_redirect_pc).",
            rtl_sop="c_trap | c_redir_ser | c_normal & h_mispredict",
            relations=[("c_trap excludes the head's commit (c_ser_go and c_normal require !c_irq && !c_exc)",
                        lambda t, s, n, m: not (t and (s or n)), f"{CORE}:980-983"),
                       ("a head is serializing or normal, never both",
                        lambda t, s, n, m: not (s and n), f"{CORE}:983-984")])
    km.kmap("w_irq_block (mret progress rule)", f"{CORE}:1032",
            "w_irq_block = c_mret || (r_mret_shadow && !c_retire)",
            [("c_mret", "an mret commits", f"{CORE}:989"),
             ("r_mret_shadow", "w_irq_block last cycle", f"{CORE}:1032"),
             ("c_retire", "the head leaves", f"{CORE}:988")],
            lambda m, s, r: None if (m and not r) else int(m or (s and not r)),
            "Holds the interrupt decision low from an mret until the next instruction leaves the head. "
            "X where c_mret without c_retire (an mret commit is a retire).",
            rtl_sop="c_mret | r_mret_shadow & !c_retire",
            relations=[("c_mret implies c_retire", lambda m, s, r: not (m and not r), f"{CORE}:987-989")])
    km.kmap("hc_ill (head CSR unit)", f"{CORE}:967",
            "hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)))",
            [("hc_is_csr", "h_valid && h_ser == SER_CSR", f"{CORE}:967"),
             ("hc_exists", "rv32_csr.r_exists", f"{CORE}:967"),
             ("hc_wen", "(hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0)", f"{CORE}:959"),
             ("ro", "hc_addr[11:10] == 2'b11 (read-only range)", f"{CORE}:967")],
            lambda c, x, w, r: int(c and (not x or (w and r))),
            "Illegal when the CSR is missing, or when the op writes a read-only CSR. A read of a "
            "read-only CSR (csrrs with rs1 = x0) is legal.",
            rtl_sop="hc_is_csr & !hc_exists | hc_is_csr & hc_wen & ro")


def build_lsu(wb):
    km = new_kmap_sheet(wb, "D_lsu", widths=(30, 10, 10, 10, 10, 12, 12, 12, 12, 12))
    km.sheet_intro("LSU: load outcome in stage A, eligibility, the data port", [STATUS])
    decision_table(
        km, "Load outcome in stage A", f"{LSU}:222-227",
        [("a_load", "r_a_valid & ~r_a_store", f"{LSU}:222"),
         ("mis", "w_mis (half: offset bit 0; word: offset != 0)", f"{LSU}:223"),
         ("hit", "w_hit: an older entry with its address overlaps the load's bytes", f"{LSU}:212"),
         ("cover", "(r_sq_strb[w_hit_slot] & w_strb) == w_strb", f"{LSU}:225")],
        [("I1", "cover is defined only for a hit: !hit rows are drawn with cover = 0", f"{LSU}:225",
          lambda e: e["hit"] or not e["cover"])],
        [("w_ld_fault", lambda e: e["a_load"] and e["mis"]),
         ("w_ld_fwd", lambda e: e["a_load"] and not e["mis"] and e["hit"] and e["cover"]),
         ("w_ld_replay", lambda e: e["a_load"] and not e["mis"] and e["hit"] and not e["cover"]),
         ("w_ld_mem", lambda e: e["a_load"] and not e["mis"] and not e["hit"]),
         ("cdb1_claim", lambda e: e["a_load"])],
        "With a_load = 1 exactly one of fault / fwd / replay / mem is 1 on every legal row. cdb1_claim "
        "is a_load regardless of the outcome (an ALU1 slot is lost on a fault or replay).")
    km.kmap("ls_elig[e] (conservative disambiguation)", f"{LSU}:165",
            "ls_elig[e] = ls_ent_valid[e] && (ls_ent_store[e] || (ok && !r_wait[e]))",
            [("valid", "ls_ent_valid[e]", f"{LSU}:165"),
             ("store", "ls_ent_store[e]", f"{LSU}:165"),
             ("ok", "every buffer entry older than the load's tail snapshot has its address", f"{LSU}:163"),
             ("wait", "r_wait[e]: replayed, waiting for a drain", f"{LSU}:165")],
            lambda v, s, o, w: int(v and (s or (o and not w))),
            "A store is always eligible (its operands are the station's business). A load needs every "
            "older store address known and no pending replay wait.",
            rtl_sop="valid & store | valid & ok & !wait")
    km.kmap("w_drain", f"{LSU}:278",
            "w_drain = ~w_a_load & (r_sq_head != r_sq_cmt)",
            [("w_a_load", "a load holds stage A (registered fact)", f"{LSU}:222"),
             ("committed", "r_sq_head != r_sq_cmt: a committed entry waits", f"{LSU}:278")],
            lambda a, c: int(not a and c),
            "The drain takes the port only when stage A holds no load; decided off the A register so it "
            "is early. One 1-cell.",
            rtl_sop="!w_a_load & committed")


def build_stations(wb):
    km = new_kmap_sheet(wb, "D_stations", widths=(30, 10, 10, 10, 10, 10, 10, 10))
    km.sheet_intro("Reservation stations and rename readiness", [STATUS])
    km.kmap("w_ready[e]", f"{RS}:111-113",
            "w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] && (r_rdy1[e] || (|w_hit1[e])) && "
            "(r_rdy2[e] || (|w_hit2[e]))",
            [("valid", "r_valid[e]", f"{RS}:111"),
             ("issued", "r_issued[e] (KEEP stations only)", f"{RS}:111"),
             ("elig", "elig[e] (all 1 on the ALU stations)", f"{RS}:111"),
             ("src1", "r_rdy1[e] || |w_hit1[e]: ready, or on a CDB now", f"{RS}:112"),
             ("src2", "r_rdy2[e] || |w_hit2[e]", f"{RS}:113")],
            lambda v, i, el, a, b: int(v and not i and el and a and b),
            "One 1-cell. sel_valid is the OR over entries, then ANDed with sel_en.",
            rtl_sop="valid & !issued & elig & src1 & src2")
    km.kmap("ALU1 entry eligibility w_elig[e]", f"{CORE}:626-628",
            "!p.m_op ? !lsu_cdb1_claim : (MUL_DSP && !p.funct3[2]) ? 1 : w_mdu_free",
            [("m_op", "p.m_op: the entry is an M op", f"{CORE}:626"),
             ("pipe", "MUL_DSP && !p.funct3[2]: a multiply for the pipelined multiplier", f"{CORE}:627"),
             ("claim", "lsu_cdb1_claim: a load drives CDB1 next cycle", f"{LSU}:229"),
             ("mdu_free", "w_mdu_free: rv32_mdu idle and not about to start", f"{CORE}:619-620")],
            lambda m, pp, c, f: int((not c) if not m else (1 if pp else f)),
            "An ALU op yields to a load (LSU first, G11); an M op ignores CDB1 (its result is on CDB0); "
            "a multiply is always eligible; a divider op waits for the free divider. No X cells: "
            "pipe is 1 for many ALU ops too (funct3[2] = 0), it is simply not read for them.",
            rtl_sop="!m_op & !claim | m_op & pipe | m_op & mdu_free")
    km.kmap("rdy1 at dispatch (gyrfalcon_rename)", f"{REN}:99",
            "rdy1 = ~r_busy[ps1] | on_cdb(ps1, cdb_valid, cdb_tag)",
            [("busy", "r_busy[ps1]", f"{REN}:99"),
             ("on_cdb", "ps1 is on CDB0 or CDB1 this cycle", f"{REN}:94")],
            lambda b, c: None if (c and not b) else int(not b or c),
            "Ready unless busy and not being written now. X where on_cdb with not busy: a register is "
            "broadcast only by its producer, while busy.",
            rtl_sop="!busy | on_cdb",
            relations=[("a CDB writes only a busy register", lambda b, c: not (c and not b), f"{REN}:99")])


def build_munit(wb):
    km = new_kmap_sheet(wb, "D_munit", widths=(30, 10, 10, 10, 10, 10, 10, 12, 12))
    km.sheet_intro("The M unit on CDB0 (stage 2)", [STATUS])
    km.kmap("w_hold (ALU0 yields CDB0)", f"{CORE}:631",
            "w_hold = (u == 0) && r_x_valid && m_out_v",
            [("u0", "the instance is ALU0", f"{CORE}:631"),
             ("x_valid", "r_x_valid: the execute register holds an op", f"{CORE}:631"),
             ("m_out_v", "r_m2_valid || mdu_done", f"{CORE}:796")],
            lambda u, v, m: int(u and v and m),
            "One 1-cell: ALU0 with an op while an M result has CDB0. It keeps its register and its "
            "station selects nothing (sel_en = !w_hold). ALU1 never holds.",
            rtl_sop="u0 & x_valid & m_out_v")
    km.kmap("mdu_take (the divider's result leaves)", f"{CORE}:763",
            "mdu_take = mdu_done && !r_m2_valid",
            [("done", "mdu_done: the divider holds a result", f"{CORE}:763"),
             ("m2", "r_m2_valid: a product this cycle", f"{CORE}:763")],
            lambda d, m: int(d and not m),
            "The multiplier has CDB0 first (it cannot hold: one product a cycle); the divider's "
            "result waits in done. m_basic.s test 3 sweeps the two into the same cycle.",
            rtl_sop="done & !m2")
    decision_table(
        km, "CDB0 source", f"{CORE}:1075-1077",
        [("csr_wb", "c_csr_wb: the head CSR op writes rd", f"{CORE}:1075"),
         ("m2", "r_m2_valid", f"{CORE}:796"),
         ("done", "mdu_done", f"{CORE}:796"),
         ("alu0", "g_alu[0].r_x_valid", f"{CORE}:631")],
        [("I1", "a CSR op runs alone in the ROB (G17): when it writes back no M op is in flight",
          f"{CORE}:1075", lambda e: not (e["csr_wb"] and (e["m2"] or e["done"]))),
         ("I2", "and no ALU0 op either", f"{CORE}:1075",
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
    km.kmap("o_mispredict", f"{CORE}:700",
            "o_mispredict = !r_x_pay.jump && (w_next_pc != w_pc4)",
            [("jump", "JAL (fetched at its target at dispatch)", f"{CORE}:700"),
             ("taken", "w_taken: branch condition, JAL or JALR", f"{CORE}:685"),
             ("tgt_is_pc4", "w_target == PC + 4", f"{CORE}:700")],
            lambda j, t, p: int(not j and t and not p),
            "Predict-not-taken (stage 1): any taken branch or JALR whose target is not the fall-through "
            "mispredicts; a JAL never does (its ROB next PC is already the target).",
            rtl_sop="!jump & taken & !tgt_is_pc4")
    km.kmap("w_misalign", f"{CORE}:689",
            "w_misalign = w_taken && w_target[1]",
            [("taken", "w_taken", f"{CORE}:685"), ("tgt1", "w_target[1]", f"{CORE}:689")],
            lambda t, b: int(t and b),
            "IALIGN only on a taken transfer: a not-taken branch to a misaligned target is legal.",
            rtl_sop="taken & tgt1")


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
    # Byte-stable output: fixed document timestamps.
    import datetime
    stamp = datetime.datetime(2026, 11, 29)
    wb.properties.created = stamp
    wb.properties.modified = stamp
    wb.save(XLSX)
    print(f"wrote {XLSX} ({len(CITES)} citations)")
    for name in wb.sheetnames:
        print(" ", name)


if __name__ == "__main__":
    main()
