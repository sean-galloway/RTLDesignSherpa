#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_port_tables
# Purpose: Regenerate the port and parameter tables of the gyrfalcon HAS and
#          MAS from the RTL, so the books cannot drift from the source.
#          (peregrine's generator, docs/peregrine_mas/gen_port_tables.py,
#          with gyrfalcon's modules and descriptions.)
#
# Each table sits between marker comments in a chapter:
#     <!-- GEN:ports:gyrfalcon_core -->  ...  <!-- /GEN -->
#     <!-- GEN:params:gyrfalcon_core --> ...  <!-- /GEN -->
# Names, directions, widths and defaults come from the module header.  The
# description is the port's own trailing comment when it has one, otherwise
# the entry in DESC below; a port with neither is an error, as is a DESC or
# GROUPS entry naming a port the module does not have.
#
# Usage: python3 gen_port_tables.py [--check]   (from any directory)
#   --check  exit 1 if any chapter would change (nothing is written)

import pathlib
import re
import sys

DOCS = pathlib.Path(__file__).resolve().parent.parent      # .../docs
RTL = DOCS.parent / "rtl"
BOOKS = [DOCS / "gyrfalcon_has", DOCS / "gyrfalcon_mas"]

SOURCES = {
    "gyrfalcon_core": RTL / "top/gyrfalcon_core.sv",
    "gyrfalcon_rename": RTL / "fub/gyrfalcon_rename.sv",
    "gyrfalcon_rob": RTL / "fub/gyrfalcon_rob.sv",
    "gyrfalcon_rs": RTL / "fub/gyrfalcon_rs.sv",
    "gyrfalcon_lsu": RTL / "fub/gyrfalcon_lsu.sv",
    "gyrfalcon_prf": RTL / "fub/gyrfalcon_prf.sv",
    "gyrfalcon_top": RTL / "top/gyrfalcon_top.sv",
}

RVFI = {
    "rvfi_valid": "Per slot (NRET = COMMIT_W, slot 0 the older): an instruction leaves the ROB this cycle (commit or trap), not under mem_wait; slot 1 only with slot 0",
    "rvfi_order": "Retire index, counting trap beats (slot 1 is slot 0's + 1)",
    "rvfi_pc_rdata": "PC of the retiring instruction",
    "rvfi_pc_wdata": "Its next PC: the redirect target on a flush (trap vector, mepc, fall-through of fence.i, resolved branch)",
    "rvfi_insn": "Instruction word",
    "rvfi_trap": "The instruction trapped (exception, or interrupted at the head)",
    "rvfi_rs1_addr": "rs1 field", "rvfi_rs2_addr": "rs2 field",
    "rvfi_rs1_rdata": "rs1 value the instruction read (0 for an unused source)",
    "rvfi_rs2_rdata": "rs2 value the instruction read (0 for an unused source)",
    "rvfi_rd_addr": "rd written (0 when none, or on a trap)",
    "rvfi_rd_wdata": "Value written to rd (read from the PRF at commit)",
    "rvfi_mem_addr": "Word address of a committed load or store",
    "rvfi_mem_rmask": "Load byte mask", "rvfi_mem_wmask": "Store byte mask",
    "rvfi_mem_rdata": "The word a load read (from memory or forwarded from the store buffer)",
    "rvfi_mem_wdata": "Store data, lane-aligned",
}

C = "Clock"
R = "Reset (asynchronous, active low)"
ADV = "0: hold every register this cycle (the core's mem_wait)"
FL = "Recovery: empty the structure (a trap, mret, fence.i, or under FLUSH_RESTART a committed mispredict, at the ROB head)"
KV = "A CKPT_RESTORE restore this cycle: drop what is younger than kill_rob"
KR = "The restoring branch's ROB index"

DESC = {
    "gyrfalcon_core": {
        "clk": C, "rst_n": R, "mem_wait": "1: memories not ready; every register in the core holds",
        "imem_addr": "Fetch address (the PC register)",
        "imem_rdata": "The 8-byte-aligned pair holding imem_addr, same cycle (combinational read, or the I$'s registered read of imem_addr_next); [31:0] the word at offset 0, [63:32] at offset 4 (G12)",
        "dmem_req": "Data request presented (a load in the LSU's address stage, a store-buffer drain, or the request in the LSU's skid); gated by mem_wait. Cacheless it is taken at once; CACHE_EN: held, unchanged, until dmem_ready",
        "dmem_addr": "Word address of the request",
        "dmem_wstrb": "Byte strobes; nonzero only on a drain (a committed store)",
        "dmem_wdata": "Lane-aligned store data",
        "irq_software": "Machine software interrupt (level)", "irq_timer": "Machine timer interrupt (level)",
        "irq_external": "Machine external interrupt (level)",
        "dmem_ready": "CACHE_EN: the request is taken this cycle (not read in the cacheless build)",
        "dmem_rdata": "Read data: the previous cycle's request (cacheless, registered read); with dmem_rvalid (CACHE_EN)",
        "dmem_rvalid": "CACHE_EN: the response to the access in flight (one per accepted request, any cycles later)",
        "dmem_rerr": "CACHE_EN: the response is a bus error (a load: EXC_LFAULT; a store: the wrapper's)",
        "fencei_req": "CACHE_EN: fence.i at the ROB head with every committed store in memory; clean the D$, invalidate the I$",
        "fencei_done": "CACHE_EN: both are done (fence.i commits)",
        "irq_buserr": "CACHE_EN: platform interrupt 16, a bus error with no instruction to trap (amber's write-back, a store's drain)",
        "buserr_info": "CACHE_EN: mbuserr's value {addr[31:2], overflow, valid}",
        "buserr_clear": "CACHE_EN: a write to mbuserr (clears the report)",
        **RVFI,
        "rvfi_trap_cause": "mcause of the trap taken with this beat (valid with rvfi_trap)",
        "rvfi_bp_pred_taken": "Fetch predicted this instruction taken (stage 4; 0 with BP_EN = 0)",
        "rvfi_bp_pred_target": "The guessed target when predicted taken, else 0",
        "rvfi_bp_mispredict": "This branch / JALR resolved to a next PC other than the one fetch followed (repaired by the flush at commit or the restore at resolution)",
        "rvfi_rob_idx": "ROB index of the retiring instruction (G19)",
        "rvfi_iss_seq": "Its issue sequence number: the order the stations selected in, ALU0 / ALU1 / LS within a cycle; a replayed load keeps its last (G19)",
        "rvfi_dsp_lat": "Its dispatch-to-commit latency in cycles, mod 2^16 (G19)",
    },
    "gyrfalcon_rename": {
        "clk": C, "rst_n": R, "adv": ADV, "flush": FL,
        "rs1": "Per slot: architectural source 1", "rs2": "Per slot: architectural source 2",
        "rd": "Per slot: architectural destination",
        "has_rd": "Per slot, from decode: rd is not x0 and no exception (drives the intra-pair bypass and slot 1's pop)",
        "ps1": "Per slot: physical source 1 (slot 1: slot 0's new register when rs1 is slot 0's rd)",
        "ps2": "Per slot: physical source 2 (likewise)",
        "rdy1": "ps1 holds its value (not busy, or written on a CDB this cycle; never for an intra-pair source)",
        "rdy2": "ps2 holds its value (likewise)",
        "pd_new": "Per slot: the free-list entry it takes (slot 1 the one after slot 0's when slot 0 allocates)",
        "pd_old": "rd's mapping before this instruction, freed when it commits (slot 1: slot 0's new register on the same rd)",
        "free_cnt": "Free physical registers now", "alloc": "Per slot: dispatch renames an rd other than x0",
        "cdb_valid": "Per CDB: a register is written this cycle", "cdb_tag": "Per CDB: which register",
        "commit_alloc": "Per commit slot: commits an instruction that allocated",
        "commit_rd": "Its architectural rd", "commit_pd": "Its physical rd (enters the committed map)",
        "commit_pd_old": "Its previous mapping (returns to the free list)",
        "ckpt_save": "CKPT_EN: a branch or JALR dispatches; snapshot the map and r_head after its rename",
        "ckpt_slot": "1: the checkpointing instruction is slot 1 (the snapshot includes slot 1's rename)",
        "ckpt_id": "The checkpoint written", "restore": "CKPT_EN: restore a checkpoint this cycle (a flush wins)",
        "restore_id": "The checkpoint restored",
    },
    "gyrfalcon_rob": {
        "clk": C, "rst_n": R, "adv": ADV, "flush": FL,
        "alloc": "Per slot: dispatch allocates (slot 1 only with slot 0)", "alloc_pc": "PC", "alloc_insn": "Instruction word",
        "alloc_next_pc": "The next PC fetch followed: a JAL's target, a branch or JALR's guess, else the fall-through",
        "alloc_done": "Completes at dispatch (decode exception, fence)",
        "alloc_exc": "Exception detected at decode (EXC_NONE if none)",
        "alloc_rd": "Architectural rd (0: writes no register)",
        "alloc_pd": "Physical rd", "alloc_pd_old": "Previous mapping of rd",
        "alloc_ps1": "Physical rs1 (the head CSR unit reads it)",
        "alloc_is_load": "Load", "alloc_is_store": "Store", "alloc_fence": "fence",
        "alloc_ser": "Serializing kind executed at the head (CSR, mret, fence.i)",
        "alloc_stamp": "This cycle's count, kept for the dispatch-to-commit latency (G19)",
        "alloc_pred_taken": "Per slot: fetch predicted it taken (stage 4)",
        "alloc_pred_npc": "Per slot: the next PC fetch followed (the guess target when taken)",
        "alloc_ckpt": "Per slot: it holds a checkpoint (CKPT_RESTORE)",
        "restore_valid": "A CKPT_RESTORE restore: the tail returns to restore_idx + 1",
        "restore_idx": "The mispredicted branch's index",
        "alloc_idx": "Per slot: the index it takes (the tail, the tail + 1)",
        "free_cnt": "Empty entries", "empty": "No entry in flight", "head_idx": "Index of the oldest entry",
        "iss_valid": "Per issue port (ALU0, ALU1, LS): a station selected an entry", "iss_idx": "Its ROB index",
        "iss_seq": "Its issue sequence number (G19)",
        "cmp_valid": "Per completion port: an entry completes", "cmp_idx": "Its index",
        "cmp_exc": "Exception found in execute (EXC_NONE if none)",
        "cmp_set_npc": "Write next_pc and mispredict (the ALU ports)",
        "cmp_next_pc": "Resolved next PC", "cmp_mispredict": "Resolved next PC is not the fetched path",
        "cmp_mem_addr": "Byte address of a load or store", "cmp_mem_rdata": "Word a load read",
        "cmp_rs1": "rs1 value read (RVFI)", "cmp_rs2": "rs2 value read (RVFI)",
        "head_valid": "Per head slot: an entry is there (slot 1: two in flight)", "head_done": "It has completed",
        "head_pc": "Head PC", "head_insn": "Head instruction", "head_next_pc": "Head next PC",
        "head_mispredict": "Head is a mispredicted branch / JALR", "head_exc": "Head exception",
        "head_rd": "Head rd (0: none)", "head_pd": "Head physical rd", "head_pd_old": "Head previous mapping",
        "head_ps1": "Head physical rs1", "head_is_load": "Head is a load", "head_is_store": "Head is a store",
        "head_fence": "Head is a fence", "head_ser": "Head serializing kind",
        "head_mem_addr": "Head access address", "head_mem_rdata": "Head load word",
        "head_rs1": "Head rs1 value", "head_rs2": "Head rs2 value",
        "head_stamp": "Head dispatch cycle (G19)", "head_iss": "Head issue sequence number (G19)",
        "head_pred_taken": "Per head slot: fetch's guess, taken", "head_pred_npc": "Per head slot: the next PC fetch followed",
        "head_ckpt": "Per head slot: holds a checkpoint (its commit frees the oldest)",
        "retire_cnt": "Entries leaving from the head this cycle, 0..2 (commit or trap)",
    },
    "gyrfalcon_rs": {
        "clk": C, "rst_n": R, "adv": ADV, "flush": FL, "kill_valid": KV, "kill_rob": KR,
        "ins_valid": "Per insert port: dispatch inserts (port 0 the lowest free entry, port 1 the next)", "ins_ps1": "Physical source 1", "ins_ps2": "Physical source 2",
        "ins_rdy1": "Source 1 ready at insert", "ins_rdy2": "Source 2 ready at insert",
        "ins_rob": "ROB index (its age)", "ins_pay": "Unit payload (opaque to the station)",
        "full": "No free entry", "free_count": "Free entries (dispatch steers to the emptier ALU station)",
        "cdb_valid": "Per CDB: a tag broadcast this cycle", "cdb_tag": "Per CDB: the tag",
        "sel_en": "0: select nothing this cycle (ALU1 while the LSU reserves CDB1)",
        "elig": "Per entry: the unit can take it now (the LS store-address rule)",
        "rob_head": "ROB head index, the reference for age",
        "sel_valid": "An entry issues this cycle", "sel_idx": "Which entry",
        "sel_ps1": "Its source 1 (PRF read address)", "sel_ps2": "Its source 2",
        "sel_byp1": "Source 1 from a CDB this cycle (one-hot {CDB1, CDB0}; 0 = PRF)",
        "sel_byp2": "Source 2 from a CDB this cycle", "sel_rob": "Its ROB index", "sel_pay": "Its payload",
        "dealloc_valid": "KEEP: the unit is done with an issued entry", "dealloc_idx": "Which entry",
        "replay_valid": "KEEP: an issued entry returns to waiting", "replay_idx": "Which entry",
        "ent_valid": "Per entry: occupied", "ent_pay": "Per entry: payload (for the unit's eligibility)",
    },
    "gyrfalcon_lsu": {
        "clk": C, "rst_n": R, "adv": ADV, "flush": FL, "kill_valid": KV, "kill_rob": KR,
        "kill_sq_tail": "The restoring branch's store-buffer tail (its checkpoint)",
        "rob_head": "ROB head index, the reference for age",
        "sq_alloc": "Dispatch of a store takes the tail entry", "sq_tail": "Tail pointer (a store's own entry; a load's older-store boundary)",
        "sq_full": "No free entry", "sq_empty": "No entry",
        "sq_commit": "Stores committing this cycle, 0..2 (the commit pointer advances by it)",
        "ls_ent_valid": "LS station entries: occupied", "ls_ent_store": "LS station entries: is a store",
        "ls_ent_sq": "LS station entries: buffer tail seen at dispatch",
        "ls_elig": "LS station entries: eligible to issue",
        "rs_dealloc_valid": "The entry in A is finished", "rs_dealloc_idx": "Which station entry",
        "rs_replay_valid": "The load in A replays (partial overlap, or an uncached load before it is the drained head)", "rs_replay_idx": "Which station entry",
        "a_in_valid": "An entry issues into A", "a_in_rsidx": "Its station entry",
        "a_in_base": "rs1 value", "a_in_rs2": "rs2 value (store data)", "a_in_imm": "Offset",
        "a_in_funct3": "Size and sign", "a_in_store": "Store", "a_in_sq": "Buffer pointer",
        "a_in_pd": "Physical rd", "a_in_has_rd": "Writes a register", "a_in_rob": "ROB index",
        "cdb1_claim": "B drives CDB1 next cycle: a load moving from A, or B's load whose late response is in",
        "a_hold": "A keeps a load that cannot move to B (B busy or the port busy): the LS station does not select",
        "uc_busy": "An uncached load is in A (as the drained head) or B: the core does not interrupt",
        "port_idle": "No access in flight and none waiting in the skid (fence.i's sequence waits for it)",
        "cb_exc": "EXC_LFAULT on an error response, else EXC_NONE",
        "dreq_valid": "A request presented: A's load, a drain, or the skid's request (never withdrawn)",
        "dreq_ready": "The port takes it (cacheless: always)",
        "dreq_addr": "Word address of the request", "dreq_wstrb": "Byte strobes; nonzero only on a drain",
        "dreq_wdata": "Lane-aligned store data",
        "drsp_valid": "The response to the access in flight (cacheless: the cycle after)",
        "drsp_rdata": "Its word", "drsp_err": "It is a bus error",
        "ca_valid": "Completion in A (a store, or a misaligned access)", "ca_rob": "Its ROB index",
        "ca_exc": "Its exception", "ca_addr": "Byte address", "ca_rs1": "rs1 value", "ca_rs2": "rs2 value",
        "cb_valid": "Load writeback in B", "cb_wen": "... with a register to write (not on an error)",
        "cb_pd": "Physical rd", "cb_data": "Aligned, extended load value", "cb_rob": "ROB index",
        "cb_addr": "Byte address", "cb_word": "The word read (memory or forwarded)", "cb_rs1": "rs1 value",
    },
    "gyrfalcon_prf": {
        "clk": C, "adv": ADV, "wen": "Per CDB: write", "waddr": "Per CDB: register", "wdata": "Per CDB: value",
        "raddr": "Read addresses", "rdata": "Read values (p0 reads 0)",
    },
}

# gyrfalcon_top: its own ports, the RVFI the core's, the fabric generated.
_AXI = {
    "arid": "AR id (the arbiter's port number above the master's)", "araddr": "AR address",
    "arlen": "AR burst length - 1", "arsize": "AR beat size", "arburst": "AR burst type (INCR)",
    "arlock": "AR lock (0)", "arcache": "AR cache attributes", "arprot": "AR protection",
    "arqos": "AR QoS", "arregion": "AR region", "arvalid": "AR valid", "arready": "AR ready",
    "rid": "R id", "rdata": "R data", "rresp": "R response (SLVERR / DECERR: a bus error)",
    "rlast": "R last beat", "rvalid": "R valid", "rready": "R ready",
    "awid": "AW id", "awaddr": "AW address", "awlen": "AW burst length - 1", "awsize": "AW beat size",
    "awburst": "AW burst type", "awlock": "AW lock (0)", "awcache": "AW cache attributes",
    "awprot": "AW protection", "awqos": "AW QoS", "awregion": "AW region", "awvalid": "AW valid",
    "awready": "AW ready", "wdata": "W data", "wstrb": "W strobes", "wlast": "W last beat",
    "wvalid": "W valid", "wready": "W ready", "bid": "B id", "bresp": "B response (SLVERR / DECERR: a bus error)",
    "bvalid": "B valid", "bready": "B ready",
}
DESC["gyrfalcon_top"] = {
    "clk": C, "rst_n": R,
    "irq_external": "Machine external interrupt (level)",
    "tb_irq_software": "TB hook: ORed into the CLINT's software interrupt (tie 0)",
    "tb_irq_timer": "TB hook: ORed into the CLINT's timer interrupt (tie 0)",
    "dc_clean_req": "TB / debug hook: clean amber (hold high until done; tie 0)",
    "dc_clean_done": "The clean is done (until dc_clean_req drops)",
    "dobs_valid": "TB observation: a D access is accepted this cycle",
    "dobs_addr": "Its word address", "dobs_wstrb": "Its strobes (0: a load)", "dobs_wdata": "Its data",
    **{f"m_axi_{k}": v for k, v in _AXI.items()},
    **{k: v for k, v in DESC["gyrfalcon_core"].items() if k.startswith("rvfi_")},
}

PDESC = {
    "RESET_ADDR": "First fetch address",
    "DISPATCH_W": "Instructions renamed and dispatched per cycle: 2 (stage 3, G10); 1 builds the scalar A/B",
    "COMMIT_W": "Instructions committed per cycle, and RVFI NRET: 2 (stage 3, G10); 1 the scalar A/B",
    "NUM_PREGS": "Physical registers; must equal 32 + ROB_ENTRIES (sizing invariant)",
    "ROB_ENTRIES": "ROB depth, a power of two (G4: 32)",
    "RS_ALU_ENTRIES": "Entries per ALU station (G11: 4)", "RS_LS_ENTRIES": "LS station entries (G11: 6)",
    "SB_ENTRIES": "Store buffer entries, a power of two (G14: 8)",
    "RECOVERY_MODE": "1 CKPT_RESTORE (default, stage 4); 0 FLUSH_RESTART (G8)",
    "NUM_CKPT": "Branch checkpoints, a power of two (G13: 4)",
    "RESTORE_REG": "0: restore in the cycle the mispredict resolves (default, G22); 1: the variant that restores from the registered mispredict a cycle later",
    "BTB_ENTRIES": "Predictor BTB entries (P5: 32)", "BHT_ENTRIES": "Predictor BHT counters (P5: 256)",
    "CKPT_EN": "1: build the checkpoints (the core's CKPT_RESTORE)", "CKW": "Checkpoint index width (derived)",
    "M_EXT": "M extension: 1 (stage 2) builds the M unit; 0 leaves the M encodings illegal",
    "MUL_DSP": "1: multiplies in the pipelined two-cycle multiplier (default, G11 amended); 0: iterative, in rv32_mdu",
    "BP_EN": "Branch prediction: 1 (stage 4, rv32_bpred with FETCH_W = 2); 0 predicts not taken",
    "CACHE_EN": "0: the cacheless build (stage 1); 1: the cached build inside gyrfalcon_top (stage 5)",
    "A_EXT": "1: gyrfalcon-A (stage 6): LR / SC and the nine word AMOs, executed at the ROB head by the head A unit, misa.A = 1; 0: the baseline, the AMO opcode illegal and none of it built",
    "UC_BASE": "Uncached window base: an address is uncached when (addr & UC_MASK) == UC_BASE (peregrine P7, TASK-005)",
    "UC_MASK": "Uncached window mask (default 0x1000_0000 / 0xF000_0000: 0x1000_0000 - 0x1FFF_FFFF)",
    "ICACHE_BYTES": "I$ capacity (peregrine P9: 4096)", "ICACHE_LINE": "I$ line (P9: 64)",
    "AXI_DW": "Fabric data width and amber's beat: 64 (the I$ fetch pair is one beat)",
    "AXI_IW": "Per-master AXI id width (the fabric id is AXI_IW + 2)",
    "MTIME_DIV": "CLINT clocks per mtime tick",
    "DC_SETS": "amber sets (128)", "DC_WAYS": "amber ways (4)", "DC_LINE": "amber line bytes (64): 32 KiB",
    "FIW": "Fabric id width (derived)", "STRBW": "Fabric strobe width (derived)",
    "PW": "Physical register tag width (derived)", "FW": "Free-list pointer width (derived)",
    "RW": "ROB index width (derived)", "EW": "Station entry index width (derived)",
    "SW": "Store-buffer pointer width (derived)",
    "ENTRIES": "Station depth", "PAY_W": "Payload width",
    "KEEP": "0: an entry leaves when selected (ALU stations); 1: it stays until the unit deallocates or replays it (LS)",
    "RS_ENTRIES": "Depth of the LS station the replay wait bits shadow",
    "STW": "Width of the G19 stamps (cycle count and issue sequence)",
    "NR": "Read ports",
}
PDESC_MOD = {}

GROUPS = {
    "gyrfalcon_core": [
        ("Clock, reset and hold", ["clk", "rst_n", "mem_wait"]),
        ("Instruction fetch", ["imem_addr", "imem_addr_next", "imem_rdata", "imem_stall", "imem_fault"]),
        ("Data access", ["dmem_req", "dmem_ready", "dmem_addr", "dmem_rdata", "dmem_rvalid", "dmem_rerr",
                         "dmem_wstrb", "dmem_wdata", "fencei_req", "fencei_done"]),
        ("Interrupts and bus errors", ["irq_software", "irq_timer", "irq_external", "irq_buserr",
                                       "buserr_info", "buserr_clear"]),
        ("RVFI retire", [p for p in RVFI]),
        ("Trap, predictor and out-of-order observation", ["rvfi_trap_cause", "rvfi_bp_pred_taken",
                                                          "rvfi_bp_pred_target", "rvfi_bp_mispredict",
                                                          "rvfi_rob_idx", "rvfi_iss_seq", "rvfi_dsp_lat"]),
    ],
    "gyrfalcon_top": [
        ("Clock, reset, interrupts and TB hooks", ["clk", "rst_n", "irq_external", "tb_irq_software",
                                                   "tb_irq_timer", "dc_clean_req", "dc_clean_done"]),
        ("Fabric AXI4 master", [f"m_axi_{k}" for k in _AXI]),
        ("D-side observation (TB)", ["dobs_valid", "dobs_addr", "dobs_wstrb", "dobs_wdata"]),
        ("RVFI and observation (gyrfalcon_core's)", [k for k in DESC["gyrfalcon_core"] if k.startswith("rvfi_")]),
    ],
}

RE_HDR = re.compile(r"^module\s+(\w+)(?P<body>.*?)^\);", re.S | re.M)
RE_PORT = re.compile(r"^\s*(input|output|inout)\s+(?:logic|wire|reg)?\s*(?:signed\s+)?"
                     r"(\w+::\w+\s*)?((?:\[[^\]]+\]\s*)+)?([\w:.]+\s+)?(\w+)\s*,?\s*(?://\s*(.*))?$")
RE_PARAM = re.compile(r"^\s*(parameter|localparam)\s+(.*?)\s*(\w+)\s*=\s*([^,/]+?)\s*,?\s*(?://\s*(.*))?$")


def parse(path):
    text = path.read_text()
    m = RE_HDR.search(text)
    if not m:
        raise SystemExit(f"{path}: no module header")
    body = m.group("body")
    split = re.search(r"^\)\s*\($", body, re.M)       # ") (" between params and ports
    if split:
        pblock, portblock = body[:split.start()], body[split.end():]
    else:
        pblock, portblock = "", body
    params, ports = [], []
    for line in pblock.splitlines():
        pm = RE_PARAM.match(line)
        if pm:
            kind, ptype, name, default, cmt = pm.groups()
            params.append(dict(kind=kind, type=ptype.strip() or "-", name=name,
                               default=default.strip(), cmt=(cmt or "").strip()))
    for line in portblock.splitlines():
        pp = RE_PORT.match(line)
        if pp:
            d, ptyp, rng, typ, name, cmt = pp.groups()
            if ptyp:                           # a package type with packed dims, e.g. ser_e [1:0]
                width = f"{ptyp.strip()} {(rng or '').strip()}".strip()
            elif typ and not rng:
                width = typ.strip()            # a struct type, e.g. peregrine_pkg::if_id_t
            else:
                width = (rng or "").strip() or "1"
            ports.append(dict(dir=d, width=width, name=name, cmt=(cmt or "").strip()))
    if not ports:
        raise SystemExit(f"{path}: no ports parsed")
    return params, ports


def esc(s):
    """Escape a table cell: pipes, and dollar signs (pandoc reads $...$ as math)."""
    return s.replace("|", "\\|").replace("$", "\\$")


def esc_code(s):
    """Escape a code-span cell: pipes only ($ is literal inside backticks)."""
    return s.replace("|", "\\|")


def port_tables(mod):
    _, ports = parse(SOURCES[mod])
    names = [p["name"] for p in ports]
    desc = DESC.get(mod, {})
    for k in desc:
        if k not in names:
            raise SystemExit(f"{mod}: DESC names '{k}', not a port")
    groups = GROUPS.get(mod, [("Ports", names)])
    seen = [n for _, g in groups for n in g]
    for n in seen:
        if n not in names:
            raise SystemExit(f"{mod}: GROUPS names '{n}', not a port")
    missing = [n for n in names if n not in seen]
    dup = {n for n in seen if seen.count(n) > 1}
    if missing or dup:
        raise SystemExit(f"{mod}: ports not grouped {missing}, grouped twice {sorted(dup)}")
    by = {p["name"]: p for p in ports}
    out = []
    for title, group in groups:
        rows = ["| Port | Dir | Width | Description |",
                "|----------------------|----------|------------|----------------------------------|"]
        for n in group:
            p = by[n]
            text = p["cmt"] or desc.get(n) or axi_desc(n)
            if not text:
                raise SystemExit(f"{mod}.{n}: no trailing comment and no DESC entry")
            rows.append(f"| `{n}` | {p['dir']} | `{esc_code(p['width'])}` | {esc(text)} |")
        cap = f": {mod} ports" if len(groups) == 1 else f": {mod} ports: {esc(title)}"
        out.append("\n".join(rows) + "\n\n" + cap + "\n")
    return "\n".join(out)


def param_table(mod):
    params, _ = parse(SOURCES[mod])
    if not params:
        return "No parameters.\n"
    rows = ["| Parameter | Kind | Type | Default | Description |",
            "|----------------|----------|------------|--------------|------------------------------|"]
    for p in params:
        text = PDESC_MOD.get((mod, p["name"])) or p["cmt"] or PDESC.get(p["name"])
        if not text:
            raise SystemExit(f"{mod}.{p['name']}: no description")
        rows.append(f"| `{p['name']}` | {p['kind']} | `{esc_code(p['type'])}` | `{esc_code(p['default'])}` | {esc(text)} |")
    return "\n".join(rows) + f"\n\n: {mod} parameters\n"


RE_BLOCK = re.compile(r"(<!-- GEN:(ports|params):(\w+) -->\n)(.*?)(<!-- /GEN -->)", re.S)


def regen(text):
    def sub(m):
        body = port_tables(m.group(3)) if m.group(2) == "ports" else param_table(m.group(3))
        return m.group(1) + "\n" + body + "\n" + m.group(5)
    return RE_BLOCK.sub(sub, text)


def main():
    check = "--check" in sys.argv[1:]
    changed = []
    for book in BOOKS:
        for md in sorted(book.rglob("*.md")):
            old = md.read_text()
            new = regen(old)
            if new != old:
                changed.append(md)
                if not check:
                    md.write_text(new)
    for md in changed:
        print(("stale: " if check else "updated: ") + str(md.relative_to(DOCS)))
    if not changed:
        print("port/parameter tables current")
    return 1 if (check and changed) else 0


if __name__ == "__main__":
    sys.exit(main())
