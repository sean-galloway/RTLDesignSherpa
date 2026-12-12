"""pumice core bench: the MC-037 streak block must reach the lookup lanes
(memory-controllers BUG-009 follow-up, Micro Architect 2026-12-08).

BANK_PICK on the head-record CAM store with the row-hit lookup lane
(CAM_LOOKUP) and the row-hit streak cap (HAS_STREAK_CAP). One AXI id (A)
streams reads to row R1 of bank 0; two reads of another id (B) to row R2 of
the same bank arrive behind A's first reads. The lane prefers A's younger row
hits over B's older conflicting head, so A streams. Once the streak reaches
fair_cap_i the cap batches B and blocks every other entry until B has issued:
B must then be served in the middle of A's stream (within fair_cap + the
window), not after it.

On a LAGGED store (HEAD_REC_EXACT = 0) the block was applied to the head
records but not to the lanes, so the lane kept offering A's blocked row hits
and B waited for the whole stream. On an EXACT store the store itself leaves
the blocked entries out (the control cell).

Measured: the cycle of each id's last R beat. Asserted: B's last R before A's
last R by at least a quarter of A's stream.

memory-controllers MC-043 (the record store, pumice's only store since
package 5): the lagged / exact store cells retired with the lagged store;
the records are always exact. The cells now set the cap against the RECORD
LOCK (spec section 10): A's stream as one-burst ARs (a record each, the old
shape) and as 8-burst ARs (each a record that the pick locks onto until its
last burst, so only the cap breaks the lock mid-record), with the cap driven
from the pins (4) and at its reset value (32, the ruled default).
"""
import os

import cocotb
import pytest
from cocotb.triggers import FallingEdge, RisingEdge
from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

import test_pumice_core_dfi as core   # noqa: E402  bring-up, address builder, BFM, geometry
from CocoTBFramework.components.axi4.axi4_sequence import AXI4Sequence  # noqa: E402

_LEVEL = os.environ.get("TEST_LEVEL", "func").lower()
N_A, N_B, A_HEAD = 64, 2, 4      # A's stream, B's reads, A reads ahead of B
ID_A, ID_B = 1, 2


async def _r_log(dut, last):
    cyc = 0
    while True:
        await FallingEdge(dut.aclk)
        cyc += 1
        if int(dut.s_axi_rvalid.value) and int(dut.s_axi_rready.value) and int(dut.s_axi_rlast.value):
            last[int(dut.s_axi_rid.value)] = cyc


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_pumice_core_streak_lane(dut):
    _memory, slave = await core._bring_up(dut)
    if 'b' not in core._BFM:
        core._masters_init(dut)
    bfm = core._BFM['b']
    dut.page_mode_i.value = 3         # fixed_open; the idle timeout off below
    dut.page_tr_init_i.value = 0
    dut.fair_en_i.value = 1          # read only with FAIR_PIN=1 (else the reset 1 / 32)
    dut.fair_cap_i.value = int(os.environ.get("TEST_FAIR_CAP", "4"))
    a_bursts = int(os.environ.get("TEST_A_BURSTS", "1"))   # bursts per A read: one record each
    dut.t_refi_i.value = 0x3FFF
    dut.refi_reload_i.value = 1
    await RisingEdge(dut.aclk)
    dut.refi_reload_i.value = 0
    beats = core.BL_WORDS
    wdata = [(k * 0x9E3779B1 + 7) & ((1 << core.DW) - 1) for k in range(beats)]
    n_a = N_A // a_bursts          # A's reads; the stream is N_A bursts either way
    a_head = max(1, A_HEAD // a_bursts)
    a_addr = [core._mkaddr(0, 0x31, 8 * a_bursts * k) for k in range(n_a)]
    b_addr = [core._mkaddr(0, 0x52, 8 * k) for k in range(N_B)]
    await bfm.write_many([(a, wdata * a_bursts) for a in a_addr] + [(b, wdata) for b in b_addr])
    for _ in range(200):
        await RisingEdge(dut.aclk)
    last = {}
    cocotb.start_soon(_r_log(dut, last))
    order = a_addr[:a_head] + b_addr + a_addr[a_head:]
    ids = [ID_A] * a_head + [ID_B] * N_B + [ID_A] * (n_a - a_head)
    seq = AXI4Sequence("rN", data_width=core.DW)
    for k, a in enumerate(order):
        seq.add_read(a, length=beats * (a_bursts if ids[k] == ID_A else 1), axid=ids[k])
    res = [list(d["data"]) for d in await bfm.run(seq, engine=True)]
    for _ in range(40):
        await RisingEdge(dut.aclk)
    bad = sum(1 for (k, d) in enumerate(res)
              if d != wdata * (a_bursts if ids[k] == ID_A else 1))
    viol = getattr(slave, "jedec_violations", []) or []
    a_end, b_end = last.get(ID_A), last.get(ID_B)
    dut._log.info("STREAK_LANE: B last R at %s, A last R at %s (A stream %d reads); mismatches %d, JEDEC %d",
                  b_end, a_end, N_A, bad, len(viol))
    assert bad == 0 and not viol, f"data mismatches {bad}, JEDEC violations {viol[:3]}"
    assert a_end is not None and b_end is not None, f"missing R: {last}"
    # B served inside A's stream: the stream takes >= N_A columns, so a B
    # served after the cap must finish well before A's tail
    assert b_end < a_end - N_A // 4, (
        f"B (the batched id) finished at {b_end}, A's stream at {a_end}: the streak block did not "
        f"hold A back -- a blocked entry kept winning")


# cell: (FAIR_PIN, TEST_FAIR_CAP, TEST_A_BURSTS)
_CELLS = {
    "cap4_burst": ("1", "4", "1"),     # one-burst ARs, cap 4 from the pins
    "cap4_rec8":  ("1", "4", "8"),     # 8-burst records: the cap breaks the record lock
    "reset_rec8": ("0", "32", "8"),    # the reset cap (32, ruled NQ3) against 8-burst records
}


@pytest.mark.parametrize("store", list(_CELLS))
def test_pumice_core_streak_lane(request, store):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=core._FILELIST)
    tag = f"streak_lane_{store}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(core.NUM_BANKS), "ROW_WIDTH": str(core.ROW_WIDTH),
              "COL_WIDTH": str(core.COL_WIDTH), "DFI_RATE": str(core.DFI_RATE),
              "DRAM_BEAT_WIDTH": str(core.DRAM_BEAT), "DRAM_BL": str(core.BL),
              "DRAM_DEVICE_WIDTH": str(core.DRAM_DEV_W),
              "NUM_ENTRIES": "16", "N_SRAM_SLOTS": "16", "RD_RET_DEPTH": "64",
              "CAM_LOOKUP": "1", "FAIR_PIN": _CELLS[store][0]}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL,
                 "TEST_FAIR_CAP": _CELLS[store][1], "TEST_A_BURSTS": _CELLS[store][2]}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_core_streak_lane",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", "--assert"],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
