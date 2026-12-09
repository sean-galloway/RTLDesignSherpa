"""pumice core bench: the fast-read release re-arm (memory-controllers BUG-009).

The scheduler plane releases a command CMD_DELAY cycles after the pick so a
write's data leads it; FAST_RD_RELEASE lets commands skip that delay while the
release is armed, and a write push disarms it. This bench measures how soon
the release re-arms behind a write phase, in the traffic shape basalt TASK-005
found on gabbro: single reads, open loop, a fixed AR period. The sweep itself
is shared with the product benches: common-ip/dv/tbclasses/mc_fast_rearm.py.

Safety is checked on the wire by the JEDEC-timed DFI slave
(`slave.jedec_violations`): a release that compresses a spacing shows up there,
whatever the fast fraction says. The proof is formal/mc_common/mc_cmd_release.

Knobs (environment):
  TEST_PERIODS   comma list of AR periods (default 16..56 step 4)
  TEST_NREADS    reads per phase (default 24)
  TEST_REARM     SCHED_POLICY.fast_rearm_span: 0 = the idle-run rule (the
                 reset), 1 = the span rule
  TEST_REARM_MIN_P  with TEST_REARM=1, the AR period from which every phase
                 must re-arm by its second read (0 = report only)
  TEST_T_RFC     tRFC after bring-up (default: the bench's 8); the idle-run
                 rule's threshold moves with it, the span rule's does not
  TEST_PAGE_MODE page_mode_i (default 3 = fixed_open: reads are row hits)
  TEST_LABEL     output label (<label>.json beside the build)
Geometry and timings: as test_pumice_core_dfi (`_cfg`).
"""
import json
import os
import sys

import cocotb
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

import test_pumice_core_dfi as core   # noqa: E402  bring-up, address builder, BFM, geometry

# the shared sweep: common-ip/dv/tbclasses (by directory: `tbclasses` here is pumice's package)
_COMMON_TB = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "..",
                                          "common-ip", "dv", "tbclasses"))
if _COMMON_TB not in sys.path:
    sys.path.insert(0, _COMMON_TB)
import mc_fast_rearm   # noqa: E402

_LEVEL = os.environ.get("TEST_LEVEL", "func").lower()


def _addr_key(addr):
    """AR address -> (bank, row, col) in the core's row|bank|col map."""
    a = addr >> core.BYTE_OFFSET
    col = a & ((1 << core.COL_WIDTH) - 1)
    bank = (a >> core.COL_WIDTH) & (core.NUM_BANKS - 1)
    row = a >> (core.COL_WIDTH + (core.NUM_BANKS - 1).bit_length())
    return (bank, row, col)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_core_fast_rearm(dut):
    label = os.environ.get("TEST_LABEL", "fast_rearm")
    periods = [int(x) for x in os.environ.get(
        "TEST_PERIODS", ",".join(str(p) for p in range(16, 60, 4))).split(",")]
    n_reads = int(os.environ.get("TEST_NREADS", "24"))
    rearm = int(os.environ.get("TEST_REARM", "0"))

    _memory, slave = await core._bring_up(dut)
    if 'b' not in core._BFM:
        core._masters_init(dut)
    bfm = core._BFM['b']
    dut.page_mode_i.value = int(os.environ.get("TEST_PAGE_MODE", "3"), 0)
    dut.fast_rd_en_i.value = 1
    dut.fast_rearm_span_i.value = rearm
    if os.environ.get("TEST_T_RFC"):
        dut.t_rfc_i.value = int(os.environ["TEST_T_RFC"])
    # refresh far away: the shape under test is the read stream, not tREFI
    dut.t_refi_i.value = 0x3FFF
    dut.refi_reload_i.value = 1
    await RisingEdge(dut.aclk)
    dut.refi_reload_i.value = 0

    beats = core.BL_WORDS
    wdata = [(k * 0x9E3779B1 + 1) & ((1 << core.DW) - 1) for k in range(beats)]
    # pre-fill every row the reads touch: the TB's read-return checker flags
    # all-zero data (an unwritten row) as a dropped read
    rows = [0x10 + i for i in range(2 * len(periods))]
    await bfm.write_many([(core._mkaddr(0, r, 8 * k), wdata) for r in rows for k in range(n_reads)])
    for _ in range(100):
        await RisingEdge(dut.aclk)

    async def write_burst():
        await bfm.write_many([(core._mkaddr(1, 0x20, 8 * k), wdata) for k in range(8)])

    async def read_stream(k):
        await bfm.read_many([core._mkaddr(0, rows[k], 8 * j) for j in range(n_reads)], length=beats)

    out = await mc_fast_rearm.sweep(dut, sp=dut.u_core.u_sched_plane, ar_channel=bfm.rd.ar_channel,
                                    periods=periods, n_reads=n_reads, write_burst=write_burst,
                                    read_stream=read_stream, addr_key=_addr_key, log=dut._log)
    viol = getattr(slave, "jedec_violations", []) or []
    out.update({"label": label, "rearm": rearm, "n_reads": n_reads, "t_rfc": int(dut.t_rfc_i.value),
                "jedec_violations": len(viol)})
    with open(f"{label}.json", "w") as fh:
        json.dump(out, fh, indent=1)
    dut._log.info("FAST_REARM r_smax %s, JEDEC violations on the wire: %d", out["r_smax"], len(viol))
    assert not viol, f"JEDEC violations on the DFI: {viol[:5]}"
    pmin = int(os.environ.get("TEST_REARM_MIN_P", "0"))
    if rearm and pmin:
        mc_fast_rearm.assert_rearm(out, pmin)


def test_pumice_core_fast_rearm(request):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=core._FILELIST)
    tag = "fast_rearm_" + os.environ.get("TEST_LABEL", "fast_rearm")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(core.NUM_BANKS), "ROW_WIDTH": str(core.ROW_WIDTH),
              "COL_WIDTH": str(core.COL_WIDTH), "DFI_RATE": str(core.DFI_RATE),
              "DRAM_BEAT_WIDTH": str(core.DRAM_BEAT), "DRAM_BL": str(core.BL),
              "DRAM_DEVICE_WIDTH": str(core.DRAM_DEV_W),
              "NUM_ENTRIES": "16", "N_SRAM_SLOTS": "16", "RD_RET_DEPTH": "64",
              **({"SCHED_CORE": os.environ["TEST_SCHED_CORE"]} if os.environ.get("TEST_SCHED_CORE") else {})}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_core_fast_rearm",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", "--assert"],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
