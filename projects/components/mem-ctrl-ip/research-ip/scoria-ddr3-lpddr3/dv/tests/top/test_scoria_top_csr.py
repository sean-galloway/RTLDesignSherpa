# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""scoria_top: the scheduler register block reaches scoria_core, by name.

memory-controllers MC-063 put one scheduler register block
(common-ip/regs/mc_sched_csr.rdl) in every controller's map. On scoria that
moved SCHED_BANK_DIR to SCHED_DIR_RP, SCHED_KNOBS.bank_rd_prio to
SCHED_POLICY.dir_mode, and made SCHED_POLICY.fast_rearm_span, SCHED_DIR_ADAPT
and SCHED_DIR_STARVE registers (they were build constants).

The DUT is scoria_top itself (regblock + scoria_core), driven on its CSR port
only: no PHY model and no traffic. For every field of the block the test
holds, with the register and the field found by name in the generated regmap:

  * the register reads its regmap reset, and scoria_core's port carries it;
  * a write of a different value reads back and arrives at the port;
  * no other field of the register moved;
  * mc_scheduler_plane's knob latch (RUNTIME_POLICY_KNOBS) takes the written
    knobs and read-priority values at a quiescent point.

Traffic on re-programmed knobs is test_scoria_core_modes' knobs_alt cell.
"""

import importlib.util
import os
import random

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_REGMAP = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "regs",
                                       "generated", "scoria_csr_regmap.py"))
_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/"
             "rtl/filelists/top/scoria_top.f")
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()

# register -> {field: scoria_core port}
PORTS = {
    "SCHED_POLICY": {
        "order_mode": "sched_order_mode_i", "prio_sub": "sched_prio_sub_i",
        "row_sel": "sched_row_sel_i", "col_sel": "sched_col_sel_i",
        "access_pref": "sched_access_pref_i", "qos_en": "sched_qos_en_i",
        "dual_issue": "dual_issue_en_i", "fast_rd_release": "fast_rd_en_i",
        "fast_rearm_span": "fast_rearm_span_i", "age_thresh": "sched_age_thresh_i",
        "dir_mode": "sched_rd_prio_en_i",
    },
    "SCHED_WR_WM": {"wr_high_wm": "sched_wr_high_wm_i", "wr_low_wm": "sched_wr_low_wm_i",
                    "wr_batch_max": "sched_wr_batch_max_i"},
    "PAGE_POLICY_CFG": {"policy_mode": "page_mode_i"},
    "PAGE_TIMEOUT_CFG": {"tr_init": "page_tr_init_i"},
    "SCHED_DIR_RP": {"wr_starve": "sched_wr_starve_i", "wr_burst": "sched_wr_burst_i"},
    "SCHED_KNOBS": {
        "close_on_drain": "close_on_drain_i",
        "fr_prepick_ap_last": "fr_prepick_ap_last_i",
        "fr_ap_next_row_early": "fr_ap_next_row_early_i",
        "fr_ap_guard_same_row": "fr_ap_guard_same_row_i",
        "fr_pre_early": "fr_pre_early_i",
        "fr_ap_on_conflict": "fr_ap_on_conflict_i",
        "fr_ap_drain_open": "fr_ap_drain_open_i",
        "fr_anre_lane": "fr_anre_lane_i",
        "fr_ref_early": "fr_ref_early_i",
        "fr_pre_hold_hit": "fr_pre_hold_hit_i",
        "fr_rd_prio": "fr_rd_prio_i",
        "pp_open_drain_arm": "pp_open_drain_arm_i",
        "bank_ap_drain_armed": "bank_ap_drain_armed_i",
        "bank_ap_sibling_hold": "bank_ap_sibling_hold_i",
        "bank_row_fire_stale": "bank_row_fire_stale_i",
        "bank_dir_owns_rows": "bank_dir_owns_rows_i",
        "bank_dir_hold_idle": "bank_dir_hold_idle_i",
    },
    "SCHED_FR_DIR": {"wr_starve": "fr_wr_starve_i", "wr_burst": "fr_wr_burst_i",
                     "dir_idle": "fr_dir_idle_i"},
    "SCHED_FAIR_CFG": {"streak_en": "fair_en_i", "bc4_otf": "fair_bc4_otf_i",
                       "streak_cap": "fair_cap_i"},
    "SCHED_DIR_ADAPT": {"en": "dir_adapt_en_i", "close_excl": "dir_close_excl_i",
                        "close": "dir_close_i", "wr_hi": "dir_wr_hi_i",
                        "wr_lo": "dir_wr_lo_i", "idle": "dir_idle_i"},
    "SCHED_DIR_STARVE": {"starve": "dir_starve_i"},
}


def _regmap():
    spec = importlib.util.spec_from_file_location("scoria_csr_regmap", _REGMAP)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.top_block


def _live_fields(reg):
    """{field: (lsb, width, reset)} of a regmap register, less the reserved fields."""
    out = {}
    for name, node in reg.items():
        if isinstance(node, dict) and node.get("type") == "field" and not name.startswith("RSVD"):
            hi, _, lo = str(node["offset"]).partition(":")
            lo = int(lo or hi)
            out[name] = (lo, int(hi) - lo + 1, int(str(node["default"]), 0))
    return out


async def _csr_wr(dut, addr, val):
    dut.s_cpuif_req.value = 1
    dut.s_cpuif_req_is_wr.value = 1
    dut.s_cpuif_addr.value = addr
    dut.s_cpuif_wr_data.value = val
    dut.s_cpuif_wr_biten.value = 0xFFFFFFFF
    for _ in range(100):
        await RisingEdge(dut.aclk)
        if int(dut.s_cpuif_wr_ack.value) or int(dut.s_cpuif_wr_err.value):
            break
    else:
        raise AssertionError(f"CSR write {addr:#x} never acked")
    assert not int(dut.s_cpuif_wr_err.value), f"CSR write {addr:#x} answered with an error"
    dut.s_cpuif_req.value = 0
    dut.s_cpuif_req_is_wr.value = 0
    await RisingEdge(dut.aclk)


async def _csr_rd(dut, addr):
    dut.s_cpuif_req.value = 1
    dut.s_cpuif_req_is_wr.value = 0
    dut.s_cpuif_addr.value = addr
    for _ in range(100):
        await RisingEdge(dut.aclk)
        if int(dut.s_cpuif_rd_ack.value) or int(dut.s_cpuif_rd_err.value):
            break
    else:
        raise AssertionError(f"CSR read {addr:#x} never acked")
    assert not int(dut.s_cpuif_rd_err.value), f"CSR read {addr:#x} answered with an error"
    val = int(dut.s_cpuif_rd_data.value)
    dut.s_cpuif_req.value = 0
    await RisingEdge(dut.aclk)
    return val


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_scoria_top_sched_block(dut):
    cocotb.start_soon(Clock(dut.aclk, 10, units="ns").start())
    cocotb.start_soon(Clock(dut.dfi_clk, 10, units="ns").start())
    for name in ("s_cpuif_req", "s_cpuif_req_is_wr", "s_cpuif_addr", "s_cpuif_wr_data",
                 "s_cpuif_wr_biten", "refi_reload_i"):
        getattr(dut, name).value = 0
    dut.aresetn.value = 0
    dut.dfi_rstn.value = 0
    await ClockCycles(dut.aclk, 10)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    await ClockCycles(dut.aclk, 8)

    rmap, core = _regmap(), dut.u_core
    latch = core.u_sched_plane.g_knob_latch
    rng = random.Random(int(os.environ.get("SEED", "1")))
    n_fields = 0
    knobs_rst = int(core.w_knobs.value)
    assert int(latch.r_knobs.value) == knobs_rst, "the knob latch does not reset to the registers' resets"

    for reg, ports in PORTS.items():
        addr, fields = int(rmap[reg]["address"], 16), _live_fields(rmap[reg])
        assert set(ports) == set(fields), f"{reg}: the regmap's fields {sorted(fields)} are not the test's"
        word = await _csr_rd(dut, addr)
        assert word == int(str(rmap[reg]["default"]), 0), f"{reg} reads {word:#x} at reset"
        for f, p in ports.items():
            lo, w, rst = fields[f]
            assert int(getattr(core, p).value) == rst, \
                f"{reg}.{f}: scoria_core {p} = {int(getattr(core, p).value)} at reset, regmap says {rst}"
        for f, p in ports.items():
            lo, w, rst = fields[f]
            new = rst ^ 1 if w == 1 else (rst ^ rng.randrange(1, 1 << w))
            want = (word & ~(((1 << w) - 1) << lo)) | (new << lo)
            await _csr_wr(dut, addr, want)
            got = await _csr_rd(dut, addr)
            assert got == want, f"{reg}.{f} = {new}: read back {got:#x}, wrote {want:#x}"
            assert int(getattr(core, p).value) == new, \
                f"{reg}.{f} = {new}: scoria_core {p} = {int(getattr(core, p).value)}"
            for g, q in ports.items():
                if g != f:
                    glo, gw, _ = fields[g]
                    assert int(getattr(core, q).value) == (word >> glo) & ((1 << gw) - 1), \
                        f"{reg}.{f} write moved scoria_core {q}"
            word = want
            n_fields += 1

    # the plane takes knobs_i and the read-priority triple at a quiescent point
    knobs_new = int(core.w_knobs.value)
    rp_new = (int(core.sched_rd_prio_en_i.value), int(core.sched_wr_starve_i.value),
              int(core.sched_wr_burst_i.value))
    assert knobs_new != knobs_rst, "the SCHED_KNOBS / SCHED_FR_DIR writes did not move knobs_i"
    for _ in range(700):
        await RisingEdge(dut.aclk)
        if int(latch.r_knobs.value) == knobs_new:
            break
    got_rp = (int(latch.r_rp_en.value), int(latch.r_rp_starve.value), int(latch.r_rp_burst.value))
    assert int(latch.r_knobs.value) == knobs_new, "the knob latch never took the written knobs"
    assert got_rp == rp_new, f"read-priority latch holds {got_rp}, SCHED_POLICY.dir_mode / SCHED_DIR_RP say {rp_new}"
    assert n_fields >= 45, f"only {n_fields} fields exercised"
    dut._log.info("PASS: %d scheduler-block fields by name: reset, write, read back, scoria_core "
                  "port; knob latch took %#x and read priority %s", n_fields, knobs_new, got_rp)


def test_scoria_top_sched_block(request):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "scoria_top"
    test_name = "test_scoria_top_sched_block"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_scoria_top_sched_block",
        sim_build=sim_build, simulator="verilator",
        extra_env={"DUT": dut_name, "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
