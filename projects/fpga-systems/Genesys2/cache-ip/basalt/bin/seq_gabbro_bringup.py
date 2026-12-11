"""gabbro bring-up on the basalt Genesys2 rig: init, then write_read.

gabbro's own flow (host/gabbro_char.py smoke(), host_level.py), split into the
two sequences the rig (b) order names, so the A/B runs the same steps on both
rigs: basalt_regs, init, write_read, basalt_ab. Both run with the client in the
bypass (its reset state, and where basalt_regs leaves it), so basalt never sees
the bring-up traffic; init refuses to start otherwise.

init: the harness and controller identities, a soft reset (the controller
re-runs its JEDEC init from the CSR resets, which are the Genesys2 board
point), the k7ddrphy alignment derived from the bitstream's BUILD_CLK_HZ, and
the mode-register decode check, then the rig's gabbro setting (param mc_cfg,
default gabbro_cfgs.RIG_DEFAULT: the bank hash, basalt TASK-007; "base" keeps
gabbro's reset map). On the board the PHY must also be levelled
before any read means anything: param level_json applies a host_level.py
result (gabbro's results/k7_leveling.json, or this area's), param leveling
runs gabbro's K7Leveling here and saves the result to
build-gabbro/results/k7_leveling.json. The sim has no PHY: neither is run.

write_read: the engines write then read txn_count bursts of burst_len full
beats (8 B at this rig's 64-bit port) through the bypass; the CRC, the per-beat
compare and the engines' error flags must be clean.

Params: mc_cfg, level_json, leveling (bool), burst_len, txn_count, base_addr.
"""

from __future__ import annotations

import json
import os
from dataclasses import asdict

import basalt_env  # noqa: F401  (import side effect: sys.path setup)
import gabbro_cfgs

from sequence import Sequence

from gabbro_char import AXI_BURST_INCR, Gabbro
from gabbro_device import k7ddrphy_alignment
from basalt_client import BasaltClient


class GabbroInit(Sequence):
    name = "init"
    description = "gabbro: identity, soft reset + JEDEC init, k7ddrphy alignment (+ leveling on the board)"

    def run(self, ctx):
        drv = ctx.bus
        client = BasaltClient(drv.bridge)
        client.check_id()
        if client.l2_selected():
            raise RuntimeError("basalt selected at init; bring-up runs through the bypass")
        drv.check_build_id()
        out = {"build_id": f"0x{drv.build_id():08X}",
               "beat_bytes": drv.axi_beat_bytes(), "clk_hz": drv.clk_hz()}
        level_json = ctx.param("level_json")
        if ctx.board is not None and level_json:
            from gabbro_leveling import apply_result, load_result
            st = apply_result(drv, load_result(level_json))
            out["level_json"] = level_json
            ctx.say(f"[init] applied {level_json}: {st}")
        drv.soft_reset()
        out["ident"] = drv.ctrl.check_identity()
        out["init_polls"] = drv.wait_init()
        a = k7ddrphy_alignment(drv.clk_hz())
        out["alignment"] = drv.program_alignment(a)
        out["mode_decode"] = drv.ctrl.check_mode_decode(a)
        out["gen_config"] = drv.sync_gen_config()
        out["mc_cfg"] = ctx.param("mc_cfg", gabbro_cfgs.RIG_DEFAULT)
        gabbro_cfgs.apply_named(drv, out["mc_cfg"])
        if ctx.board is not None and not level_json and ctx.param("leveling", True):
            out["leveling"] = self._level(ctx, drv)
        ctx.say(f"[init] BUILD_ID {out['build_id']}, {out['clk_hz'] / 1e6:.1f} MHz, "
                f"{out['beat_bytes']} B beat; init after {out['init_polls']} polls; "
                f"{Gabbro.describe(a)}; gabbro setting {out['mc_cfg']}")
        return out

    @staticmethod
    def _level(ctx, drv):
        from gabbro_leveling import K7Leveling
        from host_level import default_cdlys
        res_dir = basalt_env.results_dir()
        os.makedirs(os.path.join(res_dir, "csv"), exist_ok=True)
        for cdly in default_cdlys(drv.clk_hz()):
            lv = K7Leveling(drv, cdly=cdly, wr_bitslips=[0, 2, 4, 6], coarse_step=2,
                            csv_dir=os.path.join(res_dir, "csv"), log=ctx.say)
            try:
                res = lv.run(refine_write=True)
            except RuntimeError as exc:
                ctx.say(f"[init] cdly {cdly}: {exc}")
                continue
            if res.ok:
                path = os.path.join(res_dir, "k7_leveling.json")
                with open(path, "w") as fh:
                    json.dump(asdict(res), fh, indent=1, default=str)
                ctx.say(f"[init] k7ddrphy levelled at cdly {cdly} -> {path}")
                return path
        raise RuntimeError("k7ddrphy leveling did not converge at any cdly")


class GabbroWriteRead(Sequence):
    name = "write_read"
    requires = ("init",)
    description = "gabbro: engines write then read back through the bypass (CRC + per-beat)"

    def run(self, ctx):
        drv = ctx.bus
        beat = drv.axi_beat_bytes()
        blen = ctx.param("burst_len", 8)
        txns = ctx.param("txn_count", 64)
        common = dict(start_addr=ctx.param("base_addr", 0), burst_len=blen,
                      txn_count=txns, stride_0=blen * beat, lfsr_seed=0xABCD1234,
                      axi_size=beat.bit_length() - 1, axi_burst=AXI_BURST_INCR, gen=0)
        drv.clear_stats()
        drv.program_wr_engine(**common)
        drv.go(wr_mask=0x1)
        drv.wait_gen("wr")
        drv.program_rd_engine(**common)
        drv.go(rd_mask=0x1)
        drv.wait_gen("rd")
        errors = drv.gen_errors()
        exp, act, match, valid = drv.crc(0)
        mism = drv.beats_mismatched(0)
        ok = match and valid and mism == 0 and errors == (0, 0)
        ctx.say(f"[write_read] {txns} x {blen} beats of {beat} B: crc exp 0x{exp:08X} "
                f"act 0x{act:08X}, beats mismatched {mism}, errors {errors} -> "
                f"{'PASS' if ok else 'FAIL'}")
        if not ok:
            raise RuntimeError(f"write_read failed: crc match {match} valid {valid}, "
                               f"{mism} beats mismatched, errors {errors}")
        return {"txns": txns, "burst_len": blen, "beat_bytes": beat, "crc": f"0x{act:08X}"}
