"""basalt rig (b) register sequence -- the client's ID and its register walk.

Run FIRST on a fresh bitstream ([[register-testing]]): the walk is the house
RegisterMap.walk over host/basalt_client_regmap.py, through the same bridge
granite's driver already holds. It is destructive -- every register is left
at its reset value, which is the bypass -- so it goes before init and the
measurement, never between them. Uses ctx.bus only (a DDR2CharDriver).
"""

from __future__ import annotations

import basalt_env  # noqa: F401  (import side effect: sys.path setup)

from sequence import Sequence

from basalt_client import BasaltClient


class BasaltRegs(Sequence):
    name = "basalt_regs"
    description = "basalt client: ID, then the register walk (leaves the bypass selected)"

    def run(self, ctx):
        client = BasaltClient(ctx.bus.bridge)
        ident = client.check_id()
        fails = client.walk()
        nregs = len(client.regs.registers)
        if fails:
            for f in fails:
                ctx.say(f"[basalt_regs] {f}")
            raise RuntimeError(f"basalt client register walk: {len(fails)} failure(s) "
                               f"over {nregs} registers")
        if client.l2_selected():
            raise RuntimeError("basalt selected after the walk; its reset value is the bypass")
        ctx.say(f"[basalt_regs] ID 0x{ident:08X}; walk PASS over {nregs} registers")
        return {"id": ident, "registers": nregs, "walk_failures": 0}
