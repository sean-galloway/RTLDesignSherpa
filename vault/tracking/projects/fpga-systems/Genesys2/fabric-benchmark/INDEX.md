<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/fpga-systems/Genesys2/fabric-benchmark — task rollup

Canonical tracker for the Genesys 2 fabric benchmark
(`projects/fpga-systems/Genesys2/fabric-benchmark/`): the data fabrics under
comparison (bridge, bridge_plain, xbar, forencich, litex, pulp), `fb_harness`,
the endpoint models, the `build-*` variants and the sim gate in `dv/tests`.

Created 2026-12-06 to file BUG-001 (`test_fb_fabric[litex-gate]` hangs), the
area's first tracked item.

**Every item is its own file**, `<ID>.md`, filed under the directory for its
state. Moving an item between states is `git mv`. Each lane carries its own
`Next ID`.

| Lane | open | active | closed | dropped | deferred |
|---|---|---|---|---|---|
| [task/](task/INDEX.md) | 0 | 0 | 0 | 0 | 0 |
| [bug/](bug/INDEX.md) | 0 | 0 | 1 | 0 | 0 |
| [issue/](issue/INDEX.md) | 0 | 0 | 0 | 0 | 0 |

Open counts exclude the reserved `-000` template in each lane.

Cite an item from outside with the area: "fabric-benchmark BUG-001".
