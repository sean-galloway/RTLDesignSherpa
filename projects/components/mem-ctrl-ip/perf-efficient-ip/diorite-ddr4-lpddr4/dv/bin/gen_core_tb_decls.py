"""Generate the diorite_core DV wrapper's declarations from the core's own ports.

diorite_core declares (as gabbro_core) TWO PORTS ON ONE LINE in the AXI block:

    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,

so the unit of parsing is the COMMA-SEPARATED FRAGMENT, not the line. A
fragment that starts with input/output re-declares direction and type; one that
does not inherits both from the fragment before it (a genuine `a_i, b_i` list).
Getting that wrong produced `input logic [IW-1:0] input logic [AW-1:0]
s_axi_awaddr` and verilator rejected it on the first elaboration -- which is
why this generator is always followed by one.
"""
import re, sys

src = open("projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv").read()
block = src[src.index(") ("):]
block = block[:block.index("\n);")]

DFI = re.compile(r"^dfi_(address|bank|bg|act_n|cas_n|ras_n|we_n|cs|odt|parity_in|wrdata|wrdata_en|"
                 r"wrdata_mask|rddata_en|rddata|rddata_valid|rddata_dbi|init_start|init_complete|cke|reset_n|"
                 r"wrdata_cs|rddata_cs)_[io]$")
OBS = re.compile(r"^(ref_pending|obs_ref_|stat_|zq_busy|zq_total|zq_interval_cnt|zq_overdue|"
                 r"wrlvl_|rtt_|rd_dbi_en|wr_dbi_en|parity_enable|init_done|init_err|dfi_phylvl_req|dfi_phy_wrlvl_|"
                 r"dfi_wrlvl_)")
TYPE = r"(?:wire\s+logic|logic|memtype_e|page_policy_e|dram_op_e|mc_\w+_t)\s*(?:\[[^\]]+\]\s*)*"

# strip comments, join into one stream, split on commas
text = "\n".join(l.split("//")[0] for l in block.splitlines())
# The block starts at the ") (" that closes the parameter list and opens the
# port list, so cut past that "(" unconditionally. Guarding it on
# `startswith("(")` left the ")" glued to the first fragment, which silently
# DROPPED aclk -- and a dropped clock surfaces only as `.*` failing to find it,
# four hundred lines away.
text = text[text.index("(") + 1:]
frags = [f.strip() for f in text.split(",")]

ports, nets, dfi, mons = [], [], [], []
cur_dir = cur_typ = None
for frag in frags:
    if not frag:
        continue
    m = re.match(rf"^(input|output)\s+({TYPE})\s*(.+)$", frag, re.S)
    if m:
        cur_dir, cur_typ, rest = m.group(1), m.group(2).strip(), m.group(3).strip()
    else:
        if cur_dir is None:
            continue
        rest = frag
    # trailing unpacked dimension
    unpacked = ""
    um = re.search(r"(\[[^\]]+\])\s*$", rest)
    if um and not re.match(r"^\[", rest):
        unpacked = " " + um.group(1)
        rest = rest[:um.start()].strip()
    name = rest.split("=")[0].strip()   # drop a port default (diorite: fast_rd_en_i = CFG_...)
    if not re.match(r"^[A-Za-z_]\w*$", name):
        print(f"UNPARSED FRAGMENT: {frag!r} -> name {name!r}", file=sys.stderr)
        continue
    if name.startswith(('mon_','m_axil_mon_')):
        mons.append((cur_dir, cur_typ, name, unpacked))
    elif DFI.match(name):
        dfi.append((cur_dir, cur_typ, name))
    elif cur_dir == "output" and OBS.match(name):
        nets.append(f"    {cur_typ} {name}{unpacked};")
    else:
        ports.append(f"    {cur_dir} {cur_typ} {name}{unpacked},")

print("// ---- PORTS (BFM- and TB-driven) ----")
print("\n".join(ports))
print("\n// ---- OBSERVABLE NETS (read by the test, not wrapper ports) ----")
print("\n".join(nets))
print("\n// ---- DFI, renamed for the BFM ----")
for d, t, n in dfi:
    base = n[:-2] if n.endswith(("_i", "_o")) else n
    print(f"    {t} phy_{base};   // core {n} ({d})")

print("\n// ---- Ocelus monitor ports (HAS_MON=0): internal nets, tied off by hand ----")
for d, t, n, u in mons:
    print(f"    {t} w_{n}{u};   // core {n} ({d})")
