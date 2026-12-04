# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# Hand-authored register map for monbus_tally_axil count readback aperture,
# N_PROFILE 48 (the cache-ip reference rig, ref_harness MON_N_PROFILE; basalt
# TASK-001: the ref-l2 profile's 38 bins).  49 entries: bins 0..47 are the
# legal-set profile bins; bin 48 is the UNEXPECTED catch-all.  The 32-bin
# pair rigs use jet_tally_cnt_regmap.py; JetDriver picks by the tally's
# SIZING word. The jet bridge exposes each as
# a 64-bit entry, but the host 32-bit read path returns the lower 32 bits.

"""
Register map dictionary for jet_tally_cnt48

Compatible with bin/TBClasses/apb/register_map.py and the UART-aware
TBClasses.harness.uart_register_map.UartRegisterMap wrapper.
"""

top_block = {}

for i in range(48):
    off = i * 8
    name = f"COUNT{i}"
    top_block[name] = {
        'address': f'0x{off:03X}',
        'default': '0x00000000',
        'name': name,
        'offset': f'0x{off:03X}',
        'size': 4,
        'sw': 'r',
        'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    }

top_block['UNEXPECTED'] = {
    'address': '0x180',
    'default': '0x00000000',
    'name': 'UNEXPECTED',
    'offset': '0x180',
    'size': 4,
    'sw': 'r',
    'type': 'reg',
    'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
}
