# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# Hand-authored register map for monbus_tally_axil's config-readback
# identity window (the cfgr aperture's low words, below the generated
# tally_regs block at 0x100): the identity and the sizing word, so the host
# can pick the count regmap that matches the built N_PROFILE.

"""
Register map dictionary for jet_tally_id

Compatible with bin/TBClasses/apb/register_map.py and the UART-aware
TBClasses.harness.uart_register_map.UartRegisterMap wrapper.
"""

top_block = {
    'ID': {
        # 0x7A11_0001: TALLY_ID | bit 0 (the CAM is always on); a stubbed
        # tally (the reference rig's single-cache selections) reads 0
        'address': '0x000', 'default': '0x7A110001', 'name': 'ID', 'offset': '0x000',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'value': {'default': '0x7A110001', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    },
    'SIZING': {
        # {N_PROFILE[15:0], TALLY_ADDR_BITS[15:0]}: UNEXPECTED is bin N_PROFILE
        'address': '0x008', 'default': '0x00000000', 'name': 'SIZING', 'offset': '0x008',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'addr_bits': {'default': '0x0', 'offset': '15:0', 'sw': 'r', 'type': 'field'},
        'n_profile': {'default': '0x0', 'offset': '31:16', 'sw': 'r', 'type': 'field'},
    },
}
