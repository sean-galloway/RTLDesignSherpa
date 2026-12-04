# basalt_tally_cnt_regmap.py -- the count aperture of rig (b)'s MonBus tally
# (monbus_tally_axil in rtl/granite_ext_client.sv, N_PROFILE 16), in the
# PeakRDL regmap format the house RegisterMap loads. Bins 0..15 are the
# legal-set profile's dense bins; bin 16 is the UNEXPECTED catch-all. One
# 32-bit count per 8-byte entry (the tally's 64-bit stride). Hand-authored:
# the aperture is a count array, not an RDL regblock; keep it in step with
# MON_N_PROFILE in the RTL. Base: CLIENT_BASE + 0x400.

N_BINS = 16

top_block = {}

for i in range(N_BINS):
    off = i * 8
    name = f"COUNT{i}"
    top_block[name] = {
        'address': f'0x{off:03X}', 'default': '0x00000000', 'name': name,
        'offset': f'0x{off:03X}', 'size': 4, 'sw': 'r', 'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    }

top_block['UNEXPECTED'] = {
    'address': f'0x{N_BINS * 8:03X}', 'default': '0x00000000', 'name': 'UNEXPECTED',
    'offset': f'0x{N_BINS * 8:03X}', 'size': 4, 'sw': 'r', 'type': 'reg',
    'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
}
