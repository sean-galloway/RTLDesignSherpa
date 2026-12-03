# basalt_client_regmap.py -- granite_ext_client's registers (basalt TASK-001
# rig (b)), in the PeakRDL regmap format the house RegisterMap loads
# (`top_block`), so the host reaches them by name through Device and the
# register walk covers them. Hand-authored: the block is a few hand-written
# registers in rtl/granite_ext_client.sv, not an RDL regblock; keep the two in
# step. Base: granite's obs_apb window, 0x0009_0000.

top_block = {
    'ID': {
        'address': '0x000', 'default': '0x42415331', 'name': 'ID', 'offset': '0x000',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'value': {'default': '0x42415331', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    },
    'CTRL': {
        # l2_en: the REQUEST, 1 = the engines go through basalt, 0 = the bypass
        # (reset); it takes effect once both ports are quiet (STATUS.l2_active).
        # cache_ovr_en / cache_ovr: the AxCACHE basalt sees (reset 1 / 0xF:
        # write-back, allocate). Request a change with the engines idle and
        # basalt flushed (a Device read pass, cache_ovr 0).
        'address': '0x004', 'default': '0x00000F10', 'name': 'CTRL', 'offset': '0x004',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'l2_en': {'default': '0x0', 'offset': '0', 'sw': 'rw', 'type': 'field'},
        'cache_ovr_en': {'default': '0x1', 'offset': '4', 'sw': 'rw', 'type': 'field'},
        'cache_ovr': {'default': '0xF', 'offset': '11:8', 'sw': 'rw', 'type': 'field'},
    },
    'CNT_SEL': {
        # which basalt counter CNT reads (basalt MAS 4.2 order)
        'address': '0x008', 'default': '0x00000000', 'name': 'CNT_SEL', 'offset': '0x008',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'sel': {'default': '0x0', 'offset': '3:0', 'sw': 'rw', 'type': 'field'},
    },
    'CNT': {
        'address': '0x00C', 'default': '0x00000000', 'name': 'CNT', 'offset': '0x00C',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    },
    'MEM_RD': {
        # AR handshakes at the controller port, either path; cleared by CNT_CLEAR
        'address': '0x010', 'default': '0x00000000', 'name': 'MEM_RD', 'offset': '0x010',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    },
    'MEM_WR': {
        # AW handshakes at the controller port, either path; cleared by CNT_CLEAR
        'address': '0x014', 'default': '0x00000000', 'name': 'MEM_WR', 'offset': '0x014',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'r', 'type': 'field'},
    },
    'STATUS': {
        # l2_active: the selection in effect; eng_out / ctl_out: transactions
        # in flight on the engine and controller ports (AW .. B, AR .. RLAST,
        # saturating at 255; the controller's include basalt's victim drains)
        'address': '0x01C', 'default': '0x00000000', 'name': 'STATUS', 'offset': '0x01C',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'l2_active': {'default': '0x0', 'offset': '0', 'sw': 'r', 'type': 'field'},
        'eng_out': {'default': '0x0', 'offset': '15:8', 'sw': 'r', 'type': 'field'},
        'ctl_out': {'default': '0x0', 'offset': '23:16', 'sw': 'r', 'type': 'field'},
    },
    'CNT_CLEAR': {
        # write 1: clears basalt's counters and MEM_RD / MEM_WR (reads 0)
        'address': '0x018', 'default': '0x00000000', 'name': 'CNT_CLEAR', 'offset': '0x018',
        'size': 4, 'sw': 'w', 'type': 'reg',
        'clear': {'default': '0x0', 'offset': '0', 'sw': 'w', 'type': 'field'},
    },
}
