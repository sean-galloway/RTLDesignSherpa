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
        # spec_mode: basalt's cfg_spec_mode (TASK-006, the speculative memory
        # AR; acts only in a GEOM2.spec_en build): 0 off, 1 predicted (reset;
        # no victim job among the last four verdicts), 2 always, 3 predicted
        # on misses alone.
        'address': '0x004', 'default': '0x00001F10', 'name': 'CTRL', 'offset': '0x004',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'l2_en': {'default': '0x0', 'offset': '0', 'sw': 'rw', 'type': 'field'},
        'cache_ovr_en': {'default': '0x1', 'offset': '4', 'sw': 'rw', 'type': 'field'},
        'cache_ovr': {'default': '0xF', 'offset': '11:8', 'sw': 'rw', 'type': 'field'},
        'spec_mode': {'default': '0x1', 'offset': '13:12', 'sw': 'rw', 'type': 'field'},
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
    'MON_CTRL': {
        # basalt's MonBus observer (basalt_top mon_cfg_*): enable, the perf and
        # error layers, the address window. Reset: on, on, on, window off.
        'address': '0x020', 'default': '0x00000007', 'name': 'MON_CTRL', 'offset': '0x020',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'enable': {'default': '0x1', 'offset': '0', 'sw': 'rw', 'type': 'field'},
        'perf_enable': {'default': '0x1', 'offset': '1', 'sw': 'rw', 'type': 'field'},
        'error_enable': {'default': '0x1', 'offset': '2', 'sw': 'rw', 'type': 'field'},
        'win_enable': {'default': '0x0', 'offset': '3', 'sw': 'rw', 'type': 'field'},
    },
    'MON_PERF_MASK': {
        # bit set = that class (code 0x30 + bit) dropped. Reset 0x00FF: the
        # per-transaction classes 0-7 masked, VICT_ERR / MSHR_FULL / VICT_FULL open
        'address': '0x024', 'default': '0x000000FF', 'name': 'MON_PERF_MASK', 'offset': '0x024',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'mask': {'default': '0x00FF', 'offset': '15:0', 'sw': 'rw', 'type': 'field'},
    },
    'MON_PKT_MASK': {
        'address': '0x028', 'default': '0x00000000', 'name': 'MON_PKT_MASK', 'offset': '0x028',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'mask': {'default': '0x0000', 'offset': '15:0', 'sw': 'rw', 'type': 'field'},
    },
    'MON_ERR_MASK': {
        'address': '0x02C', 'default': '0x00000000', 'name': 'MON_ERR_MASK', 'offset': '0x02C',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'mask': {'default': '0x0000', 'offset': '15:0', 'sw': 'rw', 'type': 'field'},
    },
    'MON_WIN_LO': {
        'address': '0x030', 'default': '0x00000000', 'name': 'MON_WIN_LO', 'offset': '0x030',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'rw', 'type': 'field'},
    },
    'MON_WIN_HI': {
        'address': '0x034', 'default': '0x00000000', 'name': 'MON_WIN_HI', 'offset': '0x034',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'value': {'default': '0x00000000', 'offset': '31:0', 'sw': 'rw', 'type': 'field'},
    },
    'MON_STATUS': {
        # the observer's saturating drop count (basalt_top mon_dropped)
        'address': '0x038', 'default': '0x00000000', 'name': 'MON_STATUS', 'offset': '0x038',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'dropped': {'default': '0x00', 'offset': '7:0', 'sw': 'r', 'type': 'field'},
    },
    'TALLY_CTRL': {
        # the tally window: clear (write 1, a pulse, reads 0) and freeze (a
        # level). Protocol: settle, freeze, read the bins, clear, unfreeze.
        'address': '0x03C', 'default': '0x00000000', 'name': 'TALLY_CTRL', 'offset': '0x03C',
        'size': 4, 'sw': 'rw', 'type': 'reg',
        'clear': {'default': '0x0', 'offset': '0', 'sw': 'w', 'type': 'field'},
        'freeze': {'default': '0x0', 'offset': '1', 'sw': 'rw', 'type': 'field'},
    },
    'GEOM': {
        # basalt's build geometry (granite_ext_client BASALT_* parameters);
        # the default is the PRD default build (128 KiB, 8 ways, MSHR 8, victim 2)
        'address': '0x040', 'default': '0x08008202', 'name': 'GEOM', 'offset': '0x040',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'cache_kb': {'default': '0x080', 'offset': '31:20', 'sw': 'r', 'type': 'field'},
        'ways': {'default': '0x08', 'offset': '19:12', 'sw': 'r', 'type': 'field'},
        'mshr_count': {'default': '0x08', 'offset': '11:6', 'sw': 'r', 'type': 'field'},
        'victim_depth': {'default': '0x02', 'offset': '5:0', 'sw': 'r', 'type': 'field'},
    },
    'GEOM2': {
        # basalt's write slots (granite_ext_client BASALT_WR_SLOTS; TASK-003)
        # and whether the speculative memory AR is built (BASALT_SPEC_EN;
        # TASK-006)
        'address': '0x044', 'default': '0x00000012', 'name': 'GEOM2', 'offset': '0x044',
        'size': 4, 'sw': 'r', 'type': 'reg',
        'wr_slots': {'default': '0x2', 'offset': '3:0', 'sw': 'r', 'type': 'field'},
        'spec_en': {'default': '0x1', 'offset': '4', 'sw': 'r', 'type': 'field'},
    },
}
