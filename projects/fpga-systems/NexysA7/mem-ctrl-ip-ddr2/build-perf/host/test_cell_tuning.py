"""cell_tuning: the per-cell direction-register table (the Micro Architect 2026-12-20)."""
import cell_tuning as ct


def test_power_up_cells_get_nothing():
    # a cell the table does not name runs the reset (symmetric) register
    assert ct.lookup("granite", "seq", "defaults/incremental_bl8", env={}) is None
    # multigen incremental_bl8 lost under read priority: not tuned
    assert ct.lookup("granite", "1x2", "defaults/incremental_bl8", env={}) is None


def test_tuned_cells_by_shape():
    assert ct.lookup("granite", "seq", "defaults/mixed_bl8", env={}) == ct.RP_1024
    assert ct.lookup("granite", "1x1", "defaults/col_major_bl8", env={}) == ct.RP_512
    # the same scenario name under another shape is a different cell
    assert ct.lookup("granite", "seq", "defaults/col_major_bl8", env={}) is None


def test_only_granite_is_tuned():
    assert ct.lookup("pumice", "seq", "defaults/mixed_bl8", env={}) is None


def test_off_switches():
    cell = ("granite", "seq", "defaults/mixed_bl8")
    assert ct.lookup(*cell, env={"TEST_CELL_TUNE": "0"}) is None
    for k in ("TEST_READ_PRIORITY", "TEST_WR_BURST", "TEST_WR_STARVE"):
        assert ct.lookup(*cell, env={k: "1"}) is None
    assert ct.lookup(*cell, env={"TEST_WR_STARVE": ""}) == ct.RP_1024


def test_shape_of():
    assert ct.shape_of(None) == "seq"
    assert ct.shape_of((1, 1)) == "1x1"
    assert ct.shape_of((1, 2)) == "1x2"


def test_table_settings_are_read_priority_points_measured():
    assert {t for t in ct.CELL_DIR_TUNE.values()} == {ct.RP_512, ct.RP_1024}
    assert all(shape in ("seq", "1x1", "1x2") for shape, _ in ct.CELL_DIR_TUNE)


def test_hash_cells_both_controllers():
    for ctl in ("granite", "pumice"):
        for cfg in ("defaults", "open_page", "close_page"):
            for sc in ("col_major_bl4", "col_major_bl8", "col_major_bl16", "col_major_bl8_multiid"):
                assert ct.lookup_hash(ctl, "seq", f"{cfg}/{sc}", env={})


def test_hash_left_off_where_it_does_not_gain():
    for cell in ("defaults/col_major_bl8_gap", "defaults/col_major_interleaved_bl4",
                 "defaults/incremental_bl8", "bank_interleave/col_major_bl8"):
        assert not ct.lookup_hash("pumice", "seq", cell, env={})
    # measured on sequential cells only: a concurrent col_major cell is not hashed
    assert not ct.lookup_hash("granite", "1x1", "defaults/col_major_bl8", env={})
    assert not ct.lookup_hash("litedram", "seq", "defaults/col_major_bl8", env={})


def test_hash_off_switches():
    cell = ("pumice", "seq", "defaults/col_major_bl8")
    assert not ct.lookup_hash(*cell, env={"TEST_CELL_TUNE": "0"})
    assert not ct.lookup_hash(*cell, env={"TEST_HASH_TUNE": "0"})
    # a direction override leaves the hash table on: they are separate registers
    assert ct.lookup_hash(*cell, env={"TEST_WR_STARVE": "512"})


def test_hash_cache_cell_granite_only():
    for g in (0, 24):
        cell = f"defaults/cache_seq_cp_bl8_gap{g}"
        assert ct.lookup_hash("granite", "seq", cell, env={})
        assert not ct.lookup_hash("pumice", "seq", cell, env={})
        assert not ct.lookup_hash("granite", "seq", cell, env={"TEST_HASH_TUNE": "0"})
    # the free-running cache cells and the other page configs stay unhashed
    assert not ct.lookup_hash("granite", "seq", "defaults/cache_seq_bl8_gap0", env={})
    assert not ct.lookup_hash("granite", "seq", "open_page/cache_seq_cp_bl8_gap0", env={})
    assert not ct.lookup_hash("granite", "seq", "defaults/cache_rand_cp_bl8_gap0", env={})
