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
