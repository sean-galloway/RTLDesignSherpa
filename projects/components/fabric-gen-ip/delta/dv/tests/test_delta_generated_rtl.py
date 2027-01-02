# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# Every committed delta .sv must be what the generator emits today. Regenerates
# into a scratch directory and compares, so a hand edit or a stale artifact
# fails here (BUG-003). The commands are the ones in each file's filelist and
# in delta/CLAUDE.md.

import subprocess
import sys
from pathlib import Path

import pytest

DELTA = Path(__file__).resolve().parents[2]
GENERATOR = DELTA / 'bin' / 'delta_generator.py'

FLAT = (
    ('rtl/delta_axis_flat_4x16.sv', 4, 16, ()),
    ('rtl_test/delta_axis_flat_2x4.sv', 2, 4, ()),
    ('rtl_test/delta_axis_flat_3x8.sv', 3, 8, ()),
    ('rtl_test/delta_axis_flat_2x16.sv', 2, 16, ()),
    ('rtl_test/delta_axis_flat_4x16.sv', 4, 16, ()),
    ('rtl_test/delta_axis_flat_2x4_strb_amba5.sv', 2, 4,
     ('--data-width', '32', '--strb-width', '4', '--amba5')),
)


def _generate(out, *args):
    subprocess.run([sys.executable, str(GENERATOR), *args,
                    '--output-dir', f'{out}/'],
                   check=True, capture_output=True, text=True)


def _check(committed, generated):
    assert generated.read_text() == committed.read_text(), (
        f'{committed.relative_to(DELTA)} is not what the generator emits; '
        f'regenerate it, do not hand-edit it')


@pytest.mark.parametrize('path, masters, slaves, extra', FLAT,
                         ids=[f[0] for f in FLAT])
def test_delta_generated_flat_rtl(tmp_path, path, masters, slaves, extra):
    width = () if '--data-width' in extra else ('--data-width', '64')
    _generate(tmp_path, '--topology', 'flat', '--masters', str(masters),
              '--slaves', str(slaves), *width, *extra)
    _check(DELTA / path,
           tmp_path / f'delta_axis_flat_{masters}x{slaves}.sv')


def test_delta_generated_mesh_rtl(tmp_path):
    mesh = ('--topology', 'mesh', '--cells-x', '4', '--cells-y', '4',
            '--cells-z', '1', '--user-width', '64')
    # CXS first: both runs write the shared cell, and the committed one is the
    # AXIS default width.
    _generate(tmp_path, *mesh, '--data-width', '256', '--ifc', 'cxs')
    _generate(tmp_path, *mesh)
    emitted = sorted(tmp_path.glob('*.sv'))
    assert emitted, 'the mesh generator emitted no RTL'
    for generated in emitted:
        _check(DELTA / 'rtl' / generated.name, generated)
