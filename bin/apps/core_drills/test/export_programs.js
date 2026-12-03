#!/usr/bin/env node
// export_programs.js -- every pack program as JSON on stdout, for the merlin
// fixture generator (merlin-rv32i/dv/tests/test_merlin_drill_fixture.py)
// and, given pack ids (`node export_programs.js gyrfalcon`), for the
// gyrfalcon one (gyrfalcon-rv32ima/dv/tests/test_gyrfalcon_drill_fixture.py).
// With no argument it exports every pack the app assembler takes; a pack
// marked assembler: 'gnu' (M and A code) is exported only by name, as text
// with no words: its generator assembles it with GNU as.
// It loads the shipped js/ and packs/ bytes in run_tests.js order, assembles
// each program with the app's assembler, and prints
//   {"programs": [{"key": "<pack>/<id>", "asm": "...", "words": [...],
//                  "errors": [...]}, ...]}
// The generator assembles the same text with riscv-none-elf-as and requires
// identical words, then runs each program on merlin_tb_top.
'use strict';

var path = require('path');
var ORDER = require(path.join(__dirname, 'load_order.js'));

var root = path.join(__dirname, '..');
ORDER.JS_MODEL.forEach(function (f) { require(path.join(root, 'js', f)); });
ORDER.PACK_ORDER.forEach(function (f) { require(path.join(root, 'packs', f)); });

var CORED = globalThis.CORED;
var want = process.argv.slice(2);
var out = [];
CORED.listPacks().forEach(function (pack) {
  var gnu = pack.assembler === 'gnu';
  if (want.length ? want.indexOf(pack.id) === -1 : gnu) { return; }
  (pack.programs || []).forEach(function (p) {
    if (gnu) {
      out.push({ key: pack.id + '/' + p.id, asm: p.asm, words: [], errors: [] });
      return;
    }
    var a = CORED.assemble(p.asm);
    out.push({ key: pack.id + '/' + p.id, asm: p.asm, words: a.words, errors: a.errors });
  });
});
process.stdout.write(JSON.stringify({ programs: out }) + '\n');
