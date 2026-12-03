// test_pipe_merlin.js -- (a) the RTL fixture: for every pack program, each
// instruction's retire cycle (first retire = cycle 4), its values, and the
// per-cycle ex_fwd_a / ex_fwd_b / stall_lu / stall_ldbr / ex_flush must equal
// merlin_tb_top's; (b) hand-pinned rules copied from test_merlin_hazards.py.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var G = typeof window !== 'undefined' ? window : globalThis;
  var CORED = G.CORED;
  var PM = CORED.pipeMerlin;

  function sim(pack, id) {
    var p = CORED.findProgram(CORED.getPack(pack), id);
    return PM.simulate(CORED.assemble(p.asm).words);
  }

  function byPc(res) {
    var m = {};
    res.insts.forEach(function (x) { m[x.pc] = x; });
    return m;
  }

  function probeName(bitword) {
    return 'ex_fwd_a=' + (bitword & 3) + ' ex_fwd_b=' + ((bitword >> 2) & 3) + ' stall_lu=' +
           ((bitword >> 4) & 1) + ' stall_ldbr=' + ((bitword >> 5) & 1) + ' ex_flush=' + ((bitword >> 6) & 1);
  }

  SUITES.push({
    name: 'pipe_merlin: RTL fixture (retire cycles, values, five probes) + DV rules',
    run: function (t) {
      var F = G.CORED_FIXTURES.merlin_pipe;
      var f = F.beatFields;
      t.eq(F.firstRetireCycle, 4, 'fixture cycles are normalised to first retire = 4');
      Object.keys(F.programs).forEach(function (key) {
        var fx = F.programs[key];
        var res = PM.simulate(fx.words);
        t.ok(!!res.halt, key + ': the model halts');
        t.eq(res.insts.length, fx.beats.length, key + ': retire count == RTL');
        var bad = null;
        fx.beats.forEach(function (b, i) {
          var x = res.insts[i];
          if (bad || !x) { bad = bad || 'beat ' + i + ' missing'; return; }
          var got = [x.retireCycle, x.pc, x.insn, x.rd, x.rdv, x.pcWdata, x.trap ? 1 : 0];
          var want = [b[f.indexOf('cycle')], b[f.indexOf('pc')], b[f.indexOf('insn')],
                      b[f.indexOf('rd_addr')], b[f.indexOf('rd_wdata')], b[f.indexOf('pc_wdata')],
                      b[f.indexOf('trap')]];
          if (got.join() !== want.join()) {
            bad = 'beat ' + i + ' model ' + JSON.stringify(got) + ' rtl ' + JSON.stringify(want);
          }
        });
        t.ok(!bad, key + ': retire cycle, pc, insn, rd, rd_wdata, pc_wdata, trap == RTL' +
             (bad ? ' (' + bad + ')' : ''));
        t.eq(res.cycles.length, fx.probes.length, key + ': cycle count == RTL');
        var pbad = null;
        for (var c = 0; c < fx.probes.length && !pbad; c++) {
          var w = res.cycles[c] ? PM.probeWord(res.cycles[c]) : -1;
          if (w !== fx.probes[c]) {
            pbad = 'cycle ' + c + ': model ' + probeName(w) + ' | rtl ' + probeName(fx.probes[c]);
          }
        }
        t.ok(!pbad, key + ': per-cycle probes == RTL' + (pbad ? ' (' + pbad + ')' : ''));
      });

      // (b) test_merlin_hazards.py rules.
      var lu = byPc(sim('merlin', 'load_use_distances'));
      t.eq(lu[0x14].retireCycle, lu[0x10].retireCycle + 2, 'distance-0 load-use consumer retires at load + 2');
      t.eq(lu[0x1c].retireCycle - lu[0x18].retireCycle, 1, 'distance 1: no bubble');
      t.eq(lu[0x14].rdv, 0x12345678, 'd0 value');
      t.eq(lu[0x1c].rdv, 0x12345689, 'd1 value');
      t.eq(lu[0x28].rdv, 0x123456ab, 'd2 value');
      var lb = byPc(sim('merlin', 'load_branch'));
      [[0x18, 0x1c], [0x28, 0x30], [0x3c, 0x40], [0x48, 0x50]].forEach(function (p) {
        t.eq(lb[p[1]].retireCycle - lb[p[0]].retireCycle, 3,
             'load-branch gap 3: load 0x' + p[0].toString(16) + ' -> 0x' + p[1].toString(16));
      });
      [0x20, 0x34, 0x54, 0x60].forEach(function (pc) {
        t.ok(!lb[pc], 'load_branch: 0x' + pc.toString(16) + ' never retires');
      });
      var bb = sim('merlin', 'branch_flush_backtoback');
      t.eq(bb.insts.length, 4, 'branch_flush_backtoback retires exactly 4 beats');
      var fm = byPc(sim('merlin', 'forward_matrix'));
      t.deepEq(fm[0x08].opSrc, { a: 'memwb', b: 'exmem' }, 'add x3: x1 from MEM/WB, x2 from EX/MEM');
      t.deepEq(fm[0x10].opSrc, { a: 'wb_bypass', b: 'memwb' }, 'add x5: x2 by the WB bypass, x3 from MEM/WB');
      t.eq(fm[0x14].rdv, 0x5a, 'add x6 = 0x5a');
      var wb = byPc(sim('merlin', 'wb_bypass_distance2'));
      t.eq(wb[0x0c].opSrc.a, 'wb_bypass', 'distance 2 reads through the WB-to-ID bypass');
      var x0 = byPc(sim('merlin', 'x0_never_forwards'));
      t.eq(x0[0x04].opSrc.a, 'regfile', 'x0 never forwards');
      t.eq(x0[0x10].rdv, 4, 'EX/MEM beats MEM/WB');
      var raw = sim('merlin', 'unread_fields');
      t.eq(raw.cycles.filter(function (c) { return c.stallLu; }).length, 1,
           'unread_fields: addi, lui and jal do not stall on a field they do not read; the real consumer does');

      // Every instruction retires once, in program order, at most one per cycle.
      CORED.listPacks().filter(function (pk) { return pk.assembler !== 'gnu'; }).forEach(function (pack) {
        pack.programs.forEach(function (p) {
          var w = CORED.assemble(p.asm).words;
          var res = PM.simulate(w);
          var tr = CORED.interp.run(w).trace;
          var order = res.insts.every(function (x, i) { return tr[i] && tr[i].pc === x.pc; });
          var mono = res.insts.every(function (x, i) {
            return i === 0 || x.retireCycle > res.insts[i - 1].retireCycle;
          });
          t.ok(order && res.insts.length === tr.length, p.id + ': retires the interpreter trace in order');
          t.ok(mono, p.id + ': at most one retire per cycle');
          t.eq(res.insts[0].retireCycle, 4, p.id + ': first retire in cycle 4');
        });
      });
      // The model is pure.
      var img = CORED.assemble('ecall').words;
      var copy = img.slice();
      PM.simulate(img);
      t.deepEq(img, copy, 'simulate does not mutate its image');
      t.eq(sim('merlin', 'array_sum_loop').cpi, 42 / 32,
           'array_sum_loop: 32 retires in 42 cycles (4 load-use + 3 x 2 flush bubbles)');
    }
  });
})();
