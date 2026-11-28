// test_bpred.js -- bpred.js replay == BpredModel replay, event for event, on
// the 12 stress streams (fixture written by
// peregrine-rv32im/dv/tbclasses/peregrine/bpred_fixture.py; BpredModel ==
// RTL is held by check_trace in test_peregrine_predictor.py). Then the
// update-table rows, immutability, the what-if knobs, and eventsFromTrace
// against hand-computed expectations and the full-stream replay.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var G = typeof window !== 'undefined' ? window : globalThis;
  var CORED = G.CORED;
  var B = CORED.bpred;

  SUITES.push({
    name: 'bpred: fixture streams == bpred_model.py; rows; eventsFromTrace',
    run: function (t) {
      var F = G.CORED_FIXTURES && G.CORED_FIXTURES.bpred_streams;
      t.ok(!!F, 'bpred_streams fixture loaded');
      if (!F) { return; }
      t.eq(F.level, 'gate', 'fixture is the gate level (decision D3)');
      t.deepEq([F.config.btbEntries, F.config.bhtEntries, F.config.installCtr],
               [B.AS_BUILT.btbEntries, B.AS_BUILT.bhtEntries, B.AS_BUILT.installCtr],
               'fixture config is the as-built predictor');
      t.ok(/^[0-9a-f]{64}$/.test(F.sources['bpred_model.py']) &&
           /^[0-9a-f]{64}$/.test(F.sources['predictor_streams.py']), 'fixture records its source hashes');
      var names = Object.keys(F.streams);
      t.eq(names.length, 12, '12 stress streams');
      names.forEach(function (name) {
        var s = F.streams[name];
        var r = B.replay(s.events, F.config);
        var bad = null;
        for (var i = 0; i < s.expect.length && !bad; i++) {
          var e = s.expect[i];
          var g = r.results[i];
          if (!g || e[0] !== g.predTaken || e[1] !== g.predTarget || e[2] !== g.mispredict) {
            bad = 'first divergence: stream ' + name + ' event ' + i + ' pc 0x' +
                  (s.events[i][0] >>> 0).toString(16) + ' model ' +
                  JSON.stringify(e) + ' bpred.js ' + JSON.stringify(g && [g.predTaken, g.predTarget, g.mispredict]);
          }
        }
        t.ok(!bad && s.expect.length === s.events.length, name + ': every prediction and mispredict flag' +
             (bad ? ' (' + bad + ')' : ''));
        t.deepEq(r.final.btb, s.final.btb, name + ': final BTB');
        t.deepEq(r.final.bht, s.final.bht, name + ': final BHT');
        t.deepEq(r.counts, s.counts, name + ': counts');
      });

      // Update-table rows, one by one.
      var st = B.create();
      var br = [0x40, 'br', 1, 0x20];
      var u = B.update(st, br, false);
      t.eq(u.row, 'install', 'taken without a conditional hit installs');
      t.eq(u.state.bht[0x10], 1, 'install writes counter 01');
      t.eq(st.bht[0x10], 0, 'update never mutates its input state');
      t.eq(st.btb[0x10], null, 'input BTB untouched');
      var p = B.predict(u.state, 0x40);
      t.ok(p.hit && !p.taken && p.target === 0, 'conditional hit, counter 01: predict not taken, target 0');
      var u2 = B.update(u.state, br, false);
      t.eq(u2.row, 'step_up', 'taken with a hit steps up');
      t.ok(B.predict(u2.state, 0x40).taken, 'counter 10: predict taken');
      var s3 = B.update(B.update(u2.state, br, true).state, br, true).state;
      t.eq(s3.bht[0x10], 3, 'counter saturates at 11');
      var u4 = B.update(s3, [0x40, 'br', 0, 0], true);
      t.eq(u4.row, 'step_down', 'not taken steps down');
      t.ok(!!u4.state.btb[0x10], 'not taken leaves the BTB alone');
      var u5 = B.update(B.create(), [0x80, 'jal', 1, 0x100], false);
      t.eq(u5.row, 'uncond', 'jal installs an unconditional entry');
      t.ok(B.predict(u5.state, 0x80).taken, 'an unconditional hit predicts taken whatever the counter');
      var u6 = B.update(u5.state, [0x80, 'other', 0, 0], true);
      t.eq(u6.row, 'kill', 'a non-control instruction predicted taken clears its entry');
      t.eq(u6.state.btb[0], null, 'entry gone');
      t.eq(B.update(B.create(), [0x80, 'other', 0, 0], false).row, 'none', 'nothing else updates');
      var alias = B.update(u5.state, [0x80 + 128, 'br', 1, 0x4], false);
      t.eq(alias.row, 'install', 'a different tag at the same index is not a hit');
      t.eq(B.predict(alias.state, 0x80).hit, false, 'and it evicts the old entry');
      t.throws(function () { B.create({ btbEntries: 24 }); }, 'table sizes must be powers of two');

      // What-ifs: install 10 changes the measured outcome somewhere.
      var diff = names.some(function (name) {
        var c = { btbEntries: 32, bhtEntries: 256, installCtr: 2, bhtInit: 0 };
        return B.replay(F.streams[name].events, c).counts.mispredicts !== F.streams[name].counts.mispredicts;
      });
      t.ok(diff, 'install 10 changes the mispredict count on at least one stream');
      t.ok(!B.isAsBuilt({ installCtr: 2 }) && B.isAsBuilt({ btbEntries: 32 }), 'isAsBuilt');

      // eventsFromTrace: hand-computed.
      var a = CORED.assemble(['addi x1, x0, 2', 'loop:', 'addi x1, x1, -1', 'bnez x1, loop',
                              'jal x0, end', 'nop', 'end:', 'ecall'].join('\n'));
      var tr = CORED.interp.run(a.words).trace;
      var evs = B.eventsFromTrace(tr);
      t.deepEq(evs, [[8, 'br', 1, 4], [8, 'br', 0, 0], [12, 'jal', 1, 20]], 'events: the branch twice and the jal');
      var rr = B.replay(evs);
      t.deepEq(rr.results.map(function (x) { return [x.predTaken, x.mispredict, x.row]; }),
               [[0, 1, 'install'], [0, 0, 'step_down'], [0, 1, 'uncond']], 'replay of the hand stream');
      var fake = [{ pc: 8, ctrl: 'jal', taken: true, target: 0x40 }, { pc: 8, ctrl: null },
                  { pc: 8, ctrl: null }];
      t.deepEq(B.eventsFromTrace(fake), [[8, 'jal', 1, 0x40], [8, 'other', 0, 0]],
               'a non-control instruction predicted taken is an event; after the kill it is not');
      // The filter loses nothing: filtered replay == full-stream replay.
      CORED.getPack('peregrine').programs.forEach(function (prog) {
        var t2 = CORED.interp.run(CORED.assemble(prog.asm).words).trace;
        t.deepEq(B.replay(B.eventsFromTrace(t2)).final, B.replayTrace(t2),
                 prog.id + ': the event filter loses nothing');
      });
      var pr = B.replay(B.eventsFromTrace(CORED.interp.run(CORED.assemble(
        CORED.findProgram(CORED.getPack('peregrine'), 'two_site_call_return').asm).words).trace));
      t.ok(pr.counts.mispredicts >= 5, 'two_site_call_return: the ret mispredicts without a RAS');
    }
  });
})();
