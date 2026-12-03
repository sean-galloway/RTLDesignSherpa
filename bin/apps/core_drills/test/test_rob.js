// test_rob.js -- mode 4 (the gyrfalcon ROB Viewer): the RTL fixture's
// integrity, the pack against it, and the guess prompts against the
// fixture's next-cycle events (design spec 2026-12-02 sec. 8).
//
// The fixture is held to the RTL by the gyrfalcon regression
// (test_gyrfalcon_drill_fixture.py); this suite holds the viewer's reading
// of it, and the pack's notes, to the fixture.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var G = typeof window !== 'undefined' ? window : globalThis;
  var CORED = G.CORED;
  var R = CORED.rob;

  function runsOf(fx, pack) {
    var out = [];
    pack.programs.forEach(function (p) {
      pack.recoveryModes.forEach(function (m) {
        out.push({ prog: p, mode: m, run: R.load(fx, 'gyrfalcon/' + p.id, m) });
      });
    });
    return out;
  }

  // A look note's anchors: each names an event the fixture must show at
  // the note's cycle.
  function anchorErrors(run, l) {
    var errs = [];
    var e = l.expect || {};
    var c = l.cycle;
    function uop(text) {
      var u = R.findUop(run, text);
      if (!u) { errs.push('no uop "' + text + '"'); }
      return u;
    }
    [['dispatchOf', 'dispatch'], ['issueOf', 'issue'], ['doneOf', 'done'], ['endOf', 'end']]
      .forEach(function (kv) {
        if (!e[kv[0]]) { return; }
        var u = uop(e[kv[0]]);
        if (u && u[kv[1]] !== c) {
          errs.push(e[kv[0]] + ' ' + kv[1] + ' is cycle ' + u[kv[1]] + ', the note says ' + c);
        }
      });
    if (e.flag && R.flagNames(run, c).indexOf(e.flag) === -1) {
      errs.push('no ' + e.flag + ' at cycle ' + c + ' (flags: ' + R.flagNames(run, c).join(',') + ')');
    }
    if (e.cdbOf) {
      var hit = R.cdbAt(run, c).some(function (b) { return b.uop && b.uop.text === e.cdbOf; });
      if (!hit) { errs.push(e.cdbOf + ' is not on a CDB at cycle ' + c); }
    }
    if (e.headIs) {
      var rob = R.robAt(run, c);
      var head = rob.length && rob[0].uop ? rob[0].uop.text : '(empty)';
      if (head !== e.headIs) { errs.push('ROB head at cycle ' + c + ' is ' + head + ', not ' + e.headIs); }
    }
    return errs;
  }

  SUITES.push({
    name: 'rob: gyrfalcon fixture integrity, pack notes, guess prompts',
    run: function (t) {
      var fx = R.fixture();
      t.ok(!!fx, 'gyrfalcon_rob fixture is loaded');
      if (!fx) { return; }
      var pack = CORED.getPack('gyrfalcon');
      t.ok(!!pack && pack.modes.indexOf('rob') !== -1, 'the gyrfalcon pack lists the rob mode');
      t.deepEq(pack.recoveryModes, ['ckpt', 'flush'], 'both recovery modes');
      t.deepEq(Object.keys(fx.programs).sort(),
               pack.programs.map(function (p) { return 'gyrfalcon/' + p.id; }).sort(),
               'the fixture holds exactly the pack programs');
      var all = runsOf(fx, pack);
      all.forEach(function (x) {
        var tag = x.prog.id + '/' + x.mode;
        t.ok(!!x.run, tag + ' is in the fixture');
        if (!x.run) { return; }
        var errs = R.check(x.run);
        t.ok(errs.length === 0, tag + ': consistent rename / ROB history over ' +
             x.run.cycles.length + ' cycles' + (errs.length ? ' -- ' + errs.slice(0, 3).join(' | ') : ''));
        var unknown = x.run.uops.filter(function (u) { return !x.run.text[u.pc]; });
        t.eq(unknown.length, 0, tag + ': every uop pc is in the listing');
        var last = x.run.beats[x.run.beats.length - 1];
        t.eq(last.cycle, x.run.cycles.length - 1, tag + ': the record ends with the cycle the tohost store retires');
        // the guess prompts are the next cycle's real events
        var bad = [];
        for (var c = 0; c + 1 < x.run.cycles.length; c++) {
          var g = R.guessAt(x.run, c);
          var ids = g.choices.map(function (ch) { return ch.id; });
          g.answer.forEach(function (a) { if (ids.indexOf(a) === -1) { bad.push(c + ': answer not a choice'); } });
          if (g.kind === 'issue') {
            var nextExec = R.execAt(x.run, c + 1).map(function (e) { return e.uop && e.uop.id; });
            g.answer.forEach(function (id) {
              if (nextExec.indexOf(id) === -1) { bad.push(c + ': answered uop ' + id + ' not executing at ' + (c + 1)); }
            });
          } else if (g.kind === 'commit') {
            var n = x.run.beats.filter(function (b) { return b.cycle === c; }).length;
            if (g.answer[0] !== n) { bad.push(c + ': commit answer ' + g.answer[0] + ', RVFI ' + n); }
          } else if (g.kind === 'recover') {
            g.answer.forEach(function (id) {
              if (R.present(x.run.uops[id], c + 1)) { bad.push(c + ': removed uop ' + id + ' still present'); }
            });
            if (!g.answer.length) { bad.push(c + ': a recovery that removes nothing'); }
          }
        }
        t.ok(bad.length === 0, tag + ': every guess prompt matches the fixture' +
             (bad.length ? ' -- ' + bad.slice(0, 3).join(' | ') : ''));
      });
      // the pack's notes
      pack.programs.forEach(function (p) {
        t.ok(p.look.length > 0, p.id + ' has look notes');
        p.look.forEach(function (l) {
          var modes = l.mode ? [l.mode] : pack.recoveryModes;
          modes.forEach(function (m) {
            var run = R.load(fx, 'gyrfalcon/' + p.id, m);
            t.ok(l.cycle >= 0 && l.cycle < run.cycles.length, p.id + '/' + m + ' look cycle ' + l.cycle + ' is in the run');
            var errs = anchorErrors(run, l);
            t.ok(errs.length === 0, p.id + '/' + m + ' look cycle ' + l.cycle + ' anchors hold' +
                 (errs.length ? ' -- ' + errs.join(' | ') : ''));
          });
        });
      });
      // the recovery lesson: the same mispredict costs more under flush
      var ck = R.load(fx, 'gyrfalcon/mispredict', 'ckpt');
      var fl = R.load(fx, 'gyrfalcon/mispredict', 'flush');
      var flagged = function (run, name) {
        return run.cycles.some(function (c, i) { return R.flagNames(run, i).indexOf(name) !== -1; });
      };
      t.ok(flagged(ck, 'restore') && !flagged(ck, 'flush'), 'mispredict/ckpt recovers by a restore');
      t.ok(flagged(fl, 'flush') && !flagged(fl, 'restore'), 'mispredict/flush recovers by a flush');
      t.ok(fl.cycles.length > ck.cycles.length, 'mispredict: flush takes more cycles (' +
           fl.cycles.length + ') than ckpt (' + ck.cycles.length + ')');
      var killedBeforeBranch = function (run) {
        var br = R.findUop(run, 'bnez t1,80000024 <taken>');
        return run.uops.filter(function (u) { return u.fate === 'k' && u.end < br.end; }).length;
      };
      t.ok(killedBeforeBranch(ck) > 0, 'ckpt removes the wrong path before the branch commits');
      t.eq(killedBeforeBranch(fl), 0, 'flush removes nothing before the branch commits');
      // check() catches a planted inconsistency
      var broken = R.load(fx, 'gyrfalcon/war_waw', 'ckpt');
      broken.cycles[20].specMap = broken.cycles[20].specMap.slice();
      broken.cycles[20].specMap[5] = broken.cycles[20].specMap[6];
      t.ok(R.check(broken).length > 0, 'check() rejects a map table that names one register twice');
    }
  });
})();
