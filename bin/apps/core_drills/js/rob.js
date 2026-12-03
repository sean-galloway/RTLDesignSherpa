// rob.js -- mode 4 model layer: the gyrfalcon ROB Viewer's view of the RTL
// fixture (test/fixtures/gyrfalcon_rob.js). Pure; node-loadable. There is
// no timing model here (decision D1): every cycle comes from the RTL. This
// file only decodes the fixture's compact rows, rebuilds the rename tables
// from their per-cycle diffs, answers "what is where at cycle c", builds
// the guess-before-step prompts from the next cycle's real events, and
// checks a run's internal consistency (the node suite's integrity test).
// Design: docs/superpowers/specs/2026-12-02-core-drills-rob-viewer-design.md
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  function fixture() {
    var F = (typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES;
    return (F && F.gyrfalcon_rob) || null;
  }

  function toObj(fields, row) {
    var o = {};
    for (var i = 0; i < fields.length; i++) { o[fields[i]] = row[i]; }
    return o;
  }

  function applyDiff(prev, diff) {
    var next = prev.slice();
    for (var i = 0; i < diff.length; i++) { next[diff[i][0]] = diff[i][1]; }
    return next;
  }

  // load(fx, key, mode) -> a run: decoded cycles with the rename tables
  // rebuilt per cycle, uops as objects, the listing by pc. Null when the
  // fixture lacks the program or mode.
  function load(fx, key, mode) {
    fx = fx || fixture();
    var prog = fx && fx.programs[key];
    var raw = prog && prog.modes[mode];
    if (!raw) { return null; }
    var text = {};
    prog.listing.forEach(function (r) { text[r[0]] = r[2]; });
    var spec = raw.init.specMap;
    var com = raw.init.comMap;
    var fl = raw.init.fl;
    var cycles = raw.cycles.map(function (row) {
      var c = toObj(fx.cycleFields, row);
      spec = applyDiff(spec, c.specMap);
      com = applyDiff(com, c.comMap);
      fl = applyDiff(fl, c.fl);
      c.specDiff = c.specMap;
      c.comDiff = c.comMap;
      c.flDiff = c.fl;
      c.specMap = spec;
      c.comMap = com;
      c.flArr = fl;
      return c;
    });
    var uops = raw.uops.map(function (u, i) {
      var o = toObj(fx.uopFields, u);
      o.id = i;
      o.text = text[o.pc] || ('0x' + (o.pc >>> 0).toString(16));
      return o;
    });
    return { key: key, mode: mode, params: raw.params, cycles: cycles, uops: uops,
             beats: raw.beats.map(function (b) { return toObj(fx.beatFields, b); }),
             listing: prog.listing, text: text, fx: fx };
  }

  function nCycles(run) { return run.cycles.length; }

  // A uop is in the machine at cycle c from its dispatch cycle through its
  // end cycle (the cycle it commits or is killed, at that cycle's edge).
  function present(u, c) {
    return u.dispatch <= c && (u.end < 0 || c <= u.end);
  }

  function uopsAt(run, c) {
    return run.uops.filter(function (u) { return present(u, c); });
  }

  // The uop holding ROB entry idx at cycle c, or null.
  function uopByRob(run, c, idx) {
    for (var i = 0; i < run.uops.length; i++) {
      var u = run.uops[i];
      if (u.rob === idx && present(u, c)) { return u; }
    }
    return null;
  }

  function ptrCount(head, tail, n) { return ((tail - head) % (2 * n) + 2 * n) % (2 * n); }

  // The ROB at cycle c: [{idx, uop}] head first.
  function robAt(run, c) {
    var cy = run.cycles[c];
    var n = run.params.robEntries;
    var cnt = ptrCount(cy.robHead, cy.robTail, n);
    var out = [];
    for (var k = 0; k < cnt; k++) {
      var idx = (cy.robHead + k) % n;
      out.push({ idx: idx, uop: uopByRob(run, c, idx) });
    }
    return out;
  }

  // Free list slots holding a free register now: [flHead, flTail).
  function freeNow(run, c) {
    var cy = run.cycles[c];
    var n = cy.flArr.length;
    var cnt = ptrCount(cy.flHead, cy.flTail, n);
    var out = [];
    for (var k = 0; k < cnt; k++) { out.push(cy.flArr[(cy.flHead + k) % n]); }
    return out;
  }

  function freeCommitted(run, c) {
    var cy = run.cycles[c];
    var n = cy.flArr.length;
    var cnt = ptrCount(cy.flChead, cy.flTail, n);
    var out = [];
    for (var k = 0; k < cnt; k++) { out.push(cy.flArr[(cy.flChead + k) % n]); }
    return out;
  }

  function busy(run, c, p) {
    var cy = run.cycles[c];
    return p < 32 ? ((cy.busyLo >>> p) & 1) === 1 : ((cy.busyHi >>> (p - 32)) & 1) === 1;
  }

  function flagNames(run, c) {
    var f = run.cycles[c].flags;
    var F = run.fx.flags;
    var out = [];
    Object.keys(F).forEach(function (k) { if (f & F[k]) { out.push(k); } });
    return out;
  }

  // Station entries at cycle c: [[{rob, rdy1, rdy2, issued, uop}], ...] per
  // station in fx.stations order.
  function stationsAt(run, c) {
    return run.cycles[c].rs.map(function (st) {
      return st.map(function (e) {
        return { rob: e[0], rdy1: e[1], rdy2: e[2], issued: e[3], uop: uopByRob(run, c, e[0]) };
      });
    });
  }

  function execAt(run, c) {
    var units = run.fx.execUnits;
    return run.cycles[c].exec.map(function (r, i) {
      return { unit: units[i], rob: r, uop: r >= 0 ? uopByRob(run, c, r) : null };
    });
  }

  function cdbAt(run, c) {
    return run.cycles[c].cdb.map(function (b) {
      var owner = null;
      uopsAt(run, c).forEach(function (u) { if (u.rd !== 0 && u.pd === b[1]) { owner = u; } });
      return { bus: b[0], preg: b[1], value: b[2] >>> 0, uop: owner };
    });
  }

  // ---- guess before step (decision D5) ----------------------------------
  // The prompt for the step from cycle c to c+1, built from real events:
  //   recover -- a flush or restore fires at c: which uops are removed?
  //   issue   -- which station entries enter an execute unit at c+1?
  //   commit  -- how many instructions commit at the end of c?
  // Returns {kind, question, choices: [{id, label}], multi, answer: [ids]}
  // or null at the last cycle.
  function guessAt(run, c) {
    if (c + 1 >= run.cycles.length) { return null; }
    var cy = run.cycles[c];
    var here = uopsAt(run, c);
    if (cy.flags & (run.fx.flags.flush | run.fx.flags.restore)) {
      var kind = (cy.flags & run.fx.flags.restore) ? 'restore' : 'flush';
      return {
        kind: 'recover',
        question: 'A ' + kind + ' fires this cycle. Which instructions leave the machine without committing?',
        multi: true,
        choices: here.map(function (u) { return { id: u.id, label: u.text }; }),
        answer: here.filter(function (u) { return u.end === c && u.fate === 'k'; })
                    .map(function (u) { return u.id; })
      };
    }
    var waiting = [];
    stationsAt(run, c).forEach(function (st) {
      st.forEach(function (e) { if (!e.issued && e.uop) { waiting.push(e.uop); } });
    });
    if (waiting.length > 0) {
      return {
        kind: 'issue',
        question: 'Which of the waiting station entries are in an execute unit next cycle?',
        multi: true,
        choices: waiting.map(function (u) { return { id: u.id, label: u.text }; }),
        answer: waiting.filter(function (u) { return u.issue === c + 1; })
                       .map(function (u) { return u.id; })
      };
    }
    return {
      kind: 'commit',
      question: 'How many instructions commit at the end of this cycle?',
      multi: false,
      choices: [0, 1, 2].map(function (n) { return { id: n, label: String(n) }; }),
      answer: [cy.nCommit]
    };
  }

  function sameSet(a, b) {
    if (a.length !== b.length) { return false; }
    var s = {};
    a.forEach(function (x) { s[x] = true; });
    return b.every(function (x) { return s[x]; });
  }

  // ---- integrity (node suite) --------------------------------------------
  // check(run) -> [error strings]; empty when the run is a consistent
  // rename / ROB history (spec sec. 8).
  function check(run) {
    var errs = [];
    var P = run.params;
    var lastC = run.cycles.length - 1;
    run.uops.forEach(function (u) {
      var tag = run.key + '/' + run.mode + ' uop ' + u.id + ' (' + u.text + ')';
      if (u.issue >= 0 && u.issue < u.dispatch) { errs.push(tag + ': issue before dispatch'); }
      if (u.done >= 0 && u.done < u.dispatch) { errs.push(tag + ': done before dispatch'); }
      if (u.end >= 0 && u.end < u.dispatch) { errs.push(tag + ': end before dispatch'); }
      // A station-less op that executes at the head (an A op through the
      // head A unit) commits without its ROB done bit ever being set.
      if (u.fate === 'c' && u.done < 0 && u.unit !== 'none') {
        errs.push(tag + ': committed but never done');
      }
      if (u.fate === 'c' && u.done > u.end) { errs.push(tag + ': committed before done'); }
      if (u.fate === '-' && u.end >= 0) { errs.push(tag + ': ended with no fate'); }
    });
    // committed uops, in commit order, are the RVFI beats
    var com = run.uops.filter(function (u) { return u.fate === 'c'; });
    com.sort(function (a, b) { return a.end - b.end || a.dispatch - b.dispatch || a.id - b.id; });
    if (com.length !== run.beats.length) {
      errs.push(run.key + '/' + run.mode + ': ' + com.length + ' committed uops, ' +
                run.beats.length + ' beats');
    } else {
      com.forEach(function (u, i) {
        var b = run.beats[i];
        if (u.pc !== b.pc || u.rob !== b.rob || u.end !== b.cycle) {
          errs.push(run.key + '/' + run.mode + ': commit ' + i + ' is ' + u.text + ' at ' + u.end +
                    ', RVFI says pc 0x' + (b.pc >>> 0).toString(16) + ' at ' + b.cycle);
        }
      });
    }
    for (var c = 0; c <= lastC; c++) {
      var cy = run.cycles[c];
      var at = run.key + '/' + run.mode + ' cycle ' + c;
      if (cy.nCommit > 2) { errs.push(at + ': ' + cy.nCommit + ' commits'); }
      // the speculative map, the free registers and the old mappings of the
      // in-flight allocations partition p1..p(pregs-1)
      var seen = {};
      var dup = function (p, where) {
        if (p === 0) { errs.push(at + ': p0 in ' + where); return; }
        if (seen[p]) { errs.push(at + ': p' + p + ' in ' + seen[p] + ' and ' + where); }
        seen[p] = where;
      };
      for (var a = 1; a < 32; a++) { dup(cy.specMap[a], 'specMap[x' + a + ']'); }
      freeNow(run, c).forEach(function (p) { dup(p, 'free list'); });
      uopsAt(run, c).forEach(function (u) {
        if (u.rd !== 0) { dup(u.pdOld, 'pdOld of ' + u.text); }
      });
      if (Object.keys(seen).length !== P.pregs - 1) {
        errs.push(at + ': spec map + free + in-flight old mappings cover ' +
                  Object.keys(seen).length + ' registers, not ' + (P.pregs - 1));
      }
      // the committed map and the committed-free span partition them too
      var cseen = {};
      var cnt = 0;
      for (var b2 = 1; b2 < 32; b2++) { cseen[cy.comMap[b2]] = true; cnt++; }
      freeCommitted(run, c).forEach(function (p) {
        if (cseen[p]) { errs.push(at + ': p' + p + ' committed-free and in the committed map'); }
        cseen[p] = true;
        cnt++;
      });
      if (cnt !== P.pregs - 1 || Object.keys(cseen).length !== P.pregs - 1) {
        errs.push(at + ': committed map + committed-free span is not p1..p' + (P.pregs - 1));
      }
      // the ROB occupancy is the set of uops present
      var rob = robAt(run, c);
      if (rob.length !== uopsAt(run, c).length) {
        errs.push(at + ': ROB holds ' + rob.length + ' entries, ' + uopsAt(run, c).length + ' uops present');
      }
      rob.forEach(function (e) { if (!e.uop) { errs.push(at + ': ROB entry ' + e.idx + ' has no uop'); } });
      // every CDB broadcast is an in-flight uop's destination register
      cdbAt(run, c).forEach(function (b) {
        if (!b.uop) { errs.push(at + ': CDB' + b.bus + ' carries p' + b.preg + ', no uop in flight owns it'); }
      });
      // a killed uop ends in a recovery cycle of the run's own kind
      var want = run.mode === 'ckpt' ? (run.fx.flags.restore | run.fx.flags.flush) : run.fx.flags.flush;
      run.uops.forEach(function (u) {
        if (u.fate === 'k' && u.end === c && !(cy.flags & want)) {
          errs.push(at + ': ' + u.text + ' killed with no ' + (run.mode === 'ckpt' ? 'restore' : 'flush'));
        }
      });
    }
    return errs;
  }

  // The first uop whose listing text is `text` (and that committed, when
  // any did): the anchor `look` notes name.
  function findUop(run, text) {
    var all = run.uops.filter(function (u) { return u.text === text; });
    var com = all.filter(function (u) { return u.fate === 'c'; });
    return com[0] || all[0] || null;
  }

  CORED.rob = {
    fixture: fixture, load: load, nCycles: nCycles, present: present, uopsAt: uopsAt,
    uopByRob: uopByRob, robAt: robAt, freeNow: freeNow, freeCommitted: freeCommitted,
    busy: busy, flagNames: flagNames, stationsAt: stationsAt, execAt: execAt, cdbAt: cdbAt,
    guessAt: guessAt, sameSet: sameSet, check: check, findUop: findUop
  };
})(CORED);
