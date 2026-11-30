// bpred.js -- peregrine predictor model (pure).
// Mirrors BpredModel (peregrine-rv32im/dv/tbclasses/peregrine/bpred_model.py)
// and common-rv32i rv32_bpred.sv (FETCH_W=1) with exact counters: a direct-mapped BTB (index
// pc[log2(N)+1:2], tag pc[31:log2(N)+2], word target, uncond bit, valid bit
// that resets) and 2-bit BHT counters at pc[log2(M)+1:2] with NO reset
// (bhtInit is what they hold at the start; the as-built fixture records 0).
// Predict taken = BTB hit and (uncond or counter[1]). No RAS.
// Replay is in PROGRAM ORDER (a lookup sees every older update), the order
// bpred_model.py defines; the RTL's IF lag is what check_trace tolerates
// and this model does not show (decision D5).
// The as-built config is 32/256/install 01; any other value is a what-if
// and the UI labels it "not the RTL".
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var AS_BUILT = { btbEntries: 32, bhtEntries: 256, installCtr: 1, bhtInit: 0 };

  // The book's five-row update table, plus 'none' (nothing changes).
  var ROWS = {
    install: 'conditional taken, no conditional hit: install the entry, counter <- install value',
    step_up: 'conditional taken with a conditional hit: counter steps up, entry rewritten',
    step_down: 'conditional not taken: counter steps down, BTB untouched',
    uncond: 'JAL / JALR: install an unconditional entry',
    kill: 'non-control instruction predicted taken: clear its entry',
    none: 'nothing to update'
  };

  function log2(n) {
    var b = 0;
    while ((1 << b) < n) { b++; }
    if ((1 << b) !== n) { throw new Error('table size ' + n + ' is not a power of two'); }
    return b;
  }

  function create(cfg) {
    var c = {};
    var k;
    for (k in AS_BUILT) { c[k] = AS_BUILT[k]; }
    for (k in (cfg || {})) { if (cfg[k] !== undefined) { c[k] = cfg[k]; } }
    log2(c.btbEntries);
    log2(c.bhtEntries);
    if (c.installCtr < 0 || c.installCtr > 3 || c.bhtInit < 0 || c.bhtInit > 3) {
      throw new Error('counter values are 0..3');
    }
    var btb = [];
    var bht = [];
    var i;
    for (i = 0; i < c.btbEntries; i++) { btb.push(null); }
    for (i = 0; i < c.bhtEntries; i++) { bht.push(c.bhtInit); }
    return { cfg: c, btbBits: log2(c.btbEntries), btb: btb, bht: bht };
  }

  function btbIdx(st, pc) { return (pc >>> 2) & (st.cfg.btbEntries - 1); }
  function btbTag(st, pc) { return pc >>> (2 + st.btbBits); }
  function bhtIdx(st, pc) { return (pc >>> 2) & (st.cfg.bhtEntries - 1); }

  function isAsBuilt(cfg) {
    for (var k in AS_BUILT) {
      if (cfg[k] !== undefined && cfg[k] !== AS_BUILT[k]) { return false; }
    }
    return true;
  }

  // predict(state, pc) -> {taken, target, hit, btbIdx, bhtIdx, ctr}
  // target is the BTB's byte target when predicted taken, else 0.
  function predict(st, pc) {
    pc = pc >>> 0;
    var bi = btbIdx(st, pc);
    var hi = bhtIdx(st, pc);
    var e = st.btb[bi];
    var hit = !!e && e.tag === btbTag(st, pc);
    var ctr = st.bht[hi];
    var taken = hit && (e.uncond || ((ctr >> 1) & 1) === 1);
    return { taken: taken, target: taken ? e.target : 0, hit: hit, btbIdx: bi,
             bhtIdx: hi, ctr: ctr, uncondHit: hit && e.uncond };
  }

  function normEvent(ev) {
    if (Array.isArray(ev)) {
      return { pc: ev[0] >>> 0, kind: ev[1], taken: !!ev[2], target: ev[3] >>> 0 };
    }
    return { pc: ev.pc >>> 0, kind: ev.kind, taken: !!ev.taken, target: (ev.target || 0) >>> 0 };
  }

  // update(state, ev, predTaken) -> {state, row, ctrBefore, ctrAfter}
  // A new state; the input is never mutated.
  function update(st, evIn, predTaken) {
    var ev = normEvent(evIn);
    var cond = ev.kind === 'br';
    var uncond = ev.kind === 'jal' || ev.kind === 'jalr';
    var bi = btbIdx(st, ev.pc);
    var hi = bhtIdx(st, ev.pc);
    var btb = st.btb;
    var bht = st.bht;
    var row = 'none';
    var ctrBefore = bht[hi];
    var ctrAfter = ctrBefore;
    if (cond) {
      var e = btb[bi];
      var condHit = !!e && e.tag === btbTag(st, ev.pc) && !e.uncond;
      if (ev.taken && !condHit) {
        ctrAfter = st.cfg.installCtr;
        row = 'install';
      } else if (ev.taken) {
        ctrAfter = Math.min(ctrBefore + 1, 3);
        row = 'step_up';
      } else {
        ctrAfter = Math.max(ctrBefore - 1, 0);
        row = 'step_down';
      }
      bht = bht.slice();
      bht[hi] = ctrAfter;
    }
    if (ev.taken && (cond || uncond)) {
      btb = btb.slice();
      btb[bi] = { tag: btbTag(st, ev.pc), target: (ev.target & ~3) >>> 0, uncond: uncond };
      if (uncond) { row = 'uncond'; }
    } else if (!cond && !uncond && predTaken) {
      btb = btb.slice();
      btb[bi] = null;
      row = 'kill';
    }
    return { state: { cfg: st.cfg, btbBits: st.btbBits, btb: btb, bht: bht }, row: row,
             ctrBefore: ctrBefore, ctrAfter: ctrAfter, btbIdx: bi, bhtIdx: hi };
  }

  function mispredicted(p, ev) {
    return p.taken !== ev.taken || (ev.taken && p.target !== ev.target);
  }

  // replay(events, cfg) -> {results: [{predTaken, predTarget, mispredict, row}],
  //                          state, final, counts}
  function replay(events, cfg) {
    var st = create(cfg);
    var results = [];
    var counts = { events: 0, mispredicts: 0, taken: 0 };
    events.forEach(function (raw) {
      var ev = normEvent(raw);
      var p = predict(st, ev.pc);
      var mp = mispredicted(p, ev);
      var u = update(st, ev, p.taken);
      results.push({ predTaken: p.taken ? 1 : 0, predTarget: p.target, mispredict: mp ? 1 : 0,
                     row: u.row });
      counts.events++;
      counts.mispredicts += mp ? 1 : 0;
      counts.taken += ev.taken ? 1 : 0;
      st = u.state;
    });
    return { results: results, state: st, final: finalTables(st), counts: counts };
  }

  // The fixture's final-table shape: valid BTB entries only.
  function finalTables(st) {
    var btb = [];
    st.btb.forEach(function (e, i) {
      if (e) { btb.push([i, e.tag, e.target, e.uncond ? 1 : 0]); }
    });
    return { btb: btb, bht: st.bht.slice() };
  }

  // eventsFromTrace(trace, cfg) -> events [pc, kind, taken, target]
  // Every control instruction, plus every non-control instruction whose
  // lookup predicts taken (it clears its entry). Any other instruction
  // cannot change the predictor, so the filter loses nothing.
  function eventsFromTrace(trace, cfg) {
    var st = create(cfg);
    var out = [];
    trace.forEach(function (t) {
      var ev;
      if (t.ctrl) {
        ev = [t.pc >>> 0, t.ctrl, t.taken ? 1 : 0, t.taken ? t.target >>> 0 : 0];
      } else {
        if (!predict(st, t.pc).taken) { return; }
        ev = [t.pc >>> 0, 'other', 0, 0];
      }
      var p = predict(st, ev[0]);
      st = update(st, ev, p.taken).state;
      out.push(ev);
    });
    return out;
  }

  // Full-stream replay (every instruction), for the filter-loses-nothing check.
  function replayTrace(trace, cfg) {
    var st = create(cfg);
    trace.forEach(function (t) {
      var ev = t.ctrl ? [t.pc, t.ctrl, t.taken ? 1 : 0, t.taken ? t.target : 0]
                      : [t.pc, 'other', 0, 0];
      st = update(st, ev, predict(st, t.pc).taken).state;
    });
    return finalTables(st);
  }

  CORED.bpred = {
    AS_BUILT: AS_BUILT,
    ROWS: ROWS,
    create: create,
    predict: predict,
    update: update,
    replay: replay,
    finalTables: finalTables,
    eventsFromTrace: eventsFromTrace,
    replayTrace: replayTrace,
    isAsBuilt: isAsBuilt,
    normEvent: normEvent
  };
})(CORED);
