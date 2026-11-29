// pipe_merlin.js -- merlin cycle model (pure).
// A STRUCTURAL, cycle-stepped mirror of merlin_core
// (projects/components/riscv-ip/merlin-rv32i/rtl/top/merlin_core.sv and
// rtl/fub/merlin_hazard.sv), not a dependency count. Each cycle evaluates
// the RTL's own equations, then advances the pipeline registers with the
// RTL's payload/control split (a flush clears only the control bits; the
// payload of a bubble is stale and still feeds the raw-field compares):
//
//   pc_d     = halt ? pc : ex_flush ? ex_target : stall_ifid ? pc : pc + 4
//   id_fwd   = merlin_hazard select of ID's RAW insn[19:15]/[24:20] against
//              ID/EX (-> EX/MEM) and EX/MEM (-> MEM/WB); EX/MEM wins; x0 never
//   stall_lu = ID/EX is a valid load, rd != 0, rd == either RAW ID field
//   stall_ldbr = IF/ID valid & EX/MEM is a load & (branch|jalr) whose
//              select would be MEM/WB
//   id_ex_flush_eff = ex_flush | stall_ifid | halt_now; ex_fwd_* <= 0 on it
//   WB-to-ID bypass: wb_rd_addr == raw field != 0 & wb write enable
//
// mem_wait is not modeled (spec sec. 4). `rules` switches single rules off
// for pipe_mutants.js; the defaults ARE the RTL. Cycle 0 is the first
// fetch after reset; the first instruction retires in cycle 4. Signal names
// in the per-cycle record are the RTL's, so the viewer says what the GTKW
// save file shows.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var ISA = CORED.ISA;
  var I = CORED.interp;

  var FWD_IDEX = 0;
  var FWD_EXMEM = 1;
  var FWD_MEMWB = 2;
  var FWD_NAMES = ['FWD_IDEX', 'FWD_EXMEM', 'FWD_MEMWB'];

  var DEFAULT_RULES = {
    ldbrInterlock: true,    // false: textbook_branch (load data reaches the branch)
    resolveInId: false,     // true: id_resolve (taken control redirects from ID)
    exmemPriority: true,    // false: memwb_priority
    wbBypass: true,         // false: no_bypass
    rawFieldStall: false    // true: raw_field_stall (compare the raw fields)
  };

  function u32(v) { return v >>> 0; }

  // Control bits as rv32i_decode drives them (M_EXT=0, ZICSR=0).
  function controls(insn) {
    var d = ISA.decode(insn);
    var c = {
      d: d, aluOp: 'add', srcAPc: false, srcBImm: false, rdWen: false,
      dmemReq: false, dmemWe: false, branch: false, jump: false, jalr: false,
      halt: 0, csr: false, isLui: d.opcode === 0x37, isLoadOpc: d.opcode === 0x03
    };
    var f = d.fmt;
    if (f === 'R') { c.aluOp = d.op; c.rdWen = true; }
    else if (f === 'I' || f === 'SH') { c.aluOp = I.IMM_ALU[d.op]; c.srcBImm = true; c.rdWen = true; }
    else if (f === 'L') { c.srcBImm = true; c.rdWen = true; c.dmemReq = true; }
    else if (f === 'S') { c.srcBImm = true; c.dmemReq = true; c.dmemWe = true; }
    else if (f === 'B') { c.srcAPc = true; c.srcBImm = true; c.branch = true; }
    else if (d.op === 'jal') { c.srcAPc = true; c.srcBImm = true; c.rdWen = true; c.jump = true; }
    else if (d.op === 'jalr') { c.srcBImm = true; c.rdWen = true; c.jalr = true; }
    else if (d.op === 'lui') { c.srcBImm = true; c.rdWen = true; }
    else if (d.op === 'auipc') { c.srcAPc = true; c.srcBImm = true; c.rdWen = true; }
    else if (d.op === 'csr_stub') { c.csr = true; c.rdWen = true; }
    else if (d.op === 'ecall') { c.halt = 1; }
    else if (d.op === 'ebreak') { c.halt = 2; }
    else if (d.op === 'illegal') { c.halt = 15; }
    // fence, fence.i, mret_nop: no operation
    return c;
  }

  // rv32i_imm_gen: the immediate is selected by opcode, not by format.
  function immOf(insn) {
    var opc = insn & 0x7f;
    var fmt = opc === 0x23 ? 'S' : opc === 0x63 ? 'B' :
              (opc === 0x37 || opc === 0x17) ? 'U' : opc === 0x6f ? 'J' : 'I';
    var w = insn | 0;
    if (fmt === 'I') { return w >> 20; }
    if (fmt === 'S') { return ((w >> 25) << 5) | ((w >>> 7) & 0x1f); }
    if (fmt === 'U') { return w & 0xfffff000; }
    if (fmt === 'B') {
      return ISA.sext((((w >>> 31) & 1) << 12) | (((w >>> 7) & 1) << 11) |
                      (((w >>> 25) & 0x3f) << 5) | (((w >>> 8) & 0xf) << 1), 13);
    }
    return ISA.sext((((w >>> 31) & 1) << 20) | (((w >>> 12) & 0xff) << 12) |
                    (((w >>> 20) & 1) << 11) | (((w >>> 21) & 0x3ff) << 1), 21);
  }

  function bubble() {
    return { valid: false, rdWen: false, dmemReq: false, dmemWe: false,
             branch: false, jump: false, jalr: false, halt: 0, csr: false,
             lsMis: false };
  }

  function select(rules, src, pRd, pWen, qRd, qWen) {
    var a = pRd !== 0 && pWen && pRd === src;
    var b = qRd !== 0 && qWen && qRd === src;
    if (rules.exmemPriority) { return a ? FWD_EXMEM : b ? FWD_MEMWB : FWD_IDEX; }
    return b ? FWD_MEMWB : a ? FWD_EXMEM : FWD_IDEX;
  }

  function wbLoad(f3, word, offset) {
    var v = word >>> (offset * 8);
    switch (f3) {
      case 0: return u32(ISA.sext(v & 0xff, 8));
      case 4: return v & 0xff;
      case 1: return u32(ISA.sext(v & 0xffff, 16));
      case 5: return v & 0xffff;
      default: return word >>> 0;
    }
  }

  function brCond(f3, a, b) {
    var signed = !((f3 >> 1) & 1);
    var lt = signed ? ((a | 0) < (b | 0)) : (u32(a) < u32(b));
    switch (f3) {
      case 0: return a === b;
      case 1: return a !== b;
      case 4: case 6: return lt;
      case 5: case 7: return !lt;
      default: return false;
    }
  }

  function dis(insn, pc) { return ISA.disasm(insn, pc); }

  function srcName(sel, byp) {
    return sel === FWD_EXMEM ? 'exmem' : sel === FWD_MEMWB ? 'memwb' :
           byp ? 'wb_bypass' : 'regfile';
  }

  // simulate(image, {resetPc, maxCycles, rules}) -> {cycles, insts, fetches,
  //   cpi, halt, cycleCount, regs}
  function simulate(image, opts) {
    var words = Array.isArray(image) ? image : image.words;
    var o = opts || {};
    var rules = {};
    var k;
    for (k in DEFAULT_RULES) { rules[k] = DEFAULT_RULES[k]; }
    for (k in (o.rules || {})) { rules[k] = o.rules[k]; }
    var maxCycles = o.maxCycles || 4000;
    var mem = I.makeMem(words);
    var regs = [];
    for (var r = 0; r < 32; r++) { regs.push(0); }

    // id_resolve oracle: the n-th instruction leaving ID on the right path.
    var oracle = rules.resolveInId ? I.run(words, { resetPc: o.resetPc || 0 }).trace : null;
    var idIssued = 0;

    var fetches = [];
    function newFetch(pc, cycle) {
      fetches.push({ fid: fetches.length, pc: pc, insn: mem.read(pc), firstCycle: cycle,
                     seq: null, flushedAt: null, stages: {} });
      return fetches.length - 1;
    }

    var pc = u32(o.resetPc || 0);
    var ifFid = newFetch(pc, 0);
    var ifid = { valid: false, pc: 0, insn: 0, fid: null };
    var idex = bubble();
    idex.pc = 0; idex.insn = 0; idex.rd = 0; idex.rs1d = 0; idex.rs2d = 0;
    idex.imm = 0; idex.f3 = 0; idex.c = controls(0); idex.fid = null;
    var exmem = bubble();
    exmem.rd = 0; exmem.aluY = 0; exmem.fid = null; exmem.f3 = 0;
    var memwb = bubble();
    memwb.rd = 0; memwb.aluY = 0; memwb.fid = null; memwb.f3 = 0; memwb.wbLoad = false;
    var exFwdA = FWD_IDEX;
    var exFwdB = FWD_IDEX;
    var haltQ = false;
    var dmemRdata = 0;

    var cycles = [];
    var insts = [];
    var haltInfo = null;

    function mark(fid, stage, cycle) {
      if (fid === null || fid === undefined) { return; }
      var s = fetches[fid].stages;
      if (!s[stage]) { s[stage] = [cycle, cycle]; } else { s[stage][1] = cycle; }
    }

    for (var cyc = 0; cyc < maxCycles; cyc++) {
      var why = [];
      // ---------------- WB ----------------
      var wbRdAddr = memwb.rd;
      var wbRdWdata = (memwb.csr || wbRdAddr === 0) ? 0 :
                      memwb.wbLoad ? wbLoad(memwb.f3, dmemRdata, memwb.aluY & 3) : memwb.aluY;
      var haltNow = memwb.valid && memwb.halt !== 0;
      var halt = haltQ || haltNow;
      var wbWen = memwb.rdWen && memwb.valid && !halt;
      var retired = null;
      if (memwb.valid && !haltQ) {
        var rdWb = memwb.rdWen && memwb.rd !== 0 && !halt;
        retired = { fid: memwb.fid, cycle: cyc, pc: memwb.pc, insn: memwb.insn,
                    rd: rdWb ? memwb.rd : 0, rdv: rdWb ? wbRdWdata : 0,
                    pcWdata: memwb.nextPc, trap: haltNow };
      }

      // ---------------- EX ----------------
      var c = idex.c;
      var exRs1 = exFwdA === FWD_EXMEM ? exmem.aluY : exFwdA === FWD_MEMWB ? wbRdWdata : idex.rs1d;
      var exRs2 = exFwdB === FWD_EXMEM ? exmem.aluY : exFwdB === FWD_MEMWB ? wbRdWdata : idex.rs2d;
      var brMemwbA = rules.ldbrInterlock ? memwb.aluY : wbRdWdata;
      var brRs1 = exFwdA === FWD_EXMEM ? exmem.aluY : exFwdA === FWD_MEMWB ? brMemwbA : idex.rs1d;
      var brRs2 = exFwdB === FWD_EXMEM ? exmem.aluY : exFwdB === FWD_MEMWB ? brMemwbA : idex.rs2d;
      var aluA = c.srcAPc ? idex.pc : c.isLui ? 0 : exRs1;
      var aluB = c.srcBImm ? u32(idex.imm) : exRs2;
      var aluY = c.csr ? 0 : I.alu(c.aluOp, aluA, aluB);
      var branchTaken = idex.branch && brCond(idex.f3, u32(brRs1), u32(brRs2));
      var exTarget = idex.jalr ? u32((brRs1 + idex.imm) & ~1) : aluY;
      var exTaken = idex.valid && (idex.jump || idex.jalr || branchTaken);
      var exFlush = rules.resolveInId ? false : exTaken;
      var exPcIncr = u32(idex.pc + 4);
      var exNextPc = exTaken ? exTarget : exPcIncr;
      var tgtLoPc = (idex.pc + idex.imm) & 3;
      var tgtLoJalr = ((brRs1 & 3) + (idex.imm & 3)) & 2;
      var misTarget = (idex.jump && tgtLoPc !== 0) || (idex.jalr && tgtLoJalr !== 0) ||
                      (branchTaken && tgtLoPc !== 0);
      var lsOffset = ((exRs1 & 3) + (idex.imm & 3)) & 3;
      var lsMis = idex.dmemReq && idex.valid &&
                  ((idex.f3 & 3) === 1 ? (lsOffset & 1) === 1 :
                   (idex.f3 & 3) === 2 ? lsOffset !== 0 : false);

      // ---------------- ID ----------------
      var idc = controls(ifid.insn);
      var rs1f = (ifid.insn >>> 15) & 0x1f;
      var rs2f = (ifid.insn >>> 20) & 0x1f;
      var bypA = rules.wbBypass && wbRdAddr === rs1f && rs1f !== 0 && wbWen;
      var bypB = rules.wbBypass && wbRdAddr === rs2f && rs2f !== 0 && wbWen;
      var idRs1 = bypA ? wbRdWdata : regs[rs1f];
      var idRs2 = bypB ? wbRdWdata : regs[rs2f];
      var idexIsLoad = idex.dmemReq && !idex.dmemWe && idex.valid;
      var pWen = idex.rdWen && idex.valid;
      var qWen = exmem.rdWen && exmem.valid;
      var idFwdA = select(rules, rs1f, idex.rd, pWen, exmem.rd, qWen);
      var idFwdB = select(rules, rs2f, idex.rd, pWen, exmem.rd, qWen);
      var m1 = idex.rd === rs1f;
      var m2 = idex.rd === rs2f;
      if (!rules.rawFieldStall) {
        m1 = m1 && idc.d.readsRs1;
        m2 = m2 && idc.d.readsRs2;
      }
      var stallLu = idexIsLoad && idex.rd !== 0 && (m1 || m2);
      var exmemIsLoad = exmem.dmemReq && !exmem.dmemWe && exmem.valid;
      var stallLdbr = rules.ldbrInterlock && ifid.valid && exmemIsLoad &&
                      (((idc.branch || idc.jalr) && idFwdA === FWD_MEMWB) ||
                       (idc.branch && idFwdB === FWD_MEMWB));
      var stallIfid = stallLu || stallLdbr;

      // id_resolve mutant: a taken control in ID redirects from ID and
      // flushes only IF/ID (oracle outcome; the misconception has no hazards).
      var idRedirect = null;
      if (rules.resolveInId && ifid.valid && !stallIfid && !halt && !exTaken) {
        var ent = oracle[idIssued];
        if (ent && ent.ctrl && ent.taken && ent.pc === ifid.pc) { idRedirect = ent.target; }
      }

      // ---------------- MEM ----------------
      var memLsOk = exmem.dmemReq && exmem.valid && !exmem.lsMis && !halt;

      // ---------------- record this cycle ----------------
      var stage = {
        IF: haltQ ? null : ifFid,
        ID: ifid.valid ? ifid.fid : null,
        EX: idex.valid ? idex.fid : null,
        MEM: exmem.valid ? exmem.fid : null,
        WB: memwb.valid && !haltQ ? memwb.fid : null
      };
      ['IF', 'ID', 'EX', 'MEM', 'WB'].forEach(function (s) { mark(stage[s], s, cyc); });
      if (stallLu) {
        var raw = (m1 && !idc.d.readsRs1) || (m2 && !idc.d.readsRs2);
        var real = (m1 && idc.d.readsRs1) || (m2 && idc.d.readsRs2);
        why.push('stall_lu: ' + dis(idex.insn, idex.pc) + ' in EX writes x' + idex.rd +
                 '; ID ' + dis(ifid.insn, ifid.pc) + ' has x' + idex.rd + ' in its ' +
                 (m1 ? 'rs1 field insn[19:15]' : 'rs2 field insn[24:20]') +
                 (raw && !real ? ' (raw field: the instruction does not read it)' : ''));
      }
      if (stallLdbr) {
        why.push('stall_ldbr: ' + dis(exmem.insn, exmem.pc) + ' is a load in MEM; the ' +
                 (idc.branch ? 'branch' : 'jalr') + ' in ID would take its operand from ' +
                 'MEM/WB, which carries no load data to the branch compare');
      }
      if (exFlush) {
        why.push('ex_flush: taken ' + dis(idex.insn, idex.pc) + ' in EX redirects to 0x' +
                 exTarget.toString(16) + '; IF/ID and ID/EX flushed (2 bubbles)' +
                 (stallIfid ? '; the flush beats the stall' : ''));
      }
      if (exFwdA !== FWD_IDEX || exFwdB !== FWD_IDEX) {
        why.push('forward: ex_fwd_a=' + FWD_NAMES[exFwdA] + ' ex_fwd_b=' + FWD_NAMES[exFwdB]);
      }
      if (bypA || bypB) {
        why.push('WB-to-ID bypass: ' + dis(memwb.insn, memwb.pc) + ' in WB writes x' +
                 wbRdAddr + ', read by ID this cycle');
      }
      if (haltNow) { why.push('halt: ' + dis(memwb.insn, memwb.pc) + ' in WB halts; younger work flushed'); }
      if (idRedirect !== null) { why.push('id_resolve: taken control redirects from ID'); }
      cycles.push({
        cycle: cyc, pc: pc, stage: stage, fwdA: exFwdA, fwdB: exFwdB,
        bypass: { rs1: bypA, rs2: bypB }, stallLu: stallLu ? 1 : 0,
        stallLdbr: stallLdbr ? 1 : 0, exFlush: exFlush ? 1 : 0, haltNow: haltNow ? 1 : 0,
        retired: retired ? retired.fid : null, why: why
      });
      if (exFlush) {
        if (ifid.valid) { fetches[ifid.fid].flushedAt = cyc; }
        if (!haltQ) { fetches[ifFid].flushedAt = cyc; }
      }
      if (idRedirect !== null && !haltQ) { fetches[ifFid].flushedAt = cyc; }
      if (haltNow) {
        [ifFid, ifid.valid ? ifid.fid : null, idex.valid ? idex.fid : null,
         exmem.valid ? exmem.fid : null].forEach(function (f) {
          if (f !== null && fetches[f].flushedAt === null) { fetches[f].flushedAt = cyc; }
        });
      }
      if (retired) {
        var fe = fetches[retired.fid];
        fe.seq = insts.length;
        insts.push({ seq: insts.length, fid: retired.fid, pc: retired.pc, insn: retired.insn,
                     retireCycle: cyc, rd: retired.rd, rdv: retired.rdv,
                     pcWdata: retired.pcWdata, trap: retired.trap,
                     bubblesBefore: cyc - (insts.length ? insts[insts.length - 1].retireCycle : 3) - 1,
                     opSrc: fe.opSrc || { a: null, b: null }, stageCycles: fe.stages });
      }
      if (idex.valid && idex.fid !== null) {
        var dd = idex.c.d;
        fetches[idex.fid].opSrc = {
          a: dd.readsRs1 ? srcName(exFwdA, idex.bypA) : null,
          b: dd.readsRs2 ? srcName(exFwdB, idex.bypB) : null
        };
      }
      if (haltNow) {
        haltInfo = { cycle: cyc, pc: memwb.pc, cause: memwb.halt };
        break;
      }

      // ---------------- clock edge ----------------
      var fetchedInsn = mem.read(pc);
      var newRdata = dmemRdata;
      if (memLsOk) {
        if (exmem.dmemWe) {
          var off = exmem.aluY & 3;
          var szMask = (exmem.f3 & 3) === 0 ? 1 : (exmem.f3 & 3) === 1 ? 3 : 15;
          mem.write(exmem.aluY & ~3, u32(exmem.storeData << (off * 8)), szMask << off);
        }
        newRdata = mem.read(exmem.aluY & ~3);
      }
      var pcD = halt ? pc : exFlush ? exTarget : idRedirect !== null ? idRedirect :
                stallIfid ? pc : u32(pc + 4);

      var ifidFlush = exFlush || haltNow || idRedirect !== null;
      var nIfid = {
        valid: ifidFlush ? false : stallIfid ? ifid.valid : true,
        pc: stallIfid ? ifid.pc : pc,
        insn: stallIfid ? ifid.insn : fetchedInsn,
        fid: stallIfid ? ifid.fid : ifFid
      };

      var idexFlush = exFlush || stallIfid || haltNow;
      var nIdex = idexFlush ? bubble() : {
        valid: ifid.valid && !halt, rdWen: idc.rdWen, dmemReq: idc.dmemReq,
        dmemWe: idc.dmemWe, branch: idc.branch, jump: idc.jump, jalr: idc.jalr,
        halt: idc.halt, csr: idc.csr, lsMis: false
      };
      if (rules.resolveInId) { nIdex.branch = false; nIdex.jump = nIdex.jump && false; nIdex.jalr = false; }
      nIdex.pc = ifid.pc; nIdex.insn = ifid.insn; nIdex.rd = (ifid.insn >>> 7) & 0x1f;
      nIdex.rs1d = idRs1; nIdex.rs2d = idRs2; nIdex.imm = immOf(ifid.insn);
      nIdex.f3 = (ifid.insn >>> 12) & 7; nIdex.c = idc; nIdex.fid = ifid.fid;
      nIdex.bypA = bypA; nIdex.bypB = bypB;
      if (rules.resolveInId && ifid.valid && !idexFlush) {
        // jalr/jal still compute their link value in EX; only the redirect moved.
        nIdex.linkOnly = idc.jump || idc.jalr;
      }
      if (rules.resolveInId && !idexFlush && ifid.valid && !halt) { idIssued++; }

      var nFwdA = idexFlush ? FWD_IDEX : idFwdA;
      var nFwdB = idexFlush ? FWD_IDEX : idFwdB;

      var linkOnly = rules.resolveInId && idex.linkOnly;
      var nExmem = haltNow ? bubble() : {
        valid: idex.valid, rdWen: idex.rdWen, dmemReq: idex.dmemReq, dmemWe: idex.dmemWe,
        lsMis: lsMis, halt: idex.halt | (misTarget ? 3 : 0) | (lsMis ? (idex.dmemWe ? 5 : 4) : 0),
        csr: idex.csr
      };
      nExmem.pc = idex.pc; nExmem.insn = idex.insn; nExmem.rd = idex.rd; nExmem.f3 = idex.f3;
      nExmem.nextPc = exNextPc;
      nExmem.aluY = (idex.jump || idex.jalr || linkOnly) ? exPcIncr : aluY;
      nExmem.storeData = exRs2; nExmem.wbLoad = c.isLoadOpc; nExmem.fid = idex.fid;

      var nMemwb = {
        valid: exmem.valid, rdWen: exmem.rdWen, halt: exmem.halt, csr: exmem.csr,
        pc: exmem.pc, insn: exmem.insn, rd: exmem.rd, f3: exmem.f3, nextPc: exmem.nextPc,
        aluY: exmem.aluY, wbLoad: exmem.wbLoad, fid: exmem.fid
      };

      if (wbWen && wbRdAddr !== 0) { regs[wbRdAddr] = wbRdWdata; }
      if (haltNow) { haltQ = true; }
      dmemRdata = newRdata;
      exFwdA = nFwdA; exFwdB = nFwdB;
      memwb = nMemwb; exmem = nExmem; idex = nIdex; ifid = nIfid;
      if (pcD !== pc || ifidFlush || !stallIfid) {
        if (!(stallIfid && pcD === pc && !ifidFlush)) { ifFid = newFetch(pcD, cyc + 1); }
      }
      pc = pcD;
    }

    var n = insts.length;
    var cpi = n > 1 ? (insts[n - 1].retireCycle - insts[0].retireCycle + 1) / n : null;
    return { cycles: cycles, insts: insts, fetches: fetches, cpi: cpi, halt: haltInfo,
             cycleCount: cycles.length, regs: regs.slice(), rules: rules };
  }

  // Probe word, the fixture's per-cycle encoding:
  //   ex_fwd_a | ex_fwd_b << 2 | stall_lu << 4 | stall_ldbr << 5 | ex_flush << 6
  function probeWord(cy) {
    return cy.fwdA | (cy.fwdB << 2) | (cy.stallLu << 4) | (cy.stallLdbr << 5) | (cy.exFlush << 6);
  }

  CORED.pipeMerlin = {
    simulate: simulate,
    probeWord: probeWord,
    controls: controls,
    DEFAULT_RULES: DEFAULT_RULES,
    FWD_NAMES: FWD_NAMES,
    STAGES: ['IF', 'ID', 'EX', 'MEM', 'WB']
  };
})(CORED);
