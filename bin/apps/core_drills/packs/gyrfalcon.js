// packs/gyrfalcon.js -- gyrfalcon (out-of-order RV32IMA) content pack: the
// ROB Viewer (mode 4, design spec 2026-12-02-core-drills-rob-viewer-design.md).
// The programs use M and A, which the app's RV32I assembler does not take
// (assembler: 'gnu'): the fixture generator assembles them with GNU as,
// runs each on gyrfalcon_tb_top under both recovery modes, checks it
// against spike, and records every cycle in test/fixtures/gyrfalcon_rob.js
// (gyrfalcon-rv32ima/dv/tests/test_gyrfalcon_drill_fixture.py). Nothing in
// this mode is modelled: every cycle shown is one the RTL ran. `look`
// cycles are checked against the fixture, so a timing change that leaves a
// note stale fails the node suite. Every program is self-checking: tohost
// = 1 on success, (test << 1) | 1 on a wrong value.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var G = 'gyrfalcon-rv32ima/';
  var CORE = G + 'rtl/top/gyrfalcon_core.sv';
  var BOOK = 'Simplified RV32IMA: gyrfalcon';

  function lines(a) { return a.join('\n') + '\n'; }

  // Common tail: pass / fail and the data the programs use.
  var TAIL = [
    'pass:',
    '        li      t0, 1',
    '        la      t1, tohost',
    '        sw      t0, 0(t1)',
    '1:      j       1b',
    'fail:',
    '        slli    t0, gp, 1',
    '        ori     t0, t0, 1',
    '        la      t1, tohost',
    '        sw      t0, 0(t1)',
    '1:      j       1b',
    '',
    '        .section .data',
    '        .balign 64',
    'data:   .word   0x11, 0x22, 0x33, 0x44, 0, 0, 0, 0',
    '        .balign 64',
    '        .globl  tohost',
    'tohost: .word   0',
    '        .word   0',
    '        .globl  fromhost',
    'fromhost: .word 0'
  ];

  var HEAD = [
    '        .section .text',
    '        .globl  _start',
    '_start:'
  ];

  CORED.registerPack({
    id: 'gyrfalcon',
    name: 'gyrfalcon (out-of-order RV32IMA)',
    book: {
      title: BOOK,
      chapters: ['ch02 Renaming', 'ch03 Scheduling', 'ch04 In-order retirement', 'ch05 Recovery',
                 'ch06 Memory', 'ch07 Atomics']
    },
    modes: ['rob'],
    assembler: 'gnu',
    recoveryModes: ['ckpt', 'flush'],
    cite: {
      prd: 'projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md sec. 4, G19',
      rtl: ['projects/components/riscv-ip/' + CORE,
            'projects/components/riscv-ip/' + G + 'rtl/fub/gyrfalcon_rename.sv',
            'projects/components/riscv-ip/' + G + 'rtl/fub/gyrfalcon_rob.sv',
            'projects/components/riscv-ip/' + G + 'rtl/fub/gyrfalcon_rs.sv',
            'projects/components/riscv-ip/' + G + 'rtl/fub/gyrfalcon_lsu.sv'],
      dv: ['projects/components/riscv-ip/' + G + 'dv/tests/test_gyrfalcon_drill_fixture.py']
    },
    programs: [
      {
        id: 'div_pass', title: 'Independent work passes a divide',
        asm: lines(HEAD.concat([
          '        la      s0, data',
          '        li      a0, 1000003',
          '        li      a1, 7',
          '        div     s1, a0, a1          # 142857: the divider is busy ~33 cycles',
          '        addi    t1, zero, 5         # independent of the divide',
          '        addi    t2, t1, 6           # depends on t1 only',
          '        lw      t3, 0(s0)           # independent load: 0x11',
          '        add     t4, t2, t3          # 0x1c',
          '        addi    s2, s1, 1           # needs the quotient: waits for its broadcast',
          '        add     s3, t4, t1          # independent again: 0x21',
          '        li      gp, 1',
          '        li      t0, 142858',
          '        bne     s2, t0, fail',
          '        li      gp, 2',
          '        li      t0, 0x21',
          '        bne     s3, t0, fail',
          '        j       pass'
        ]).concat(TAIL)),
        focus: 'The divide dispatches first and holds ALU1\'s M unit for about 33 cycles. ' +
               'Everything that does not need its quotient issues, completes and waits in the ROB ' +
               'behind it; only addi s2 sits in a station until CDB0 carries the quotient. ' +
               'Nothing commits past the divide: completion is out of order, retirement is not.',
        look: [
          { cycle: 9, note: 'div s1 is in ALU1\'s execute register and starts the divider, busy until cycle 43.',
            expect: { issueOf: 'div s1,a0,a1' } },
          { cycle: 14, note: 'add s3, six instructions behind the divide, is done. It waits in the ROB: completion is out of order, commit is not.',
            expect: { doneOf: 'add s3,t4,t1' } },
          { cycle: 42, note: 'CDB0 carries the quotient. addi s2 has waited in the ALU0 station since cycle 10; its source turns ready now.',
            expect: { cdbOf: 'div s1,a0,a1' } },
          { cycle: 43, note: 'The divide commits, and the finished work behind it follows two a cycle.',
            expect: { endOf: 'div s1,a0,a1' } }
        ],
        cite: BOOK + ' ch03.2; PRD G11'
      },
      {
        id: 'mispredict', title: 'A mispredict behind a slow divide, both recovery modes',
        asm: lines(HEAD.concat([
          '        li      a0, 1000003',
          '        li      a1, 7',
          '        div     s1, a0, a1          # slow and older than the branch',
          '        li      t1, 1',
          '        bnez    t1, taken           # cold predictor: predicted not taken; it is taken',
          '        addi    s2, zero, 99        # wrong path',
          '        addi    s3, s2, 1           # wrong path',
          '        mul     s4, a0, a1          # wrong path',
          'taken:',
          '        addi    s5, s1, 1           # right path, needs the quotient',
          '        addi    s6, zero, 7         # right path, independent',
          '        li      gp, 1',
          '        li      t0, 142858',
          '        bne     s5, t0, fail',
          '        li      gp, 2',
          '        li      t0, 7',
          '        bne     s6, t0, fail',
          '        j       pass'
        ]).concat(TAIL)),
        focus: 'The branch resolves a few cycles after dispatch, long before the divide ahead of it ' +
               'commits. Under ckpt the checkpoint is restored in the resolution cycle and the right ' +
               'path starts at once. Under flush the branch waits to reach the ROB head, behind the ' +
               'divide, and the wrong path sits in the machine until then. Compare the cycle each mode ' +
               'commits addi s6.',
        look: [
          { cycle: 9, mode: 'ckpt', note: 'bnez resolves in ALU0: taken, predicted not taken. The checkpoint is restored this cycle, 33 cycles before the divide commits: the four instructions fetched behind the branch leave the machine (addi s5 among them, fetched down the fall-through and fetched again from the target).',
            expect: { flag: 'restore' } },
          { cycle: 12, mode: 'ckpt', note: 'The right path dispatches: addi s5 waits for the quotient, li s6 runs at once.',
            expect: { dispatchOf: 'addi s5,s1,1' } },
          { cycle: 10, mode: 'flush', note: 'bnez is done, mispredicted, but FLUSH_RESTART only recovers at the head. Fetch keeps following the wrong path, and the wrong-path work executes.',
            expect: { doneOf: 'bnez t1,80000024 <taken>' } },
          { cycle: 43, mode: 'flush', note: 'The branch reaches the head behind the divide: the flush empties the machine and fetch restarts at the target.',
            expect: { flag: 'flush' } }
        ],
        cite: BOOK + ' ch05; PRD sec. 4.6, G8, G13'
      },
      {
        id: 'war_waw', title: 'Renaming removes WAR and WAW',
        asm: lines(HEAD.concat([
          '        li      a0, 1000003',
          '        li      a1, 7',
          '        div     s1, a0, a1          # slow producer',
          '        add     t1, s1, zero        # t1 (first version) = the quotient',
          '        addi    t2, t1, 1           # reads the first t1: waits',
          '        addi    t1, zero, 42        # WAW on t1, WAR against addi t2: a new register',
          '        addi    t3, t1, 1           # reads the second t1: 43 at once',
          '        li      gp, 1',
          '        li      t0, 142858',
          '        bne     t2, t0, fail',
          '        li      gp, 2',
          '        li      t0, 43',
          '        bne     t3, t0, fail',
          '        li      gp, 3',
          '        li      t0, 42',
          '        bne     t1, t0, fail',
          '        j       pass'
        ]).concat(TAIL)),
        focus: 'Both writes of t1 get their own physical register, so the second one does not wait ' +
               'for the first (WAW) or for addi t2 to read the old value (WAR). Watch the speculative ' +
               'map for t1 change twice at dispatch, and the committed map follow only at commit. ' +
               'The first t1 register returns to the free list only when the second addi t1 commits.',
        look: [
          { cycle: 7, note: 'add t1 dispatches: t1 now names a fresh physical register. Its value waits on the divide.',
            expect: { dispatchOf: 'add t1,s1,zero' } },
          { cycle: 8, note: 'li t1,42 dispatches one cycle later and takes another register: no WAW wait on add t1, no WAR wait on addi t2, which still reads the first one.',
            expect: { dispatchOf: 'li t1,42' } },
          { cycle: 10, note: 'li t1,42 is done, 33 cycles before the first write of t1.',
            expect: { doneOf: 'li t1,42' } },
          { cycle: 44, note: 'li t1,42 commits: the committed map takes its register for t1, and its old mapping (the first t1) goes back to the free list.',
            expect: { endOf: 'li t1,42' } }
        ],
        cite: BOOK + ' ch02.1-02.3; PRD sec. 4.3, G3'
      },
      {
        id: 'store_load', title: 'Store-to-load forwarding and an unknown store address',
        asm: lines(HEAD.concat([
          '        la      s0, data',
          '        li      t0, 0x1234',
          '        sw      t0, 0(s0)           # store: address and data ready',
          '        lw      t1, 0(s0)           # forwards from the store buffer',
          '        li      a0, 1000003',
          '        li      a1, 7',
          '        div     s1, a0, a1',
          '        andi    s2, s1, 0           # 0, but only once the quotient exists',
          '        add     s3, s0, s2',
          '        sw      t0, 4(s3)           # this store\'s address waits on the divide',
          '        lw      t2, 8(s0)           # a younger load to another word: must wait',
          '        addi    t4, t1, 1           # independent: runs',
          '        li      gp, 1',
          '        li      t5, 0x1234',
          '        bne     t1, t5, fail',
          '        li      gp, 2',
          '        li      t5, 0x33',
          '        bne     t2, t5, fail',
          '        li      gp, 3',
          '        lw      t6, 4(s0)',
          '        bne     t6, t0, fail',
          '        j       pass'
        ]).concat(TAIL)),
        focus: 'The first load reads the word the store has not yet written to memory: it forwards ' +
               'from the store buffer. The second store\'s address depends on the divide, and no load ' +
               'issues past an older store whose address is unknown (G14), so lw t2 waits in the LS ' +
               'station although it reads a different word.',
        look: [
          { cycle: 11, note: 'lw t1 is in the LSU address stage. The store it reads has committed but not drained: its data comes from the store buffer (forward).',
            expect: { issueOf: 'lw t1,0(s0)', flag: 'forward' } },
          { cycle: 13, note: 'lw t2 dispatches and waits in the LS station: the older sw t0,4(s3) has no address yet.',
            expect: { dispatchOf: 'lw t2,8(s0)' } },
          { cycle: 48, note: 'The quotient has arrived; sw t0,4(s3) computes its address.',
            expect: { issueOf: 'sw t0,4(s3)' } },
          { cycle: 50, note: 'With every older store address known, lw t2 issues: 37 cycles after it dispatched.',
            expect: { issueOf: 'lw t2,8(s0)' } }
        ],
        cite: BOOK + ' ch06.1; PRD sec. 4.5, G14'
      },
      {
        id: 'amo_head', title: 'An AMO at the head of the ROB',
        asm: lines(HEAD.concat([
          '        la      s0, data',
          '        li      t0, 5',
          '        sw      t0, 0(s0)           # two stores in the buffer',
          '        sw      t0, 4(s0)',
          '        amoadd.w t1, t0, (s0)       # waits at the head for the buffer to drain',
          '        addi    t2, zero, 7         # younger work executes meanwhile',
          '        addi    t3, t2, 1',
          '        lw      t4, 0(s0)           # a load behind the AMO waits for it to leave',
          '        li      gp, 1',
          '        li      t5, 5',
          '        bne     t1, t5, fail',
          '        li      gp, 2',
          '        li      t5, 10',
          '        bne     t4, t5, fail',
          '        li      gp, 3',
          '        li      t5, 8',
          '        bne     t3, t5, fail',
          '        j       pass'
        ]).concat(TAIL)),
        focus: 'The AMO has no station: it waits in the ROB until it is the head and every committed ' +
               'store has drained, then reads, adds and writes through the head A unit. Younger ALU ' +
               'work issues and completes behind it; the younger load is held until the AMO leaves ' +
               'the ROB, so it reads 10.',
        look: [
          { cycle: 7, note: 'amoadd.w dispatches into the ROB only: there is no station for it.',
            expect: { dispatchOf: 'amoadd.w t1,t0,(s0)' } },
          { cycle: 11, note: 'addi t3, younger than the AMO, is done; the AMO is at the head waiting for the store buffer to drain.',
            expect: { doneOf: 'addi t3,t2,1', headIs: 'amoadd.w t1,t0,(s0)' } },
          { cycle: 19, note: 'The AMO has read, added and written; it commits with t1 = 5.',
            expect: { endOf: 'amoadd.w t1,t0,(s0)' } },
          { cycle: 21, note: 'lw t4 was held behind the AMO; with the AMO gone it issues, and reads 10.',
            expect: { issueOf: 'lw t4,0(s0)' } }
        ],
        cite: BOOK + ' ch07.2; PRD sec. 4.9, G20'
      }
    ]
  });
})(CORED);
