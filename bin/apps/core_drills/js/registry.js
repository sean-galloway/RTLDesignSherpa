// registry.js -- CORED namespace root, pack registry, pack schema validation.
// Dual-environment: plain <script> tag in the browser (window.CORED),
// require()-able in node unchanged (globalThis.CORED). ES modules are banned
// so the app works from file:// (module fetches are CORS-blocked there).
// Mechanics: vault/handbook/tools/apps/core-drills.md
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var packs = {};
  var packOrder = [];

  // Every mode id the shell knows. rob/fpsched are reserved for the
  // gyrfalcon and garuda rungs (spec sec. 12); no pack lists them yet.
  var MODES = ['stage', 'hazard', 'bpred', 'rob', 'fpsched'];

  function isAscii(s) {
    return typeof s === 'string' && /^[\x00-\x7F]*$/.test(s);
  }

  function checkAsciiStrings(value, path, errors) {
    if (typeof value === 'string') {
      if (!isAscii(value)) { errors.push('non-ASCII string at ' + path); }
    } else if (Array.isArray(value)) {
      for (var i = 0; i < value.length; i++) {
        checkAsciiStrings(value[i], path + '[' + i + ']', errors);
      }
    } else if (value && typeof value === 'object') {
      for (var k in value) {
        if (Object.prototype.hasOwnProperty.call(value, k)) {
          checkAsciiStrings(value[k], path + '.' + k, errors);
        }
      }
    }
  }

  function nonEmptyString(s) { return typeof s === 'string' && s.length > 0; }

  function checkCite(cite, path, errors) {
    if (!nonEmptyString(cite)) { errors.push(path + ' needs a citation'); }
  }

  // validatePack(pack) -> {ok, errors[]}. Structural checks only; whether a
  // program assembles, halts and matches the RTL fixture is test_packs'.
  function validatePack(pack) {
    var errors = [];
    if (!pack || typeof pack !== 'object') {
      return { ok: false, errors: ['pack is not an object'] };
    }
    if (!nonEmptyString(pack.id) || !/^[a-z0-9_]+$/.test(pack.id)) {
      errors.push('id missing or not [a-z0-9_]+');
    }
    if (!nonEmptyString(pack.name)) { errors.push('name missing'); }
    if (!pack.book || !nonEmptyString(pack.book.title) ||
        !Array.isArray(pack.book.chapters)) {
      errors.push('book {title, chapters[]} missing');
    }
    if (!Array.isArray(pack.modes) || pack.modes.length === 0) {
      errors.push('modes must be a non-empty array');
    } else {
      pack.modes.forEach(function (m) {
        if (MODES.indexOf(m) === -1) { errors.push('unknown mode ' + m); }
      });
    }
    if (!pack.cite || !nonEmptyString(pack.cite.prd) ||
        !Array.isArray(pack.cite.rtl) || pack.cite.rtl.length === 0 ||
        !Array.isArray(pack.cite.dv)) {
      errors.push('cite {prd, rtl[], dv[]} missing');
    }
    var progIds = {};
    (pack.programs || []).forEach(function (p, i) {
      var at = 'programs[' + i + ']';
      if (!nonEmptyString(p.id) || !/^[a-z0-9_]+$/.test(p.id)) {
        errors.push(at + '.id missing');
      } else if (progIds[p.id]) {
        errors.push('duplicate program id ' + p.id);
      }
      progIds[p.id] = true;
      if (!nonEmptyString(p.title)) { errors.push(at + '.title missing'); }
      if (!nonEmptyString(p.asm)) { errors.push(at + '.asm missing'); }
      if (!nonEmptyString(p.focus)) { errors.push(at + '.focus missing'); }
      if (!Array.isArray(p.look)) { errors.push(at + '.look must be an array'); }
      (p.look || []).forEach(function (l, j) {
        if (typeof l.cycle !== 'number' || !nonEmptyString(l.note)) {
          errors.push(at + '.look[' + j + '] needs {cycle, note}');
        }
      });
      checkCite(p.cite, at + '.cite', errors);
    });
    (pack.quizBank || []).forEach(function (q, i) {
      var at = 'quizBank[' + i + ']';
      if (!nonEmptyString(q.q)) { errors.push(at + '.q missing'); }
      if (!Array.isArray(q.answers) || q.answers.length < 2) {
        errors.push(at + ' needs >= 2 answers (correct first)');
      }
      if (!nonEmptyString(q.explanation)) {
        errors.push(at + '.explanation missing');
      }
      checkCite(q.cite, at + '.cite', errors);
      if (pack.quizTiers && !pack.quizTiers[q.tier]) {
        errors.push(at + '.tier ' + q.tier + ' not in quizTiers');
      }
    });
    (pack.streams || []).forEach(function (s, i) {
      var at = 'streams[' + i + ']';
      if (!!s.fixture === !!s.program) {
        errors.push(at + ' needs exactly one of fixture / program');
      }
      if (s.program && !progIds[s.program]) {
        errors.push(at + '.program ' + s.program + ' is not a pack program');
      }
    });
    if (pack.modes && pack.modes.indexOf('bpred') !== -1) {
      var pr = pack.params || {};
      ['btbEntries', 'bhtEntries', 'installCtr'].forEach(function (k) {
        if (typeof pr[k] !== 'number') { errors.push('params.' + k + ' missing'); }
      });
    }
    checkAsciiStrings(pack, 'pack', errors);
    return { ok: errors.length === 0, errors: errors };
  }

  function registerPack(pack) {
    var result = validatePack(pack);
    if (!result.ok) {
      throw new Error('invalid pack "' + (pack && pack.id) + '": ' +
                      result.errors.join('; '));
    }
    if (packs[pack.id]) { throw new Error('duplicate pack id: ' + pack.id); }
    packs[pack.id] = pack;
    packOrder.push(pack.id);
    return pack;
  }

  function listPacks() {
    return packOrder.map(function (id) { return packs[id]; });
  }

  function getPack(id) { return packs[id] || null; }

  function findProgram(pack, id) {
    var list = (pack && pack.programs) || [];
    for (var i = 0; i < list.length; i++) {
      if (list[i].id === id) { return list[i]; }
    }
    return null;
  }

  CORED.MODES = MODES;
  CORED.isAscii = isAscii;
  CORED.validatePack = validatePack;
  CORED.registerPack = registerPack;
  CORED.listPacks = listPacks;
  CORED.getPack = getPack;
  CORED.findProgram = findProgram;
})(CORED);
