// test_shell.js -- (1) app.js: tab switches never re-mount a mode section; a
// pack change or a new deep-link item does; tabs follow the pack's modes.
// (2) The order-sync check: index.html and selftest.html load exactly the
// files test/load_order.js lists, in that order, every local tag carrying a
// ?v=YYYYMMDD[letter] cache-bust query (the drift ddr_drills has today).
//
// Node-only (fake DOM, file reads); in selftest.html it records a skip.
// Registered LAST in TEST_ORDER: it sets globalThis.window/document and
// removes them and its stub modes in a finally block.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  if (typeof window !== 'undefined' || typeof require !== 'function') {
    SUITES.push({ name: 'shell (node only)', run: function (t) {
      t.ok(true, 'shell and html order-sync checks run under node only');
    } });
    return;
  }

  var fs = require('fs');
  var path = require('path');
  var CORED = globalThis.CORED;
  var ORDER = require(path.join(__dirname, 'load_order.js'));
  var appRoot = path.join(__dirname, '..');
  var MODE_IDS = CORED.MODES.slice();
  var USED = ['stage', 'hazard', 'bpred', 'rob'];

  function makeEl(tag) {
    var el = { tagName: tag, children: [], listeners: {}, className: '', textContent: '',
               value: '', hidden: false, disabled: false, title: '' };
    var classes = {};
    el.classList = {
      add: function (c) { classes[c] = true; },
      remove: function (c) { delete classes[c]; },
      toggle: function (c, force) {
        if (force === undefined) { force = !classes[c]; }
        if (force) { classes[c] = true; } else { delete classes[c]; }
        return force;
      },
      contains: function (c) { return !!classes[c]; }
    };
    el.setAttribute = function (k, v) { el['attr:' + k] = v; };
    el.getAttribute = function (k) { return el['attr:' + k]; };
    el.addEventListener = function (ev, fn) { (el.listeners[ev] = el.listeners[ev] || []).push(fn); };
    el.appendChild = function (c) { el.children.push(c); return c; };
    el.fire = function (ev) { (el.listeners[ev] || []).forEach(function (fn) { fn(); }); };
    Object.defineProperty(el, 'innerHTML', {
      get: function () { return el._html || ''; },
      set: function (v) { el._html = v; if (v === '') { el.children = []; } }
    });
    return el;
  }

  function scripts(html) {
    var out = [];
    var re = /<script\s+src="([^"]+)"/g;
    var m;
    while ((m = re.exec(html))) { out.push(m[1]); }
    return out;
  }

  function strip(u) { return u.replace(/\?v=.*$/, ''); }

  function shellSuite(t) {
    var byId = {};
    MODE_IDS.forEach(function (m) { byId['mode-' + m] = makeEl('section'); });
    byId['pack-picker'] = makeEl('select');
    byId['pack-citation'] = makeEl('p');
    var tabs = MODE_IDS.map(function (m) {
      var tb = makeEl('button');
      tb.setAttribute('data-mode', m);
      return tb;
    });
    var winListeners = {};
    var fakeDocument = {
      readyState: 'complete',
      getElementById: function (id) { return byId[id] || null; },
      querySelectorAll: function (sel) { return sel === '.mode-tab' ? tabs : []; },
      createElement: function (tag) { return makeEl(tag); },
      addEventListener: function () {}
    };
    var fakeWindow = {
      CORED: CORED, document: fakeDocument, location: { hash: '' },
      addEventListener: function (ev, fn) { (winListeners[ev] = winListeners[ev] || []).push(fn); }
    };
    var mounts = {};
    var unmounts = {};
    var items = {};
    USED.forEach(function (m) {
      mounts[m] = 0;
      unmounts[m] = 0;
      CORED[m + 'Mode'] = {
        mount: function (el, pack, item) {
          mounts[m]++;
          items[m] = item;
          var marker = makeEl('div');
          marker.textContent = 'live-' + pack.id;
          el.appendChild(marker);
        },
        unmount: function () { unmounts[m]++; }
      };
    });
    function tab(mode) { return tabs[MODE_IDS.indexOf(mode)]; }
    function click(mode) { tab(mode).fire('click'); }
    function nav(hash) {
      fakeWindow.location.hash = hash;
      (winListeners.hashchange || []).forEach(function (fn) { fn(); });
    }
    function marker(mode) {
      var k = byId['mode-' + mode].children;
      return k.length ? k[0].textContent : '';
    }
    try {
      globalThis.window = fakeWindow;
      globalThis.document = fakeDocument;
      require(path.join(appRoot, 'js', 'app.js'));
      t.eq(mounts.stage, 1, 'boot mounts the first pack\'s first mode (stage)');
      t.eq(fakeWindow.location.hash, '#/stage/merlin', 'boot writes the hash');
      t.eq(tab('bpred').disabled, true, 'bpred tab disabled for merlin');
      t.eq(tab('rob').disabled, true, 'rob tab disabled for merlin');
      t.eq(tab('fpsched').disabled, true, 'fpsched tab reserved (disabled)');
      click('hazard');
      t.eq(mounts.hazard, 1, 'hazard mounts on first visit');
      t.eq(byId['mode-stage'].hidden, true, 'stage section hidden, not destroyed');
      click('stage');
      t.eq(mounts.stage, 1, 'returning to stage re-mounts nothing');
      t.eq(marker('stage'), 'live-merlin', 'the stage section DOM survived the detour');
      click('bpred');
      t.eq(mounts.bpred, 0, 'a disabled tab does nothing');
      byId['pack-picker'].value = 'peregrine';
      byId['pack-picker'].fire('change');
      t.eq(mounts.bpred, 1, 'switching to peregrine mounts its only mode');
      t.eq(fakeWindow.location.hash, '#/bpred/peregrine', 'hash follows the pack change');
      t.eq(tab('stage').disabled, true, 'stage disabled for peregrine');
      nav('#/stage/merlin/load_branch');
      t.eq(mounts.stage, 2, 'a deep link with an item re-mounts the stage viewer');
      t.eq(items.stage, 'load_branch', 'the item reaches mount()');
      t.eq(unmounts.stage, 1, 'the stale mount is unmounted first');
      nav('#/bpred/peregrine/bht_alias');
      t.eq(items.bpred, 'bht_alias', 'bpred deep link passes the stream');
      t.eq(mounts.bpred, 2, 'bpred re-mounted for the new item');
      nav('#/stage/merlin/load_branch');
      t.eq(mounts.stage, 2, 'the same item again re-mounts nothing');
      nav('#/bpred/merlin');
      t.eq(fakeWindow.location.hash, '#/bpred/peregrine', 'a mode the pack lacks falls to a pack that has it');
      byId['pack-picker'].value = 'gyrfalcon';
      byId['pack-picker'].fire('change');
      t.eq(mounts.rob, 1, 'switching to gyrfalcon mounts the ROB viewer');
      t.eq(fakeWindow.location.hash, '#/rob/gyrfalcon', 'hash follows to the rob mode');
      nav('#/rob/gyrfalcon/mispredict');
      t.eq(items.rob, 'mispredict', 'a rob deep link passes the program');
    } finally {
      USED.forEach(function (m) { delete CORED[m + 'Mode']; });
      delete globalThis.window;
      delete globalThis.document;
    }
  }

  function orderSuite(t) {
    var V = /\?v=\d{8}[a-z]?$/;
    var index = fs.readFileSync(path.join(appRoot, 'index.html'), 'utf8');
    var self = fs.readFileSync(path.join(appRoot, 'selftest.html'), 'utf8');
    function pre(dir, list) { return list.map(function (f) { return dir + f; }); }
    var wantIndex = pre('js/', ORDER.JS_MODEL).concat(pre('packs/', ORDER.PACK_ORDER),
      pre('test/fixtures/', ORDER.APP_FIXTURES), pre('js/', ORDER.JS_UI));
    var wantSelf = pre('js/', ORDER.JS_MODEL).concat(pre('packs/', ORDER.PACK_ORDER),
      pre('test/fixtures/', ORDER.TEST_FIXTURES), pre('test/', ORDER.TEST_ORDER));
    [['index.html', index, wantIndex], ['selftest.html', self, wantSelf]].forEach(function (c) {
      var got = scripts(c[1]);
      t.deepEq(got.map(strip), c[2], c[0] + ' script tags == load_order.js, in order');
      var unbusted = got.filter(function (u) { return !V.test(u); });
      t.deepEq(unbusted, [], c[0] + ': every script tag carries ?v=YYYYMMDD[letter]');
      t.ok(!/(?:href|src)="\//.test(c[1]), c[0] + ': no absolute root URLs');
      got.map(strip).forEach(function (u) {
        t.ok(fs.existsSync(path.join(appRoot, u)), c[0] + ': ' + u + ' exists');
      });
    });
    var css = /<link rel="stylesheet" href="([^"]+)"/.exec(index);
    t.ok(css && V.test(css[1]) && strip(css[1]) === 'style.css', 'index.html stylesheet carries ?v=');
    t.ok(/href="\.\.\/"/.test(index), 'index.html has the All apps link to ../');
    MODE_IDS.forEach(function (m) {
      t.ok(index.indexOf('id="mode-' + m + '"') !== -1, 'index.html has section mode-' + m);
      t.ok(index.indexOf('data-mode="' + m + '"') !== -1, 'index.html has the ' + m + ' tab');
    });
    var onDisk = fs.readdirSync(path.join(appRoot, 'js')).filter(function (f) { return /\.js$/.test(f); }).sort();
    t.deepEq(onDisk, ORDER.JS_MODEL.concat(ORDER.JS_UI).slice().sort(), 'every js/ file is in load_order.js');
    var tests = fs.readdirSync(__dirname).filter(function (f) { return /^test_.*\.js$/.test(f); }).sort();
    t.deepEq(tests, ORDER.TEST_ORDER.slice().sort(), 'every test_*.js suite is in TEST_ORDER');
    var all = fs.readdirSync(appRoot);
    t.ok(all.indexOf('README.md') === -1, 'no README beside the app (the handbook note is the guide)');
    [index, self].concat(onDisk.map(function (f) {
      return fs.readFileSync(path.join(appRoot, 'js', f), 'utf8');
    })).forEach(function (s, i) {
      t.ok(/^[\x00-\x7F]*$/.test(s), 'ASCII only (file ' + i + ')');
    });
  }

  SUITES.push({ name: 'shell: mount persistence, mode/pack routing, deep links', run: shellSuite });
  SUITES.push({ name: 'shell: html load order and ?v= cache-bust presence', run: orderSuite });
})();
