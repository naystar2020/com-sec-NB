/* Chart pattern engine. Compounding Secrets by Nayan Bahua.
   Works on bars [{o,h,l,c}] with "up" = larger number. No network, no dependencies. */
(function (root) {
'use strict';
var INFO = {
  'Double top': 'Two failed pushes to about the same high. A close below the low between them completes it.',
  'Double bottom': 'Two tests of about the same low. A close above the high between them completes it.',
  'Triple top': 'Three failed pushes to about the same high.',
  'Triple bottom': 'Three tests of about the same low.',
  'Head and shoulders': 'A higher peak between two lower ones, after a rise. A close below the neckline completes it.',
  'Inverse head and shoulders': 'A deeper low between two shallower ones, after a fall. A close above the neckline completes it.',
  'Rounding top': 'A slow, curved turn from rising to falling.',
  'Rounding bottom': 'A slow, curved turn from falling to rising.',
  'Cup and handle': 'A rounded base followed by a small pullback near the old high.',
  'Inverse cup and handle': 'A rounded top followed by a small bounce near the old low.',
  'Bull flag': 'A sharp rise, then a short, tight pause between parallel lines.',
  'Bear flag': 'A sharp fall, then a short, tight pause between parallel lines.',
  'Bull pennant': 'A sharp rise, then a short pause that narrows.',
  'Bear pennant': 'A sharp fall, then a short pause that narrows.',
  'Ascending triangle': 'Flat highs with rising lows: buyers step in earlier each time.',
  'Descending triangle': 'Flat lows with falling highs: sellers step in earlier each time.',
  'Symmetrical triangle': 'Lower highs and higher lows. The direction is set by the breakout.',
  'Rising wedge': 'Highs and lows both rise but squeeze together, a sign of tiring buyers.',
  'Falling wedge': 'Highs and lows both fall but squeeze together, a sign of tiring sellers.',
  'Rising channel': 'Price climbs between two parallel lines.',
  'Falling channel': 'Price falls between two parallel lines.',
  'Rectangle': 'Price moves sideways between a flat ceiling and a flat floor.',
  'Broadening pattern': 'Higher highs and lower lows: swings are getting wider and less stable.'
};
var FLIP = { 'Double top': 'Double bottom', 'Triple top': 'Triple bottom', 'Head and shoulders': 'Inverse head and shoulders', 'Rounding bottom': 'Rounding top', 'Cup and handle': 'Inverse cup and handle', 'Bull flag': 'Bear flag', 'Bull pennant': 'Bear pennant' };

function clamp(x) { return Math.max(0, Math.min(1, x)); }
function flip(b) { return b.map(function (x) { return { o: -x.o, h: -x.l, l: -x.h, c: -x.c }; }); }
function unit(b) { // average true range over the chart
  var s = 0; for (var i = 1; i < b.length; i++) s += Math.max(b[i].h - b[i].l, Math.abs(b[i].h - b[i - 1].c), Math.abs(b[i].l - b[i - 1].c));
  return s / Math.max(1, b.length - 1) || 1e-9;
}
function pivots(b, thr) { // alternating swing highs (t=1) and lows (t=-1)
  var out = [], hi = 0, lo = 0, dir = 0;
  for (var i = 1; i < b.length; i++) {
    if (dir >= 0 && b[i].h >= b[hi].h) hi = i;
    if (dir <= 0 && b[i].l <= b[lo].l) lo = i;
    if (dir >= 0 && i > hi && b[hi].h - b[i].l >= thr) { out.push({ i: hi, p: b[hi].h, t: 1 }); dir = -1; lo = i; for (var a = hi + 1; a <= i; a++) if (b[a].l < b[lo].l) lo = a; }
    else if (dir <= 0 && i > lo && b[i].h - b[lo].l >= thr) { out.push({ i: lo, p: b[lo].l, t: -1 }); dir = 1; hi = i; for (var z = lo + 1; z <= i; z++) if (b[z].h > b[hi].h) hi = z; }
  }
  if (dir) { var e = dir > 0 ? hi : lo; out.push({ i: e, p: dir > 0 ? b[e].h : b[e].l, t: dir, open: true }); }
  return out;
}
function fit(p) { // least squares line
  var n = p.length, sx = 0, sy = 0, xx = 0, xy = 0;
  p.forEach(function (q) { sx += q.i; sy += q.p; xx += q.i * q.i; xy += q.i * q.p; });
  var d = n * xx - sx * sx, m = d ? (n * xy - sx * sy) / d : 0; return { m: m, k: (sy - m * sx) / n };
}
function at(L, i) { return L.m * i + L.k; }

/* What happened after the pattern: did price close through the trigger, reach the target, or cancel it? (pattern points down) */
function follow(b, P, u) {
  var n = b.length, wait = Math.max(8, Math.round((P.b - P.a) * 0.8));
  for (var t = P.b + 1; t < n; t++) {
    if (b[t].c > P.stop + 0.1 * u) return false;
    if (b[t].c < at(P.neck, t) - 0.1 * u) { P.hit = t; break; }
    if (t - P.b > wait) return false;
  }
  var ref = P.hit == null ? n - 1 : P.hit;
  P.trigger = at(P.neck, ref); P.target = P.trigger - P.size;
  if (P.hit == null) { P.state = 'forming'; return true; }
  P.state = 'confirmed';
  for (t = P.hit; t < n; t++) {
    if (b[t].l <= P.target) { P.state = 'target'; P.done = t; break; }
    if (b[t].c > P.stop) { P.state = 'failed'; P.done = t; break; }
  }
  return true;
}
function priorRise(b, i, need, back) { var lo = Infinity; for (var t = Math.max(0, i - Math.round(back)); t < i; t++) lo = Math.min(lo, b[t].l); return b[i].h - lo >= need; }

function tops(b, u, out) {
  [2, 3, 4.5, 6.5].forEach(function (k) {
    var v = pivots(b, k * u);
    for (var j = 0; j + 2 < v.length; j++) {
      if (v[j].t !== 1) continue;
      var A = v[j], n1 = v[j + 1], B = v[j + 2], n2 = v[j + 3], C = v[j + 4];
      // double top
      var top = Math.max(A.p, B.p), d = top - n1.p, w = B.i - A.i;
      if (d >= 3 * u && w >= 8 && Math.abs(A.p - B.p) <= 0.15 * d && priorRise(b, A.i, 0.9 * d, Math.max(15, w * 1.5))) {
        var low = Infinity; for (var t = B.i; t < b.length; t++) low = Math.min(low, b[t].l);
        if (B.p - low >= 0.4 * d) {
          var P = { name: 'Double top', kind: 'pts', a: A.i, b: B.i, pts: [A, n1, B], neck: { m: 0, k: n1.p }, stop: top, size: d, dir: -1, pri: 1,
            fit: 0.45 + 0.3 * (1 - Math.abs(A.p - B.p) / (0.15 * d)) + 0.25 * clamp(d / (7 * u)) };
          if (follow(b, P, u)) out.push(P);
        }
      }
      if (!C) continue;
      // triple top
      var hi = Math.max(A.p, B.p, C.p), hl = Math.min(A.p, B.p, C.p), nk = Math.min(n1.p, n2.p), D = hi - nk, span = C.i - A.i;
      if (D >= 3 * u && span >= 14 && hi - hl <= 0.18 * D && Math.abs(n1.p - n2.p) <= 0.3 * D && priorRise(b, A.i, 0.9 * D, span)) {
        var T = { name: 'Triple top', kind: 'pts', a: A.i, b: C.i, pts: [A, n1, B, n2, C], neck: { m: 0, k: nk }, stop: hi, size: D, dir: -1, pri: 2,
          fit: 0.5 + 0.3 * (1 - (hi - hl) / (0.18 * D)) + 0.2 * clamp(D / (7 * u)) };
        if (follow(b, T, u)) out.push(T);
      }
      // head and shoulders
      var N = { m: (n2.p - n1.p) / (n2.i - n1.i) }; N.k = n1.p - N.m * n1.i;
      var H = B.p - at(N, B.i), s1 = A.p - at(N, A.i), s2 = C.p - at(N, C.i), l = B.i - A.i, r = C.i - B.i;
      if (H >= 4 * u && l >= 4 && r >= 4 && span >= 14 && l / r >= 0.4 && l / r <= 2.5 && s1 >= 0.35 * H && s2 >= 0.35 * H && s1 <= 0.82 * H && s2 <= 0.82 * H &&
          Math.abs(s1 - s2) <= 0.28 * H && Math.abs(n1.p - n2.p) <= 0.35 * H && priorRise(b, A.i, 0.8 * s1, span)) {
        var S = { name: 'Head and shoulders', kind: 'pts', a: A.i, b: C.i, pts: [A, n1, B, n2, C], neck: N, stop: C.p + 0.02 * H, size: H, dir: -1, pri: 3,
          fit: 0.5 + 0.2 * (1 - Math.abs(s1 - s2) / (0.28 * H)) + 0.15 * (1 - Math.abs(Math.log(l / r)) / 0.92) + 0.15 * (1 - Math.abs(n1.p - n2.p) / (0.35 * H)) };
        if (follow(b, S, u)) out.push(S);
      }
    }
  });
}
/* Rounded bases, written for the bullish case. */
function cups(b, u, out) {
  var n = b.length, hs = [], i, t;
  for (i = 0; i < n; i++) { var ok = true; for (t = Math.max(0, i - 4); t <= Math.min(n - 1, i + 4); t++) if (b[t].h > b[i].h) { ok = false; break; } if (ok) hs.push(i); }
  hs.forEach(function (x) {
    var ends = hs.slice(), low0 = Infinity; // also accept the first return to the old high
    for (t = x + 1; t < n; t++) { low0 = Math.min(low0, b[t].l); if (b[t].h >= b[x].h && b[x].h - low0 >= 5 * u) { if (ends.indexOf(t) < 0) ends.push(t); break; } }
    ends.forEach(function (y) {
    var w = y - x; if (w < 24 || w > 180) return;
    var lo = Infinity, li = x, mx = -Infinity;
    for (t = x + 1; t < y; t++) { if (b[t].l < lo) { lo = b[t].l; li = t; } mx = Math.max(mx, b[t].c); }
    var rim = Math.min(b[x].h, b[y].h), d = rim - lo;
    if (d < 5 * u || Math.abs(b[x].h - b[y].h) > 0.18 * d || mx > rim + 0.05 * d) return;
    var pos = (li - x) / w; if (pos < 0.28 || pos > 0.72) return;
    // closes against a parabola: 0 at the middle, 1 at each rim
    var low = 0, ys = [], qs = [];
    for (t = x; t <= y; t++) { var g = (b[t].c - lo) / d, f = 2 * (t - x) / w - 1; if (g < 0.36) low++; ys.push(g); qs.push({ i: f * f, p: g }); }
    var L = fit(qs), mean = ys.reduce(function (a, c) { return a + c; }, 0) / ys.length, sr = 0, st = 0;
    qs.forEach(function (q) { sr += Math.pow(q.p - at(L, q.i), 2); st += Math.pow(q.p - mean, 2); });
    var r2 = 1 - sr / st; if (r2 < 0.78 || low / (w + 1) < 0.42) return;
    var hl = Infinity, he = null, end = Math.min(n - 1, y + Math.max(6, Math.round(w * 0.4)));
    for (t = y + 1; t <= end; t++) { if (b[t].c > Math.max(b[x].h, b[y].h)) break; if (b[t].l < hl) { hl = b[t].l; he = t; } }
    var pull = he == null ? 0 : (b[y].h - hl) / d, handle = he != null && he - y >= 3 && pull >= 0.12 && pull <= 0.5;
    if (!handle && pull > 0.5) return;
    var level = Math.max(b[x].h, b[y].h);
    var P = { name: handle ? 'Cup and handle' : 'Rounding bottom', kind: 'cup', a: x, b: handle ? he : y, x: x, y: y, lo: lo, rim: [b[x].h, b[y].h], hl: handle ? { i: he, p: hl } : null,
      curve: { x: x, w: w, k: lo + d * L.k, m: d * L.m }, size: d, dir: 1, pri: handle ? 3 : 1.5, fit: 0.35 + 0.65 * clamp((r2 - 0.7) / 0.28) };
    // follow() is written for falling patterns, so mirror
    var M = { a: P.a, b: P.b, neck: { m: 0, k: -level }, stop: -(handle ? hl : lo + d * 0.5), size: d };
    if (!follow(flip(b), M, u)) return;
    P.neck = { m: 0, k: level }; P.stop = -M.stop; P.trigger = -M.trigger; P.target = -M.target; P.state = M.state; P.hit = M.hit; P.done = M.done;
    out.push(P);
  }); });
}
/* Flags and pennants, bullish case. */
function flags(b, u, out) {
  var n = b.length;
  for (var s = 0; s < n - 8; s++) for (var len = 3; len <= 14 && s + len < n - 4; len++) {
    var e = s + len, pole = b[e].h - b[s].l; if (pole < 6 * u || pole / len < 0.7 * u) continue;
    var bad = false, path = 0, t; for (t = s; t <= e; t++) { if (b[t].h > b[e].h || b[t].l < b[s].l) bad = true; if (t > s) path += Math.abs(b[t].c - b[t - 1].c); }
    if (bad || (b[e].c - b[s].c) / path < 0.75) continue;
    var best = null;
    for (var f = e + 5; f <= Math.min(n - 1, e + 22); f++) {
      var hi = [], lo = [], mn = Infinity, over = false;
      for (t = e + 1; t <= f; t++) { hi.push({ i: t, p: b[t].h }); lo.push({ i: t, p: b[t].l }); mn = Math.min(mn, b[t].l); if (b[t].c > b[e].h) over = true; }
      if (over || b[e].h - mn > 0.5 * pole) break;
      var U = fit(hi), D = fit(lo), w = f - e; // shift lines to hold the bars
      hi.forEach(function (q) { U.k = Math.max(U.k, q.p - U.m * q.i - 0.35 * u); }); lo.forEach(function (q) { D.k = Math.min(D.k, q.p - D.m * q.i + 0.35 * u); });
      var wa = at(U, e + 1) - at(D, e + 1), wb = at(U, f) - at(D, f), drift = (U.m + D.m) / 2 * w;
      if (wa <= 0 || wb <= 0 || wa > 0.45 * pole || drift > 0.1 * pole || drift < -0.45 * pole) continue;
      var pen = wb / wa < 0.55 && U.m < 0 && D.m > -0.1 * u; if (!pen && (wb / wa < 0.6 || wb / wa > 1.5)) continue;
      best = { f: f, U: U, D: D, pen: pen, wa: wa };
      if (f + 1 < n && b[f + 1].c > at(U, f + 1) + 0.25 * u) break;
    }
    if (!best) continue;
    var P = { name: best.pen ? 'Bull pennant' : 'Bull flag', kind: 'flag', a: s, b: best.f, e: e, U: best.U, D: best.D, size: pole, dir: 1, pri: 2.2, fit: 0.4 + 0.35 * clamp((pole / u - 6) / 8) + 0.25 * (1 - best.wa / (0.45 * pole)) };
    var M = { a: e, b: best.f, neck: { m: -best.U.m, k: -best.U.k }, stop: -at(best.D, best.f), size: pole };
    if (!follow(flip(b), M, u)) continue;
    P.neck = best.U; P.stop = -M.stop; P.trigger = -M.trigger; P.target = -M.target; P.state = M.state; P.hit = M.hit; P.done = M.done;
    out.push(P);
  }
}
/* Triangles, wedges, channels, rectangles, broadening. */
function lines(b, u, out) {
  var n = b.length;
  [1.6, 2.3, 3.2, 4.5, 6].forEach(function (k) {
    var v = pivots(b, k * u);
    for (var j = 0; j < v.length; j++) for (var m = 5; m <= 9 && j + m <= v.length; m++) {
      var s = v.slice(j, j + m), H = s.filter(function (q) { return q.t > 0; }), L = s.filter(function (q) { return q.t < 0; });
      var a = s[0].i, z = s[m - 1].i, w = z - a; if (w < 15) continue;
      var U = fit(H), D = fit(L), wa = at(U, a) - at(D, a), wb = at(U, z) - at(D, z), big = Math.max(wa, wb);
      if (wa <= 0 || wb <= 0 || big < 3 * u) continue;
      var tol = Math.min(0.8 * u, 0.13 * big), err = 0;
      H.forEach(function (q) { err = Math.max(err, Math.abs(q.p - at(U, q.i))); }); L.forEach(function (q) { err = Math.max(err, Math.abs(q.p - at(D, q.i))); });
      if (err > tol) continue;
      var out1 = 0; for (var t = a; t <= z; t++) if (b[t].c > at(U, t) + 0.3 * u || b[t].c < at(D, t) - 0.3 * u) out1++;
      if (out1 > 0.04 * w) continue;
      var su = U.m * w / big, sl = D.m * w / big, r = wb / wa, name = null, dir = 0, pri = 1.6;
      if (r < 0.62) {
        if (Math.abs(su) < 0.14 && sl > 0.25) { name = 'Ascending triangle'; dir = 1; pri = 2.4; }
        else if (Math.abs(sl) < 0.14 && su < -0.25) { name = 'Descending triangle'; dir = -1; pri = 2.4; }
        else if (su < -0.14 && sl > 0.14) { name = 'Symmetrical triangle'; pri = 2.2; }
        else if (su > 0.14 && sl > 0.14) { name = 'Rising wedge'; dir = -1; pri = 2.2; }
        else if (su < -0.14 && sl < -0.14) { name = 'Falling wedge'; dir = 1; pri = 2.2; }
      } else if (r > 1.6 && su > 0.14 && sl < -0.14) { name = 'Broadening pattern'; pri = 2.6; }
      else if (r > 0.78 && r < 1.28) {
        var g = (su + sl) / 2;
        if (Math.abs(su) < 0.16 && Math.abs(sl) < 0.16) { name = 'Rectangle'; pri = m > 5 ? 2.7 : 1.6; }
        else if (g > 0.5) { name = 'Rising channel'; dir = 1; pri = m > 5 ? 2.5 : 1.3; }
        else if (g < -0.5) { name = 'Falling channel'; dir = -1; pri = m > 5 ? 2.5 : 1.3; }
      }
      if (!name) continue;
      var P = { name: name, kind: 'lines', a: a, b: z, U: U, D: D, dir: dir, pri: pri + 0.15 * (m - 5), size: big, touches: m,
        fit: 0.35 + 0.35 * (1 - err / tol) + 0.3 * clamp((m - 4) / 4), state: 'forming' };
      var lim = z + Math.max(8, Math.round(w * 0.6)), last = Math.min(n - 1, lim);
      for (t = z + 1; t <= last; t++) {
        if (at(U, t) <= at(D, t)) { last = t - 1; break; }
        var up = b[t].c > at(U, t) + 0.25 * u, dn = b[t].c < at(D, t) - 0.25 * u;
        if (up || dn) { P.hit = t; P.brk = up ? 1 : -1; break; }
      }
      if (P.hit == null && last < n - 1) continue; // drifted out without a decision
      if (P.hit != null) {
        P.expected = dir; P.dir = P.brk; P.trigger = at(P.brk > 0 ? U : D, P.hit); P.target = P.trigger + P.brk * P.size; P.stop = at(P.brk > 0 ? D : U, P.hit); P.state = 'confirmed';
        for (t = P.hit; t < n; t++) {
          if (P.brk > 0 ? b[t].h >= P.target : b[t].l <= P.target) { P.state = 'target'; P.done = t; break; }
          if (P.brk > 0 ? b[t].c < P.stop : b[t].c > P.stop) { P.state = 'failed'; P.done = t; break; }
        }
      } else { P.upper = at(U, n - 1); P.lower = at(D, n - 1); }
      out.push(P);
    }
  });
}
function unflip(P) {
  P.name = FLIP[P.name]; P.dir = -P.dir;
  ['trigger', 'target', 'stop', 'lo'].forEach(function (k) { if (P[k] != null) P[k] = -P[k]; });
  ['neck', 'U', 'D'].forEach(function (k) { if (P[k]) P[k] = { m: -P[k].m, k: -P[k].k }; });
  if (P.kind === 'flag') { var x = P.U; P.U = P.D; P.D = x; }
  if (P.pts) P.pts = P.pts.map(function (q) { return { i: q.i, p: -q.p, t: -q.t }; });
  if (P.rim) P.rim = P.rim.map(function (q) { return -q; });
  if (P.hl) P.hl = { i: P.hl.i, p: -P.hl.p };
  if (P.curve) P.curve = { x: P.curve.x, w: P.curve.w, k: -P.curve.k, m: -P.curve.m };
  return P;
}
function candles(b, u) {
  var out = [], n = b.length, i;
  function B(x) { return Math.abs(x.c - x.o); }
  function add(i, name, dir, len) { out.push({ i: i, name: name, dir: dir, len: len || 1 }); }
  for (i = Math.max(6, n - 20); i < n; i++) {
    var x = b[i], y = b[i - 1], z = b[i - 2], r = x.h - x.l || 1e-9, bd = B(x), uw = x.h - Math.max(x.o, x.c), lw = Math.min(x.o, x.c) - x.l, up = x.c > x.o, avg = 0, t;
    for (t = i - 6; t < i; t++) avg += B(b[t]) / 6;
    var tr = (b[i - 1].c - b[i - 6].c) / u, tr3 = (b[i - 3].c - b[Math.max(0, i - 7)].c) / u, m = out.length;
    if (tr3 < -1 && z.c < z.o && B(z) > avg && B(y) < 0.5 * B(z) && up && x.c > (z.o + z.c) / 2 && Math.max(y.o, y.c) < (z.o + z.c) / 2) add(i, 'Morning star', 1, 3);
    else if (tr3 > 1 && z.c > z.o && B(z) > avg && B(y) < 0.5 * B(z) && !up && x.c < (z.o + z.c) / 2 && Math.min(y.o, y.c) > (z.o + z.c) / 2) add(i, 'Evening star', -1, 3);
    else if ([z, y, x].every(function (q) { return q.c > q.o && B(q) > 0.55 * (q.h - q.l) && B(q) > 0.6 * u; }) && y.c > z.c && x.c > y.c) add(i, 'Three white soldiers', 1, 3);
    else if ([z, y, x].every(function (q) { return q.c < q.o && B(q) > 0.55 * (q.h - q.l) && B(q) > 0.6 * u; }) && y.c < z.c && x.c < y.c) add(i, 'Three black crows', -1, 3);
    else if (tr < -1 && up && y.c < y.o && x.c > y.o && x.o <= y.c + 0.05 * u && bd > 1.1 * B(y) && bd > 0.5 * u) add(i, 'Bullish engulfing', 1, 2);
    else if (tr > 1 && !up && y.c > y.o && x.c < y.o && x.o >= y.c - 0.05 * u && bd > 1.1 * B(y) && bd > 0.5 * u) add(i, 'Bearish engulfing', -1, 2);
    else if (tr < -1 && up && y.c < y.o && B(y) > avg && x.o < y.c && x.c > (y.o + y.c) / 2 && x.c < y.o) add(i, 'Piercing line', 1, 2);
    else if (tr > 1 && !up && y.c > y.o && B(y) > avg && x.o > y.c && x.c < (y.o + y.c) / 2 && x.c > y.o) add(i, 'Dark cloud cover', -1, 2);
    else if (r > 0.8 * u && bd < 0.35 * r && lw > 2 * bd && lw > 0.6 * r && uw < 0.15 * r && Math.abs(tr) > 1) tr < 0 ? add(i, 'Hammer', 1) : add(i, 'Hanging man', -1);
    else if (r > 0.8 * u && bd < 0.35 * r && uw > 2 * bd && uw > 0.6 * r && lw < 0.15 * r && Math.abs(tr) > 1) tr > 0 ? add(i, 'Shooting star', -1) : add(i, 'Inverted hammer', 1);
    else if (r > 1.4 * u && bd > 0.9 * r) add(i, up ? 'Strong up candle' : 'Strong down candle', up ? 1 : -1);
    else if (Math.abs(tr) > 1 && B(y) > 1.2 * avg && bd < 0.4 * B(y) && Math.max(x.o, x.c) < Math.max(y.o, y.c) && Math.min(x.o, x.c) > Math.min(y.o, y.c) && (y.c > y.o) === (tr > 0)) add(i, tr < 0 ? 'Bullish harami' : 'Bearish harami', tr < 0 ? 1 : -1, 2);
    else if (r > 0.6 * u && bd < 0.08 * r) add(i, 'Doji', 0);
  }
  return out;
}
function ema(b, p) { var e = b[0].c, k = 2 / (p + 1), o = [e]; for (var i = 1; i < b.length; i++) o.push(e = b[i].c * k + e * (1 - k)); return o; }
function levels(b, u) { // price zones touched by three or more swings
  var v = pivots(b, 2 * u).filter(function (q) { return !q.open; }).sort(function (x, y) { return x.p - y.p; }), z = [], cur = [];
  v.forEach(function (q) { if (cur.length && q.p - cur[0].p > 0.9 * u) { z.push(cur); cur = []; } cur.push(q); }); if (cur.length) z.push(cur);
  var c = b[b.length - 1].c;
  z = z.filter(function (g) { return g.length >= 3; }).map(function (g) { return { p: g.reduce(function (s, q) { return s + q.p; }, 0) / g.length, n: g.length }; });
  return { up: z.filter(function (q) { return q.p > c; }).slice(0, 2), down: z.filter(function (q) { return q.p <= c; }).slice(-2).reverse() };
}
function analyse(b) {
  var n = b.length, u = unit(b), raw = [], neg = [];
  tops(b, u, raw); cups(b, u, raw); flags(b, u, raw); lines(b, u, raw);
  var f = flip(b); tops(f, u, neg); cups(f, u, neg); flags(f, u, neg);
  raw = raw.concat(neg.map(unflip));
  raw = raw.filter(function (P) { return P.fit >= 0.6; });
  raw.sort(function (x, y) { return (y.pri + 2 * y.fit) - (x.pri + 2 * x.fit); });
  var keep = [];
  raw.forEach(function (P) {
    if (keep.length >= 6) return;
    if (keep.some(function (Q) { return Math.min(P.b, Q.b) - Math.max(P.a, Q.a) > 0.4 * Math.min(P.b - P.a, Q.b - Q.a); })) return;
    keep.push(P);
  });
  keep.sort(function (x, y) { return (y.hit || y.b) - (x.hit || x.b); });
  keep.forEach(function (P) { P.what = INFO[P.name]; P.live = P.state === 'forming' || (P.state === 'confirmed' && n - 1 - P.hit <= Math.max(20, P.b - P.a)); });
  var e20 = ema(b, 20), e50 = ema(b, 50), c = b[n - 1].c, q = Math.min(10, n - 1), sl = e20[n - 1] - e20[n - 1 - q], s = 0;
  s += c > e20[n - 1] ? 1 : -1; s += sl > 0.5 * u ? 1 : sl < -0.5 * u ? -1 : 0; if (n >= 50) s += e20[n - 1] > e50[n - 1] ? 1 : -1;
  return { patterns: keep, candles: candles(b, u), levels: levels(b, u), trend: s >= 2 ? 1 : s <= -2 ? -1 : 0, unit: u };
}

/* ---------- reading candles from a picture ---------- */
function read(px, W, H, mode) {
  var N = W * H, cls = new Uint8Array(N), i, x, y, cnt = [0, 0, 0];
  function hue(r, g, b, mx, d) { var h = mx === r ? ((g - b) / d) % 6 : mx === g ? (b - r) / d + 2 : (r - g) / d + 4; return (h * 60 + 360) % 360; }
  for (i = 0; i < N; i++) {
    var r = px[i * 4], g = px[i * 4 + 1], b = px[i * 4 + 2], mx = Math.max(r, g, b), d = mx - Math.min(r, g, b);
    if (d < 60 || d / mx < 0.35) continue;
    var h = hue(r, g, b, mx, d);
    if (h >= 338 || h <= 18) { cls[i] = 1; cnt[0]++; } else if (h >= 80 && h < 192) { cls[i] = 2; cnt[1]++; } else if (h >= 192 && h < 262) { cls[i] = 3; cnt[2]++; }
  }
  var upC = mode === 'blue' ? 3 : mode === 'green' || mode === 'swap' ? 2 : cnt[1] >= 0.15 * cnt[2] && cnt[1] > 0.02 * cnt[0] ? 2 : 3;
  for (i = 0; i < N; i++) if (cls[i] && cls[i] !== 1) cls[i] = cls[i] === upC ? 2 : 0;
  // drop thin horizontal lines (last-price line, drawn levels)
  for (y = 3; y < H - 3; y++) {
    var thin = []; for (x = 0; x < W; x++) { i = y * W + x; if (cls[i] && !cls[i - 3 * W] && !cls[i + 3 * W]) thin.push(i); }
    if (thin.length > 0.1 * W) thin.forEach(function (q) { cls[q] = 0; });
  }
  // connected shapes
  var seen = new Uint8Array(N), stack = new Int32Array(N), shapes = [];
  for (i = 0; i < N; i++) {
    if (!cls[i] || seen[i]) continue;
    var col = cls[i], sp = 0, q, pts = [], x0 = W, x1 = 0, y0 = H, y1 = 0; stack[sp++] = i; seen[i] = 1;
    while (sp) {
      q = stack[--sp]; pts.push(q); x = q % W; y = (q / W) | 0;
      if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
      if (x > 0 && cls[q - 1] === col && !seen[q - 1]) { seen[q - 1] = 1; stack[sp++] = q - 1; }
      if (x < W - 1 && cls[q + 1] === col && !seen[q + 1]) { seen[q + 1] = 1; stack[sp++] = q + 1; }
      if (y > 0 && cls[q - W] === col && !seen[q - W]) { seen[q - W] = 1; stack[sp++] = q - W; }
      if (y < H - 1 && cls[q + W] === col && !seen[q + W]) { seen[q + W] = 1; stack[sp++] = q + W; }
    }
    if (pts.length >= 3) shapes.push({ col: col, x0: x0, x1: x1, y0: y0, y1: y1, pts: pts });
  }
  // rows of shapes sharing a baseline are volume bars or text
  var base = {}; shapes.forEach(function (s) { base[s.y1] = (base[s.y1] || 0) + 1; });
  function share(yy) { return (base[yy - 1] || 0) + (base[yy] || 0) + (base[yy + 1] || 0); }
  var lim = Math.max(8, 0.14 * shapes.length), foot = shapes.filter(function (s) { return share(s.y1) > lim; });
  shapes = shapes.filter(function (s) { return share(s.y1) <= lim; });
  // usual candle width
  var wc = {}; shapes.forEach(function (s) { var w = s.x1 - s.x0 + 1, hh = s.y1 - s.y0 + 1; if (w <= 60 && hh >= 3) wc[w] = (wc[w] || 0) + 1; });
  var bw = 0, bs = 0; for (var w in wc) { var sc = wc[w] + 0.7 * ((wc[+w + 1] || 0) + (wc[+w - 1] || 0)); if (sc > bs) { bs = sc; bw = +w; } }
  if (!bw) return null;
  var single = shapes.filter(function (s) { var w = s.x1 - s.x0 + 1; return w >= bw - 1 && w <= bw + 1; }).map(function (s) { return (s.x0 + s.x1) / 2; }).sort(function (a, c) { return a - c; });
  var gaps = []; for (i = 1; i < single.length; i++) { var gp = single[i] - single[i - 1]; if (gp >= bw * 0.9 && gp < bw * 4) gaps.push(gp); }
  gaps.sort(function (a, c) { return a - c; }); if (gaps.length < 5) return null;
  var pitch = gaps[Math.floor(gaps.length * 0.3)], near = gaps.filter(function (g) { return Math.abs(g - pitch) <= 1.01; }); pitch = near.reduce(function (a, c) { return a + c; }, 0) / near.length;
  // cut away price tags: a run of columns with one flat top and one flat bottom, wider than any candle
  shapes = shapes.filter(function (s) {
    var w = s.x1 - s.x0 + 1; if (w < 1.7 * bw + 2) return true;
    var ct = new Array(w).fill(H), cb = new Array(w).fill(-1), st = 0, c;
    s.pts.forEach(function (q) { var x = q % W - s.x0, y = (q / W) | 0; if (y < ct[x]) ct[x] = y; if (y > cb[x]) cb[x] = y; });
    for (c = 1; c <= w; c++) if (c === w || Math.abs(ct[c] - ct[st]) > 1 || Math.abs(cb[c] - cb[st]) > 1) {
      if (c - st > 1.7 * bw + 2 && cb[st] - ct[st] > 5) { if (st < 0.6 * bw) return false; s.x1 = s.x0 + Math.min(st, Math.max(bw, st - bw)) - 1; s.pts = s.pts.filter(function (q) { return q % W <= s.x1; }); return s.pts.length > 2; }
      st = c;
    }
    return true;
  });
  function part(s, a, z) { // one candle out of columns a..z of a shape
    var mn = {}, mxx = {}, t = H, bt = -1;
    s.pts.forEach(function (q) { var x = q % W, y = (q / W) | 0; if (x < a || x > z) return; if (mn[y] == null || x < mn[y]) mn[y] = x; if (mxx[y] == null || x > mxx[y]) mxx[y] = x; if (y < t) t = y; if (y > bt) bt = y; });
    if (bt < 0) return null;
    var bt0 = null, bt1 = null, need = Math.max(2, 0.6 * Math.min(bw, z - a + 1));
    for (var y = t; y <= bt; y++) if (mn[y] != null && mxx[y] - mn[y] + 1 >= need) { if (bt0 == null) bt0 = y; bt1 = y; }
    return { col: s.col, cx: (a + z) / 2, top: t, bot: bt, b0: bt0, b1: bt1 };
  }
  var cand = [];
  shapes.forEach(function (s) {
    var w = s.x1 - s.x0 + 1, k = Math.round((w + pitch - bw) / pitch);
    if (w > 0.35 * W) return;
    if (k <= 1) { if (w <= bw * 1.7 + 1) { var c = part(s, s.x0, s.x1); if (c) cand.push(c); } return; }
    var ps = []; for (var j = 0; j < k; j++) { var a = Math.round(s.x0 + j * pitch), p = part(s, a, Math.min(s.x1, a + bw - 1)); if (p) ps.push(p); }
    if (ps.length > 1 && ps.every(function (p) { return Math.abs(p.top - ps[0].top) <= 1 && Math.abs(p.bot - ps[0].bot) <= 1; })) return; // label box
    cand = cand.concat(ps);
  });
  // one candle per column
  cand.sort(function (a, c) { return a.cx - c.cx; });
  var slots = []; cand.forEach(function (c) { var s = slots[slots.length - 1]; if (s && c.cx - s.cx < 0.5 * pitch) s.list.push(c); else slots.push({ cx: c.cx, list: [c] }); });
  slots.forEach(function (s) {
    s.list.sort(function (a, c) { return a.top - c.top; });
    var m = []; s.list.forEach(function (c) { // rejoin pieces cut by an indicator line
      var p = m[m.length - 1];
      if (p && p.col === c.col && c.top - p.bot <= Math.max(6, 0.012 * H)) { p.bot = Math.max(p.bot, c.bot); if (c.b0 != null) { if (p.b0 == null) p.b0 = c.b0; p.b1 = c.b1; } } else m.push(Object.assign({}, c));
    }); s.list = m;
  });
  // where a column has several shapes, or a stray one, follow the neighbours
  function mid(c) { return (c.top + c.bot) / 2; }
  function big(s) { return s.list.reduce(function (a, c) { return c.bot - c.top > a.bot - a.top ? c : a; }); }
  slots.forEach(function (s) { s.pick = big(s); });
  for (var pass = 0; pass < 2; pass++) slots.forEach(function (s, k) {
    var o = slots.slice(Math.max(0, k - 4), k + 5).filter(function (z) { return z !== s; }).map(function (z) { return mid(z.pick); }).sort(function (a, c) { return a - c; }), md = o[o.length >> 1];
    s.list.forEach(function (c) { if (Math.abs(mid(c) - md) + (c.b0 == null ? 0.03 * H : 0) < Math.abs(mid(s.pick) - md) + (s.pick.b0 == null ? 0.03 * H : 0)) s.pick = c; }); s.off = Math.abs(mid(s.pick) - md);
  });
  var hs = slots.map(function (s) { return s.pick.bot - s.pick.top + 1; }).sort(function (a, c) { return a - c; }), typ = hs[hs.length >> 1] || 1;
  slots.forEach(function (s) { s.cx = s.pick.cx; });
  slots = slots.filter(function (s) { return s.pick.b0 != null && s.off <= Math.max(0.22 * H, 6 * typ); });
  // longest run without a big hole (drops axis labels and side panels)
  var run = [], best = []; slots.forEach(function (s, k) { if (k && s.cx - slots[k - 1].cx > 6 * pitch) { if (run.length > best.length) best = run; run = []; } run.push(s); }); if (run.length > best.length) best = run;
  // stray label scraps: off the candle grid
  function off(g) { g = g / pitch; return Math.abs(g - Math.max(1, Math.round(g))); }
  for (i = 1; i < best.length; i++) if (best[i].cx - best[i - 1].cx < Math.min(0.8 * pitch, pitch - 1.7)) {
    var pv = best[i - 2], nx = best[i + 1], sc0 = 0, sc1 = 0;
    if (pv) { sc0 += off(best[i - 1].cx - pv.cx); sc1 += off(best[i].cx - pv.cx); }
    if (nx) { sc0 += off(nx.cx - best[i - 1].cx); sc1 += off(nx.cx - best[i].cx); }
    best.splice(sc0 > sc1 ? i - 1 : i, 1); i = Math.max(0, i - 2);
  }
  for (var e = 4; e >= 1; e--) {
    var gz = best.length > 20 ? best[best.length - e].cx - best[best.length - e - 1].cx : 0; if (gz > 1.6 * pitch || (gz && off(gz) > Math.max(0.25, 1.7 / pitch))) best = best.slice(0, -e);
    gz = best.length > 20 ? best[e].cx - best[e - 1].cx : 0; if (gz > 1.6 * pitch || (gz && off(gz) > Math.max(0.25, 1.7 / pitch))) best = best.slice(e);
  }
  // refine the spacing over the whole chart
  for (var it = 0; it < 4 && best.length > 5; it++) {
    var idx = [0]; for (i = 1; i < best.length; i++) idx.push(it < 2 ? idx[i - 1] + Math.max(1, Math.round((best[i].cx - best[i - 1].cx) / pitch)) : Math.round((best[i].cx - best[0].cx) / pitch));
    pitch = fit(best.map(function (s, k) { return { i: idx[k], p: s.cx }; })).m;
  }
  var sw = mode === 'swap', bars = best.map(function (s) {
    var c = s.pick, up = (c.col === 2) !== sw, t = H - c.b0, l = H - c.b1 - 1; if (c.b0 === c.b1) l = t;
    return { x: s.cx, h: H - c.top, l: H - c.bot - 1, o: up ? l : t, c: up ? t : l };
  });
  return { bars: bars, pitch: pitch, bw: bw, slots: bars.length > 1 ? Math.round((bars[bars.length - 1].x - bars[0].x) / pitch) + 1 : bars.length };
}

/* ---------- reading a price file ---------- */
function when(s) {
  s = String(s).trim(); var m;
  if (/^\d{9,13}$/.test(s)) return s.length > 10 ? +s : s * 1000;
  if ((m = s.match(/^(\d{1,2})[-\/ ]([A-Za-z]{3})[a-z]*[-\/ ,]+(\d{2,4})/))) return Date.UTC(+m[3] < 100 ? 2000 + +m[3] : +m[3], 'janfebmaraprmayjunjulaugsepoctnovdec'.indexOf(m[2].toLowerCase()) / 3, +m[1]);
  if ((m = s.match(/^(\d{1,2})[-\/](\d{1,2})[-\/](\d{4})/))) return Date.UTC(+m[3], m[2] - 1, +m[1]);
  return Date.parse(s);
}
function csv(text) {
  var rows = text.replace(/^\uFEFF/, '').split(/\r?\n/).filter(function (l) { return l.trim(); }).map(function (l) {
    var o = [], c = '', q = false; for (var i = 0; i < l.length; i++) { var ch = l[i]; if (ch === '"') q = !q; else if ((ch === ',' || ch === '\t' || ch === ';') && !q) { o.push(c); c = ''; } else c += ch; } o.push(c); return o;
  });
  var hi = -1, col = {};
  for (var r = 0; r < Math.min(rows.length, 15) && hi < 0; r++) {
    col = {}; rows[r].forEach(function (c, i) { c = c.trim().toLowerCase(); [['o', /^open( price)?$/], ['h', /^high( price)?$/], ['l', /^low( price)?$/], ['c', /^close( price)?$|^price$/], ['d', /^(date|time|datetime|timestamp)/]].forEach(function (k) { if (col[k[0]] == null && k[1].test(c)) col[k[0]] = i; }); });
    if (col.o != null && col.h != null && col.l != null && col.c != null) hi = r;
  }
  if (hi < 0) return null;
  function num(s) { return parseFloat(String(s).replace(/[^\d.\-]/g, '')); }
  var b = rows.slice(hi + 1).map(function (w) { return { o: num(w[col.o]), h: num(w[col.h]), l: num(w[col.l]), c: num(w[col.c]), d: col.d == null ? null : when(w[col.d]) }; })
    .filter(function (x) { return x.o > 0 && x.h > 0 && x.l > 0 && x.c > 0 && x.h >= x.l; });
  if (b.length && b.every(function (x) { return x.d != null && !isNaN(x.d); })) b.sort(function (x, y) { return x.d - y.d; }); else b.forEach(function (x) { x.d = null; });
  return b;
}
root.CSEngine = { analyse: analyse, read: read, csv: csv, at: at, names: Object.keys(INFO) };
})(typeof window !== 'undefined' ? window : globalThis);
