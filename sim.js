/* Mikroskopische Einfädelsimulation an einer (versetzten) Fahrstreifensperrung.
   Fahrzeugfolge: Intelligent Driver Model (IDM) mit Reaktionszeit (verzögerte Umsetzung).
   Spurwechsel: MOBIL mit Rechtsfahrgebot; Pflichtwechsel aus gesperrten Spuren mit Lückenannahme.
   Fahrertypen: Reißverschluss (Mehrheit), Früheinfädler, Späteinfädler. Kooperation: jeder Fahrer
   im Zielstreifen lässt höchstens einen Einfädler vor sich (Reißverschluss-Abwechslung). */
(function (root) {
  'use strict';
  const KMH = 1 / 3.6;
  const LANE_KMH = [90, 110, 130];
  const B_MAX = 9;           // physikalische Bremsgrenze in m/s²
  const DEFAULTS = {
    lanes: 3, closed: [2], demand: 3400, truckShare: 0.1, strategy: 'zipper', deviators: 0.15,
    reaction: 0.8, headway: 1.2, zipZone: 200, signDist: 1000, coop: 0.9, seed: 11,
    stagger: 1000,     // Versatz zwischen den Enden der gesperrten Streifen in m (0 = alle an einer Stelle)
    limit: 80,         // Tempolimit in der Baustelle in km/h (0 = keins), mit Geschwindigkeitstrichter
    firstEnd: 3000, after: 1000, dt: 0.1, polite: 0.2, threshold: 0.15, keepRight: 0.25,
  };

  const laneKmh = lane => LANE_KMH[Math.min(lane, LANE_KMH.length - 1)];
  const laneSpeed = lane => laneKmh(lane) * KMH;

  function mulberry(seed) {
    let s = seed >>> 0 || 1;
    return () => {
      s = (s + 0x6D2B79F5) >>> 0;
      let t = s;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  // IDM-Beschleunigung für Fahrzeug veh bei Lücke gap (Heck des Vordermanns bis eigene Front) und Differenzgeschwindigkeit dv.
  function idm(veh, v0, gap, dv) {
    const v = veh.v;
    const free = 1 - Math.pow(v / Math.max(v0, 0.5), 4);
    if (!(gap < 1e8)) return veh.amax * free;
    const sStar = veh.s0 + Math.max(0, v * veh.T + v * dv / (2 * Math.sqrt(veh.amax * veh.b)));
    const g = Math.max(gap, 0.2);
    return veh.amax * (free - (sStar / g) * (sStar / g));
  }

  // Enhanced IDM (Kesting, Treiber, Helbing 2010): mischt IDM mit der Constant-Acceleration-Heuristik,
  // damit ein Fahrer bei einem Einscherer mit ausreichender Lücke nicht überreagiert.
  function eidm(veh, v0, gap, vl, al) {
    const aI = idm(veh, v0, gap, veh.v - vl);
    if (!(gap < 1e8)) return aI;
    const v = veh.v, s = Math.max(gap, 0.2), alEff = Math.min(al, veh.amax), den = vl * vl - 2 * s * alEff;
    const aC = vl * (v - vl) <= -2 * s * alEff && den > 0.01
      ? v * v * alEff / den
      : alEff - (v > vl ? (v - vl) * (v - vl) : 0) / (2 * s);
    if (aI >= aC) return aI;
    return 0.01 * aI + 0.99 * (aC + veh.b * Math.tanh((aI - aC) / veh.b));
  }

  class Sim {
    constructor(options = {}) {
      const p = this.p = Object.assign({}, DEFAULTS, options);
      const n = this.n = p.lanes;
      this.closed = Array.from({length: n}, (_, i) => p.closed.includes(i));
      if (this.closed.every(Boolean)) throw Error('Mindestens ein Fahrstreifen muss offen bleiben.');
      // Versetzte Sperrung: zuerst endet der Streifen, der am weitesten von den durchgehenden entfernt ist
      // (bei Gleichstand der linke), jeder weitere p.stagger Meter später.
      const open = this.closed.map((c, i) => c ? null : i).filter(i => i !== null);
      const dOpen = this.closed.map((c, i) => Math.min(...open.map(o => Math.abs(o - i))));
      this.order = this.closed.map((c, i) => i).filter(i => this.closed[i]).sort((a, b) => dOpen[b] - dOpen[a] || b - a);
      this.end = new Array(n).fill(Infinity);
      this.order.forEach((l, k) => { this.end[l] = p.firstEnd + k * p.stagger; });
      this.firstEnd = p.firstEnd; this.lastEnd = Math.max(...this.order.map(l => this.end[l]));
      this.sites = [...new Set(this.order.map(l => this.end[l]))].sort((a, b) => a - b);
      this.xs = p.firstEnd - p.signDist;   // Ankündigung aller Sperrungen
      this.xc = this.lastEnd;              // letzte Engstelle: hier wird der Durchfluss gezählt
      this.L = this.lastEnd + p.after;
      // dist: Streifen bis zu einem, der später endet; dirs: Richtungen, die dorthin führen
      this.dist = this.end.map((e, i) => isFinite(e) ? Math.min(...this.end.map((e2, j) => e2 > e ? Math.abs(j - i) : Infinity)) : 0);
      this.dirs = this.end.map((e, i) => isFinite(e) ? [-1, 1].filter(d => {
        const j = i + d; return j >= 0 && j < n && (this.end[j] > e || (this.end[j] === e && this.dist[j] < this.dist[i]));
      }) : []);
      // Geschwindigkeitstrichter (z. B. 120 -> 100 -> 80) von 400 m vor der Ankündigung bis 300 m vor der ersten Engstelle
      this.limSteps = [];
      if (p.limit) {
        const speeds = [120, 100, 80, 60].filter(v => v >= p.limit), a = this.xs - 400, b = p.firstEnd - 300;
        speeds.forEach((kmh, i) => this.limSteps.push({x: speeds.length === 1 ? this.xs : a + i * (b - a) / (speeds.length - 1), kmh}));
      }
      this.w = Array.from({length: this.n}, (_, i) => i === 0 ? 0.7 : 1);
      this.wSum = this.w.reduce((a, b) => a + b, 0);
      this.lanes = Array.from({length: this.n}, () => []);
      this.pending = Array.from({length: this.n}, () => []);
      this.arrR = mulberry(p.seed); this.bR = mulberry(p.seed * 31 + 7);
      this.t = 0; this.steps = 0; this.nextId = 1;
      this.nextArr = this.expo(0);
      const cells = Math.ceil(this.L / 50);
      this.heat = {cells, cols: [], sum: new Float64Array(cells), cnt: new Float64Array(cells)};
      this.s = {passed: 0, stoppedPassed: 0, brake3: 0, brake6: 0, conflicts: 0, merges: [], forced: 0,
        bins: [], bin: 0, exits: [], series: [], queue: 0, queues: [], pendingMax: 0};
    }

    expo(from) { return from - Math.log(1 - this.arrR()) * 3600 / Math.max(1, this.p.demand); }
    limitAt(x) {
      let v = Infinity;
      for (const st of this.limSteps) if (x >= st.x) v = st.kmh * KMH;
      return v;
    }
    // Wunschgeschwindigkeit: Spurtempo (90/110/130) bzw. eigene, gedeckelt durch das Tempolimit, das der
    // Fahrer 60 m vor dem Schild schon sieht; jeder hält es unterschiedlich genau ein (comp).
    v0(veh, lane, x = veh.x) { return Math.min(Math.min(veh.vpref, laneSpeed(lane)) * veh.f, this.limitAt(x + 60) * veh.comp); }
    freeTime(veh) {
      const base = veh.vpref * veh.f, xs = [0, ...this.limSteps.map(st => st.x), this.L];
      let t = 0;
      for (let i = 0; i < xs.length - 1; i++) t += (xs[i + 1] - xs[i]) / Math.min(base, this.limitAt(xs[i]) * veh.comp);
      return t;
    }

    makeVehicle(time) {
      const p = this.p, u = Array.from({length: 10}, this.arrR);
      const truck = u[0] < p.truckShare;
      let lane = 0;
      if (!truck) { let acc = u[1] * this.wSum; while (lane < this.n - 1 && (acc -= this.w[lane]) > 0) lane++; }
      let driver = 'zipper';
      if (p.strategy === 'early' && u[2] < p.deviators) driver = 'early';
      if (p.strategy === 'late' && u[2] < p.deviators) driver = 'late';
      const vpref = truck ? 25 : laneSpeed(Math.min(lane + (u[7] < 0.15 ? 1 : 0), this.n - 1));
      const tau = p.reaction * (0.75 + 0.5 * u[6]);
      return {
        id: this.nextId++, lane, x: 0, px: 0, v: 0, a: 0, aT: 0, aNext: 0, truck, driver, vpref,
        len: truck ? 16.5 : 4.5, s0: truck ? 3 : 2, f: truck ? 0.97 + 0.03 * u[3] : 0.94 + 0.12 * u[3],
        T: p.headway * (truck ? 1.25 : 1) * (0.8 + 0.4 * u[4]),
        amax: truck ? 0.6 : 1.2 + 0.6 * u[5], b: driver === 'late' ? 3.5 : truck ? 1.6 : 2.0,
        tau, aHold: 0, nextDec: time + tau * u[8],
        comp: truck ? 1 + 0.06 * u[9] : driver === 'late' ? 1.05 + 0.15 * u[9] : 0.97 + 0.18 * u[9],
        arr: time, earlyOff: 30 + 200 * u[8], cool: 0, lcFrom: lane, lcT: 99, wait: 0,
        wants: false, tgt: null, vT: null, yieldTo: null, yieldedAt: -1e9, coopDec: null,
        stopped: false, b3: false, b6: false, v0e: 0,
      };
    }

    // Index des ersten Fahrzeugs (Array absteigend nach x) mit x < x0
    idxBehind(arr, x0) {
      let lo = 0, hi = arr.length;
      while (lo < hi) { const m = (lo + hi) >> 1; if (arr[m].x >= x0) lo = m + 1; else hi = m; }
      return lo;
    }
    neighbors(lane, x0, self) {
      const arr = this.lanes[lane], i = this.idxBehind(arr, x0);
      let ln = arr[i - 1], fn = arr[i];
      if (ln === self) ln = arr[i - 2];
      if (fn === self) fn = arr[i + 1];
      return {ln, fn};
    }

    regionStart(veh) {
      const k = this.dist[veh.lane], e = this.end[veh.lane];
      if (veh.driver === 'early') return Math.min(this.xs + veh.earlyOff, e - this.p.zipZone * k);
      // Späteinfädler: bis kurz vor das Ende, bei Tempo aber ein paar Sekunden vorher (sonst müsste jeder anhalten).
      if (veh.driver === 'late') return e - Math.max(40, 4 * veh.v) * k;
      return e - this.p.zipZone * k;
    }
    // Reißverschlusspunkt: bei fließendem Zielstreifen (ab ~54 km/h) die ganze Zone, im Stau nur die
    // letzten 60 m je zu querendem Streifen (StVO §7 Abs. 4: „unmittelbar vor Beginn der Verengung“).
    // Davor nehmen Reißverschluss-Fahrer nur bequeme Lücken und bitten nicht um Platz.
    atZipPoint(veh) {
      const k = this.dist[veh.lane], vT = veh.vT ?? 30, f = Math.max(0, Math.min(1, (vT - 5) / 10));
      return this.end[veh.lane] - veh.x <= 60 * k + Math.max(0, this.p.zipZone - 60) * k * f;
    }
    chooseTarget(veh) {
      const dirs = this.dirs[veh.lane];
      if (dirs.length === 1) return veh.lane + dirs[0];
      const count = l => this.lanes[l].filter(o => Math.abs(o.x - veh.x) < 150).length;
      return count(veh.lane + 1) < count(veh.lane - 1) ? veh.lane + 1 : veh.lane - 1;
    }

    effV0(veh) {
      let v0 = this.v0(veh, veh.lane);
      veh.wants = false;
      if (this.closed[veh.lane] && veh.x >= this.xs && veh.x >= this.regionStart(veh)) {
        veh.wants = true;
        if (veh.tgt === null || !this.dirs[veh.lane].includes(veh.tgt - veh.lane)) veh.tgt = this.chooseTarget(veh);
        if (veh.driver !== 'late') {
          const {ln, fn} = this.neighbors(veh.tgt, veh.x);
          const near = [ln, fn].filter(o => o && Math.abs(o.x - veh.x) < 80);
          const vT = veh.vT = near.length ? near.reduce((s, o) => s + o.v, 0) / near.length : this.v0(veh, veh.tgt);
          v0 = Math.min(v0, Math.max(vT + (veh.driver === 'early' ? 1 : 3), 3));
        }
      }
      return v0;
    }

    // Kooperation: der erste geeignete Fahrer hinter einem Einfädler im Zielstreifen öffnet eine Lücke.
    cooperation() {
      const p = this.p;
      for (const arr of this.lanes) for (const veh of arr) veh.yieldTo = null;
      for (let l = 0; l < this.n; l++) {
        if (!this.closed[l]) continue;
        for (const m of this.lanes[l]) {
          if (!m.wants || m.tgt === null) continue;
          const pCoop = m.driver === 'late' ? p.coop * 0.6 : this.atZipPoint(m) ? p.coop : p.coop * 0.3;
          const arr = this.lanes[m.tgt];
          for (let j = this.idxBehind(arr, m.x), k = 0; k < 3 && j < arr.length; j++, k++) {
            const f = arr[j];
            if (m.x - f.x > 80) break;
            // Nur wer noch hinter dem Heck des Einfädlers ist, kann eine Lücke öffnen; wer daneben fährt, fährt vorbei.
            if (f.x > m.x - m.len - 0.5 || f.yieldTo || f.x - f.yieldedAt < 300) continue;
            m.coopDec ??= new Map();
            if (!m.coopDec.has(f.id)) m.coopDec.set(f.id, this.bR() < pCoop);
            if (m.coopDec.get(f.id)) { f.yieldTo = m; break; }
          }
        }
      }
    }

    accelerations() {
      for (let l = 0; l < this.n; l++) {
        const arr = this.lanes[l], closed = this.closed[l];
        for (let i = 0; i < arr.length; i++) {
          const veh = arr[i], lead = arr[i - 1];
          const v0 = veh.v0e = this.effV0(veh);
          let gap = Infinity, dv = 0, lv = 0, la = 0;
          if (lead) { gap = lead.x - lead.len - veh.x; dv = veh.v - lead.v; lv = lead.v; la = lead.a; }
          // Vorausschau: der Fahrer schätzt die Lücke für die Mitte seines Reaktionsintervalls.
          const ant = veh.tau * 0.5;
          let a = eidm(veh, v0, gap - ant * dv, lv, la);
          let sGap = gap, sLv = lead ? lead.v : 0, sLa = lead ? lead.a : 0;
          if (closed && veh.x < this.end[l]) {
            const dEnd = this.end[l] - veh.x - 0.5;
            if (dEnd < gap && (veh.driver !== 'late' || dEnd < 150)) a = Math.min(a, eidm(veh, v0, dEnd - ant * veh.v, 0, 0));
            if (dEnd < sGap) { sGap = dEnd; sLv = 0; sLa = 0; }
          }
          const m = veh.yieldTo;
          if (m) a = Math.min(a, Math.max(eidm(veh, v0, Math.max(m.x - m.len - veh.x, 0.5), m.v, m.a), -3.5));
          // Lückenausrichtung: wer einfädeln will (nicht die Späteinfädler), ordnet sich im Rollen
          // hinter dem künftigen Vordermann im Zielstreifen ein, statt bis zum Spurende vorzufahren.
          if (veh.wants && veh.tgt !== null && (veh.driver === 'early' || (veh.driver === 'zipper' && this.atZipPoint(veh)))) {
            const {ln} = this.neighbors(veh.tgt, veh.x);
            if (ln && ln.x - veh.x < 40) {
              const g = ln.x - ln.len - veh.x;
              if (g < veh.s0 + veh.v * veh.T) a = Math.min(a, Math.max(eidm(veh, v0, Math.max(g, 0.5), ln.v, ln.a), -2.5));
            }
          }
          veh.aT = a;
          // Reaktionszeit als Entscheidungszeitpunkte: der Fahrer hält seine Beschleunigung eine
          // Reaktionszeit lang (aus dem Stand länger). Droht ein Auffahren, reagiert er sofort (Schreckbremsung).
          const need = this.needed(veh, sGap, sLv, sLa);
          if (this.t >= veh.nextDec || need > 4) {
            veh.aHold = a;
            veh.nextDec = this.t + veh.tau * (veh.v < 0.5 ? 1.5 : 1);
          }
          let applied = veh.aHold;
          if (need > 4) applied = Math.min(applied, -Math.min(B_MAX, need * 1.15));
          veh.aNext = Math.max(-B_MAX, Math.min(veh.amax, applied));
        }
      }
    }
    needed(veh, gap, lv, la) {
      const g = gap - 0.5, v = veh.v;
      if (!(g < 1e8)) return 0;
      if (g <= 0) return v > lv ? B_MAX : 0;
      if (la < -0.5) return v * v / (2 * (g + lv * lv / (2 * -la)));
      const dv = v - lv;
      return dv > 0 ? dv * dv / (2 * g) : 0;
    }

    acceptance(veh) {
      // Reißverschluss-Fahrer nehmen in der Zone nur bequeme Lücken, am Reißverschlusspunkt auch knappere.
      const base = veh.driver === 'late' ? 3 : veh.driver === 'early' ? 2 : this.atZipPoint(veh) ? 2.5 : 1.2;
      const cap = veh.driver === 'late' ? 7.5 : 4.5;
      const dEnd = this.end[veh.lane] - veh.x;
      let b = base + Math.max(0, (60 - dEnd) / 60);
      if (veh.v < 1 && dEnd < 40) b += veh.wait * (veh.driver === 'late' ? 1.5 : 0.6);
      return Math.min(cap, b);
    }

    laneChanges() {
      const due = this.steps % 10, all = [];
      for (const arr of this.lanes) for (const veh of arr) all.push(veh);
      for (const veh of all) {
        if (veh.cool > 0) continue;
        if (this.closed[veh.lane] && veh.wants) this.tryMerge(veh);
        else if (veh.id % 10 === due) this.tryDiscretionary(veh);
      }
    }

    tryMerge(veh) {
      const bAcc = this.acceptance(veh);
      let best = null;
      for (const d of this.dirs[veh.lane]) {
        const T = veh.lane + d, {ln, fn} = this.neighbors(T, veh.x);
        const gF = ln ? ln.x - ln.len - veh.x : Infinity, gR = fn ? veh.x - veh.len - fn.x : Infinity;
        const tg = bAcc > 4 ? 0.15 : 0.3;   // Mindestzeitlücke; beim Hineindrängen kleiner
        if (gF < 1 + tg * veh.v || gR < 1 + tg * (fn ? fn.v : 0)) continue;
        const aSelf = eidm(veh, this.v0(veh, T), gF, ln ? ln.v : 0, ln ? ln.a : 0);
        if (aSelf < -bAcc - 1) continue;
        const aF = fn ? eidm(fn, fn.v0e || this.v0(fn, T), gR, veh.v, veh.a) : 0;
        if (aF < -bAcc) continue;
        const score = aF + aSelf + (T === veh.tgt ? 0.5 : 0);
        if (!best || score > best.score) best = {T, score, fn, aF};
      }
      if (best) this.changeLane(veh, best.T, {merge: true, fn: best.fn, aF: best.aF});
    }

    allowed(veh, T) {
      if (T < 0 || T >= this.n) return false;
      if (!this.closed[T]) return true;
      return veh.x < this.xs;   // vor der Ankündigung ist die Sperrung noch unbekannt
    }

    mobil(veh, T) {
      const {ln, fn} = this.neighbors(T, veh.x);
      const gF = ln ? ln.x - ln.len - veh.x : Infinity, gR = fn ? veh.x - veh.len - fn.x : Infinity;
      if (gF < veh.s0 + 0.5 * veh.v || gR < 2 + 0.5 * (fn ? fn.v : 0)) return null;
      const aNew = eidm(veh, this.v0(veh, T), gF, ln ? ln.v : 0, ln ? ln.a : 0);
      const fnNew = fn ? eidm(fn, fn.v0e || this.v0(fn, T), gR, veh.v, veh.a) : 0;
      if (fnNew < -2) return null;
      const own = this.lanes[veh.lane], i = own.indexOf(veh), of = own[i + 1], ol = own[i - 1];
      let dOf = 0;
      if (of) dOf = (ol ? eidm(of, of.v0e, ol.x - ol.len - of.x, ol.v, ol.a) : idm(of, of.v0e, Infinity, 0)) - of.aT;
      return aNew - veh.aT + this.p.polite * ((fnNew - (fn ? fn.aT : 0)) + dOf);
    }

    tryDiscretionary(veh) {
      const p = this.p;
      if (this.closed[veh.lane] && veh.x >= this.xs) return;   // bleibt bis zur eigenen Einfädelzone
      // Späteinfädler nutzen einen freieren Sperrstreifen, um an der Schlange vorbeizufahren.
      if (veh.driver === 'late' && !veh.truck && veh.x >= this.xs) {
        for (const d of [1, -1]) {
          const T = veh.lane + d;
          if (T < 0 || T >= this.n || !this.closed[T] || veh.x > this.end[T] - 250) continue;
          const ahead = this.lanes[T].filter(o => o.x > veh.x && o.x - veh.x < 150);
          const vAhead = ahead.length ? ahead.reduce((s, o) => s + o.v, 0) / ahead.length : this.v0(veh, T);
          if (vAhead < veh.v + 4 || veh.v > 0.8 * veh.v0e) continue;
          const {ln, fn} = this.neighbors(T, veh.x);
          if (ln && ln.x - ln.len - veh.x < veh.s0 + 0.5 * veh.v) continue;
          if (fn && (veh.x - veh.len - fn.x < 2 + 0.5 * fn.v || eidm(fn, fn.v0e, veh.x - veh.len - fn.x, veh.v, veh.a) < -2.5)) continue;
          this.changeLane(veh, T, {});
          return;
        }
      }
      let best = null;
      for (const d of veh.truck ? [-1] : [-1, 1]) {
        const T = veh.lane + d;
        if (!this.allowed(veh, T)) continue;
        const inc = this.mobil(veh, T);
        if (inc === null) continue;
        const need = p.threshold + (d > 0 ? p.keepRight : -p.keepRight);
        if (inc > need && (!best || inc - need > best.margin)) best = {T, margin: inc - need};
      }
      if (best) this.changeLane(veh, best.T, {});
    }

    changeLane(veh, T, info) {
      const from = veh.lane, own = this.lanes[from];
      own.splice(own.indexOf(veh), 1);
      const arr = this.lanes[T];
      arr.splice(this.idxBehind(arr, veh.x), 0, veh);
      veh.lane = T; veh.lcFrom = from; veh.lcT = 0; veh.cool = this.closed[T] ? 1.5 : 3;
      veh.tgt = null; veh.wait = 0;
      if (info.merge) {
        if (info.fn && info.fn.yieldTo === veh) info.fn.yieldedAt = info.fn.x;
        if (this.end[T] > this.end[from]) {   // echter Einfädelvorgang an der Engstelle des eigenen Streifens
          const forced = info.aF < -3;
          if (forced) this.s.forced++;
          this.s.merges.push({d: this.end[from] - veh.x, lane: from, site: this.sites.indexOf(this.end[from]), driver: veh.driver, forced, t: this.t});
          if (this.s.merges.length > 600) this.s.merges.shift();
        }
      }
    }

    integrate() {
      const dt = this.p.dt, s = this.s, xc = this.xc;
      for (let l = 0; l < this.n; l++) {
        const arr = this.lanes[l], e = this.end[l];
        for (const veh of arr) {
          const a = veh.aNext, v = veh.v;
          let vn = v + a * dt, dx;
          if (vn < 0) { dx = a < 0 ? -v * v / (2 * a) : 0; vn = 0; } else dx = v * dt + 0.5 * a * dt * dt;
          veh.px = veh.x; veh.x += dx; veh.v = vn; veh.a = a;
          veh.cool -= dt; veh.lcT += dt;
          if (veh.x > e - 0.05) { veh.x = e - 0.05; veh.v = 0; s.conflicts++; }
          if (a < -3 && !veh.b3) { veh.b3 = true; s.brake3++; }
          if (a < -6 && !veh.b6) { veh.b6 = true; s.brake6++; }
          if (a > -1) veh.b3 = veh.b6 = false;
          if (vn < 0.3) veh.stopped = true;
          if (veh.v < 1 && e - veh.x < 40) veh.wait += dt;
          if (veh.px < xc && veh.x >= xc) { s.passed++; s.bin++; if (veh.stopped) s.stoppedPassed++; }
        }
        // Kein Überlappen in derselben Spur (zählt als Konflikt, sollte praktisch nie greifen)
        for (let i = 1; i < arr.length; i++) {
          const lead = arr[i - 1], veh = arr[i], max = lead.x - lead.len - 0.2;
          if (veh.x > max) { veh.x = max; veh.v = Math.min(veh.v, lead.v); s.conflicts++; }
        }
        while (arr.length && arr[0].x > this.L) {
          const veh = arr.shift(), tt = this.t - veh.arr;
          s.exits.push({t: this.t, tt, delay: tt - this.freeTime(veh)});
        }
      }
      if (s.exits.length && s.exits[0].t < this.t - 600) s.exits.splice(0, s.exits.findIndex(e => e.t >= this.t - 600));
    }

    spawn() {
      while (this.nextArr <= this.t) {
        const veh = this.makeVehicle(this.nextArr);
        this.pending[veh.lane].push(veh);
        this.nextArr = this.expo(this.nextArr);
      }
      let waiting = 0;
      for (let l = 0; l < this.n; l++) {
        const q = this.pending[l], arr = this.lanes[l];
        if (q.length) {
          const veh = q[0], lead = arr[arr.length - 1];
          const gap = lead ? lead.x - lead.len : Infinity, v0 = this.v0(veh, l);
          const v = Math.min(v0, lead ? lead.v : v0);
          // Einspeisen erst bei Gleichgewichtsabstand für die Einfahrgeschwindigkeit, sonst wartet das Fahrzeug davor.
          if (gap > veh.s0 + v * veh.T && (!lead || eidm(veh, v0, gap, lead.v, lead.a) > -1)) {
            q.shift(); veh.v = v; veh.v0e = v0; arr.push(veh);
          }
        }
        waiting += q.length;
      }
      this.waiting = waiting;
      this.s.pendingMax = Math.max(this.s.pendingMax, waiting);
    }

    sortLanes() {
      for (const arr of this.lanes) for (let i = 1; i < arr.length; i++) {
        const veh = arr[i]; let j = i - 1;
        while (j >= 0 && arr[j].x < veh.x) { arr[j + 1] = arr[j]; j--; }
        arr[j + 1] = veh;
      }
    }

    sample() {
      const h = this.heat, s = this.s, st = this.steps;
      if (st % 5 === 0) for (const arr of this.lanes) for (const veh of arr) {
        const c = Math.min(h.cells - 1, Math.floor(veh.x / 50)); h.sum[c] += veh.v; h.cnt[c]++;
      }
      if (st % 100 === 0) {   // alle 10 s
        h.cols.push(Array.from(h.sum, (v, i) => h.cnt[i] ? v / h.cnt[i] : -1));
        if (h.cols.length > 120) h.cols.shift();
        h.sum.fill(0); h.cnt.fill(0);
        s.bins.push(s.bin); s.bin = 0;
        if (s.bins.length > 360) s.bins.shift();
      }
      if (st % 50 === 0) s.queue = this.queueLength();
      if (st % 300 === 0) {
        const m = this.metrics();
        s.series.push({t: this.t, q: m.flow, queue: m.queue, tt: m.tt});
        if (s.series.length > 240) s.series.shift();
      }
    }

    // Staulänge: von jeder Engstelle stromaufwärts zusammenhängende Zellen unter 40 km/h; gemeldet wird die längste.
    queueLength() {
      const cell = 50, nC = Math.ceil(this.lastEnd / cell), sum = new Float64Array(nC), cnt = new Float64Array(nC);
      for (const arr of this.lanes) for (const veh of arr) if (veh.x < this.lastEnd) {
        const c = Math.floor(veh.x / cell); sum[c] += veh.v; cnt[c]++;
      }
      let best = 0;
      this.s.queues = this.sites.map(e => {
        const c0 = Math.ceil(e / cell) - 1;
        let tail = null, misses = 0;
        for (let c = c0; c >= 0; c--) {
          const jam = cnt[c] > 0 && sum[c] / cnt[c] < 40 * KMH;
          if (jam) { tail = c; misses = 0; continue; }
          if (tail === null) { if (c < c0 - 3) break; continue; }
          if (++misses > 3) break;
        }
        const q = tail === null ? 0 : e - tail * cell;
        best = Math.max(best, q);
        return q;
      });
      return best;
    }

    metrics() {
      const s = this.s, recent = s.bins.slice(-30), win = Math.max(1, recent.length) * 10;
      const ex = s.exits.filter(e => e.t >= this.t - 300);
      const mean = (list, k) => list.length ? list.reduce((a, e) => a + e[k], 0) / list.length : null;
      let onRoad = 0; for (const arr of this.lanes) onRoad += arr.length;
      return {
        t: this.t, flow: recent.reduce((a, b) => a + b, 0) * 3600 / win, queue: s.queue, waiting: this.waiting || 0,
        tt: mean(ex, 'tt'), delay: mean(ex, 'delay'), passed: s.passed,
        stops: s.passed ? s.stoppedPassed / s.passed : 0,
        brake3: s.passed ? s.brake3 / s.passed * 1000 : 0, brake6: s.passed ? s.brake6 / s.passed * 1000 : 0,
        forced: s.forced, conflicts: s.conflicts, onRoad,
      };
    }

    step() {
      this.t += this.p.dt; this.steps++;
      this.spawn();
      this.sortLanes();
      this.cooperation();
      this.accelerations();
      this.laneChanges();
      this.integrate();
      this.sample();
    }
    run(seconds) { const n = Math.round(seconds / this.p.dt); for (let i = 0; i < n; i++) this.step(); }
  }

  const api = {Sim, DEFAULTS, LANE_KMH, laneKmh, KMH, STRATEGIES: ['zipper', 'early', 'late']};
  if (typeof module === 'object' && module.exports) module.exports = api; else root.MergeSim = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
