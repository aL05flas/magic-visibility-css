# -*- coding: utf-8 -*-
"""
Раунд 12: групповой слой Поливов — численная валидация Части IX (physical.lean).

Модель (в точности Lean-определения Части VIII/IX):
  natdot(a,b) = wt(a&b);  natdot3(v,x,k) = wt(v&x&k);
  g_v(x)      = omega^{wt(v&x) mod 8},  omega = exp(i*pi/4);
  Psi_v(x)    = g_v(x)*[x in K];
  (P(u,w) f)(y) = i^{wt(u&w)} * (-1)^{wt(w&(y XOR u))} * f(y XOR u).

Проверяем (Т12.1-Т12.4, physical.lean Часть IX, AXLE 0/0):
  0. Т12.4 (композиция): P(u,w) o P(u',w') = (-1)^{E+SG} * i^{E+F} * P(u+u', w+w'),
     E = wt(u&w'), F = wt(u'&w),
     SG = wt(u&u'&w)+wt(u&u'&w')+wt(u&w&w')+wt(u'&w&w')   [чистый Python];
     Т12.1 (инволюция): P(u,w)^2 = Id                                    [чистый Python].
  1. Т12.1 массово (векторизовано, int64-безопасно): P^2 = Id на случайных f.
  2. S_v = {(u,w): u in K, P(u,w) psi_v = lambda*psi_v, lambda != 0} — ПОДГРУППА
     (замыкание: (u,w),(u',w') in S_v => (u^u', w^w') in S_v; содержит (0,0)).
  3. Т12.3: lambda^2 = 1 для всех (u,w) in S_v.
  4. Т12.2 + Т12.4: lambda(u,w)*lambda(u',w') == phase(u,u',w,w')*lambda(u^u', w^w')
     для всех пар из S_v — фаза композиции на собственных векторах.
  5. |S_v| in {0} U {2^k};  |S_v| = 2^n <=> (S)  [перекрёстно с C27/conj10 critS].
  6. Санити: целочисленный критерий раунда 11 <=> P(u,w)psi_v = lambda*psi_v (float).

Критерий membership (раунд 11, точная целочисленная арифметика): для u in K
     P(u,w) psi_v = lambda*psi_v  <=>  forall y in K: 2*wt(y&(v&u)) = 4*(w*y) (mod 8),
решения w по фиксированному u — смежный класс K^perp (если (S)_u разрешимо).
"""
import time

import numpy as np

from css_core import CSS, popcount_vec
from real_codes import code_steane, code_shor, gf2_nullspace
from sweep5 import span_set
from conj10_wigner import critS, basis_coords, counterexample_n9
from conj11_pauli import Su_data, Su_linear, find_s

OMEGA = np.exp(1j * np.pi / 4)
TOL = 1e-9


def pc(x):
    return bin(int(x) & ((1 << 64) - 1)).count("1")


# ---------------------------------------------------------------- Часть 0 ----
def part0_composition_pure():
    """Т12.4 + Т12.1 на чистом Python (без numpy): 5000 композиций + 300 инволюций."""
    print("=" * 72)
    print("ЧАСТЬ 0. Т12.4 (фаза композиции) и Т12.1 (инволюция) — чистый Python")
    print("=" * 72)
    rng = np.random.default_rng(7)
    n, N = 9, 512
    idx = list(range(N))
    f = [complex(a, b) for a, b in rng.uniform(-1, 1, size=(N, 2))]

    def P(uu, ww, g):
        ph = 1j ** pc(uu & ww)
        return [ph * (1 - 2 * (pc(ww & (y ^ uu)) % 2)) * g[y ^ uu] for y in idx]

    bad_inv = 0
    for _ in range(300):
        u = int(rng.integers(N)); w = int(rng.integers(N))
        g2 = P(u, w, P(u, w, f))
        if max(abs(g2[y] - f[y]) for y in idx) > TOL:
            bad_inv += 1
    print(f"Т12.1  P^2=Id: 300 прогонов, нарушений: {bad_inv}")

    bad_ydep = bad_phase = tested = 0
    for _ in range(5000):
        u = int(rng.integers(N)); up = int(rng.integers(N))
        w = int(rng.integers(N)); wp = int(rng.integers(N))
        L = P(u, w, P(up, wp, f))
        R = P(u ^ up, w ^ wp, f)
        r0 = None
        ok = True
        for y in idx:
            if abs(R[y]) < 1e-12:
                if abs(L[y]) > 1e-12:
                    ok = False
                    break
            else:
                r = L[y] / R[y]
                if r0 is None:
                    r0 = r
                elif abs(r - r0) > TOL:
                    ok = False
                    break
        if not ok or r0 is None:
            bad_ydep += 1
            continue
        tested += 1
        E = pc(u & wp); F = pc(up & w)
        SG = pc(u & up & w) + pc(u & up & wp) + pc(u & w & wp) + pc(up & w & wp)
        c = ((-1) ** ((E + SG) % 2)) * (1j ** ((E + F) % 4))
        if abs(r0 - c) > TOL:
            bad_phase += 1
    print(f"Т12.4  композиция: {tested} тестов, y-зависимостей: {bad_ydep}, "
          f"несовпадений фазы: {bad_phase}")
    return bad_inv + bad_ydep + bad_phase


# ---------------------------------------------------------------- Часть 1 ----
def pauli_apply(n, u, w, psi):
    """(P(u,w) psi)[y] = i^{u.w} * (-1)^{w.(y^u)} * psi[y^u]  (векторизовано)."""
    idx = np.arange(1 << n, dtype=np.int64)
    yu = idx ^ int(u)
    sign = 1 - 2 * (popcount_vec(yu & int(w)) % 2)
    return (1j ** pc(int(u) & int(w))) * sign * psi[yu]


def part1_involutive(codes):
    """Т12.1 массово: P(u,w)^2 = Id на случайных комплексных f."""
    print("=" * 72)
    print("ЧАСТЬ 1. Т12.1 массово: P(u,w)^2 = Id (векторизовано, случайные f)")
    print("=" * 72)
    rng = np.random.default_rng(12)
    total_bad = 0
    for name, c, n_pairs in codes:
        n = c.n
        N = 1 << n
        f = rng.normal(size=N) + 1j * rng.normal(size=N)
        Kidx = c.Kidx
        bad = 0
        tested = 0
        pairs = [(int(u), int(rng.integers(N))) for u in Kidx for _ in range(n_pairs // max(len(Kidx), 1) + 1)]
        pairs += [(int(rng.integers(N)), int(rng.integers(N))) for _ in range(n_pairs)]
        for u, w in pairs:
            g2 = pauli_apply(n, u, w, pauli_apply(n, u, w, f))
            if np.max(np.abs(g2 - f)) > TOL:
                bad += 1
            tested += 1
        print(f"  {name}: {tested} пар (u,w), нарушений P^2=Id: {bad}")
        total_bad += bad
    return total_bad


# ------------------------------------------------------------- helpers B ----
def kperp(n, Kidx):
    """K^perp = {w: w.y = 0 для всех y in K} — ВСЯ группа (разворот базиса)."""
    basis = gf2_nullspace(sorted(int(k) for k in Kidx), n)
    elems = [0]
    for b in basis:
        elems += [e ^ int(b) for e in elems]
    return elems


def build_S_v(c, basis_rows, CT, v, kperp_arr):
    """S_v = {(u,w): u in K, P(u,w)psi_v = lambda*psi_v, lambda != 0}
    через точный критерий раунда 11. Возвращает (us, ws, lam)."""
    n = c.n
    us, ws, lam = [], [], []
    for u in c.Kidx:
        u = int(u)
        ok, T, chi = Su_linear(c, basis_rows, CT, v, u)
        if not ok:
            continue
        w0 = int(find_s(c, basis_rows, chi, n))
        for kw in kperp_arr:
            w = w0 ^ int(kw)
            # lambda = P(psi)(0)/psi(0) = i^{u.w} * (-1)^{w.u} * g_v(u), psi(0)=1
            l = (1j ** pc(u & w)) * ((-1) ** pc(w & u)) * OMEGA ** (pc(v & u) % 8)
            us.append(u)
            ws.append(w)
            lam.append(l)
    return np.array(us, dtype=np.int64), np.array(ws, dtype=np.int64), np.array(lam)


def phase_composition(u, up, w, wp):
    """(-1)^{E+SG} * i^{E+F} — фаза Т12.4 (векторизовано)."""
    E = popcount_vec(u & wp)
    F = popcount_vec(up & w)
    SG = (popcount_vec(u & up & w) + popcount_vec(u & up & wp)
          + popcount_vec(u & w & wp) + popcount_vec(up & w & wp))
    neg = 1 - 2 * ((E + SG) % 2)
    ii = np.array([1, 1j, -1, -1j])[(E + F) % 4]
    return neg * ii


def part2_group(name, c, vs, sample_cap=2048):
    """Части 2-5 для одного кода. При |S_v| > sample_cap — замыкание/мультипликативность
    на случайной выборке 200000 пар (иначе полный перебор s^2)."""
    n = c.n
    N = 1 << n
    basis_rows, C = basis_coords(c.Kidx)
    CT = C.T
    kperp_arr = np.array(sorted(int(x) for x in kperp(n, c.Kidx)), dtype=np.int64)
    rZ = len(kperp_arr).bit_length() - 1 if len(kperp_arr) else 0
    bad_closure = bad_lam2 = bad_mul = bad_count = bad_pow2 = 0
    n_v = n_group = 0
    rng = np.random.default_rng(5150)
    vs = list(vs)
    t0 = time.time()
    for v in vs:
        v = int(v)
        us, ws, lam = build_S_v(c, basis_rows, CT, v, kperp_arr)
        s = len(us)
        # 5: |S_v| in {0} U {2^k}; |S_v| = 2^n <=> (S)
        Sv = critS_from_cache(c, basis_rows, CT, v)
        if s > 0 and (s & (s - 1)) != 0:
            bad_pow2 += 1
        if (s == (1 << n)) != Sv:
            bad_count += 1
        if s == (1 << n):
            n_v += 1
        if s == 0:
            continue
        # (0,0) in S_v
        if not bool(((us == 0) & (ws == 0)).any()):
            bad_closure += 1
        # 3: lambda^2 = 1 (все элементы)
        if np.max(np.abs(lam * lam - 1)) > TOL:
            bad_lam2 += 1
        if s < 2:
            continue
        n_group += 1
        if 2 * n <= 20:
            lut = np.full(1 << (2 * n), np.nan + 0j, dtype=np.complex128)
            lut[(us << n) | ws] = lam
        else:
            lut = {}
            for u_, w_, l_ in zip(us.tolist(), ws.tolist(), lam.tolist()):
                lut[(u_ << n) | w_] = l_
        if s <= sample_cap:
            U = us[:, None] ^ us[None, :]
            W = ws[:, None] ^ ws[None, :]
            keys = (U.ravel() << n) | W.ravel()
            prod = (lam[:, None] * lam[None, :]).ravel()
            ph = phase_composition(us[:, None], us[None, :], ws[:, None], ws[None, :]).ravel()
            if isinstance(lut, np.ndarray):
                tgt = lut[keys]
                close = ~np.isnan(tgt.real)
            else:
                close = np.array([int(k) in lut for k in keys.tolist()])
                tgt = np.array([lut[int(k)] for k in keys.tolist() if int(k) in lut])
                prod, ph = prod[close], ph[close]
        else:
            ii = rng.integers(0, s, size=200000)
            jj = rng.integers(0, s, size=200000)
            Uf = us[ii] ^ us[jj]
            Wf = ws[ii] ^ ws[jj]
            keys = (Uf << n) | Wf
            prod = lam[ii] * lam[jj]
            ph = phase_composition(us[ii], us[jj], ws[ii], ws[jj])
            if isinstance(lut, np.ndarray):
                tgt = lut[keys]
                close = ~np.isnan(tgt.real)
                prod, ph = prod[close], ph[close]
                tgt = tgt[close]
            else:
                close = np.array([int(k) in lut for k in keys.tolist()])
                tgt = np.array([lut[int(k)] for k in keys.tolist() if int(k) in lut])
                prod, ph = prod[close], ph[close]
        # 2: замыкание
        if not bool(close.all()):
            bad_closure += 1
        # 4: мультипликативность lambda через фазу Т12.4
        if len(tgt) and np.max(np.abs(prod - ph * tgt)) > TOL:
            bad_mul += 1
    dt = time.time() - t0
    print(f"  {name}: v={len(vs)}, r_Z={rZ}, |K|={len(c.Kidx)}; "
          f"|S_v|=2^n: {n_v}; замыкание нарушено: {bad_closure}; "
          f"lambda^2!=1: {bad_lam2}; lambda-мультипликативность: {bad_mul}; "
          f"|S_v|=2^n<=>(S): {bad_count}; |S_v| не степень 2: {bad_pow2} [{dt:.1f} с]", flush=True)
    return bad_closure + bad_lam2 + bad_mul + bad_count + bad_pow2


_CRITS = {}


def critS_from_cache(c, basis_rows, CT, v):
    key = (id(c), v)
    if key not in _CRITS:
        _CRITS[key] = critS_from_parts(c, basis_rows, CT, v)
    return _CRITS[key]


def critS_from_parts(c, basis_rows, CT, v):
    """Критерий (S) для одного v (логика conj10_wigner.critS, без WignerCalc)."""
    Kidx = c.Kidx
    T = popcount_vec((v & Kidx)[:, None] & Kidx[None, :])
    even = ((T % 2) == 0).all(axis=1)
    Gm = (T >> 1) & 1
    PRED = (Gm[:, basis_rows] @ CT) % 2
    lin = (PRED == Gm).all(axis=1)
    return bool((even & lin).all())


# ---------------------------------------------------------------- Часть 6 ----
def part6_sanity(c, v, n_samples=100):
    """Санити: критерий раунда 11 <=> float-проверка P(u,w)psi = lambda*psi."""
    n = c.n
    N = 1 << n
    basis_rows, C = basis_coords(c.Kidx)
    CT = C.T
    kperp_arr = np.array(sorted(int(x) for x in kperp(n, c.Kidx)), dtype=np.int64)
    idx = np.arange(N, dtype=np.int64)
    psi = np.zeros(N, dtype=np.complex128)
    g = OMEGA ** (popcount_vec(idx & v) % 8)
    psi[c.Kidx] = g[c.Kidx]
    rng = np.random.default_rng(99)
    us, ws, lam = build_S_v(c, basis_rows, CT, v, kperp_arr)
    bad = 0
    if len(us):
        for _ in range(n_samples):
            j = int(rng.integers(len(us)))
            u, w, l = int(us[j]), int(ws[j]), lam[j]
            lhs = pauli_apply(n, u, w, psi)
            if np.max(np.abs(lhs - l * psi)) > 1e-7:
                bad += 1
    return bad


if __name__ == "__main__":
    print("РАУНД 12: групповой слой Поливов — conj12_group.py", flush=True)
    bad_total = 0

    bad_total += part0_composition_pure()
    print(flush=True)

    c9 = counterexample_n9()
    steane = code_steane()
    iceberg = CSS(4, [0b1111], [0b1111], "[[4,2,2]] iceberg")
    c2 = CSS(2, [], [0b11], "[[2,1]]")

    bad_total += part1_involutive([
        ("n=9 контрпример", c9, 400),
        ("Steane", steane, 400),
        ("iceberg", iceberg, 200),
    ])
    print(flush=True)

    print("=" * 72)
    print("ЧАСТИ 2-5. S_v — подгруппа; lambda^2=1; lambda-мультипликативность (Т12.2+Т12.4);")
    print("|S_v| = 2^n <=> (S)")
    print("=" * 72, flush=True)
    bad_total += part2_group("n=9 контрпример", c9, range(512))
    bad_total += part2_group("[[7,1,3]] Steane", steane, range(128))
    bad_total += part2_group("[[4,2,2]] iceberg", iceberg, range(16))
    bad_total += part2_group("[[2,1]]", c2, range(4))
    shor = code_shor()
    bad_total += part2_group("[[9,1,3]] Shor (32 v)", shor, range(0, 512, 16))
    print(flush=True)

    print("=" * 72)
    print("ЧАСТЬ 6. Санити: критерий <=> float P(u,w)psi = lambda*psi")
    print("=" * 72)
    s_bad = 0
    for name, c, vs in [("n=9", c9, (0, 2, 6, 255, 100)),
                        ("Steane", steane, (0, 1, 42)),
                        ("iceberg", iceberg, (0, 5)),
                        ("[[2,1]]", c2, (0, 1))]:
        b = sum(part6_sanity(c, int(v)) for v in vs)
        print(f"  {name}: нарушений {b}")
        s_bad += b
    bad_total += s_bad

    print()
    print("=" * 72)
    print(f"ИТОГ: суммарно нарушений: {bad_total} (ожидается 0)")
    print("=" * 72, flush=True)
