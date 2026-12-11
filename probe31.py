#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Раунд 31: "приёмка" -- проверка точного критерия на реальных кодах против всех мер.

Сценарий: дан код, надо для каждой Паули-вставки v (A = supp(v)) решить, несёт ли
состояние psi_{v,K} магию (видимо), и сравнить способы решения:

  exact  -- точный критерий crit_omega (теорема T4/omega, C17/C20, Lean 0/0);
  N>0    -- Wigner-негативность N = ||W||_1 - 1 (conj7 WignerCalc; на больших кодах --
            ТА ЖЕ математика, чанкированная по столбцам M0 и строкам W: пиковая
            память ~1 ГиБ вместо >4 ГиБ; валидация бит-в-бит против conj7 на
            Steane/Shor);
  (S)    -- стабилизаторный критерий (conj10.critS, только Kidx -- без таблиц);
  P1     -- дешёвый тест "g_v|_{K_A} не характер" (Theta29.C, необходимое направление);
  Mermin -- maxM>2 по звёздам (conj15.max_mermin);
  Delta  -- delta_frobenius (независимая числовая наземная истина по матрице фаз).

ЧАСТЬ A -- BCH [[15,7,3]] (n=15, |K|=2048, d=3): ПОЛНЫЙ перебор всех 2^15 = 32768
  вставок: exact + P1 на всех; Delta-сверка на 150 v (wt<=10); N на 4 v (чанки),
  (S) на 256, Mermin на 8. Калибровка exact ⟺ Delta>0 на контрпримере n=9.
ЧАСТЬ B -- Голей [[23,1,7]] (n=23, |K|=4096, d=7): таблица Wigner непостроима
  (M0: |K| x 2^23 complex128 ~ 550 ГиБ -- линия negativity неприменима даже
  чанкированная), известный cubic_only-свидетель C18 (v = A = 0b1010010011111,
  вес 8), 11 генераторов C⊥ веса 8, 512 случайных v: exact + P1 + Delta (wt<=12)
  на всех, (S) на 64, Mermin свидетеля.

Маркер нарушений -- "!!".
"""
import sys
import time
from types import SimpleNamespace

import numpy as np

from css_core import CSS, popcount_vec, popcount
from real_codes import code_steane, code_shor, code_bch_15_7, code_golay_23_1_7
from conj7_wigner import WignerCalc, wht_axes
from conj10_wigner import critS, basis_coords
from conj15_context import psi_vec, max_mermin, E_canon, prod_phase, pauli_letter
from conj13_wigner import counterexample_n9

TOL = 1e-9


def fpc(a):
    """Быстрый popcount (значения < 2^63, popcount < 64 -- uint8 от bitwise_count)."""
    return np.bitwise_count(np.asarray(a, dtype=np.int64)).astype(np.int64)


def negativity_chunked(wc, v, yblk=4096):
    """N = mult * Σ_j Σ_ξ |W_j(ξ)| - 1 -- та же математика, что conj7 WignerCalc.wigner,
    но M0 строится чанками по столбцам (y) и строки W обрабатываются по одной.
    Пиковая память: M0 (m x V complex) -- без F/uph/Wrows/T-копий conj7."""
    m, n = wc.m, wc.n
    V = 1 << n
    nd = fpc(wc.Kidx & v) % 8
    G = np.exp(1j * np.pi / 4 * nd.astype(float))
    Hm = G[wc.pos]
    HG = Hm * np.conj(G)[None, :]
    M0 = np.empty((m, V), dtype=np.complex128)
    for y0 in range(0, V, yblk):
        yb = np.arange(y0, min(y0 + yblk, V), dtype=np.int64)
        par = fpc(wc.Kidx[:, None] & yb[None, :]) % 2
        Fblk = (1 - 2 * par).astype(np.float64)
        M0[:, y0:y0 + len(yb)] = (HG @ Fblk) / m
        M0[:, y0:y0 + len(yb)] *= (1j ** par)
    S = wc.S_R.astype(np.float64)
    mult = len(wc.SZarr)
    norm = 2.0 ** (-2 * n)
    acc = 0.0
    for j in range(wc.R):
        t = S[j] @ M0
        wr = wht_axes(t.reshape((2,) * n)) * norm
        acc += float(np.abs(wr.reshape(-1)).sum())
    return mult * acc - 1.0


def light_wc(c):
    """Шим с Kidx/pos/S_R/SZarr/R -- без гигантских F/uph из WignerCalc.__init__."""
    Kidx = np.array(sorted(c.K), dtype=np.int64)
    m = len(Kidx)
    n = c.n
    V = 1 << n
    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
    varr = np.arange(V, dtype=np.int64)
    qrep = (varr[:, None] ^ SZarr[None, :]).min(axis=1)
    reps, _ = np.unique(qrep, return_inverse=True)
    S_R = (1 - 2 * (fpc(reps[:, None] & Kidx[None, :]) % 2)).astype(np.float64)
    pos = np.searchsorted(Kidx, (Kidx[:, None] ^ Kidx[None, :]).T)
    return SimpleNamespace(Kidx=Kidx, m=m, n=n, SZarr=SZarr, reps=reps,
                           S_R=S_R, pos=pos, R=len(reps))


def validate_negativity_chunked():
    """Чанковая N == conj7 WignerCalc N на Steane (все 128 v) и Shor (все 512 v)."""
    ok = True
    for c in (code_steane(), code_shor()):
        wc = WignerCalc(c)
        wcl = light_wc(c)
        bad = 0
        for v in range(1 << c.n):
            _, _, neg = wc.wigner(v)
            neg2 = negativity_chunked(wcl, v)
            if abs(neg2 - neg) > 1e-6:
                bad += 1
        print(f"валидация чанковой N vs conj7 ({c.name}): {1 << c.n} v, "
              f"расхождений {bad}{' !!' if bad else ''}", flush=True)
        ok = ok and (bad == 0)
    return ok


def P1_fast(c, v, m):
    """P1: exists a,b in K_A: wt(v&a&b) % 4 != 0 (векторизовано по парам K_A x K_A)."""
    Kidx = c.Kidx
    KA = Kidx[(Kidx & ~m) == 0]
    if len(KA) == 0:
        return False
    pairs = KA[:, None] & KA[None, :]
    w = fpc(v & pairs.ravel()) % 4
    return bool((w != 0).any())


def delta_visible(c, v, m):
    """Независимая числовая наземная истина: Delta_A > tol (видимо ⟺ Delta > 0)."""
    g, _ = c.gate_omega(v)
    d = c.delta_frobenius(g, m)
    return d > TOL, d


def mermin_reduced(c, v, psi, ntriples=24, seed=3131):
    """maxM по звёздам, тройки только внутри supp(v) (для n=23)."""
    sup = [i for i in range(c.n) if (v >> i) & 1]
    triples = [(i, j, k) for i in sup for j in sup for k in sup if i < j < k]
    if len(triples) > ntriples:
        r = np.random.default_rng(seed)
        triples = [triples[t] for t in sorted(r.choice(len(triples), ntriples,
                                                       replace=False))]
    best = (-1.0, None)
    for o in "XYZ":
        for ch in "XYZ":
            if o == ch:
                continue
            for (i, j, k) in triples:
                oi, oj, ok = pauli_letter(o, i), pauli_letter(o, j), pauli_letter(o, k)
                ci, cj, ck = pauli_letter(ch, i), pauli_letter(ch, j), pauli_letter(ch, k)
                rows = [(oi, cj, ck), (ci, oj, ck), (ci, cj, ok)]
                ray = (oi, oj, ok)
                M = 0.0
                for elems in rows:
                    g, phi = prod_phase(elems)
                    M += phi * E_canon(psi, g[0], g[1])
                g4, phi4 = prod_phase(ray)
                M -= phi4 * E_canon(psi, g4[0], g4[1])
                if abs(M) > best[0]:
                    best = (abs(M), (o, ch, i, j, k))
    return best


def pc_(x):
    return bin(int(x)).count("1")


def part_a():
    print("=== ЧАСТЬ A: BCH [[15,7,3]] -- ПОЛНЫЙ перебор всех 2^15 вставок ===", flush=True)
    c = code_bch_15_7()
    n = c.n
    N = 1 << n
    Kidx = c.Kidx
    print(f"n={n}, |K|={len(Kidx)}, вставок: {N}", flush=True)

    if not validate_negativity_chunked():
        print("!! чанковая N не сошлась с conj7 -- стоп", flush=True)
        return

    # --- калибровка Delta: exact ⟺ Delta>0 на контрпримере n=9 (все 512 v) ---
    c9 = counterexample_n9()
    bad = 0
    for v in range(1 << 9):
        vis = c9.crit_omega(v, v)
        dv, _ = delta_visible(c9, v, v)
        if vis != dv:
            bad += 1
    print(f"калибровка exact ⟺ Delta>0 (контрпример n=9, все 512 v): "
          f"расхождений {bad}{' !!' if bad else ''}", flush=True)

    # --- полный скан: exact + P1 на всех v ---
    vis_cnt = p1_cnt = 0
    vis_list = []
    miss_p1 = fa_p1 = 0
    t0 = time.time()
    for v in range(N):
        m = v
        vis = c.crit_omega(v, m)
        p1 = P1_fast(c, v, m)
        vis_cnt += int(vis)
        p1_cnt += int(p1)
        if vis and not p1:
            miss_p1 += 1
        if p1 and not vis:
            fa_p1 += 1
        if vis:
            vis_list.append(v)
    t_full = time.time() - t0
    print(f"полный скан exact+P1 по всем {N} v за {t_full:.1f} с "
          f"({t_full / N * 1000:.2f} мс/v)", flush=True)
    print(f"visible: {vis_cnt}, P1: {p1_cnt}", flush=True)
    print(f"P1 vs exact: ложных тревог {fa_p1}{' !!' if fa_p1 else ''}, "
          f"пропусков {miss_p1}", flush=True)

    # --- Delta-сверка на выборке (wt <= 10) ---
    rng = np.random.default_rng(3131)
    cand = [v for v in rng.choice(N, 4000, replace=False) if pc_(v) <= 10][:150]
    bad = 0
    for v in cand:
        vis = c.crit_omega(v, v)
        dv, _ = delta_visible(c, v, v)
        if vis != dv:
            bad += 1
    print(f"Delta-сверка exact ⟺ Delta>0 ({len(cand)} v с wt<=10): "
          f"расхождений {bad}{' !!' if bad else ''}", flush=True)

    # --- выборка: (S) на 256, N на 4, Mermin на 8 ---
    sub = [int(v) for v in rng.choice(N, 256, replace=False)]
    rngm = np.random.default_rng(3131)
    nvs = [int(x) for x in rngm.choice(sub, 4, replace=False)]
    mvs = [int(x) for x in rngm.choice(sub, 8, replace=False)]

    wcl = light_wc(c)
    basis_rows, C = basis_coords(wcl.Kidx)
    CT = C.T
    tS = 0.0
    s_pos = dS = 0
    for v in sub:
        t0 = time.time()
        s_ok = critS(wcl, basis_rows, CT, v)
        tS += time.time() - t0
        if not s_ok:
            s_pos += 1
            if not c.crit_omega(v, v):
                dS += 1

    tN = 0.0
    n_pos = dN = 0
    for v in nvs:
        vis = c.crit_omega(v, v)
        t0 = time.time()
        neg = negativity_chunked(wcl, v)
        tN += time.time() - t0
        if neg > TOL:
            n_pos += 1
            if not vis:
                dN += 1

    tM = 0.0
    m_pos = dM = 0
    for v in mvs:
        vis = c.crit_omega(v, v)
        t0 = time.time()
        psi = psi_vec(c, v)
        maxM, _ = max_mermin(c, v, psi, rngm)
        tM += time.time() - t0
        if maxM > 2 + 1e-9:
            m_pos += 1
            if not vis:
                dM += 1

    print(f"выборка: (S) на 256 v: не-(S): {s_pos} (ложных тревог {dS}); "
          f"N>0 на 4 v: {n_pos} (ложных тревог {dN})", flush=True)
    print(f"Mermin (8 v, полные тройки): maxM>2: {m_pos} (ложных тревог {dM})", flush=True)
    print(f"ТАЙМИНГИ, мс/вставку: exact+P1={t_full / N * 1000:.2f} (полный перебор!), "
          f"N(чанк)={tN / len(nvs) * 1000:.0f}, (S)={tS / len(sub) * 1000:.0f}, "
          f"Mermin={tM / len(mvs) * 1000:.0f}", flush=True)
    print(f"всего visible в [[15,7,3]]: {vis_cnt} из {N} "
          f"({100.0 * vis_cnt / N:.1f}%)", flush=True)


def part_b():
    print("=== ЧАСТЬ B: Голей [[23,1,7]] -- n=23, таблица Wigner непостроима ===",
          flush=True)
    c = code_golay_23_1_7()
    n = c.n
    Kidx = c.Kidx
    print(f"n={n}, |K|={len(Kidx)}", flush=True)
    mem_gib = len(Kidx) * (1 << n) * 16 / 2**30
    print(f"M0 (|K| x 2^n complex128) потребовал бы {mem_gib:.0f} ГиБ -- "
          f"линия negativity неприменима даже чанкированная; "
          f"точный критерий и P1 -- целочисленные, работают", flush=True)

    witness = 0b1010010011111
    gens = [int(h) for h in Kidx if bin(int(h)).count("1") == 8][:11]
    print(f"свидетель C18: v=A={witness:023b} (вес {pc_(witness)}); "
          f"генераторов веса 8: {len(gens)}", flush=True)

    rng = np.random.default_rng(3131)
    rands = [int(x) for x in rng.choice(1 << n, 512, replace=False)]
    vs = [witness] + gens + rands

    # exact + P1 + Delta на всех (Delta -- только при wt(v) <= 12: иначе |U| > 2^12)
    t_ex = t_p1 = t_d = 0.0
    rows = []
    n_delta = 0
    for v in vs:
        t0 = time.time()
        vis = c.crit_omega(v, v)
        t_ex += time.time() - t0
        t0 = time.time()
        p1 = P1_fast(c, v, v)
        t_p1 += time.time() - t0
        dv, d = None, None
        if pc_(v) <= 12:
            t0 = time.time()
            dv, d = delta_visible(c, v, v)
            t_d += time.time() - t0
            n_delta += 1
        rows.append((v, vis, p1, dv, d))
    n_vis = sum(1 for r in rows if r[1])
    bad_ed = sum(1 for r in rows if r[3] is not None and r[1] != r[3])
    bad_p1 = sum(1 for r in rows if r[2] and not r[1])
    miss_p1 = sum(1 for r in rows if r[1] and not r[2])
    print(f"exact+P1+Delta на {len(vs)} v: exact {t_ex:.1f} с, P1 {t_p1:.1f} с, "
          f"Delta {t_d:.1f} с (на {n_delta} v)", flush=True)
    print(f"visible (exact): {n_vis}, расхождений exact vs Delta: {bad_ed}"
          f"{' !!' if bad_ed else ''}", flush=True)
    print(f"P1 vs exact: ложных тревог {bad_p1}{' !!' if bad_p1 else ''}, "
          f"пропусков {miss_p1}", flush=True)
    w = rows[0]
    print(f"СВИДЕТЕЛЬ C18: exact={w[1]}, P1={w[2]}, Delta>0={w[3]}, "
          f"Delta_A={w[4]:.4f} (ожидалось 0.1169)", flush=True)
    gen_vis = sum(1 for r in rows[1:12] if r[1])
    print(f"генераторы веса 8: visible {gen_vis} из 11", flush=True)
    r_vis = sum(1 for r in rows[12:] if r[1])
    print(f"случайные 512 v: visible {r_vis}", flush=True)
    print(f"ТАЙМИНГИ, мс/вставку: exact={t_ex / len(vs) * 1000:.1f}, "
          f"P1={t_p1 / len(vs) * 1000:.1f}, Delta={t_d / max(1, n_delta) * 1000:.0f}",
          flush=True)

    # (S) на выборке 64 (лёгкий шим -- Kidx-only, без таблиц)
    sub = [int(x) for x in rng.choice(1 << n, 64, replace=False)]
    wc = SimpleNamespace(Kidx=Kidx)
    basis_rows, C = basis_coords(wc.Kidx)
    CT = C.T
    t0 = time.time()
    s_pos = 0
    for v in sub:
        if not critS(wc, basis_rows, CT, v):
            s_pos += 1
    tS = time.time() - t0
    print(f"(S) на выборке 64 v: не-(S): {s_pos}, время {tS / 64 * 1000:.0f} мс/v",
          flush=True)

    # Mermin свидетеля (24 тройки внутри supp(v))
    psi = psi_vec(c, witness)
    t0 = time.time()
    maxM, mwit = mermin_reduced(c, witness, psi, ntriples=24)
    tM = time.time() - t0
    print(f"Mermin свидетеля (24 тройки в supp): maxM={maxM:.4f} {mwit}, "
          f"время {tM:.0f} с; exact на свидетеле: {c.crit_omega(witness, witness)}"
          f" (мс-класс)", flush=True)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("a", "all"):
        part_a()
    if part in ("b", "all"):
        part_b()
    print("Готово.", flush=True)
