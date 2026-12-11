# -*- coding: utf-8 -*-
"""
Раунд 15, пункт 3 плана: G3-контекстуальность — «видимость <=> мера контекстуальности».

Мера контекстуальности (sum-negativity, ОВР-линия Raussendorf et al. PRX 5, 021003;
в нашей канонической картине F_2^n):
    SN(v) = sum_xi max(0, -W_v(xi)) = N(v)/2   (т.к. sum W = 1, sum|W| = 1 + N),
где W_v — Вигнер-функция |psi_v> в конвенции conj7 (WignerCalc), N = sum|W| - 1.
Контекстуальность подготовки состояния в ОВР-картине <=> SN > 0 (негативность Вигнера).

Гипотезы раунда:
  H15.A: SN(v) = N(v)/2 точно; visible <=> SN > 0 на реальных кодах (C24-усиление);
         контрпример n=9: 63 v с Delta_A = 1.0 и SN = 0 («Delta-зона без контекстуальности»).
  H15.B: на случайных кодах: (S) => SN = 0 (стабилизатор => неконтекстуальность);
         visible <=> SN > 0 с честным подсчётом Delta-зоны.
  H15.C: Mermin-звёзды (GHZ-тип): для тройки кубитов (i,j,k) и пары букв (o,c) из
         {X,Y,Z}:
             M = <row1> + <row2> + <row3> - <ray>,   row_r = перестановки (o,c,c),
             ray = (o,o,o);
         NCHV-граница |M| <= 2 (проверяется перебором 2^6 детерминированных
         назначений); квантовая |M| <= 4.  Нарушение |M| > 2 — свидетель
         контекстуальности.
         Проверки: (S) => max|M| <= 2 (стабилизатор => неконтекстуальность);
         покрытие: SN > 0 <=> существует звезда с |M| > 2 (честный подсчёт).

Маркер нарушений — «!!».
"""
import random
import sys
import time

import numpy as np

from css_core import CSS, popcount_vec
from real_codes import code_steane, code_shor, gf2_nullspace
from sweep5 import span_set, random_code
from conj7_wigner import WignerCalc, branch_flags
from conj10_wigner import critS, basis_coords
from conj8_gate import delta_univ, _spearman

OMEGA = np.exp(1j * np.pi / 4)
TOL = 1e-7


def pc(x):
    return bin(int(x)).count("1")


def psi_vec(c: CSS, v):
    """|psi_v> = (1/sqrt(|K|)) sum_{x in K} omega^{wt(v&x) mod 8} |x>."""
    n = c.n
    K = np.asarray(sorted(c.K), dtype=np.int64)
    nd = popcount_vec(K & v) % 8
    psi = np.zeros(1 << n, dtype=np.complex128)
    psi[K] = np.exp(1j * np.pi / 4 * nd.astype(float))
    psi /= np.sqrt(len(K))
    return psi


def E_canon(psi, u, w):
    """<P~(u,w)> = i^{par(u&w)} <X^u Z^w>  (вещественно, P~ эрмитов)."""
    n = int(np.log2(len(psi)))
    idx = np.arange(1 << n, dtype=np.int64)
    s = 1 - 2 * (popcount_vec(idx & w) % 2)
    val = np.vdot(psi, s * psi[idx ^ u])
    val = (1j ** (pc(u & w) % 4)) * val
    assert abs(val.imag) < 1e-8, f"<P~({u},{w})> не вещественно: {val}"
    return float(val.real)


def ccanon(g, gp):
    """P~(g) P~(g') = c * P~(g^g');  c = (-1)^{w.u'} * i^{A+B-C}."""
    u, w = g
    up, wp = gp
    A = pc(u & w) % 2
    B = pc(up & wp) % 2
    C = pc((u ^ up) & (w ^ wp)) % 2
    ph = (1j) ** ((A + B - C) % 4)
    sign = -1.0 if (pc(w & up) % 2) else 1.0
    val = sign * ph
    assert abs(val.imag) < 1e-9, f"фаза не вещественна для {g},{gp}: {val}"
    return float(val.real)


def prod_phase(elems):
    """(g, phi) произведения элементов elems: P~(e1)P~(e2)... = phi * P~(g)."""
    g = (0, 0)
    phi = 1.0
    for e in elems:
        phi *= ccanon(g, e)
        g = (g[0] ^ e[0], g[1] ^ e[1])
    return g, phi


def pauli_letter(letter, q):
    """Канонический элемент Паули X/Z/Y на кубите q: (u, w)."""
    if letter == "X":
        return (1 << q, 0)
    if letter == "Z":
        return (0, 1 << q)
    if letter == "Y":
        return (1 << q, 1 << q)
    raise ValueError(letter)


def mermin_bound_check():
    """C0: NCHV-граница |M| <= 2 для звезды (o,c,c)/(c,o,c)/(c,c,o)-(o,o,o)."""
    worst = 0.0
    for o_vals in (0, 1):
        for c_vals in (0, 1):
            oi, oj, ok = o_vals, o_vals, o_vals
            ci, cj, ck = c_vals, c_vals, c_vals
            # с учетом перестановок букв между позициями проверяем все варианты
            for perm in range(8):
                a = [(oi, ci), (oj, cj), (ok, ck)]
                if perm & 1:
                    a[0] = a[0][::-1]
                if perm & 2:
                    a[1] = a[1][::-1]
                if perm & 4:
                    a[2] = a[2][::-1]
                (voi, vci), (voj, vcj), (vok, vck) = a
                m = (voi * vcj * vck + vci * voj * vck + vci * vcj * vok
                     - voi * voj * vok)
                worst = max(worst, abs(m))
    return worst


def max_mermin(c: CSS, v, psi, rng, triple_cap=260):
    """max |M| по звёздам; возвращает (maxM, witness-описание)."""
    n = c.n
    all_triples = [(i, j, k) for i in range(n) for j in range(i + 1, n)
                   for k in range(j + 1, n)]
    if len(all_triples) > triple_cap:
        sel = rng.choice(len(all_triples), size=triple_cap, replace=False)
        triples = [all_triples[t] for t in sorted(sel)]
    else:
        triples = all_triples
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


# ---------------------------------------------------------------- часть A ----

def part_a():
    print("=== ЧАСТЬ A: SN = N/2, зоны видимость x SN, (S) => SN=0, corr(Delta_A, SN) ===",
          flush=True)
    from conj13_wigner import counterexample_n9
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]
    bits = lambda s: sum(1 << i for i in s)
    codes = [
        ("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]"), None),
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg"), None),
        ("[[7,1,3]] Steane", code_steane(), None),
        ("[[9,1,3]] Shor", code_shor(), None),
        ("n=9 контрпример", counterexample_n9(), None),
        ("[[12,4]] STARS/FACES",
         CSS(12, [bits(s) for s in STARS], [bits(f) for f in FACES], "[[12,4]]"),
         256),
    ]
    total_bad = 0
    for name, c, vcap in codes:
        t0 = time.time()
        n = c.n
        wc = WignerCalc(c)
        basis_rows, C = basis_coords(wc.Kidx)
        CT = C.T
        mult = len(wc.SZarr)
        vs = list(range(1 << n)) if vcap is None else \
            list(np.random.default_rng(1515).choice(1 << n, size=vcap,
                                                    replace=False))
        bad = 0
        zones = {"vc": 0, "vd": 0, "ic": 0, "id": 0}
        dA_list, sn_list, vis_list, s_list = [], [], [], []
        for v in vs:
            v = int(v)
            Wrows, total, neg = wc.wigner(v)
            if abs(total - 1.0) > 1e-6:
                print(f"!! A1 {name} v={v}: sum W = {total}", flush=True)
                bad += 1
            sn = mult * np.maximum(0.0, -Wrows).sum()
            if abs(sn - neg / 2.0) > 1e-6:
                print(f"!! A2 {name} v={v}: SN={sn}, N/2={neg / 2}", flush=True)
                bad += 1
            vis = branch_flags(c, v)[2]
            s_ok = critS(wc, basis_rows, CT, v)
            if s_ok and neg > 1e-9:
                print(f"!! A3 {name} v={v}: (S) но N={neg:.3e}", flush=True)
                bad += 1
            key = ("v" if vis else "i") + ("c" if neg > 1e-9 else "d")
            zones[key] += 1
            dA_list.append(delta_univ(c, v))
            sn_list.append(sn)
            vis_list.append(vis)
            s_list.append(s_ok)
        dA_arr = np.array(dA_list)
        sn_arr = np.array(sn_list)
        vis_arr = np.array(vis_list)
        if vis_arr.sum() >= 2:
            rho = _spearman(dA_arr[vis_arr], sn_arr[vis_arr])
        else:
            rho = float("nan")
        print(f"== {name}: n={n}, |K|={wc.m}, v={len(vs)} [{time.time() - t0:.1f}s]",
              flush=True)
        print(f"   зоны: visible&SN>0: {zones['vc']}, visible&SN=0 (Delta-зона): "
              f"{zones['vd']}, invisible&SN>0: {zones['ic']}, invisible&SN=0: "
              f"{zones['id']}", flush=True)
        print(f"   corr(Delta_A, SN) по видимым: {rho:.4f}" if vis_arr.sum() >= 2
              else "   corr: н/д", flush=True)
        print(f"   нарушений (A1/A2/A3): {bad}", flush=True)
        total_bad += bad
    print(f"ЧАСТЬ A: всего нарушений: {total_bad}", flush=True)


# ---------------------------------------------------------------- часть B ----

def part_b():
    print("=== ЧАСТЬ B: случайные коды — (S) => SN=0, visible <=> SN>0 ===",
          flush=True)
    rng = random.Random(1515)
    nrng = np.random.default_rng(1515)
    plan = {9: (4, 4, 4), 10: (5, 5, 3), 11: (5, 5, 2), 12: (6, 6, 2)}
    tot_bad = 0
    tot_disc = 0
    tot_delta_zone = 0
    for n, (rz, rx, ncodes) in plan.items():
        got = 0
        tries = 0
        while got < ncodes and tries < 400:
            tries += 1
            c = random_code(rng, n, rz, rx)
            if c is None:
                continue
            got += 1
            t0 = time.time()
            wc = WignerCalc(c)
            basis_rows, C = basis_coords(wc.Kidx)
            CT = C.T
            mult = len(wc.SZarr)
            vs = nrng.choice(1 << n, size=min(48, 1 << n), replace=False)
            bad = disc = dz = 0
            n_s = n_vis = n_sn = 0
            for v in vs:
                v = int(v)
                Wrows, total, neg = wc.wigner(v)
                if abs(total - 1.0) > 1e-6:
                    print(f"!! B1 {n=} v={v}: sum W = {total}", flush=True)
                    bad += 1
                sn = mult * np.maximum(0.0, -Wrows).sum()
                if abs(sn - neg / 2.0) > 1e-6:
                    print(f"!! B2 {n=} v={v}: SN != N/2", flush=True)
                    bad += 1
                s_ok = critS(wc, basis_rows, CT, v)
                if s_ok and neg > 1e-9:
                    print(f"!! B3 n={n} v={v}: (S) но N={neg:.3e}", flush=True)
                    bad += 1
                vis = branch_flags(c, v)[2]
                n_s += int(s_ok)
                n_vis += int(vis)
                n_sn += int(neg > 1e-9)
                if vis != (neg > 1e-9):
                    disc += 1
                    if vis:
                        dz += 1
            print(f"== rand n={n} r_z={rz} код {got}: |K|={wc.m}, v={len(vs)} "
                  f"[{time.time() - t0:.1f}s]", flush=True)
            print(f"   (S): {n_s}, visible: {n_vis}, SN>0: {n_sn}, "
                  f"расхождений visible<->SN>0: {disc} (из них Delta-зона "
                  f"visible&SN=0: {dz})", flush=True)
            print(f"   нарушений: {bad}", flush=True)
            tot_bad += bad
            tot_disc += disc
            tot_delta_zone += dz
    print(f"ЧАСТЬ B: нарушений: {tot_bad}, расхождений visible<->SN>0: {tot_disc} "
          f"(Delta-зона: {tot_delta_zone})", flush=True)


# ---------------------------------------------------------------- часть C ----

def part_c():
    print("=== ЧАСТЬ C: Mermin-звёзды — (S) => max|M|<=2; покрытие SN>0 <=> maxM>2 ===",
          flush=True)
    w0 = mermin_bound_check()
    print(f"C0 sanity: NCHV-граница звезды по перебору назначений: "
          f"max|M| = {w0:.0f} (ожидаем 2)", flush=True)
    assert abs(w0 - 2.0) < 1e-9, "NCHV-граница не 2 — ошибка паттерна"
    from conj13_wigner import counterexample_n9
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]
    bits = lambda s: sum(1 << i for i in s)
    rng = np.random.default_rng(1515)
    codes = [
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg"), None),
        ("[[7,1,3]] Steane", code_steane(), None),
        ("[[9,1,3]] Shor", code_shor(), None),
        ("n=9 контрпример", counterexample_n9(), None),
        ("[[12,4]] STARS/FACES",
         CSS(12, [bits(s) for s in STARS], [bits(f) for f in FACES], "[[12,4]]"),
         48),
    ]
    tot_bad = 0
    agg = {"s_pos": 0, "s_neg": 0, "cov": 0, "anti": 0}
    for name, c, vcap in codes:
        t0 = time.time()
        n = c.n
        wc = WignerCalc(c)
        basis_rows, C = basis_coords(wc.Kidx)
        CT = C.T
        mult = len(wc.SZarr)
        vs = list(range(1 << n)) if vcap is None else \
            list(rng.choice(1 << n, size=vcap, replace=False))
        bad = 0
        n_s = n_cov = n_sn = n_anti = 0
        ex = []
        for v in vs:
            v = int(v)
            Wrows, total, neg = wc.wigner(v)
            sn_pos = neg > 1e-9
            s_ok = critS(wc, basis_rows, CT, v)
            psi = psi_vec(c, v)
            maxM, wit = max_mermin(c, v, psi, rng)
            if s_ok and maxM > 2 + 1e-9:
                print(f"!! C1 {name} v={v}: (S) но max|M|={maxM:.4f} wit={wit}",
                      flush=True)
                bad += 1
            if (not s_ok) and (not sn_pos) and maxM > 2 + 1e-9:
                print(f"!! C2 {name} v={v}: SN=0 (не (S)) но max|M|={maxM:.4f}",
                      flush=True)
                bad += 1
            n_s += int(s_ok)
            n_sn += int(sn_pos)
            if sn_pos and maxM > 2 + 1e-9:
                n_cov += 1
            if (not sn_pos) and maxM > 2 + 1e-9:
                n_anti += 1
            if sn_pos and maxM > 2 + 1e-9 and len(ex) < 5:
                ex.append((v, f"{maxM:.4f}", wit))
        print(f"== {name}: n={n}, v={len(vs)} [{time.time() - t0:.1f}s]", flush=True)
        print(f"   (S): {n_s}, SN>0: {n_sn}, покрытие (SN>0 и maxM>2): {n_cov}, "
              f"анти-примеров (SN=0, maxM>2): {n_anti}", flush=True)
        print(f"   нарушений: {bad}; примеры нарушителей: {ex if ex else '-'}",
              flush=True)
        agg["s_pos"] += n_s
        agg["s_neg"] += len(vs) - n_s
        agg["cov"] += n_cov
        agg["anti"] += n_anti
        tot_bad += bad
    print(f"ЧАСТЬ C: нарушений: {tot_bad}; агрегат: (S)={agg['s_pos']}, "
          f"не-(S)={agg['s_neg']}, покрытие SN>0 звёздами: {agg['cov']}, "
          f"анти-примеров: {agg['anti']}", flush=True)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("a", "all"):
        part_a()
    if part in ("b", "all"):
        part_b()
    if part in ("c", "all"):
        part_c()
    print("Готово.", flush=True)
