#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Раунд 30: батарея сравнения мер (предикторы видимости) + мост-скан "характер на K_A".

Меры на каждом v (код c):
  N(v)   -- Wigner-негативность состояния psi_v (conj7, ||W||_1 - 1); mana = log2(1+N),
            RoM = (1+N)^2 для чистых состояний -- монотонны по N, отдельно не считаем;
  SN(v)  -- сумма-негативность = N/2 (теорема-аналог Theta29.A в конкретной модели);
  maxM   -- максимум |M| по Mermin-звёздам (конъюнктурный свидетель);
  (S)    -- стабилизаторный критерий (conj10.critS);
  P1(v,A)-- предикат "g_v|_{K_A} — НЕ характер": существует a,b in K_A:
            wt(v&a&b) =/= 0 (mod 4)  [нарушение мультипликативности lam(a+b)=lam(a)lam(b)];
  vis(v,A) = crit_omega(c, v, A) -- точный критерий видимости (теорема, C1/C20).

Вопросы:
  A1. Кто предсказывает visible(v, A=supp v): N>0 / maxM>2 / not(S) / P1? Таблица
      расхождений по кодам + время на меру (сек / 1000 v).
  A2. Delta-зона (visible & N=0): где есть, каков (S)-статус.
  B.  Мост-скан на контрпримере n=9 (полный: все 2^9 v x все 2^9 областей A):
      necessary (visible => P1)? sufficient (P1 => visible)? характеристика исключений.
  C.  Случайные коды n=9,10: та же батарея на выборке v.

Маркер нарушений ожиданий -- "!!" (нарушений априорных теорем быть не должно;
расхождения предикторов -- не нарушения, а РЕЗУЛЬТАТ).
"""
import random
import sys
import time

import numpy as np

from css_core import CSS, popcount_vec
from real_codes import code_steane, code_shor
from sweep5 import random_code
from conj7_wigner import WignerCalc
from conj10_wigner import critS, basis_coords
from conj13_wigner import counterexample_n9
from conj15_context import psi_vec

TOL = 1e-9
RNG_M = None


def pc(x):
    return bin(int(x)).count("1")


def crit_omega_mask(c, v, m):
    """Точный критерий видимости при области-маске m (css_core.crit_omega)."""
    return c.crit_omega(v, m)


def P1(c, v, m):
    """g_v|_{K_A} не характер: exists a,b in K_A: wt(v&a&b) % 4 != 0."""
    KA = [k for k in c.K if (k & ~m) == 0]
    for a in KA:
        for b in KA:
            if bin(v & a & b).count("1") % 4:
                return True
    return False


def P1_time(c, v, m):
    return P1(c, v, m)


def battery(c, name, vs, mermin_limit=None, mermin_fn=None):
    """Считает все меры на списке vs; возвращает таблицу расхождений и тайминги."""
    n = c.n
    wc = WignerCalc(c)
    basis_rows, C = basis_coords(wc.Kidx)
    CT = C.T
    res = {k: 0 for k in ("N_pos", "M_pos", "notS", "P1")}
    disc = {k: 0 for k in ("N_pos", "M_pos", "notS", "P1")}
    disc_names = {k: (0, 0) for k in disc}  # (pred=T,vis=F), (pred=F,vis=T)
    tN = tS = tP1 = tM = tV = 0.0
    delta_zone = []
    vis_cnt = 0
    for idx, v in enumerate(vs):
        v = int(v)
        m = v  # A = supp(v)
        t0 = time.time()
        _, _, neg = wc.wigner(v)
        tN += time.time() - t0
        Npos = neg > TOL
        t0 = time.time()
        s_ok = critS(wc, basis_rows, CT, v)
        tS += time.time() - t0
        t0 = time.time()
        p1 = P1(c, v, m)
        tP1 += time.time() - t0
        t0 = time.time()
        vis = crit_omega_mask(c, v, m)
        tV += time.time() - t0
        t0 = time.time()
        if mermin_fn is not None and (mermin_limit is None or idx < mermin_limit):
            psi = psi_vec(c, v)
            maxM, _ = mermin_fn(c, v, psi, RNG_M)
            Mpos = maxM > 2 + 1e-9
        else:
            Mpos = None
        tM += time.time() - t0
        vis_cnt += int(vis)
        res["N_pos"] += int(Npos)
        res["P1"] += int(p1)
        res["notS"] += int(not s_ok)
        if Mpos is not None:
            res["M_pos"] += int(Mpos)
        for key, pred in (("N_pos", Npos), ("P1", p1), ("notS", not s_ok)):
            if pred != vis:
                disc[key] += 1
                a, b = disc_names[key]
                disc_names[key] = (a + int(pred and not vis), b + int(vis and not pred))
        if Mpos is not None and Mpos != vis:
            disc["M_pos"] += 1
            a, b = disc_names["M_pos"]
            disc_names["M_pos"] = (a + int(Mpos and not vis), b + int(vis and not Mpos))
        if vis and not Npos:
            delta_zone.append((v, "S" if s_ok else "notS", p1))
    n_v = len(vs)
    timing = {
        "N": tN / n_v * 1000, "S": tS / n_v * 1000, "P1": tP1 / n_v * 1000,
        "vis": tV / n_v * 1000, "M": (tM / max(1, min(n_v, mermin_limit or n_v))) * 1000,
    }
    print(f"== {name}: n={n}, v={n_v}, visible: {vis_cnt}", flush=True)
    print(f"   счетчики: N>0: {res['N_pos']}, maxM>2: {res['M_pos']}"
          f"{' (выборка)' if mermin_limit and mermin_limit < n_v else ''}, "
          f"не-(S): {res['notS']}, P1: {res['P1']}", flush=True)
    for key in disc:
        a, b = disc_names[key]
        print(f"   расхождений {key} vs visible: {disc[key]} "
              f"(ложн.тревога {a}, пропуск {b})", flush=True)
    print(f"   время, мс/v: N={timing['N']:.2f}, (S)={timing['S']:.2f}, "
          f"P1={timing['P1']:.2f}, vis={timing['vis']:.2f}, Mermin={timing['M']:.2f}",
          flush=True)
    if delta_zone:
        print(f"   Delta-зона (visible & N=0): {len(delta_zone)}: "
              f"{delta_zone[:6]}{'...' if len(delta_zone) > 6 else ''}", flush=True)
    return disc, timing, delta_zone


def part_a():
    global RNG_M
    RNG_M = np.random.default_rng(3030)
    print("=== ЧАСТЬ A: батарея мер на реальных кодах + контрпример n=9, [[12,4]] ===",
          flush=True)
    from conj15_context import max_mermin
    # rng уже в RNG_M
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]
    bits = lambda s: sum(1 << i for i in s)
    codes = [
        ("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]"), None, None),
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg"), None, None),
        ("[[7,1,3]] Steane", code_steane(), 64, max_mermin),
        ("[[9,1,3]] Shor", code_shor(), 32, max_mermin),
        ("n=9 контрпример", counterexample_n9(), 64, max_mermin),
        ("[[12,4]] STARS/FACES",
         CSS(12, [bits(s) for s in STARS], [bits(f) for f in FACES], "[[12,4]]"),
         32, None),
    ]
    agg_disc = {}
    agg_time = {}
    for name, c, mlim, mfn in codes:
        n = c.n
        if n <= 9:
            vs = list(range(1 << n))
        else:
            vs = list(RNG_M.choice(1 << n, size=256, replace=False))
        disc, timing, dz = battery(c, name, vs, mermin_limit=mlim, mermin_fn=mfn)
        for k, v in disc.items():
            agg_disc.setdefault(k, [0, 0])
            agg_disc[k][0] += v
        for k, v in timing.items():
            agg_time.setdefault(k, []).append(v)
    print("СВОДКА A: суммарные расхождения по всем кодам:", flush=True)
    for k, v in agg_disc.items():
        print(f"   {k}: {v} (всего расхождений)", flush=True)
    print("СВОДКА A: среднее время, мс/оценку:", flush=True)
    for k, v in agg_time.items():
        print(f"   {k}: {sum(v)/len(v):.2f}", flush=True)


def part_b():
    print("=== ЧАСТЬ B: мост-скан на контрпримере n=9: все v x все A ===", flush=True)
    c = counterexample_n9()
    n = c.n
    K = [k for k in c.K]
    print(f"K (|K|={len(K)}): {[bin(k) for k in K]}", flush=True)
    nec_bad = suf_bad = both = 0
    vis_total = p1_total = 0
    suf_examples = []
    nec_examples = []
    t0 = time.time()
    for v in range(1 << n):
        # предвычисления по v
        for m in range(1 << n):
            vis = crit_omega_mask(c, v, m)
            p1 = P1(c, v, m)
            vis_total += vis
            p1_total += p1
            if vis and not p1:
                nec_bad += 1
                if len(nec_examples) < 5:
                    nec_examples.append((v, m))
            if p1 and not vis:
                suf_bad += 1
                if len(suf_examples) < 12:
                    suf_examples.append((v, m))
    print(f"скан {1 << n}x{1 << n} за {time.time()-t0:.1f}s", flush=True)
    print(f"visible пар: {vis_total}, P1 пар: {p1_total}", flush=True)
    print(f"НАРУШЕНИЕ НЕОБХОДИМОСТИ (visible, но характер на K_A): {nec_bad}"
          f" {nec_examples}", flush=True)
    print(f"НАРУШЕНИЕ ДОСТАТОЧНОСТИ (P1, но невидимо): {suf_bad} "
          f"примеры: {suf_examples}", flush=True)
    if suf_examples:
        print("характеристика нарушений достаточности (v, m, lin_silent_on_KA):",
              flush=True)
        for (v, m) in suf_examples[:12]:
            KA = [k for k in K if (k & ~m) == 0]
            silent = all((popcount_vec(np.array([k]) & v)[0] % 8) == 0 for k in KA)
            print(f"   v={v:03b} m={m:03b} K_A={[bin(k) for k in KA]} "
                  f"lin_silent={silent}", flush=True)


def part_c():
    print("=== ЧАСТЬ C: случайные коды n=9,10 ===", flush=True)
    rng = random.Random(3030)
    nrng = np.random.default_rng(3030)
    plan = {9: (4, 4, 3), 10: (5, 5, 2)}
    tot_disc = {"N_pos": 0, "P1": 0, "notS": 0}
    tot_dz = 0
    for n, (rz, rx, ncodes) in plan.items():
        got = tries = 0
        while got < ncodes and tries < 300:
            tries += 1
            c = random_code(rng, n, rz, rx)
            if c is None:
                continue
            got += 1
            vs = list(nrng.choice(1 << n, size=48, replace=False))
            disc, timing, dz = battery(c, f"rand n={n} r_z={rz} #{got}", vs)
            for k in tot_disc:
                tot_disc[k] += disc[k]
            tot_dz += len(dz)
    print(f"СВОДКА C: суммарные расхождения: {tot_disc}, Delta-зона: {tot_dz}",
          flush=True)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("a", "all"):
        part_a()
    if part in ("b", "all"):
        part_b()
    if part in ("c", "all"):
        part_c()
    print("Готово.", flush=True)
