"""
Раунд 6, E2b: точное внутреннее условие cubic_only-способности — T4.

T4(c) :== exists u in SZ, k in K\\{0}:
  (i)   wt(u & k) ≡ 0 (mod 8),  u & k ≠ 0
  (ii)  forall k' in K, k' ⊆ k: wt(u & k') ≡ 0 (mod 8)
  (iii) exists x in K: wt(u & x & k) ≢ 0 (mod 4)

ТЕОРЕМА (достаточность — элементарная арифметика битов, без редукции):
при A = k, v = u & k имеем K_A = {k' ⊆ k}, |v&k'| = |u&k'| ≡ 0 (mod 8)
(линейное молчание по (ii)), а (iii) даёт выстрел куба в (k, x):
2·|v&x&k| = 2·|u&x&k| ≢ 0 = |v&k| (mod 8).

ТЕОРЕМА (необходимость — через редукцию REPORT_ROUND5 §4):
cubic_only при (v,A) ⟹ линейное молчание ⟹ v&A = u&A, u∈SZ; стреляющий
k ∈ K_A удовлетворяет (i) (иначе u&k = 0 и выстрел невозможен), (ii)
(k' ⊆ k ⊆ A ⟹ k' ∈ K_A) и (iii) (|v&x&k| = |u&x&k|, т.к. x&k ⊆ k ⊆ A).

ИТОГ: T4 ⟺ cubic_only-способность — ВНУТРЕННЕЕ описание кода
(третье условие классификационной гипотезы T найдено и это теорема).

Проверка: все 1265 кодов conj6_h1 (rng 4242, полная развёртка v — без
выборки!) + реальные коды ([[12,4]], Steane, Shor, [[15,7,3]] BCH,
[[15,1,3]] qRM, Голей [[23,1,7]], iceberg, [[2,1]]) + контрпример n=9.
"""
import numpy as np
import random
import time

from css_core import CSS, span_set
from sweep5 import make_mask, lc_counts, random_code
from conj6_h1 import inv_violated, code_cubic
from real_codes import (code_steane, code_shor, code_bch_15_7,
                        code_qrm_15_1_3, code_golay_23_1_7)


def wt(a):
    return bin(a).count("1")


def t4_witness(c):
    """Свидетель T4 (u, k) или None."""
    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
    Karr = np.array(sorted(c.K), dtype=np.int64)
    P = np.bitwise_count(SZarr[:, None] & Karr[None, :])      # wt(u & k')
    Pm8 = (P % 8 == 0)
    SUB = (Karr[:, None] & Karr[None, :]) == Karr[:, None]    # SUB[m,j]: K[m] ⊆ K[j]
    # (ii): B[i,j] = все k' ⊆ K[j] имеют wt(u_i & k') ≡ 0 (mod 8)
    B = np.empty((len(SZarr), len(Karr)), dtype=bool)
    for j in range(len(Karr)):
        B[:, j] = Pm8[:, SUB[:, j]].all(axis=1)
    W = SZarr[:, None] & Karr[None, :]
    cand = Pm8 & (W != 0) & B
    if not cand.any():
        return None
    # (iii): Q4[i,j] = exists x: wt(u_i & x & K[j]) ≢ 0 (mod 4)
    idx = np.argwhere(cand)
    q4 = {}
    for i in np.unique(idx[:, 0]):
        u = int(SZarr[i])
        acc = np.zeros(len(Karr), dtype=bool)
        for x0 in range(0, len(Karr), 1024):
            Xc = Karr[x0:x0 + 1024]
            acc |= (np.bitwise_count(
                u & Karr[None, :] & Xc[:, None]) % 4 != 0).any(axis=0)
        q4[int(i)] = acc
    for (i, j) in idx:
        if q4[int(i)][j]:
            return int(SZarr[i]), int(Karr[j])
    return None


def check_t4_sufficiency(c, u, k):
    """Достаточность в коде: при A=k, v=u&k должен быть cubic_only."""
    Karr, M = make_mask(c)
    L, C = lc_counts(c, u & k, Karr, M)
    return int((C[1:] & ~L[1:]).sum()) > 0


def capable_full(c):
    """Полная развёртка: cubic_only-способность и первый реализующий v."""
    Karr, M = make_mask(c)
    for v in range(1, 1 << c.n):
        L, C = lc_counts(c, v, Karr, M)
        if int((C[1:] & ~L[1:]).sum()) > 0:
            return True, v
    return False, None


# ---------------------------------------------------------------- случайные
if __name__ == "__main__":
    rng = random.Random(4242)  # те же коды, что в conj6_h1
    t0 = time.time()
    print("config; A,B,C,D по ПОЛНОЙ развёртке; из них с T4; расхождений T4<->cap", flush=True)
    tot = {k: [0, 0] for k in "ABCD"}
    mism = []
    nsuff_fail = 0

    def process(c, tag):
        viol = inv_violated(c)
        w = t4_witness(c)
        cap, v1 = capable_full(c)
        # согласие T4 <-> capability
        if bool(w) != cap:
            mism.append((tag, c.n, bool(w), cap))
        suff_ok = True
        if w is not None and not check_t4_sufficiency(c, *w):
            suff_ok = False
            print(f"  !!! СБОЙ ДОСТАТОЧНОСТИ: tag={tag} u={w[0]:b} k={w[1]:b}")
        cls = "B" if (not viol and cap) else "D" if (viol and cap) \
            else "C" if viol else "A"
        return cls, w is not None, suff_ok

    configs = [
        (9, 7, 1, 150, 0), (9, 6, 2, 150, 0), (9, 7, 2, 100, 0),
        (10, 8, 1, 100, 0), (10, 7, 2, 100, 0), (10, 8, 2, 80, 0),
        (11, 9, 1, 60, 0), (11, 8, 2, 60, 0), (11, 9, 2, 40, 0),
        (12, 9, 2, 30, 512), (12, 10, 1, 30, 512), (12, 9, 3, 20, 512),
        (12, 8, 3, 20, 512),
        (8, 3, 2, 150, 0), (8, 2, 3, 150, 0), (10, 3, 3, 100, 0), (12, 3, 4, 25, 512),
    ]
    for (n, rz, rx, nc, vl) in configs:
        got = tries = 0
        res = {k: [0, 0] for k in "ABCD"}
        while got < nc and tries < nc * 30:
            tries += 1
            c = random_code(rng, n, rz, rx)
            if c is None:
                continue
            got += 1
            code_cubic(c, rng, vl)  # держим поток rng как в conj6_h1
            cls, has, sok = process(c, f"({n},{rz},{rx})")
            res[cls][0] += 1
            res[cls][1] += int(has)
            nsuff_fail += int(not sok)
        for k in tot:
            for i in range(2):
                tot[k][i] += res[k][i]
        print(f"n={n} r_Z={rz} r_X={rx}: A={res['A']} B={res['B']} "
              f"C={res['C']} D={res['D']}  [{time.time()-t0:.0f}s]", flush=True)
    print(f"\nИТОГО (полная развёртка): A={tot['A']} B={tot['B']} "
          f"C={tot['C']} D={tot['D']}", flush=True)
    print(f"T4-свидетель: A:{tot['A'][1]} B:{tot['B'][1]} C:{tot['C'][1]} "
          f"D:{tot['D'][1]}", flush=True)
    print(f"сбоев достаточности: {nsuff_fail}; расхождений T4<->capability: "
          f"{len(mism)} {mism[:5]}", flush=True)

    # ---------------------------------------------------------- реальные коды
    print("\n=== Реальные коды: T4 и capability ===", flush=True)
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]

    def bits(s):
        return sum(1 << i for i in s)

    def counterexample_n9():
        K9 = span_set([255, 257])
        from real_codes import gf2_nullspace
        HZ = gf2_nullspace(sorted(K9), 9)
        c = CSS(9, HZ, [255], "n=9 counterexample")
        assert c.k_log == 1 and sorted(c.K) == sorted(K9)
        return c

    real = [
        ("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]"), True),
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg"), True),
        ("[[7,1,3]] Steane", code_steane(), True),
        ("[[9,1,3]] Shor", code_shor(), True),
        ("n=9 контрпример", counterexample_n9(), True),
        ("[[12,4]] STARS/FACES", CSS(12, [bits(s) for s in STARS],
                                     [bits(f) for f in FACES], "[[12,4]]"), False),
        ("[[15,7,3]] BCH", code_bch_15_7(), False),
        ("[[15,1,3]] qRM", code_qrm_15_1_3(), True),
        ("[[23,1,7]] Голей", code_golay_23_1_7(), False),
    ]
    for name, c, do_full in real:
        w = t4_witness(c)
        viol = inv_violated(c)
        if do_full:
            cap, v1 = capable_full(c)
            caps = f"capability={cap} (1-й v={v1:b})" if cap else "capability=False"
        else:
            caps = "capability: полная развёртка вне диапазона"
        ws = f"T4: ДА (u={w[0]:b}, k={w[1]:b}, wt(u&k)={wt(w[0]&w[1])})" if w else "T4: нет"
        ok = "" if (not do_full or bool(w) == capable_full(c)[0]) else "  <-- РАСХОЖДЕНИЕ!"
        print(f"{name}: {ws}; INV нарушен: {viol}; {caps}{ok}", flush=True)
    print(f"\nГотово за {time.time()-t0:.0f}s", flush=True)
