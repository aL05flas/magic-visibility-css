"""Раунд 6, E4: критерий видимости на РЕАЛЬНЫХ кодах из литературы.

Набор: [[2,1]], [[4,2,2]] iceberg, [[7,1,3]] Steane, [[9,1,3]] Shor,
[[15,7,3]] BCH, [[15,1,3]] (квантовый Рида–Маллера, код дистилляции
Бравого–Китаева), [[23,1,7]] квантовый Голей.

Для каждого кода: параметры, INV, все физические T-гейты (подмножества
ZBAR размера ≤ 3, с |A| ≤ 2^13 для Δ) и CCZ-гейты (тройки, k_log ≥ 3):
линейная/кубическая/кубическая-only видимость, Δ_A, консистентность
crit ⟺ Δ_A > 0.
"""
import numpy as np
import itertools
import time

import css_core
from css_core import CSS, parity, rref, span_set, TOL

# --- быстрый kernel_bits (numpy), чтобы тянуть n=23 -------------------------
def kernel_bits_fast(rows, n):
    x = np.arange(1 << n, dtype=np.int64)
    mask = np.ones(1 << n, dtype=bool)
    for r in rows:
        mask &= (np.bitwise_count(x & r) % 2) == 0
    return x[mask].tolist()

css_core.kernel_bits = kernel_bits_fast


def gf2_nullspace(rows, n):
    """Базис нуль-пространства матрицы (строки) над GF(2).
    Полный Gauss-Jordan: каждый поворотный столбец исключается из ВСЕХ
    прочих строк (иначе базис по свободным столбцам неверен — фикс E4)."""
    rs = [int(r) for r in rows if int(r)]
    piv = {}  # столбец -> строка с ведущей единицей в нём
    for c in range(n - 1, -1, -1):
        # найти неиспользованную строку с единицей в столбце c
        idx = next((i for i, v in enumerate(rs)
                    if i not in piv.values() and (v >> c) & 1), None)
        if idx is None:
            continue
        # исключить столбец c из всех прочих строк
        for j, v in enumerate(rs):
            if j != idx and (v >> c) & 1:
                rs[j] ^= rs[idx]
        piv[c] = idx
    free = [i for i in range(n) if i not in piv]
    basis = []
    for f in free:
        v = 1 << f
        for c, idx in piv.items():
            if (rs[idx] >> f) & 1:
                v ^= 1 << c
        basis.append(v)
    return basis


def min_wt(vecs):
    return min((bin(v).count("1") for v in vecs if v), default=0)


def inv_violated(c):
    for u in c.SZ:
        for k in c.K:
            s = bin(u & k).count("1")
            if s % 8 == 0 and (u & k) != 0:
                return True
    return False


def gate_analysis(c, v, cap_delta=13):
    """Видимость гейта с фазой v: (lin, cub, cub_only, delta или None, mism)."""
    m = v
    KA = [k for k in c.K if (k & ~m) == 0]
    if not KA:
        return False, False, False, 0.0, False
    g, _ = c.gate_omega(v)
    Kidx = c.Kidx
    gx = g[Kidx]
    lin = any(popcount_mod(v, k) % 8 != 0 for k in KA)
    cub = False
    for k in KA:
        nd_k = popcount_mod(v, k) % 8
        nd3 = (np.bitwise_count(Kidx & k & v) % 8)
        if np.any((2 * nd3) % 8 != nd_k):
            cub = True
            break
    delta = None
    mism = False
    if m == (1 << c.n) - 1:
        # трансверсальный случай (A = всё V): wSet = {0} при u,u' ∈ K,
        # ||ED||_F^2 = 2|K|^2 - 2|Σ g(u)|^2
        gx = g[c.Kidx]
        s = complex(gx.sum())
        delta = float((2 * len(gx) ** 2 - 2 * abs(s) ** 2) ** 0.5) / len(gx)
        mism = (delta > TOL) != (lin or cub)
    elif bin(m).count("1") <= cap_delta:
        delta = c.delta_frobenius(g, m)
        mism = (delta > TOL) != (lin or cub)
    return lin, cub, cub and not lin, delta, mism


def popcount_mod(a, b):
    return bin(a & b).count("1")


def subsets_up_to(lst, size):
    for r in range(1, min(size, len(lst)) + 1):
        for s in itertools.combinations(range(len(lst)), r):
            yield s


def quantum_distance(c):
    """d(CSS) = min(d(K\\SZ), d(J\\SX))."""
    szs = span_set(c.hz)
    sxs = span_set(c.hx)
    d1 = min((bin(k).count("1") for k in c.K if k not in szs), default=99)
    d2 = min((bin(j).count("1") for j in c.J if j not in sxs), default=99)
    return min(d1, d2)


def analyze_code(c, tsub=3, cap_delta=None):
    t0 = time.time()
    cap = cap_delta if cap_delta is not None else c.n
    inv = inv_violated(c)
    dK = min_wt(c.K)
    dJ = min_wt(c.J)
    nvis = nlincub = ncubonly = nmism = ndone = nccz = nccz_vis = 0
    ex_cub = []
    for s in subsets_up_to(c.ZBAR, tsub):
        v = 0
        for j in s:
            v ^= c.ZBAR[j]
        lin, cub, cubonly, delta, mism = gate_analysis(c, v, cap)
        nvis += (lin or cub)
        nlincub += cub
        ncubonly += cubonly
        nmism += mism
        ndone += delta is not None
        if cubonly and len(ex_cub) < 3:
            ex_cub.append((s, v, delta))
    if c.k_log >= 3:
        for tri in itertools.combinations(range(c.k_log), 3):
            v = c.ZBAR[tri[0]] ^ c.ZBAR[tri[1]] ^ c.ZBAR[tri[2]]
            g, _ = c.gate_ccz(tri)
            lin, cub, cubonly, delta, mism = gate_analysis(c, v, cap)
            nccz += 1
            nccz_vis += (lin or cub)
            nmism += mism
            ndone += delta is not None
    # физический трансверсальный T: фаза на ВСЕХ n кубитах
    vt = (1 << c.n) - 1
    lin, cub, cubonly, delta, mism = gate_analysis(c, vt, cap)
    nmism += mism
    ndone += delta is not None
    tq = f"T-лин={lin}, T-куб={cub}, T-cubic_only={cubonly}, Δ_T={delta}"
    print(f"  n={c.n} k={c.k_log} r_Z={c.r_z} r_X={c.r_x} |K|={len(c.K)}: "
          f"d(K)={dK} d(J)={dJ}, d_кв={quantum_distance(c)}, INV нарушен: {inv}")
    print(f"  T-гейты логические (|подмн.|≤{tsub}): видимых {nvis}, кубических "
          f"{nlincub}, cubic_only {ncubonly}; CCZ: {nccz_vis}/{nccz}")
    print(f"  ТРАНСВЕРСАЛЬНЫЙ T (v=2^n-1): {tq}")
    print(f"  Δ посчитан для {ndone} гейтов, расхождений crit↔Δ: {nmism}"
          f"  [{time.time()-t0:.1f}s]")
    if ex_cub:
        for s, v, d in ex_cub:
            print(f"    cubic_only пример: ZBAR^{s}, v={v:b}, Δ={d}")
    return c


# --- построение реальных кодов ----------------------------------------------
def code_shor():
    return CSS(9, [0b111111000, 0b000111111],
               [0b110000000, 0b011000000, 0b000110000,
                0b000011000, 0b000000110, 0b000000011], "[[9,1,3]] Shor")


def code_steane():
    return CSS(7, [0b1111000, 0b0110110, 0b1010101],
               [0b1111000, 0b0110110, 0b1010101], "[[7,1,3]] Steane")


def code_bch_15_7():
    # H Хэмминга [15,11,3]: столбец позиции p = двоичная запись p+1 (4 бита)
    h = [sum((1 << p) for p in range(15) if ((p + 1) >> j) & 1) for j in range(4)]
    return CSS(15, h, h, "[[15,7,3]] BCH/Hamming")


def bch_15_7_5():
    """C2 = BCH[15,7,5]: сдвиги g2(x) = (x^4+x+1)(x^4+x^3+x^2+x+1)."""
    m1 = 0b10011   # x^4+x+1
    m3 = 0b11111   # x^4+x^3+x^2+x+1
    g2 = 0
    a, b = m1, m3
    for i in range(b.bit_length()):
        if (b >> i) & 1:
            g2 ^= a << i
    assert g2.bit_length() == 9, g2  # степень 8
    return [g2 << i for i in range(7)]


def code_qrm_15_1_3():
    """[[15,1,3]] квантовый Рида-Маллера (EC Zoo / esabo): CSS из
    укороченных RM(1,4) (X-стабилизаторы, 4 строки: x_i) и RM(2,4)
    (Z-стабилизаторы, 10 строк: x_i, x_i*x_j) на 15 ненулевых точках GF(2)^4.
    K = ker H_Z = RM*(1,4) [15,5,7]; J = ker H_X = RM*(2,4) = Хэмминг [15,11,3]."""
    pts = range(1, 16)
    hx = [sum((1 << (p - 1)) for p in pts if (p >> i) & 1) for i in range(4)]
    hz = [sum((1 << (p - 1)) for p in pts if (p >> i) & 1) for i in range(4)] + \
         [sum((1 << (p - 1)) for p in pts if (p >> i) & 1 and (p >> j) & 1)
          for i in range(4) for j in range(i + 1, 4)]
    c = CSS(15, hz, hx, "[[15,1,3]] qRM")
    assert c.k_log == 1 and min_wt(c.J) == 3 and min_wt(c.K) == 7
    return c


def code_golay_23_1_7():
    r"""[[23,1,7]]: квантовый Голей (Steane enlargement, EC Zoo: self-dual CSS,
    11 генераторов каждого типа веса 8). Классический Голей C=[23,12,7]
    содержит свой дуал C⊥=[23,11,8] (укорочение расширенного Голая [24,12,8]),
    поэтому H_Z = H_X = базис C⊥ — самортогонален. K = ker H_Z = C,
    SX = SZ = C⊥, k = 23−11−11 = 1, d = min wt(C\C⊥) = 7.
    (Фикс E4: прежний падеж был из-за бага gf2_nullspace — без полного
    Gauss–Jordan базис C⊥ считался неверно.)"""
    g = 0
    for coef in [11, 10, 6, 5, 4, 2, 0]:  # x^11+x^10+x^6+x^5+x^4+x^2+1
        g ^= 1 << coef
    C = span_set([g << i for i in range(12)])
    assert len(C) == 4096 and min_wt(C) == 7, (len(C), min_wt(C))
    Hz = gf2_nullspace(list(C), 23)
    assert len(Hz) == 11
    assert all(min_wt([h]) == 8 for h in Hz), [bin(h).count("1") for h in Hz]
    assert all(bin(a & b).count("1") % 2 == 0 for a in Hz for b in Hz), "C⊥ self-orth"
    c = CSS(23, Hz, Hz, "[[23,1,7]] Golay")
    assert c.k_log == 1 and quantum_distance(c) == 7
    return c


if __name__ == "__main__":
    print("=== Реальные коды: критерий видимости ===\n")
    analyze_code(CSS(2, [], [0b11], "[[2,1]] degenerate"))
    print()
    analyze_code(CSS(4, [0b1111], [0b1111], "[[4,2,2]] iceberg"))
    print()
    analyze_code(code_steane())
    print()
    analyze_code(code_shor())
    print()
    analyze_code(code_bch_15_7())
    print()
    analyze_code(code_qrm_15_1_3())
    print()
    analyze_code(code_golay_23_1_7())
    print("\nГотово.")
