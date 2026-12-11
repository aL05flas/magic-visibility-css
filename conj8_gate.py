"""
Раунд 8b: «всё остальное» после завершения формализации (физический слой в Lean,
physical.lean 0/0). Два ограниченных эксперимента.

ЧАСТЬ A (G3, mana): квантификация mana гейта.
  Mana-подобная величина (Gross, F_2^n): M(rho) = log2( sum |W| ) = log2(1 + N),
  где N — Wigner-негативность из conj7_wigner.py.
  Вопросы:
  A1. visible (A = univ) <=> M > 0 на реальных кодах (раунд 7: N>0 <=> cubic <=> visible;
      mana монотонна в N, так что предсказание: 0 расхождений visible vs mana>0).
  A2. Связь «количества» видимости Δ_A (A = univ) с N: среди кубически видимых v
      корреляция Δ_A <-> N (Spearman + Pearson). Замкнутая форма при A = univ:
      Δ_A^2 = 2 (1 - |S|^2/m^2), S = sum_{k in K} g_v(k), m = |K|
      (ED u u' != 0 только при u,u' in K; проверено на контрпримере n=9: Δ_A = 0.5).
  A3. Контрпример n=9: 63 линейно-видимых v с N = 0 — их Δ_A > 0 (теорема C,
      physical.lean) при нулевой mana: видимость кубической ветки, а не линейной,
      эквивалентна магии выходного состояния.

ЧАСТЬ B (G1, порог r_Z >= 7): разбор горлышка.
  Гипотеза (CLAIMS G1/C22): при малых r_Z (большая размерность d = n - r_Z кода K)
  горлышко — условие (ii): слишком много подслов k' in K, k' ⊆ k с
  wt(u&k') !== 0 (mod 8). При больших r_Z (маленький K) — горлышко (i):
  нет кандидатов веса >= 8.
  Тест: для каждого кода считаем для (i)-кандидатов (u, k) число нарушителей
  V(u,k) = #{k' in K: k' ⊆ k, wt(u&k') !== 0 mod 8}  ((ii) <=> V = 0);
  предсказание: свидетель <=> существует кандидат с V = 0 и (iii);
  min V по кодам без свидетеля растёт с d; witness всегда имеет V = 0.
"""
import random
import time

import numpy as np

from css_core import CSS, popcount_vec
from sweep5 import random_code
from conj6_e2c import t4_witness_fast
from conj7_wigner import WignerCalc, branch_flags
from real_codes import code_steane, code_shor


# ---------------------------------------------------------------- ЧАСТЬ A ----

def delta_univ(c: CSS, v):
    """Δ_A при A = univ через замкнутую форму: sqrt(2 (1 - |S|^2/m^2))."""
    nd = popcount_vec(c.Kidx & v) % 8
    G = np.exp(1j * np.pi / 4 * nd.astype(float))
    S = G.sum()
    m = len(G)
    val = 2.0 * (1.0 - abs(S) ** 2 / m ** 2)
    return float(np.sqrt(max(val, 0.0)))


def _pearson(a, b):
    a = a - a.mean()
    b = b - b.mean()
    den = np.sqrt((a * a).sum() * (b * b).sum())
    return float((a * b).sum() / den) if den > 0 else float("nan")


def _spearman(a, b):
    ra = np.argsort(np.argsort(a)).astype(float)
    rb = np.argsort(np.argsort(b)).astype(float)
    return _pearson(ra, rb)


def part_a():
    codes = []
    # [[2,1]] degenerate (как в real_codes.py)
    codes.append(CSS(2, [], [0b11], "[[2,1]]"))
    # iceberg [[4,2,2]]
    ice = CSS(4, [0b1111], [0b1111], "[[4,2,2]] iceberg")
    codes.append(ice)
    codes.append(code_steane())
    codes.append(code_shor())
    # [[12,4]] STARS/FACES — Wigner по выборке (полный обход = 1359 c, сделан в раунде 7:
    # там 0 расхождений visible vs N>0 на всех 4096 v)
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]
    bits = lambda s: sum(1 << i for i in s)
    c124 = CSS(12, [bits(s) for s in STARS], [bits(s) for s in FACES], "[[12,4]]")
    codes.append((c124, 256))

    print("=== ЧАСТЬ A: mana vs видимость vs Δ_A (A = univ, все v) ===", flush=True)
    print("код | v | visible | mana>0 | расх. | max mana | средн. mana(>0) | "
          "corr(Δ_A,N) по видимым | corr кубич.", flush=True)
    for c, samp in [(x, None) if isinstance(x, CSS) else x for x in codes]:
        n = c.n
        wc = WignerCalc(c)
        vs = (list(range(1 << n)) if samp is None
              else [int(x) for x in np.random.RandomState(8).choice(1 << n, samp, replace=False)])
        Ns, das, viss, manas = [], [], [], []
        disc = 0
        for v in vs:
            _, total, neg = wc.wigner(v)
            mana = max(0.0, np.log2(1.0 + neg))
            _, _, vis = branch_flags(c, v)
            if (mana > 1e-12) != vis:
                disc += 1
            Ns.append(neg)
            das.append(delta_univ(c, v))
            viss.append(vis)
            manas.append(mana)
        viss = np.array(viss)
        Ns = np.array(Ns)
        das = np.array(das)
        manas = np.array(manas)
        cubmask = np.array([branch_flags(c, v)[1] for v in vs])
        # корреляции среди видимых (Δ_A > 0) и среди кубических
        vm = viss & (das > 1e-12)
        if vm.sum() > 3:
            rs = _spearman(das[vm], Ns[vm])
            rp = _pearson(das[vm], Ns[vm])
        else:
            rs = rp = float("nan")
        cm = cubmask & (das > 1e-12)
        if cm.sum() > 3:
            rs2 = _spearman(das[cm], Ns[cm])
            rp2 = _pearson(das[cm], Ns[cm])
        else:
            rs2 = rp2 = float("nan")
        pos = manas > 1e-12
        print(f"{c.name}{' (выборка ' + str(samp) + ')' if samp else ''} | {len(vs)} | {int(viss.sum())} | "
              f"{int(pos.sum())} | {disc} | "
              f"{manas.max():.4f} | {manas[pos].mean() if pos.any() else 0:.4f} | "
              f"ρ={rs:.3f} r={rp:.3f} | ρ={rs2:.3f} r={rp2:.3f}", flush=True)

    # A3: контрпример n=9
    print("\n--- Контрпример n=9 (K = span{255,257}) ---", flush=True)
    v9 = np.arange(1 << 9, dtype=np.int64)
    vec = lambda b: sum(((b >> i) & 1) << i for i in range(9))
    K9 = np.array(sorted({0, vec(255), vec(257), vec(255) ^ vec(257)}), dtype=np.int64)

    class C9:
        n = 9
        Kidx = K9
        K = set(int(k) for k in K9)
        # SZ = orth(K): s·255 чётно и s·257 чётно
        SZ = [int(s) for s in range(1 << 9)
              if bin(s & 255).count("1") % 2 == 0 and bin(s & 257).count("1") % 2 == 0]

    wc9 = WignerCalc(C9())
    lin_vis_n0 = 0
    ex = []
    for v in range(1 << 9):
        _, _, neg = wc9.wigner(v)
        lin_silent, cub, vis = branch_flags(C9(), v)
        d = delta_univ(C9(), v)
        if vis and neg <= 1e-9:
            lin_vis_n0 += 1
            if len(ex) < 5:
                ex.append((v, neg, d, cub))
    print(f"видимых v с N=0 (mana=0): {lin_vis_n0} (примеры: v, N, Δ_A, cubic):", flush=True)
    for v, neg, d, cub in ex:
        print(f"  v={v:09b} N={neg:.2e} Δ_A={d:.4f} cubic={cub}", flush=True)


# ------------------------------------------------------------ ЧАСТЬ B --------

def throat_stats(c: CSS):
    """Для кода: witness есть/нет; для (i)-кандидатов min V (число нарушителей (ii));
    статус (iii) у лучших кандидатов."""
    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
    Karr = np.array(sorted(c.K), dtype=np.int64)
    P = np.bitwise_count(SZarr[:, None] & Karr[None, :])
    Pm8 = (P % 8 == 0)
    W = SZarr[:, None] & Karr[None, :]
    cand_i = Pm8 & (W != 0)
    if not cand_i.any():
        return "no_i", None, None
    BAD = (~Pm8).astype(np.float32)
    SUBf = ((Karr[:, None] & Karr[None, :]) == Karr[:, None]).astype(np.float32)
    Vmat = BAD @ SUBf                       # V[i, j] = #нарушителей k' ⊆ Karr[j]
    wit = t4_witness_fast(c)
    if wit is not None:
        # witness: найти его V (должно быть 0)
        return "witness", 0, int(Vmat.min())
    # код без свидетеля, но с (i)-кандидатами: min V по кандидатам
    vm = np.where(cand_i, Vmat, np.inf)
    return "i_no_wit", float(vm.min()), None


def part_b():
    rng = random.Random(20251)
    t0 = time.time()
    T_CAP = 25 * 60
    print("\n=== ЧАСТЬ B: горлышко r_Z >= 7 (V = #нарушителей (ii)) ===", flush=True)
    print("n r_Z r_X d | кодов | witness | i_no_wit | no_i | minV=0 без свид | "
          "средн minV (без свид) | средн minV (witness)", flush=True)
    for n in (9, 10, 11, 12):
        for r_z in range(max(1, n - 7), n):
            for r_x in (1, 2):
                if r_z + r_x > n:
                    continue
                if time.time() - t0 > T_CAP:
                    print("лимит времени — остановка", flush=True)
                    return
                ncodes = {9: 30, 10: 25, 11: 15, 12: 12}[n]
                got, tries = [], 0
                while len(got) < ncodes and tries < ncodes * 60:
                    tries += 1
                    c = random_code(rng, n, r_z, r_x)
                    if c is not None:
                        got.append(c)
                nw = nwi = nnoi = 0
                minv_nowit, minv_wit = [], []
                for c in got:
                    st, mv, mvw = throat_stats(c)
                    if st == "witness":
                        nw += 1
                        minv_wit.append(mv)
                    elif st == "i_no_wit":
                        nwi += 1
                        minv_nowit.append(mv)
                    else:
                        nnoi += 1
                d = n - r_z
                mv0 = sum(1 for x in minv_nowit if x == 0)
                m1 = np.mean(minv_nowit) if minv_nowit else float("nan")
                m2 = np.mean(minv_wit) if minv_wit else float("nan")
                print(f"{n} {r_z} {r_x} {d} | {len(got)} | {nw} | {nwi} | {nnoi} | "
                      f"{mv0} | {m1:.2f} | {m2:.2f}", flush=True)
    print(f"время части B: {time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    part_a()
    part_b()
