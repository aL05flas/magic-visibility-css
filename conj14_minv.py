"""
Раунд 14 (пункт 2 плана): C25-аналитика — комбинаторика подкубов K, закон minV ~ x2
на единицу d = n - r_Z (двухгорлышковая картина раунда 8b).

СТРУКТУРА (всё доказано руками в REPORT_ROUND14.md, здесь — численная валидация):

  Кандидат (i): u in SZ (строка H_Z), k in K, wt(u&k) =: s = 0 (mod 8), u&k != 0.
  t := u&k; L := K_W = {k' in K : k' ⊆ k}  (подпространство K, dim e).
  Нарушители (ii): k' in L с wt(u&k') = wt(t&k') <> 0 (mod 8); V(u,k) = их число.

  КЛЮЧЕВАЯ СТРУКТУРА (Theta 14.1):
    так как u in K^perp: wt(t&x) чётно для всех x in K, в частности для x in L;
    t&x ⊆ t (поточечно), поэтому
      s = 8:  wt(t&x) % 8 == 0  <=>  t&x ∈ {0, t}
      => необ violators = A ⊔ B, A = {x in L: t&x = 0} (подпространство, dim c),
         B = {x in L: t&x = t} — пусто или смежный класс y0 + A (y0: t&y0 = t)
      => ТОЧНАЯ ФОРМУЛА  V = 2^e - 2^c * (1 + [1_S in M]),  M = проекция L на supp(t)
    общее s = 0 mod 8: необ violators = {x in L: t&x in Z_S},
      Z_S = {z <= t: wt(z) = 0 mod 8}, |Z_S| = Z(s) = sum_j C(s,j), j = 0 (8)
      => ОЦЕНКА  V >= 2^e - 2^c * Z(s), причём c >= e - (s-1)  (M ⊆ чётные веса)
      => V >= 2^e * (1 - Z(s)/2^(s-1));  для s = 8: V >= (63/64) * 2^e.

  СЛЕДСТВИЕ (Theta 14.3, 解释 горлышка (ii)): V = 0 <=> t&x ∈ {0, t} на всём L
    <=> проекция K_W на supp(u&k) лежит в {0, все-единицы}.

ЧАСТЬ A (валидация структуры): на всех (i)-кандидатах случайных кодов
  A1. точная формула V = 2^e - 2^c (1 + [1_S in M]) при s = 8 — 0 нарушений;
  A2. оценка V >= 2^e - 2^c * Z(s) при всех s — 0 нарушений;
  A3. A — подпространство, B — смежный класс A (или пусто) — 0 нарушений;
  A4. V = 0 <=> t&x ∈ {0,t} на L — 0 нарушений.

ЧАСТЬ B (закон x2): протокол раунда 8b — witness/без-witness (t4_witness_fast),
  minV только по кодам БЕЗ свидетеля; у argmin-кандидата фиксируем (s, e, c, 1_S in M);
  сводная таблица по d: средний minV, среднее e_*, доля argmin с c = 0 и 1_S in M.
"""
import math
import random
import sys
import time

import numpy as np

sys.path.insert(0, '.')
from sweep5 import random_code
from conj6_e2c import t4_witness_fast


def pc(x):
    return bin(int(x)).count('1')


def pcv(arr):
    arr = np.asarray(arr)
    out = np.array([pc(v) for v in arr.ravel()], dtype=np.int64)
    return out.reshape(arr.shape)


def zbinom(s):
    """Z(s) = #{z <= t : wt(z) = 0 mod 8} = sum C(s, 8j)."""
    return sum(math.comb(s, j) for j in range(0, s + 1, 8))


def candidate_decomp(c, i, j):
    """Разложение кандидата (SZ[i], K[j]): возвращает dict со структурой."""
    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
    Karr = np.array(sorted(c.K), dtype=np.int64)
    u, k = int(SZarr[i]), int(Karr[j])
    S = u & k
    s = pc(S)
    KW = Karr[(Karr & ~k) == 0]
    e = len(KW).bit_length() - 1
    xS = KW & S
    img = np.unique(xS)
    dimM = img.size.bit_length() - 1
    cdim = e - dimM
    has_one = bool((xS == S).any())
    wts = pcv(xS)
    V = int((wts % 8 != 0).sum())
    nonV = int((wts % 8 == 0).sum())
    # A = {x in L: t&x = 0}, B = {x in L: t&x = t}
    A = KW[xS == 0]
    B = KW[xS == S]
    res = dict(u=u, k=k, S=S, s=s, e=e, c=cdim, dimM=dimM, has_one=has_one,
               V=V, KW=KW, A=A, B=B, xS=xS, wts=wts, nonV=nonV)
    return res


def check_candidate(res, counters):
    """Проверки A1–A4 на одном кандидате. Возвращает число нарушений."""
    bad = 0
    e, c, s, V = res['e'], res['c'], res['s'], res['V']
    A, B, KW = res['A'], res['B'], res['KW']
    # A3: A — подпространство
    if A.size:
        Aset = set(int(a) for a in A)
        for a in A:
            for b in A:
                if int(a) ^ int(b) not in Aset:
                    bad += 1
                    counters['A3'] += 1
                    if counters['A3'] <= 3:
                        print(f"  !! A3: A не подпространство", flush=True)
                break
            if bad:
                break
    # A3: B пусто или смежный класс A (B = y0 ^ A)
    if B.size:
        y0 = int(B[0])
        As = set(int(a) for a in A)
        if set(int(b) for b in B) != {y0 ^ a for a in As}:
            bad += 1
            counters['A3'] += 1
            if counters['A3'] <= 3:
                print("  !! A3: B не смежный класс A", flush=True)
    # A1: точная формула при s = 8
    if s == 8:
        ident = (1 << e) - (1 << c) * (1 + int(res['has_one']))
        if V != ident:
            bad += 1
            counters['A1'] += 1
            if counters['A1'] <= 3:
                print(f"  !! A1: s=8 e={e} c={c} ед={res['has_one']} V={V} формула={ident}", flush=True)
    # A2: оценка V >= 2^e - 2^c Z(s)
    if V < (1 << e) - (1 << c) * zbinom(s):
        bad += 1
        counters['A2'] += 1
        if counters['A2'] <= 3:
            print(f"  !! A2: s={s} e={e} c={c} V={V} < 2^e-2^c*Z(s)={(1 << e) - (1 << c) * zbinom(s)}", flush=True)
    # A2b: c >= e - (s-1)
    if c < e - (s - 1):
        bad += 1
        counters['A2b'] += 1
        if counters['A2b'] <= 3:
            print(f"  !! A2b: c={c} < e-(s-1)={e - s + 1}", flush=True)
    # A4: V = 0 <=> t&x in {0, t} на всём L
    v0 = (V == 0)
    all01 = bool(np.isin(res['xS'], [0, res['S']]).all())
    if v0 != all01:
        bad += 1
        counters['A4'] += 1
        if counters['A4'] <= 3:
            print("  !! A4: V=0 не эквивалентно t&x in {0,t}", flush=True)
    # доп: необ violators = |Z_S ∩ M| * 2^c (точное общее s)
    zs = len({int(w) for w in res['wts'] if w % 8 == 0})
    if res['nonV'] != zs * (1 << c):
        bad += 1
        counters['nonV'] += 1
        if counters['nonV'] <= 3:
            print(f"  !! nonV: {res['nonV']} != |Z_S∩M|*2^c = {zs} * {1 << c}", flush=True)
    return bad


def part_a():
    rng = random.Random(20261)
    t0 = time.time()
    counters = {'A1': 0, 'A2': 0, 'A2b': 0, 'A3': 0, 'A4': 0, 'nonV': 0}
    ncand = 0
    ncodes = 0
    ns = {}
    print("=== ЧАСТЬ A: структура V(u,k) на всех (i)-кандидатах ===", flush=True)
    for n in (9, 10, 11, 12):
        for r_z in range(max(1, n - 7), n):
            for r_x in (1, 2):
                if r_z + r_x > n:
                    continue
                want = {9: 6, 10: 5, 11: 4, 12: 4}[n]
                got, tries = [], 0
                while len(got) < want and tries < want * 40:
                    tries += 1
                    cc = random_code(rng, n, r_z, r_x)
                    if cc is not None:
                        got.append(cc)
                for c in got:
                    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
                    Karr = np.array(sorted(c.K), dtype=np.int64)
                    P = pcv(SZarr[:, None] & Karr[None, :])
                    cand = (P % 8 == 0) & ((SZarr[:, None] & Karr[None, :]) != 0)
                    for i, j in np.argwhere(cand):
                        res = candidate_decomp(c, int(i), int(j))
                        ncand += 1
                        ns[res['s']] = ns.get(res['s'], 0) + 1
                        check_candidate(res, counters)
                    ncodes += len(got)
        print(f"  n={n} готово: кодов {ncodes}, кандидатов {ncand}, "
              f"нарушений {sum(counters.values())}, t={time.time()-t0:.0f}s", flush=True)
    print(f"\nитог Части A: кодов {ncodes}, кандидатов {ncand}, нарушений: "
          f"{sum(counters.values())} {counters}", flush=True)
    print("распределение s = wt(u&k):", dict(sorted(ns.items())), flush=True)
    print(f"время части A: {time.time() - t0:.0f}s", flush=True)


def part_b():
    rng = random.Random(20262)
    t0 = time.time()
    print("\n=== ЧАСТЬ B: закон x2 (протокол 8b + разложение argmin) ===", flush=True)
    print("n r_z r_x d | кодов | witness | i_no_wit | no_i | minV=0(бeз свид) | "
          "сред minV (без свид) | argmin s,e,c,ед | ср e_*", flush=True)
    agg = {}
    for n in (9, 10, 11, 12):
        for r_z in range(max(1, n - 7), n):
            for r_x in (1, 2):
                if r_z + r_x > n:
                    continue
                want = {9: 15, 10: 12, 11: 8, 12: 8}[n]
                got, tries = [], 0
                while len(got) < want and tries < want * 40:
                    tries += 1
                    cc = random_code(rng, n, r_z, r_x)
                    if cc is not None:
                        got.append(cc)
                nw = nwi = nnoi = 0
                minvs,eargs, flags = [], [], []
                for c in got:
                    wit = t4_witness_fast(c)
                    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
                    Karr = np.array(sorted(c.K), dtype=np.int64)
                    P = pcv(SZarr[:, None] & Karr[None, :])
                    cand = (P % 8 == 0) & ((SZarr[:, None] & Karr[None, :]) != 0)
                    if wit is not None:
                        nw += 1
                        continue
                    if not cand.any():
                        nnoi += 1
                        continue
                    nwi += 1
                    best = None
                    for i, j in np.argwhere(cand):
                        res = candidate_decomp(c, int(i), int(j))
                        if best is None or res['V'] < best['V']:
                            best = res
                    minvs.append(best['V'])
                    eargs.append(best['e'])
                    flags.append((best['c'] == 0, best['has_one'], best['s']))
                d = n - r_z
                mv0 = sum(1 for x in minvs if x == 0)
                m1 = float(np.mean(minvs)) if minvs else float('nan')
                me = float(np.mean(eargs)) if eargs else float('nan')
                c0 = sum(1 for f in flags if f[0])
                h1 = sum(1 for f in flags if f[1])
                s8 = sum(1 for f in flags if f[2] == 8)
                det = f"{minvs[0] if minvs else '-'}"
                if minvs:
                    bm = min(zip(minvs, eargs, flags), key=lambda z: z[0])
                    det = f"s={bm[2][2]},e={bm[1]},c={bm[2][0]},ед={int(bm[2][1])},V={bm[0]}"
                if minvs:
                    agg.setdefault(d, []).append(m1)
                print(f"{n} {r_z} {r_x} {d} | {len(got)} | {nw} | {nwi} | {nnoi} | {mv0} | "
                      f"{m1:6.2f} | {det} | e*={me:.2f} c0:{c0}/{len(flags)} "
                      f"ед:{h1}/{len(flags)} s8:{s8}/{len(flags)}", flush=True)
    print("\nагрегат по d (средний minV, кодов без свидетеля):", flush=True)
    for d in sorted(agg):
        print(f"  d={d}: {np.mean(agg[d]):.2f}  (ячеек {len(agg[d])})", flush=True)
    print(f"время части B: {time.time() - t0:.0f}s", flush=True)


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'a':
        part_a()
    elif len(sys.argv) > 1 and sys.argv[1] == 'b':
        part_b()
    else:
        part_a()
        part_b()
