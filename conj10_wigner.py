"""
Раунд 10 (v2): стабилизаторный критерий (S) (C27) — числовая валидация моста
к Wigner-негативности.

Состояние: |psi_v> = (1/sqrt(|K|)) sum_{x in K} g_v(x) |x>, g_v(x) = omega^{wt(v&x) mod 8}.

Критерий (A) — «характер» (Т10.1 в Lean, physical.lean Часть VII):
  (A)  <=>  forall x,k in K: wt(v&x&k) = 0 (mod 4)  <=>  g_v|_K — характер группы K
  =>  стабилизатор (Гросс) => N = 0.  ДОСТАТОЧНОЕ, но НЕ НЕОБХОДИМОЕ:
  на контрпримере n=9 есть 28 v с N=0 вне (A) (v=6: фаза i^a — квадратичный
  «кластерный» тип, 512 стабилизирующих Поливов — матричная проверка).

Критерий (S) — ПОЛНЫЙ стабилизаторный (C27, руки+числа):
  (S)(v)  <=>  forall u in K:
     (i)  t := v&u in K^perp            (т.е. wt(y&t) чётно для всех y in K);
     (ii) y -> (wt(y&t)/2 mod 2) линейна на K.
  Выведен из условий на собственные Поливы: g(y+u)/g(y) =
  omega^{natdot(v,u)} * i^{-wt(y&(v&u))}; фаза должна быть характером K^perp-сдвига.
  (S) => |psi_v> стабилизатор (группа G = {(u, w(u)+s)}) => N = 0 (Гросс, нечётные n);
  обратное строго для нечётных n. (A) => (S) (хрон = случай chi = 0).

Проверяем на всех v всех кодов проекта:
  1. N > 0  <=>  not (S)   (ГЛАВНАЯ метрика disc_S; ожидание: 0 расхождений);
  2. N > 0  <=>  not (A)   (для контекста — известные 28 «лишних» на контрпримере);
  3. Т10.3: если (A) и v видимо, то ЕСТЬ линейный свидетель веса 4 (mod 8)
     (при (A) все веса ∈ {0,4}, visible ⟺ ∃k: вес 4 — точная форма Т10.3).
Санити контрпримера: v=0 => (S); v=6 => (S); v=2, v=255 => not (S).
"""
import time

import numpy as np

from css_core import CSS, popcount_vec
from real_codes import code_steane, code_shor, gf2_nullspace
from sweep5 import span_set
from conj7_wigner import WignerCalc


def basis_coords(Kidx):
    """Базис K (жадно, старшие биты как pivots) + координаты C (m x k)."""
    m = len(Kidx)
    piv_val, piv_tr = {}, {}
    basis_idx, basis_vals = [], []
    trs = [0] * m
    for idx in range(m):
        val = int(Kidx[idx])
        tr = 0
        while val:
            p = val.bit_length() - 1
            if p in piv_val:
                val ^= piv_val[p]
                tr ^= piv_tr[p]
            else:
                j = len(basis_vals)
                piv_val[p] = val
                piv_tr[p] = tr | (1 << j)
                basis_vals.append(val)
                basis_idx.append(idx)
                trs[idx] = tr | (1 << j)
                break
        else:
            trs[idx] = tr
    k = len(basis_vals)
    C = np.array([[(trs[i] >> j) & 1 for j in range(k)] for i in range(m)],
                 dtype=np.int64)
    return np.array(basis_idx, dtype=np.int64), C


def critS(wc, basis_rows, CT, v):
    """Критерий (S): forall u in K: t=v&u in K^perp и wt(y&t)/2 линейна по y in K."""
    Kidx = wc.Kidx
    T = popcount_vec((v & Kidx)[:, None] & Kidx[None, :])   # wt(y & (v&u))
    even = ((T % 2) == 0).all(axis=1)                        # (i) по строкам u
    Gm = (T >> 1) & 1                                        # wt(y&t)/2 mod 2
    PRED = (Gm[:, basis_rows] @ CT) % 2                      # (ii) линейность
    lin = (PRED == Gm).all(axis=1)
    return bool((even & lin).all())


def critA(c, v):
    """(A): forall x,k in K: wt(v&x&k) % 4 == 0 (характер)."""
    T3 = popcount_vec(c.Kidx[:, None] & c.Kidx[None, :] & v)
    return bool(((T3 % 4) == 0).all())


def critB(c, v):
    """(B): forall k in K: wt(v&k) % 4 == 0."""
    return bool(((popcount_vec(c.Kidx & v) % 4) == 0).all())


def weights_mod8(c, v):
    return np.unique((popcount_vec(c.Kidx & v) % 8).tolist())


def counterexample_n9():
    K9 = span_set([255, 257])
    HZ = gf2_nullspace(sorted(K9), 9)
    return CSS(9, HZ, [255], "n=9 counterexample")


def run_code(name, c):
    n = c.n
    wc = WignerCalc(c)
    basis_rows, C = basis_coords(wc.Kidx)
    CT = C.T
    vs = range(1 << n)
    t0 = time.time()
    disc_S = disc_A = 0
    n_pos = n_S = n_A = 0
    ex_S, ex_A = [], []
    t103_bad = []
    t103_checked = 0
    report_every = max(1, (1 << n) // 8)
    for v in vs:
        _, _, neg = wc.wigner(v)
        isneg = neg > 1e-9
        s, a = critS(wc, basis_rows, CT, v), critA(c, v)
        n_pos += int(isneg)
        n_S += int(s)
        n_A += int(a)
        if isneg != (not s):
            disc_S += 1
            if len(ex_S) < 5:
                ex_S.append((v, float(neg), s))
        if isneg == a:
            disc_A += 1
            if len(ex_A) < 5:
                ex_A.append((v, float(neg), a))
        if a:
            wm = weights_mod8(c, v)
            if (wm != 0).any():
                t103_checked += 1
                # Т10.3: при (A) visible ⟺ ∃k: вес 4 (mod 8); при (A) все веса ∈ {0,4},
                # поэтому проверяем существование свидетеля веса 4, а не «все по 4».
                if not (wm == 4).any():
                    t103_bad.append((v, wm.tolist()))
        if (v + 1) % report_every == 0:
            print(f"   [{name}] прогресс {v+1}/{1 << n}, disc_S={disc_S} "
                  f"[{time.time()-t0:.1f}s]", flush=True)
    print(f"== {name}: n={n}, |K|={wc.m} [{time.time()-t0:.1f}s]", flush=True)
    print(f"   всего v={1 << n}: N>0: {n_pos}, (S)-стабилизатор: {n_S}, "
          f"(A)-характер: {n_A}", flush=True)
    print(f"   РАСХОЖДЕНИЙ N>0 <-> not(S): {disc_S} {ex_S if ex_S else ''}", flush=True)
    print(f"   расхождений N>0 <-> not(A): {disc_A} {ex_A if ex_A else ''}", flush=True)
    print(f"   Т10.3 (A и visible => есть свидетель веса 4 mod 8): проверено "
          f"{t103_checked}, нарушений {len(t103_bad)} "
          f"{t103_bad[:3] if t103_bad else ''}", flush=True)
    return disc_S, disc_A, len(t103_bad)


if __name__ == "__main__":
    total = [0, 0, 0]
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]

    def bits(s):
        return sum(1 << i for i in s)

    for name, c in [
        ("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]")),
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg")),
        ("[[7,1,3]] Steane", code_steane()),
        ("[[9,1,3]] Shor", code_shor()),
        ("n=9 контрпример", counterexample_n9()),
        ("[[12,4]] STARS/FACES", CSS(12, [bits(s) for s in STARS],
                                     [bits(f) for f in FACES], "[[12,4]]")),
    ]:
        dS, dA, dT = run_code(name, c)
        total[0] += dS
        total[1] += dA
        total[2] += dT

    print(f"\nИТОГО: расхождений N>0<->not(S): {total[0]}; "
          f"N>0<->not(A): {total[1]}; нарушений Т10.3: {total[2]}", flush=True)
    print("Готово.", flush=True)
