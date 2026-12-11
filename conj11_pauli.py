"""
Раунд 11: слой Поливов — численная валидация Т10.5/Т10.6 (physical.lean Часть VIII,
AXLE 0/0) и подсчёт стабилизирующих Поливов.

Модель (в точности Lean-определения Части VIII):
  natdot(a,b)   = wt(a&b);          natdot3(v,x,k) = wt(v&x&k);
  g_v(x)        = omega^{wt(v&x) mod 8},  omega = exp(i*pi/4);
  Psi_v(x)      = g_v(x)·[x in K]                        (нормировка 1/sqrt(m) опущена);
  (P(u,w) f)(y) = i^{natdot(u,w)} · (-1)^{natdot(w, y+u)} · f(y+u),   y+u = y XOR u.

Т10.5 (pauli_stabilizes): если (S)-условие для (u,s):
     (S)_u(s):  forall y in K: (natdot3 v y u + 2*natdot s y) % 4 = 0,
то P(u,s) Psi_v = lambda_u · Psi_v,  lambda_u = i^{u·s}·(-1)^{s·u}·omega^{u·v}.

Проверяем:
  A. Т10.5 на контрпримере n=9 (K = span{255,257}, |K|=4):
     для v in {0,2,6,255}, для КАЖДОГО u in K:
       - (S)_u разрешимо => находим s решением Гаусса GF(2);
       - проверяем гипотезу Т10.5 дословно: (wt(v&y&u)+2*wt(s&y))%4=0 для всех y in K;
       - ЯВНАЯ матрица P 512x512: ||P·psi - lambda·psi||_inf = 0;
       - lambda_матрица (из P·psi) == lambda_формула (Т10.5);
       - векторизованная проверка для всех u (без матрицы) — 0 нарушений.
  B. Подсчёт стабилизирующих пар (u,w), u in K, w in F_2^n:
     P(u,w)·psi_v = lambda·psi_v  <=>  для всех y in K:
        2*wt(y&(v&u)) ≡ 4*(w·y)  (mod 8)   [точная целочисленная арифметика]
     (при w=const-решениях: смежный класс K^perp, |K^perp| = 2^{r_Z}).
     Метрики (ожидаем 0 расхождений на всех кодах):
       B1. per-u: (S)_u  <=>  существует стабилизирующий w;
       B2. по v:  count == 2^n  <=>  (S)(v)  [критерий C27, conj10_wigner].
     Коды: контрпример n=9 (все 512 v), Steane (128), iceberg (16), [[2,1]] (4),
     Shor (512).
"""
import time

import numpy as np

from css_core import CSS, popcount_vec
from real_codes import code_steane, code_shor, gf2_nullspace
from sweep5 import span_set
from conj7_wigner import WignerCalc
from conj10_wigner import critS, basis_coords, counterexample_n9

OMEGA = np.exp(1j * np.pi / 4)
TOL = 1e-9


def pc(x):
    return bin(int(x)).count("1")


def gvec(n, v, xs):
    """g_v(x) = omega^{wt(v&x) mod 8} для массива xs."""
    return OMEGA ** (popcount_vec(xs & v) % 8)


def solve_gf2(eq_rows, rhs, n):
    """Решить s·row = b (mod 2) для всех уравнений; свободные переменные = 0."""
    rows = [(int(r) & ((1 << n) - 1), int(b) & 1) for r, b in zip(eq_rows, rhs)]
    piv = {}
    for r, b in rows:
        while r:
            p = r.bit_length() - 1
            if p in piv:
                pr, pb = piv[p]
                r ^= pr
                b ^= pb
            else:
                piv[p] = (r, b)
                break
        else:
            if b:
                return None  # несовместно
    # RREF: убираем старшие пивоты из младших строк
    for p in sorted(piv):
        for q in sorted(piv):
            if q < p and (piv[q][0] >> p) & 1:
                piv[q] = (piv[q][0] ^ piv[p][0], piv[q][1] ^ piv[p][1])
    s = 0
    for p, (r, b) in piv.items():
        if b:
            s |= 1 << p
    return s


def Su_data(c, v, u):
    """Данные (S)_u для фиксированного u in K: T[y]=wt(v&y&u), chi=(T//2)%2."""
    Kidx = c.Kidx
    T = popcount_vec(Kidx & (v & u))
    even = bool((T % 2 == 0).all())
    chi = (T >> 1) & 1
    return T, even, chi


def Su_linear(c, basis_rows, CT, v, u):
    """(S)_u целиком: (i) все T чётны; (ii) chi линеен на K (через базис)."""
    T, even, chi = Su_data(c, v, u)
    PRED = (chi[basis_rows] @ CT) % 2
    lin = bool((PRED == chi).all())
    return even and lin, T, chi


def find_s(c, basis_rows, chi, n):
    """Найти s: wt(s&y) ≡ chi(y) (mod 2) для всех y in K (решение по базису K)."""
    s = solve_gf2(c.Kidx[basis_rows], chi[basis_rows], n)
    return s


def lam_formula(v, u, s):
    """lambda_u = i^{u·s}·(-1)^{s·u}·omega^{u·v}  (Т10.5)."""
    return (1j ** pc(u & s)) * ((-1) ** pc(s & u)) * OMEGA ** (pc(v & u) % 8)


def pauli_apply_vec(n, u, s, psi):
    """(P(u,s) psi)[y] = i^{u·s}·(-1)^{s·(y+u)}·psi[y+u], y+u = y^u (векторизовано)."""
    idx = np.arange(1 << n)
    yu = idx ^ u
    sign = 1 - 2 * (popcount_vec(yu & s) % 2)      # (-1)^{s·(y+u)}, знак по y^u!
    return (1j ** pc(u & s)) * sign * psi[yu]


def pauli_matrix(n, u, s):
    """Явная матрица P(u,s): P[y,x] = i^{u·s}·(-1)^{s·(y+u)}·[x == y+u]."""
    N = 1 << n
    idx = np.arange(N)
    yu = idx ^ u
    P = np.zeros((N, N), dtype=np.complex128)
    # знак (-1)^{s·(y+u)} берётся по y+u = y^u = x, как в pauliAct
    P[idx, yu] = (1j ** pc(u & s)) * (1 - 2 * (popcount_vec(yu & s) % 2))
    return P


# ---------------------------------------------------------------- Часть A ----
def part_a():
    print("=" * 72)
    print("ЧАСТЬ A. Т10.5 (pauli_stabilizes) на контрпримере n=9: явные матрицы")
    print("=" * 72, flush=True)
    c = counterexample_n9()
    n = c.n
    Kidx = c.Kidx
    N = 1 << n
    basis_rows, C = basis_coords(Kidx)
    CT = C.T
    idx = np.arange(N)
    total_bad = 0
    n_checked = 0
    for v in [0, 2, 6, 255]:
        psi = np.zeros(N, dtype=np.complex128)
        psi[Kidx] = gvec(n, v, Kidx)
        line = []
        for u in Kidx:
            okSu, T, chi = Su_linear(c, basis_rows, CT, v, u)
            if not okSu:
                line.append(f"u={u}: ¬(S)_u")
                continue
            s = find_s(c, basis_rows, chi, n)
            assert s is not None, f"u={u}: система неразрешима при (S)_u?!"
            # гипотеза Т10.5 дословно: (natdot3 v y u + 2*natdot s y) % 4 == 0
            cond = ((T + 2 * popcount_vec(Kidx & s)) % 4 == 0).all()
            lam = lam_formula(v, u, s)
            # векторизованная проверка P·psi = lam·psi
            Ppsi_v = pauli_apply_vec(n, u, s, psi)
            err_v = float(np.abs(Ppsi_v - lam * psi).max())
            # явная матрица
            P = pauli_matrix(n, u, s)
            Ppsi = P @ psi
            err_m = float(np.abs(Ppsi - lam * psi).max())
            lam_m = Ppsi[Kidx[0]] / psi[Kidx[0]]     # psi(0) = g(0) = 1
            err_lam = float(abs(lam_m - lam))
            bad = (not cond) or err_v > TOL or err_m > TOL or err_lam > TOL
            total_bad += int(bad)
            n_checked += 1
            line.append(f"u={u}: s={s} cond={cond} err_vec={err_v:.1e} "
                        f"err_mat={err_m:.1e} err_lam={err_lam:.1e}"
                        f"{' ПЛОХО' if bad else ''}")
        print(f"v={v}: " + " | ".join(line), flush=True)
    print(f"ЧАСТЬ A ИТОГ: проверено (u,s)-пар: {n_checked}, нарушений Т10.5: "
          f"{total_bad} (ожидаем 0)", flush=True)
    return total_bad


# ---------------------------------------------------------------- Часть B ----
def stab_w_mask(n, Kidx, v, u):
    """Булева маска по w: P(u,w)·psi_v = lambda·psi_v для некоторого lambda
    <=> 2*wt(y&(v&u)) ≡ 4*(w·y) (mod 8) для всех y in K (точная арифметика)."""
    varr = np.arange(1 << n, dtype=np.int64)
    T = popcount_vec(Kidx & (v & u))                     # (m,)
    wy = popcount_vec(varr[:, None] & Kidx[None, :]) % 2  # (2^n, m)
    lhs = (2 * T) % 8                                    # (m,)
    rhs = (4 * wy) % 8                                   # {0,4}^ (2^n, m)
    return (lhs[None, :] == rhs).all(axis=1)             # bool (2^n,)


def run_code_B(name, c, vs, show_counts=()):
    n = c.n
    r_z = n - (len(c.Kidx).bit_length() - 1)   # dim K = n - r_z
    wc = WignerCalc(c)
    basis_rows, C = basis_coords(c.Kidx)
    CT = C.T
    t0 = time.time()
    disc_pu = 0      # B1: (S)_u <=> exists stabilizing w
    disc_v = 0       # B2: count == 2^n <=> (S)(v)
    ex_pu, ex_v = [], []
    n_Sv = 0
    counts = {}
    for v in vs:
        s_v = critS(wc, basis_rows, CT, v)
        n_Sv += int(s_v)
        count = 0
        for u in c.Kidx:
            okSu, _, _ = Su_linear(c, basis_rows, CT, v, u)
            mask = stab_w_mask(n, c.Kidx, v, u)
            has_w = bool(mask.any())
            count += int(mask.sum())
            if okSu != has_w and len(ex_pu) < 5:
                disc_pu += 1
                ex_pu.append((v, int(u), okSu, has_w))
        counts[v] = count
        if (count == (1 << n)) != s_v and len(ex_v) < 5:
            disc_v += 1
            ex_v.append((v, count, s_v))
    print(f"== {name}: n={n}, |K|={len(c.Kidx)}=2^{n - r_z}, "
          f"|K^perp|=2^{r_z} [{time.time() - t0:.1f}s]", flush=True)
    if show_counts:
        print("   контрольные counts: " + ", ".join(
            f"v={v}: {counts[v]}" for v in show_counts), flush=True)
    print(f"   v: {len(vs)}, (S)-стабилизаторов: {n_Sv}; "
          f"B1 расхождений per-u (S)_u<=>exists w: {disc_pu} {ex_pu if ex_pu else ''}",
          flush=True)
    print(f"   B2 расхождений count==2^n <=> (S): {disc_v} {ex_v if ex_v else ''}",
          flush=True)
    return disc_pu, disc_v


if __name__ == "__main__":
    bad_a = part_a()

    print()
    print("=" * 72)
    print("ЧАСТЬ B. Подсчёт стабилизирующих Поливов: count == 2^n <=> (S) (C27)")
    print("=" * 72, flush=True)

    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]

    def bits(sset):
        return sum(1 << i for i in sset)

    tot_pu = tot_v = 0
    for name, c, vs, show in [
        ("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]"), range(4), ()),
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg"), range(16), ()),
        ("[[7,1,3]] Steane", code_steane(), range(128), (0,)),
        ("n=9 контрпример", counterexample_n9(), range(512), (0, 2, 6, 255)),
        ("[[9,1,3]] Shor", code_shor(), range(512), (0,)),
    ]:
        dpu, dv = run_code_B(name, c, list(vs), show_counts=show)
        tot_pu += dpu
        tot_v += dv

    print()
    print(f"ИТОГО: нарушений Т10.5 (часть A): {bad_a}; "
          f"B1 (per-u (S)_u <=> exists w): {tot_pu}; "
          f"B2 (count==2^n <=> (S)): {tot_v}  — все ожидаемо 0", flush=True)
    print("Готово.", flush=True)
