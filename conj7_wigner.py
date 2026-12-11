"""
Раунд 7 (в): Wigner-негативность состояний omega-гейтов и её связь с
критериями видимости (cubic_only vs linear).

Состояние: |psi_v> = (1/sqrt(|K|)) sum_{x in K} g_v(x) |x>,
g_v(x) = exp(i*pi/4 * (popcount(x & v) % 8))  (как gate_omega в css_core).

Конвенция Wigner (F_2^n):
  P(u,v) = i^{u·v} X^u Z^v                (эрмитовы),
  A(p,q) = 2^{-n} sum_{u,v} (-1)^{p·v+q·u} P(u,v),
  W_rho(p,q) = 2^{-n} <A(p,q)> = 2^{-2n} sum_{u,v} (-1)^{p·v+q·u} <P(u,v)>.
  M[u,v] = <P(u,v)> = i^{u·v} (1/|K|) sum_x conj(g(x)) g(x^u) (-1)^{v·x};
  M[u,v] = 0 при u не из K (носитель |psi> = K).

Эффективность: u-сумма только по u in K; T[q,v] = sum_{u in K} (-1)^{q·u} M[u,v]
постоянна на смежных классах q + SZ (K^perp = SZ) -> считаем T только на
представителях классов, затем БПХ-преобразование по v-осям.

Метрика: N(rho) = sum_{p,q} |W| - 1 >= 0 (негативность Вигнера).
Санити: sum W = Tr rho = 1; W вещественно; v=0 (g=1, стабилизатор) -> N=0,
min W >= 0; n=1: v=0 (|+>) -> N=0, v=1 (T-состояние) -> N>0.

Главный вопрос (честная фиксация любого исхода, CLAIMS C21):
  N > 0  <=>  кубическая ветка стреляет (T4/capability при A=univ)?
  Отдельно сравнение с visible (crit_new): линейно-видимые стабилизаторные
  случаи (например [[2,1]], v = ZBAR[0]) ожидаемо дают N = 0.
"""
import time

import numpy as np

from css_core import CSS, popcount_vec, popcount
from real_codes import code_steane, code_shor


def wht_axes(A):
    """Преобразование Адамара 2x2 [[1,1],[1,-1]] по каждой оси (shape (2,)*k)."""
    for ax in range(A.ndim):
        A0 = np.take(A, 0, axis=ax)
        A1 = np.take(A, 1, axis=ax)
        A = np.stack([A0 + A1, A0 - A1], axis=ax)
    return A


class WignerCalc:
    def __init__(self, c: CSS):
        self.c = c
        n = c.n
        self.n = n
        self.Kidx = np.array(sorted(c.K), dtype=np.int64)
        self.m = len(self.Kidx)
        self.SZarr = np.array(sorted(c.SZ), dtype=np.int64)
        self.varr = np.arange(1 << n, dtype=np.int64)
        # представители смежных классов q + SZ
        q = self.varr[:, None]
        shifted = q ^ self.SZarr[None, :]
        self.qrep = shifted.min(axis=1)
        self.reps, self.rep_of = np.unique(self.qrep, return_inverse=True)
        self.R = len(self.reps)
        # S_R[j, u] = (-1)^{rep_j · u}, u in K
        self.S_R = 1 - 2 * (popcount_vec(self.reps[:, None] & self.Kidx[None, :]) % 2)
        # F[x, v] = (-1)^{x·v}, x in K (не зависит от v-гейта)
        self.F = (1 - 2 * (popcount_vec(self.Kidx[:, None] & self.varr[None, :]) % 2)
                  ).astype(np.float64)
        # HmU[u, x] = g(x^u)  (u-строки, x-столбцы -- согласовано с @ F[x,v])
        self.pos = np.searchsorted(
            self.Kidx, (self.Kidx[:, None] ^ self.Kidx[None, :]).T)
        # фаза i^{u·v} (u·v — скалярное произведение mod 2!) для строк u in K
        self.uph = popcount_vec(self.Kidx[:, None] & self.varr[None, :]) % 2

    def wigner(self, v):
        n, m = self.n, self.m
        nd = popcount_vec(self.Kidx & v) % 8
        G = np.exp(1j * np.pi / 4 * nd.astype(float))
        Hm = G[self.pos]                                   # H[u,x] = g(x^u)
        M0 = (Hm * np.conj(G)[None, :]) @ self.F / m       # без фазы i^{u·v}
        M0 = M0 * (1j ** self.uph)
        T = self.S_R.astype(np.float64) @ M0               # (R, 2^n)
        norm = 2.0 ** (-2 * n)
        Wrows = np.empty((self.R, 1 << n), dtype=np.float64)
        for j in range(self.R):
            Wr = wht_axes(T[j].reshape((2,) * n)) * norm
            Wrows[j] = Wr.reshape(-1).real
            im = np.abs(Wr.reshape(-1).imag).max()
            assert im < 1e-7, f"W не вещественно: {im}"
        mult = len(self.SZarr)                             # |класс| = |SZ|
        total = mult * Wrows.sum()
        neg = mult * np.abs(Wrows).sum() - 1.0
        return Wrows, total, neg


def branch_flags(c: CSS, v):
    """(linear_silent, cubic_fires, visible) при A = univ, по матрице отношений."""
    n = c.n
    Kidx = c.Kidx
    wvk = popcount_vec(Kidx & v) % 8                       # wt(v&k) mod 8
    T3 = popcount_vec(Kidx[:, None] & Kidx[None, :] & v)   # wt(v&x&k), [x,k]
    cub = ((2 * (T3 % 8)) % 8 != wvk[None, :]).any()
    lin_silent = bool((wvk == 0).all())
    visible = (not lin_silent) or cub
    return lin_silent, bool(cub), visible


def run_code(name, c, vlist=None, full=True):
    n = c.n
    wc = WignerCalc(c)
    vs = list(range(1 << n)) if full else vlist
    t0 = time.time()
    rows = []
    disc_cub = disc_vis = 0
    n_pos = n_vis = n_cub = n_linonly = 0
    ex_cub = []
    for v in vs:
        Wrows, total, neg = wc.wigner(v)
        assert abs(total - 1.0) < 1e-6, f"Tr rho != 1: {total} (v={v})"
        lin_silent, cub, vis = branch_flags(c, v)
        isneg = neg > 1e-9
        n_pos += int(isneg)
        n_vis += int(vis)
        n_cub += int(cub)
        n_linonly += int(vis and not cub)
        if isneg != cub:
            disc_cub += 1
            if len(ex_cub) < 5:
                ex_cub.append((v, neg, cub))
        if isneg != vis:
            disc_vis += 1
        if cub and lin_silent and len(ex_cub) < 8:
            pass
        rows.append((v, neg, lin_silent, cub, vis))
    # санити стабилизатора: v=0 (g=1) -> N=0, min W >= 0
    W0, tot0, neg0 = wc.wigner(0)
    wmin0 = float(W0.min())
    print(f"== {name}: n={n}, |K|={wc.m}, |SZ|={len(wc.SZarr)} "
          f"[{time.time()-t0:.1f}s]", flush=True)
    print(f"   v=0: N={neg0:.2e} (стабилизатор: ожидаем 0), "
          f"min W(v=0)={wmin0:.2e} (ожидаем >= 0)", flush=True)
    print(f"   всего v={len(vs)}: N>0: {n_pos}, visible: {n_vis}, "
          f"cubic: {n_cub}, visible-но-не-cubic (только linear): {n_linonly}",
          flush=True)
    print(f"   расхождений N>0 <-> cubic: {disc_cub} {ex_cub if ex_cub else ''}",
          flush=True)
    print(f"   расхождений N>0 <-> visible: {disc_vis}", flush=True)
    co = [(v, f"{neg:.4f}") for (v, neg, ls, cub, vis) in rows
          if cub and ls][:6]
    print(f"   cubic_only-примеры (v: N): {co if co else '-'}", flush=True)
    lo = [(v, f"{neg:.2e}") for (v, neg, ls, cub, vis) in rows
          if vis and not cub][:6]
    print(f"   linear_only-примеры (v: N): {lo if lo else '-'}", flush=True)
    return rows


if __name__ == "__main__":
    # санити n=1
    print("=== Санити n=1 (K = F_2) ===", flush=True)
    c1 = CSS(1, [], [0], "n=1 trivial") if False else CSS(1, [], [], "n=1")
    wc1 = WignerCalc(c1)
    for v in (0, 1):
        _, tot, neg = wc1.wigner(v)
        print(f"v={v}: Tr={tot:.6f}, N={neg:.6f} "
              f"(ожидаем {'0 (|+>)' if v == 0 else '>0 (T-состояние)'})",
              flush=True)

    def counterexample_n9():
        from real_codes import gf2_nullspace
        from sweep5 import span_set
        K9 = span_set([255, 257])
        HZ = gf2_nullspace(sorted(K9), 9)
        return CSS(9, HZ, [255], "n=9 counterexample")

    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]

    def bits(s):
        return sum(1 << i for i in s)

    run_code("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]"))
    run_code("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg"))
    run_code("[[7,1,3]] Steane", code_steane())
    run_code("[[9,1,3]] Shor", code_shor())
    run_code("n=9 контрпример (cubic_only)", counterexample_n9())
    run_code("[[12,4]] STARS/FACES",
             CSS(12, [bits(s) for s in STARS], [bits(f) for f in FACES],
                 "[[12,4]]"))
    print("Готово.", flush=True)
