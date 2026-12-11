"""
Раунд 6, E2c: T4 для реальных кодов с большим |K| (Голей [[23,1,7]] и др.).

Оптимизация (ii): NOTB[i,j] = OR_{m: K_m ⊆ K_j} BAD[i,m] считается как
матричное произведение BAD @ SUBf (float32/BLAS), только по столбцам j
с wt(K_j) ≡ 0 (mod 8) — другие не могут удовлетворить (i).
"""
import time

import numpy as np

from css_core import CSS
from conj6_h1 import inv_violated
from conj6_e2b import check_t4_sufficiency, wt
from real_codes import (code_steane, code_shor, code_bch_15_7,
                        code_qrm_15_1_3, code_golay_23_1_7)


def t4_witness_fast(c):
    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
    Karr = np.array(sorted(c.K), dtype=np.int64)
    wK = np.bitwise_count(Karr)
    cols = np.where((wK % 8 == 0) & (Karr != 0))[0]          # k с условием (i)
    if len(cols) == 0:
        return None
    P = np.bitwise_count(SZarr[:, None] & Karr[None, :])      # wt(u & k')
    Pm8 = (P % 8 == 0)
    W = SZarr[:, None] & Karr[None, :]
    # (i): wt(u&k) ≡ 0 (mod 8), u&k ≠ 0
    cand_i = Pm8[:, cols] & ((W[:, cols] != 0))
    if not cand_i.any():
        return None
    # (ii): NOTB[i,j] = exists k' ⊆ K[j]: wt(u_i & k') ≢ 0 (mod 8)
    BAD = (~Pm8).astype(np.float32)
    SUBf = ((Karr[:, None] & Karr[None, cols]) == Karr[:, None]).astype(np.float32)
    NOTB = (BAD @ SUBf) > 0.5
    surv = cand_i & ~NOTB
    if not surv.any():
        return None
    # (iii): per u: exists x: wt(u & x & k) ≢ 0 (mod 4)
    idx = np.argwhere(surv)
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
        if q4[int(i)][cols[j]]:
            return int(SZarr[i]), int(Karr[cols[j]])
    return None


def check_suff_direct(c, u, k):
    """Достаточность без make_mask (для больших n): cubic_only при A=k, v=u&k
    напрямую: линейное молчание по всем k'∈K, k'⊆k, и выстрел куба."""
    Karr = np.array(sorted(c.K), dtype=np.int64)
    v = u & k
    KA = Karr[(Karr & ~k) == 0]
    lin = all(wt(int(v & kp)) % 8 == 0 for kp in KA)
    fires = any(2 * wt(int(v & x & k0)) % 8 != wt(int(v & k0)) % 8
                for k0 in KA for x in Karr)
    return lin, fires


if __name__ == "__main__":
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]

    def bits(s):
        return sum(1 << i for i in s)

    real = [
        ("[[7,1,3]] Steane", code_steane()),
        ("[[9,1,3]] Shor", code_shor()),
        ("[[12,4]] STARS/FACES", CSS(12, [bits(s) for s in STARS],
                                     [bits(f) for f in FACES], "[[12,4]]")),
        ("[[15,7,3]] BCH", code_bch_15_7()),
        ("[[15,1,3]] qRM", code_qrm_15_1_3()),
        ("[[23,1,7]] Голей", code_golay_23_1_7()),
    ]
    for name, c in real:
        t0 = time.time()
        w = t4_witness_fast(c)
        viol = inv_violated(c)
        if w:
            lin, fires = check_suff_direct(c, *w)
            ws = (f"T4: ДА (u={w[0]:b}, k={w[1]:b}, wt(u&k)={wt(w[0] & w[1])}, "
                  f"lin_silent={lin}, cub_fires={fires})")
        else:
            ws = "T4: нет"
        print(f"{name}: {ws}; INV нарушен: {viol}; |K|={len(c.K)} "
              f"[{time.time()-t0:.1f}s]", flush=True)
