"""Раунд 19, разведка часть 2: проверка трёх законов-кандидатов.

 L1 (чистота): Tr rho_R^2 = 2^{dim K_R - rank pi_R} для ВСЕХ v
    (кривая Пейджа не зависит от магии).
 L2 (нет волос): rho_R зависит только от младших r бит v.
 L3 (магия = (S) на ограниченном коде): rho_R - смешанное стабилизерное
    состояние <=> критерий (S) выполнен для пары (v_low, K_R),
    K_R = K & mask, v_low = v & mask, применённый к системе F_2^r.
    (S): для всех u in K_R существует s in F_2^r:
         (dot3(v,y,u) + 2*dot(s,y)) % 4 == 0 для всех y in K_R.
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe19 as P  # noqa: E402
from css_core import popcount_vec  # noqa: E402
import real_codes  # noqa: E402

TOL = 1e-7


def criterion_S(KR, vlow, r):
    """(S) для системы из r бит: (vlow, KR). True = стабилизер."""
    if len(KR) == 1:
        return True
    Kidx = np.array(KR, dtype=np.int64)
    ys = np.arange(1 << r, dtype=np.int64)
    inK = np.zeros(1 << r, dtype=bool)
    inK[Kidx] = True
    ysK = ys[inK]
    for u in Kidx:
        g = (popcount_vec(ysK & u & vlow) % 4).astype(np.int64)
        ok = False
        for s in range(1 << r):
            sy = (2 * popcount_vec(ysK & s)) % 4
            if np.all((g + sy) % 4 == 0):
                ok = True
                break
        if not ok:
            return False
    return True


def kernel_D(K, r):
    """D = {delta in F_2^r : (0,delta) in K} - ядро проекции K -> старшие биты."""
    return sorted(int(x) & ((1 << r) - 1) for x in K if (x >> r) == 0)


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    mism_l1 = mism_l2 = mism_l3 = 0
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = kernel_D(K, r)
        dimD = int(np.log2(len(D)))
        imgs = set(int(x) & mask for x in K)
        rank = int(np.log2(len(imgs)))
        pred_purity = 2.0 ** (dimD - rank)
        ns = nstab = 0
        for v in vs:
            vlow = v & mask
            amp = P.state_vec(K, v, n)
            A = amp.reshape(1 << (n - r), 1 << r)
            rho = A.conj().T @ A
            purity = float(np.real(np.trace(rho @ rho)))
            if abs(purity - pred_purity) > 1e-9:
                mism_l1 += 1
            # L2: возмущение старших бит v (если есть)
            if n > r:
                amp2 = P.state_vec(K, v ^ (1 << (n - 1)), n)
                A2 = amp2.reshape(1 << (n - r), 1 << r)
                rho2 = A2.conj().T @ A2
                if np.max(np.abs(rho - rho2)) > 1e-9:
                    mism_l2 += 1
            # L3
            stab_pat = P.probe_state(amp, n, r)[2]
            stab_S = criterion_S(D, vlow, r)
            ns += 1
            nstab += int(stab_pat)
            if stab_pat != stab_S:
                mism_l3 += 1
        print(f"r={r:2d} dimD={dimD} rank={rank} purity={pred_purity} "
              f"stab%(паттерн)={100*nstab/ns:5.1f} "
              f"[L1 mism={mism_l1} L2 mism={mism_l2} L3 mism={mism_l3}]",
              flush=True)
    verdict = ("OK" if (mism_l1 == mism_l2 == mism_l3 == 0)
               else f"ЕСТЬ РАСХОЖДЕНИЯ L1={mism_l1} L2={mism_l2} L3={mism_l3}")
    print(f"--- {label}: {verdict}", flush=True)
    return mism_l1, mism_l2, mism_l3


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tot = [0, 0, 0]
    if which in ("all", "steane"):
        c = real_codes.code_steane()
        tot = np.add(tot, run_family("Steane[[7,1,3]]", c.K, c.n,
                                     list(range(1 << c.n)), c.n))
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        tot = np.add(tot, run_family("Shor[[9,1,3]]", c.K, c.n,
                                     list(range(1 << c.n)), c.n))
    if which in ("all", "rand8"):
        for t in range(4):
            K = P.random_subspace(8, 4, rng)
            tot = np.add(tot, run_family(f"rand8#{t}", K, 8,
                                         list(range(1 << 8)), 8))
    if which in ("all", "rand10"):
        for t in range(2):
            K = P.random_subspace(10, 5, rng)
            tot = np.add(tot, run_family(f"rand10#{t}", K, 10,
                                         [int(x) for x in rng.integers(0, 1 << 10, size=128)],
                                         10))
    print(f"\nИТОГ: L1={tot[0]} L2={tot[1]} L3={tot[2]} расхождений", flush=True)


if __name__ == "__main__":
    main()
