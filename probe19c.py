"""Раунд 19, часть 3: проверка излучательного критерия (S_R).

  rho_R[a,a'] = 2^{-rank} * omega^{pc(a&v_low)-pc(a'&v_low)} * [a,a' in im, a^a' in D]
  где D = ker(pi_R) = {delta: (0,delta) in K}, im = pi_R(K), rank = dim im.

  (S_R): для всех delta in D, delta != 0:
         (pc(a&delta&v_low) - pc(0&delta&v_low)) % 4 == 0  для всех a in im.
  Гипотеза L3': rho_R - смешанное стабилизерное состояние <=> (S_R).
  Дополнительно: порог магии = первый r, где (S_R) нарушимо.
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe19 as P  # noqa: E402
import probe19b as PB  # noqa: E402
import real_codes  # noqa: E402


def criterion_SR(D, im, vlow, r):
    if len(D) <= 1:
        return True
    for d in D:
        if d == 0:
            continue
        base = bin(0 & d & vlow).count("1")
        for a in im:
            if (bin(a & d & vlow).count("1") - base) % 4 != 0:
                return False
    return True


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    mism = mism1 = mism2 = 0
    threshold = None
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        dimD = int(np.log2(len(D)))
        rank = int(np.log2(len(im)))
        pred_purity = 2.0 ** (dimD - rank)
        ns = nstab = 0
        bad_vlows = []
        for v in vs:
            amp = P.state_vec(K, v, n)
            A = amp.reshape(1 << (n - r), 1 << r)
            rho = A.conj().T @ A
            purity = float(np.real(np.trace(rho @ rho)))
            if abs(purity - pred_purity) > 1e-9:
                mism1 += 1
            if n > r:
                A2 = P.state_vec(K, v ^ (1 << (n - 1)), n).reshape(1 << (n - r), 1 << r)
                if np.max(np.abs(rho - (A2.conj().T @ A2))) > 1e-9:
                    mism2 += 1
            stab_pat = P.probe_state(amp, n, r)[2]
            stab_SR = criterion_SR(D, im, v & mask, r)
            ns += 1
            nstab += int(stab_pat)
            if stab_pat != stab_SR:
                mism += 1
            if stab_pat and (v & mask) not in bad_vlows:
                bad_vlows.append(v & mask)
        if nstab < ns and threshold is None:
            threshold = r
        print(f"r={r:2d} dimD={dimD} rank={rank} purity={pred_purity} "
              f"stab%={100*nstab/ns:5.1f} стабильные v_low={bad_vlows[:6]}"
              f"{'...' if len(bad_vlows) > 6 else ''} "
              f"[L3' mism={mism} L1 mism={mism1} L2 mism={mism2}]", flush=True)
    verdict = "OK" if (mism + mism1 + mism2) == 0 else \
        f"РАСХОЖДЕНИЯ: L3'={mism} L1={mism1} L2={mism2}"
    print(f"--- {label}: порог магии r*={threshold}; {verdict}", flush=True)
    return mism, mism1, mism2, threshold


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tm = tm1 = tm2 = 0
    thr = {}
    if which in ("all", "steane"):
        c = real_codes.code_steane()
        m, m1, m2, t = run_family("Steane[[7,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tm, tm1, tm2 = tm + m, tm1 + m1, tm2 + m2
        thr["Steane"] = t
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        m, m1, m2, t = run_family("Shor[[9,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tm, tm1, tm2 = tm + m, tm1 + m1, tm2 + m2
        thr["Shor"] = t
    if which in ("all", "rand8"):
        for i in range(4):
            K = P.random_subspace(8, 4, rng)
            m, m1, m2, t = run_family(f"rand8#{i}", K, 8, list(range(1 << 8)), 8)
            tm, tm1, tm2 = tm + m, tm1 + m1, tm2 + m2
            thr[f"rand8#{i}"] = t
    if which in ("all", "rand10"):
        for i in range(2):
            K = P.random_subspace(10, 5, rng)
            vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
            m, m1, m2, t = run_family(f"rand10#{i}", K, 10, vs, 10)
            tm, tm1, tm2 = tm + m, tm1 + m1, tm2 + m2
            thr[f"rand10#{i}"] = t
    print(f"\nИТОГ: L1 (чистота) расхождений: {tm1}; L2 (нет волос) расхождений: {tm2}; "
          f"L3' ((S_R) vs паттерн) расхождений: {tm}")
    print("Пороги магии r*:", thr, flush=True)


if __name__ == "__main__":
    main()
