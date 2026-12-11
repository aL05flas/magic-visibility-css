"""Раунд 19, числовая разведка: дискретный переход Пейджа для магии в CSS-модели.

Модель: состояние psi_{v,K}(x) = omega^{(pc(x&v) % 8)} / sqrt(|K|) для x in K
  (точно как в physical.lean / css_core.gate_omega).
"Испарение": разбиение кубитов на B (чёрная дыра, старшие биты) и R (излучение,
младшие r бит). rho_R = Tr_B |psi><psi|.

Наблюдаемые по r = 0..n:
  purity(r)  = Tr rho_R^2            (аналог кривой Пейджа; не зависит от v)
  M2(r)      = стабилизерная энтропия Реньи-2:
               M2 = -log2( (1/2^r) * sum_P <P>^4 ),  P - эрмитовы Pauli.
               0 для чистого стабилизера, r для I/2^r.
  stab(r)    = флаг "rho_R - стабилизерное (смешанное) состояние":
               все |<P>| in {0,1} (для чистых состояний это iff-критерий;
               для смешанных - диагностика; v=0 служит контролем).

Санити:
  S1: v = 0 (равномерная суперпозиция по K - стабилизер) => stab(r) = True при всех r.
  S2: r = n (полное состояние): stab(n) должен совпадать с crit_omega(v, full)
      (зеркало теоремы omega /Theta18: стабилизер <=> (S)).
"""
import sys
import numpy as np

sys.path.insert(0, ".")
from css_core import CSS, popcount_vec  # noqa: E402
import real_codes  # noqa: E402

TOL = 1e-7
OMEGA = np.exp(1j * np.pi / 4)


def wht_last(X):
    X = X.copy()
    m = X.shape[-1]
    h = 1
    while h < m:
        X = X.reshape(X.shape[:-1] + (m // (2 * h), 2, h))
        a, b = X[..., 0, :], X[..., 1, :]
        X = np.stack([a + b, a - b], axis=-2).reshape(X.shape[:-3] + (m,))
        h *= 2
    return X


def pauli_expectations_real(rho, r):
    w = np.arange(1 << r)
    ax = np.arange(1 << r)[:, None]
    idx = w[None, :] ^ ax
    T = rho[w[None, :], idx].astype(np.complex128)
    E = wht_last(T)
    az = np.arange(1 << r)[None, :]
    par = popcount_vec((ax & az).astype(np.int64))
    E = E * ((-1j) ** par.astype(np.int64))
    return E.real


def state_vec(K, v, n):
    amp = np.zeros(1 << n, dtype=np.complex128)
    x = np.arange(1 << n, dtype=np.int64)
    amp[K] = OMEGA ** (popcount_vec(x[K] & v) % 8).astype(np.int64)
    return amp / np.sqrt(len(K))


def probe_state(amp, n, r):
    A = amp.reshape(1 << (n - r), 1 << r)
    rho = A.conj().T @ A
    purity = float(np.real(np.trace(rho @ rho)))
    if r == 0:
        return purity, 0.0, True
    E = pauli_expectations_real(rho, r)
    m2 = -np.log2((1 << r) * np.mean(E ** 4))
    a = np.abs(E)
    stab = bool(np.all((a < TOL) | (np.abs(a - 1) < TOL)))
    return purity, float(m2), stab


def random_subspace(n, d, rng):
    while True:
        rows = [int(b) for b in rng.integers(1, 1 << n, size=2 * d)]
        piv = {}
        for x in rows:
            v = x
            while v:
                p = v.bit_length() - 1
                if p in piv:
                    v ^= piv[p]
                else:
                    piv[p] = v
                    break
        if len(piv) == d:
            basis = list(piv.values())
            s = {0}
            for b in basis:
                s |= {e ^ b for e in s}
            return np.array(sorted(s), dtype=np.int64)


def sweep(K, n, vs, rmax, label, page_ref=True):
    Karr = np.zeros(1 << n, dtype=bool)
    Karr[K] = True
    rows = []
    for r in range(0, rmax + 1):
        pur, m2s, stabs = [], [], []
        for v in vs:
            amp = state_vec(K, v, n)
            purity, m2, stab = probe_state(amp, n, r)
            pur.append(purity)
            m2s.append(m2)
            stabs.append(stab)
        stabs = np.array(stabs)
        line = (f"{label} n={n} |K|=2^{int(np.log2(len(K)))} r={r:2d} "
                f"nv={len(vs)} stab%={100*stabs.mean():5.1f} "
                f"M2 mean={np.mean(m2s):6.3f} max={np.max(m2s):6.3f} "
                f"purity={np.mean(pur):.6f}")
        if page_ref:
            line += f" page~{2.0**(-min(r, n-r)):.6f}"
        rows.append(line)
        print(line, flush=True)
    return rows


def sanity(K, n, code_label):
    print(f"--- SANITY {code_label} ---", flush=True)
    amp = state_vec(K, 0, n)
    ok = all(probe_state(amp, n, r)[2] for r in range(n + 1))
    print(f"S1 v=0: stab(r) for all r = {ok} (ожидается True)", flush=True)
    mism = 0
    n_check = (1 << n) if n <= 8 else 64
    for v in range(n_check):
        Kidx = np.array(K, dtype=np.int64)
        KA = Kidx
        found = False
        nd_all = popcount_vec(Kidx & v) % 8
        for k, ndk in zip(KA, nd_all):
            nd3 = popcount_vec(Kidx & k & v) % 8
            if np.any((2 * nd3) % 8 != ndk):
                found = True
                break
        crit_omega_magical = found
        amp = state_vec(K, v, n)
        stab_full = probe_state(amp, n, n)[2]
        if stab_full == crit_omega_magical:
            mism += 1
    print(f"S2 r=n: расхождений stab_full vs crit_omega: {mism} "
          f"(ожидается 0: stab <=> not magical)", flush=True)


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"

    if which in ("all", "steane"):
        c = real_codes.code_steane()
        sanity(c.K, c.n, "Steane[[7,1,3]]")
        sweep(c.K, c.n, list(range(1 << c.n)), c.n, "Steane")
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        sanity(c.K, c.n, "Shor[[9,1,3]]")
        sweep(c.K, c.n, list(range(1 << c.n)), c.n, "Shor")
    if which in ("all", "rand8"):
        for t in range(4):
            K = random_subspace(8, 4, rng)
            sweep(K, 8, list(range(1 << 8)), 8, f"rand8#{t}")
    if which in ("all", "rand10"):
        for t in range(3):
            K = random_subspace(10, 5, rng)
            sweep(K, 10, list(rng.integers(0, 1 << 10, size=256)), 10, f"rand10#{t}")
    if which in ("all", "bch"):
        c = real_codes.code_bch_15_7()
        vs = [int(x) for x in rng.integers(0, 1 << 15, size=256)]
        sweep(c.K, c.n, vs, 9, "BCH[[15,7,3]]")


if __name__ == "__main__":
    main()
