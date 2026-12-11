"""
Раунд 22: эмпирическая валидация полного точного L3-критерия (Θ17.3, C40).

  (S_Q): для всех u in D = LowSub K, w in F_2^r:
         |Σ_{a∈im} (−1)^{pc(w&a)} · ω^{(pc(u&v_low) + 6·pc(a&u&v_low)) % 8}| ∈ {0, |im|}
         — квадратично-знаковый критерий (QuadCrit, косплект с фазой Θ16.2).

  Проверки:
  L3  (iff Θ17.3): стабилизерность rho_R (паттерн probe19, все |E| ∈ {0,1}) <=> (S_Q).
                    Ожидание: 0 расхождений.
  SQ  (Θ17.3 в lean-конвенции Паули P(u,w)=Z^w X^u, Tr(Pρ) = ω^{2uw}Σ_y(−1)^{wy}ρ[y+u,y]):
                    та же стабилизерность в точной конвенции physical.lean. Ожидание: 0.
  SR  (контраст C37): (S_R) vs паттерн — ожидание 113 расхождений (недостаточность не
                    необходимости (S_R), доказанная в Θ17.4/Θ17.5 как достаточность).
  IMP (Θ17.4/Θ17.5): (S_R) => (S_Q) — ожидание 0 нарушений.
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe19 as P  # noqa: E402
import probe19b as PB  # noqa: E402
import probe19c as PC  # noqa: E402
import real_codes  # noqa: E402

TOL = 1e-7
OMEGA = np.exp(1j * np.pi / 4)

_cache_W = {}


def sign_matrix(r, im):
    """W[w, a] = (−1)^{pc(w&a)} для w ∈ F_2^r, a ∈ im."""
    key = (r, tuple(im))
    if key not in _cache_W:
        w = np.arange(1 << r, dtype=np.int64)[:, None]
        a = np.array(im, dtype=np.int64)[None, :]
        _cache_W[key] = (-1.0) ** P.popcount_vec(w & a).astype(np.int64)
    return _cache_W[key]


def cospec_all_w(im, u, vlow, r):
    """Σ_{a∈im}(−1)^{pc(w&a)}·ω^{(pc(u&v_low)+6·pc(a&u&v_low))%8} сразу по всем w."""
    im_arr = np.array(im, dtype=np.int64)
    ph = OMEGA ** ((P.popcount_vec(im_arr & u & vlow) * 6 + (u & vlow).bit_count()
                    ) % 8).astype(np.complex128)
    return sign_matrix(r, im) @ ph


def criterion_SQ(D, im, vlow, r):
    card = len(im)
    for u in D:
        c = cospec_all_w(im, u, vlow, r)
        a = np.abs(c)
        if not np.all((a < TOL) | (np.abs(a - card) < TOL)):
            return False
    return True


def stab_lean(rho, r):
    """StabR в точной lean-конвенции: |Tr(P(u,w)·ρ)| ∈ {0,1} для всех 4^r Паули.

    ⟨x|P(u,w)|y⟩ = ω^{2·pc(u&w)}·(−1)^{pc(w&y)}·[x = y^u], фаза единичного модуля,
    поэтому |⟨P(u,w)⟩| = |Σ_y (−1)^{pc(w&y)}·ρ[y^u, y]|.
    """
    ax = np.arange(1 << r, dtype=np.int64)
    T = rho[ax[:, None] ^ ax[None, :], ax[None, :]].astype(np.complex128)
    E = P.wht_last(T)
    a = np.abs(E)
    return bool(np.all((a < TOL) | (np.abs(a - 1) < TOL)))


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    mism_sq = mism_lean = mism_sr = viol_imp = 0
    threshold = None
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        ns = nsq = nl = nsr = nimp = 0
        for v in vs:
            amp = P.state_vec(K, v, n)
            stab_pat = P.probe_state(amp, n, r)[2]
            A = amp.reshape(1 << (n - r), 1 << r)
            rho = A.conj().T @ A
            vlow = v & mask
            sq = criterion_SQ(D, im, vlow, r)
            sr = PC.criterion_SR(D, im, vlow, r)
            ns += 1
            nsq += int(sq)
            nl += int(stab_lean(rho, r))
            nsr += int(sr)
            if stab_pat != sq:
                mism_sq += 1
            if stab_pat != stab_lean(rho, r):
                mism_lean += 1
            if stab_pat != sr:
                mism_sr += 1
            if sr and not sq:
                viol_imp += 1
        if nsq < ns and threshold is None:
            threshold = r
        print(f"r={r:2d} dimD={int(np.log2(len(D)))} rank={int(np.log2(len(im)))} "
              f"stab%={100 * nsq / ns:5.1f} "
              f"[L3(S_Q) mism={mism_sq} lean mism={mism_lean} "
              f"(S_R) mism={mism_sr} (S_R)=>(S_Q) viol={viol_imp}]", flush=True)
    verdict = "OK" if (mism_sq + mism_lean + viol_imp) == 0 else \
        f"РАСХОЖДЕНИЯ: L3={mism_sq} lean={mism_lean} viol={viol_imp}"
    print(f"--- {label}: порог магии r*={threshold}; контраст (S_R) mism={mism_sr}; "
          f"{verdict}", flush=True)
    return mism_sq, mism_lean, mism_sr, viol_imp, threshold


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tm = tl = tsr = tv = 0
    thr = {}
    if which in ("all", "steane"):
        c = real_codes.code_steane()
        m, l, s, vi, t = run_family("Steane[[7,1,3]]", c.K, c.n,
                                    list(range(1 << c.n)), c.n)
        tm, tl, tsr, tv = tm + m, tl + l, tsr + s, tv + vi
        thr["Steane"] = t
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        m, l, s, vi, t = run_family("Shor[[9,1,3]]", c.K, c.n,
                                    list(range(1 << c.n)), c.n)
        tm, tl, tsr, tv = tm + m, tl + l, tsr + s, tv + vi
        thr["Shor"] = t
    if which in ("all", "rand8"):
        for i in range(4):
            K = P.random_subspace(8, 4, rng)
            m, l, s, vi, t = run_family(f"rand8#{i}", K, 8, list(range(1 << 8)), 8)
            tm, tl, tsr, tv = tm + m, tl + l, tsr + s, tv + vi
            thr[f"rand8#{i}"] = t
    if which in ("all", "rand10"):
        for i in range(2):
            K = P.random_subspace(10, 5, rng)
            vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
            m, l, s, vi, t = run_family(f"rand10#{i}", K, 10, vs, 10)
            tm, tl, tsr, tv = tm + m, tl + l, tsr + s, tv + vi
            thr[f"rand10#{i}"] = t
    print(f"\nИТОГ: L3 ((S_Q) vs паттерн, iff Θ17.3) расхождений: {tm}; "
          f"lean-Паули расхождений: {tl}; (S_R)=>(S_Q) нарушений: {tv}; "
          f"контраст (S_R) vs паттерн (C37): {tsr}")
    print("Пороги магии r*:", thr, flush=True)


if __name__ == "__main__":
    main()
