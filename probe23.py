"""
Раунд 23: эмпирическая валидация элементарной классификации (S_Q) (Часть XVIII, Θ18.*).

  pc3lin (pc₃-линейность mod 4 на im): ∀ a,a' ∈ im:
         (pc₃(a)+pc₃(a')) % 4 = pc₃(a^a') % 4,  pc₃(a) = pc(v_low & a & u);
         эквивалентно полярная форма β(a,a') = 2·pc(a&a'&u&v_low) ≡ 0 (mod 4).

  Проверки:
  IFF   (классификация, Θ18.4 + раунд 24): pc3lin по u <=> QuadCrit по u — 0 расхождений;
        глобально: pc3lin по всем u ∈ D <=> stab-паттерн — 0 расхождений.
  IMP   (Θ18.6): (S_R) => pc3lin — 0 нарушений.
  CONTR (контраст C37): (S_R)-fail, но pc3lin — ожидание ровно 113
        (pc₃-линейность с pc₃(a) ≡ 2 mod 4, кубические ±1-поправки C39).
  LAW   (закон величины, к раунду 24): при Σ_w ≠ 0:
        |Σ_w| = 2^{(dim im + dim rad β)/2}, rad β = {x ∈ im: pc(x&a&u&v_low) чётен ∀a} — 0 нарушений.
  ZERO  (аудит Θ18.5): каждый нулевой Σ_w объясним механизмом радикала:
        ∃ r₀ ∈ rad β с (4·pc(w&r₀) + 6·pc₃(r₀)) % 8 = 4 (фаза q_w(r₀) = ω^4 = −1).
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe19 as P  # noqa: E402
import probe19b as PB  # noqa: E402
import probe19c as PC  # noqa: E402
import probe22 as P22  # noqa: E402
import real_codes  # noqa: E402

TOL = 1e-7

_cache_xor = {}


def xor_index(im):
    """Матрица индексов im[i]^im[j] (кеш по кортежу im)."""
    key = tuple(im)
    if key not in _cache_xor:
        pos = {a: i for i, a in enumerate(key)}
        arr = np.array(key, dtype=np.int64)
        _cache_xor[key] = np.vectorize(pos.get)(arr[:, None] ^ arr[None, :])
    return _cache_xor[key]


def pc3lin_u(u, vlow, im):
    """pc₃-линейность mod 4 на im для данного u (векторно)."""
    pcs = np.array([(vlow & a & u).bit_count() for a in im], dtype=np.int64)
    px = pcs[xor_index(im)]
    return bool(np.all((pcs[:, None] + pcs[None, :]) % 4 == px % 4))


def quadcrit_u(u, vlow, im, r):
    """QuadCrit по u: |Σ_w| ∈ {0, |im|} для всех w; возвращает (флаг, массив Σ_w)."""
    c = P22.cospec_all_w(im, u, vlow, r)
    a = np.abs(c)
    return bool(np.all((a < TOL) | (np.abs(a - len(im)) < TOL))), c


def radical(u, vlow, im):
    """rad β = {x ∈ im: pc(x&a&u&v_low) чётен ∀a ∈ im}; проверка замкнутости (подгруппа)."""
    arr = np.array(im, dtype=np.int64)
    cnt = P.popcount_vec(arr[:, None] & arr[None, :] & (u & vlow))
    xs = [im[i] for i in np.nonzero(np.all(cnt % 2 == 0, axis=1))[0]]
    sub = all(((x ^ y) in set(xs)) for x in xs for y in xs)
    return xs, sub


def mech_vector(u, vlow, rad, r):
    """Для всех w ∈ F_2^r сразу: выполнен ли механизм нуля Θ18.5
    (∃ r₀ ∈ rad β с фазой q_w(r₀) = ω^4 = −1)."""
    if not rad:
        return np.zeros(1 << r, dtype=bool)
    rad_arr = np.array(rad, dtype=np.int64)
    w = np.arange(1 << r, dtype=np.int64)[:, None]
    pcw = P.popcount_vec(w & rad_arr[None, :])
    pc3r = np.array([(vlow & x & u).bit_count() for x in rad], dtype=np.int64)
    return np.any((4 * pcw + 6 * pc3r[None, :]) % 8 == 4, axis=1)


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    mism_iff = mism_glob = viol_imp = viol_law = rad_fail = 0
    contrast = zeros_total = zeros_mech = 0
    threshold = None
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        dim_im = int(np.log2(len(im)))
        nl = nsr = npl = 0
        for v in vs:
            amp = P.state_vec(K, v, n)
            stab_pat = P.probe_state(amp, n, r)[2]
            vlow = v & mask
            sr = PC.criterion_SR(D, im, vlow, r)
            pl_all = all(pc3lin_u(u, vlow, im) for u in D)
            nsr += int(sr)
            npl += int(pl_all)
            nl += int(stab_pat)
            if stab_pat != pl_all:
                mism_glob += 1
            if sr and not pl_all:
                viol_imp += 1
            if (not sr) and pl_all:
                contrast += 1
            for u in D:
                qc, c = quadcrit_u(u, vlow, im, r)
                if pc3lin_u(u, vlow, im) != qc:
                    mism_iff += 1
                rad, sub = radical(u, vlow, im)
                if not sub:
                    rad_fail += 1
                dim_rad = int(np.log2(len(rad)))
                cabs = np.abs(c)
                nz = cabs >= TOL
                zeros_total += int((~nz).sum())
                zeros_mech += int((mech_vector(u, vlow, rad, r) & ~nz).sum())
                target = 2.0 ** ((dim_im + dim_rad) / 2.0)
                viol_law += int(np.count_nonzero(np.abs(cabs[nz] - target)
                                                 > 1e-6 * max(1.0, target)))
        if npl < len(vs) and threshold is None:
            threshold = r
        print(f"r={r:2d} dimD={int(np.log2(len(D)))} rank={dim_im} "
              f"pc3lin%={100 * npl / len(vs):5.1f} stab%={100 * nl / len(vs):5.1f} "
              f"(S_R)%={100 * nsr / len(vs):5.1f} "
              f"[iff-u mism={mism_iff} glob mism={mism_glob} "
              f"(S_R)=>pl viol={viol_imp} LAW viol={viol_law} "
              f"zero mech={zeros_mech}/{zeros_total}]", flush=True)
    verdict = "OK" if (mism_iff + mism_glob + viol_imp + viol_law + rad_fail) == 0 \
        else f"РАСХОЖДЕНИЯ: iff={mism_iff} glob={mism_glob} imp={viol_imp} " \
             f"law={viol_law} rad={rad_fail}"
    print(f"--- {label}: порог pc3lin r*={threshold}; контраст (S_R)-fail-but-pc3lin "
          f"={contrast}; {verdict}", flush=True)
    return mism_iff, mism_glob, viol_imp, viol_law, rad_fail, contrast, \
        zeros_total, zeros_mech, threshold


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tiff = tgl = timp = tlaw = trad = tcon = 0
    zt = zm = 0
    thr = {}
    if which in ("all", "steane"):
        c = real_codes.code_steane()
        res = run_family("Steane[[7,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tiff += res[0]; tgl += res[1]; timp += res[2]; tlaw += res[3]
        trad += res[4]; tcon += res[5]; zt += res[6]; zm += res[7]
        thr["Steane"] = res[8]
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        res = run_family("Shor[[9,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tiff += res[0]; tgl += res[1]; timp += res[2]; tlaw += res[3]
        trad += res[4]; tcon += res[5]; zt += res[6]; zm += res[7]
        thr["Shor"] = res[8]
    if which in ("all", "rand8"):
        for i in range(4):
            K = P.random_subspace(8, 4, rng)
            res = run_family(f"rand8#{i}", K, 8, list(range(1 << 8)), 8)
            tiff += res[0]; tgl += res[1]; timp += res[2]; tlaw += res[3]
            trad += res[4]; tcon += res[5]; zt += res[6]; zm += res[7]
            thr[f"rand8#{i}"] = res[8]
    if which in ("all", "rand10"):
        for i in range(2):
            K = P.random_subspace(10, 5, rng)
            vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
            res = run_family(f"rand10#{i}", K, 10, vs, 10)
            tiff += res[0]; tgl += res[1]; timp += res[2]; tlaw += res[3]
            trad += res[4]; tcon += res[5]; zt += res[6]; zm += res[7]
            thr[f"rand10#{i}"] = res[8]
    print(f"\nИТОГ: классификация (pc3lin_u vs QuadCrit_u) расхождений: {tiff}; "
          f"глобально (pc3lin-all vs паттерн): {tgl}; "
          f"(S_R)=>pc3lin нарушений: {timp}; "
          f"контраст (S_R)-fail-but-pc3lin (C37): {tcon}; "
          f"закон величины нарушений: {tlaw}; "
          f"радикал-не-подгруппа: {trad}; "
          f"механизм нуля Θ18.5: {zm}/{zt}")
    print("Пороги pc3lin r*:", thr, flush=True)


if __name__ == "__main__":
    main()
