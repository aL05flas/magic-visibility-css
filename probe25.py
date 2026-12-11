"""
Раунд 25: эмпирическая валидация полного iff классификации (S_Q) (Часть XX, Θ20).

  S_w = Σ_{a∈im} q_w(a),  q_w(a) = ω^{(4·pc(w&a) + 6·pc₃(a)) % 8},  pc₃(a) = pc(v_low&a&u);
  pc3lin (pc₃-линейность mod 4 на im): ∀ a,a' ∈ im: pc₃(a) + pc₃(a') ≡ pc₃(a+a') (mod 4);
  rad β = {x ∈ im : pc(a&x&u&v_low) чётен ∀a ∈ im} — подгруппа im.

  Проверки (для всех семейств, всех v, всех u ∈ D):
  WAL  (Θ20.0 + Walsh-тождество): Σ_w Σ_{a∈im} q_w(a) = 2^r, и поточечно
       Σ_w (−1)^{pc(w&a)} = 2^r при a = 0 и 0 при a ≠ 0 — ожидание 0 нарушений;
  EXI  (Θ20.1): ∃ w₀ с S_{w₀} ≠ 0 — ожидание 0 нарушений;
  IFF  (Θ20.MAIN, главный результат раунда): pc3lin по u <=> QuadCrit по u
       (|S_w| ∈ {0, |im|} ∀w) — ожидание 0 расхождений;
  MECH (механизм ⇒-направления): при ¬pc3lin по u — rad β ⊊ im и ∃ w₀ с
       промежуточным значением 0 < |S_{w₀}|² < |im|², причём |S_{w₀}|² = |im|·|rad β|
       — ожидание 0 нарушений; при pc3lin — rad β = im.
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe23 as P23  # noqa: E402  (тянет probe19/probe19b/probe19c/probe22/real_codes)
import real_codes  # noqa: E402

TOL = 1e-7
OMEGA = np.exp(1j * np.pi / 4)
P = P23.P


def qchar_matrix(r, im, u, vlow):
    """Q[w, a] = ω^{(4·pc(w&a) + 6·pc₃(a)) % 8} сразу для всех w ∈ F_2^r, a ∈ im."""
    im_arr = np.array(im, dtype=np.int64)
    w = np.arange(1 << r, dtype=np.int64)[:, None]
    pcwa = P.popcount_vec(w & im_arr[None, :])
    pc3 = np.array([(vlow & a & u).bit_count() for a in im], dtype=np.int64)
    return OMEGA ** ((4 * pcwa + 6 * pc3[None, :]) % 8).astype(np.complex128)


def walsh_matrix(r, im):
    """W[w, a] = (−1)^{pc(w&a)} для всех w ∈ F_2^r, a ∈ im."""
    im_arr = np.array(im, dtype=np.int64)
    w = np.arange(1 << r, dtype=np.int64)[:, None]
    return (-1.0) ** P.popcount_vec(w & im_arr[None, :]).astype(np.float64)


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    wal_fail = exi_fail = iff_mism = mech_viol = 0
    inter = 0
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = P23.PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        card_im = len(im)
        card_im2 = card_im * card_im
        wf = ef = im_ = mv = it = 0
        for v in vs:
            vlow = v & mask
            W = walsh_matrix(r, im)
            col0 = np.abs(W[:, 0].sum() - (1 << r)) > TOL
            colnz = np.any(np.abs(W[:, 1:].sum(axis=0)) > TOL)
            wal_total_bad = False
            for u in D:
                pl = P23.pc3lin_u(u, vlow, im)
                rad, sub = P23.radical(u, vlow, im)
                card_rad = len(rad)
                strict = card_rad < card_im
                Q = qchar_matrix(r, im, u, vlow)
                S = Q.sum(axis=1)
                total = S.sum()
                if col0 or colnz or np.abs(total - (1 << r)) > 1e-6 * (1 << r):
                    wf += 1
                    wal_total_bad = True
                if not np.any(np.abs(S) > TOL):
                    ef += 1
                qc = bool(np.all((np.abs(S) < TOL)
                                 | (np.abs(np.abs(S) - card_im) < TOL)))
                if pl != qc:
                    im_ += 1
                sq = np.abs(S) ** 2
                it += int(np.count_nonzero((sq > TOL) & (sq < card_im2 - TOL)))
                if not pl:
                    if not strict:
                        mv += 1
                    else:
                        w0 = int(np.argmax(sq))
                        if not (TOL < sq[w0] < card_im2 - TOL):
                            mv += 1
                        else:
                            target = card_im * card_rad
                            if np.abs(sq[w0] - target) > 1e-6 * max(1.0, target):
                                mv += 1
            if not wal_total_bad:
                pass
        wal_fail += wf
        exi_fail += ef
        iff_mism += im_
        mech_viol += mv
        inter += it
        print(f"r={r:2d} rank={int(np.log2(card_im))} dimD={int(np.log2(len(D)))} "
              f"[WAL viol={wf} EXI viol={ef} IFF mism={im_} MECH viol={mv} "
              f"промежуточных |S|²={it}]", flush=True)
    verdict = "OK" if (wal_fail + exi_fail + iff_mism + mech_viol) == 0 else \
        f"РАСХОЖДЕНИЯ: wal={wal_fail} exi={exi_fail} iff={iff_mism} mech={mech_viol}"
    print(f"--- {label}: {verdict}", flush=True)
    return wal_fail, exi_fail, iff_mism, mech_viol, inter


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tw = te = ti = tm = tt = 0
    if which in ("all", "steane"):
        c = real_codes.code_steane()
        res = run_family("Steane[[7,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tw += res[0]; te += res[1]; ti += res[2]; tm += res[3]; tt += res[4]
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        res = run_family("Shor[[9,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tw += res[0]; te += res[1]; ti += res[2]; tm += res[3]; tt += res[4]
    if which in ("all", "rand8"):
        for i in range(4):
            K = P.random_subspace(8, 4, rng)
            res = run_family(f"rand8#{i}", K, 8, list(range(1 << 8)), 8)
            tw += res[0]; te += res[1]; ti += res[2]; tm += res[3]; tt += res[4]
    if which in ("all", "rand10"):
        for i in range(2):
            K = P.random_subspace(10, 5, rng)
            vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
            res = run_family(f"rand10#{i}", K, 10, vs, 10)
            tw += res[0]; te += res[1]; ti += res[2]; tm += res[3]; tt += res[4]
    print(f"\nИТОГ: Walsh-тождество (Θ20.0) нарушений: {tw}; "
          f"существование w₀ с S≠0 (Θ20.1) нарушений: {te}; "
          f"iff (pc3lin <=> QuadCrit) расхождений: {ti}; "
          f"механизм (¬pc3lin => rad β ⊊ im и промежуточное |S|² = |im|·|rad β|) нарушений: {tm}; "
          f"промежуточных 0<|S|²<|im|² (ожидаемо при ¬pc3lin): {tt}", flush=True)


if __name__ == "__main__":
    main()
