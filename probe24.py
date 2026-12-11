"""
Раунд 24: эмпирическая валидация ⟹-направления классификации (S_Q) — закон величины
(Часть XIX, Θ19.MAIN).

  S_w = Σ_{a∈im} q_w(a),  q_w(a) = ω^{(4·pc(w&a) + 6·pc₃(a)) % 8},  pc₃(a) = pc(v_low&a&u);
  bichar(a,x) = (−1)^{pc4(a,x)},  pc4(a,x) = Σ_i (vR v)_i·u_i·a_i·x_i — половина полярной
  формы (β = 2·pc4);  rad β = {x ∈ im : pc(a&x&u&v_low) чётен ∀a∈im} — подгруппа im.

  Θ19.MAIN (закон величины): S_w · conj S_w = |im|·Σ_{x∈rad β} conj q_w(x).
  Θ19.3: ∃x∈rad β, q_w(x) ≠ 1  =>  S_w = 0  (механизм: инволюция a ↦ a+x, S = −S).
  Θ19.4: q_w ≡ 1 на rad β      =>  |S_w|² = |im|·|rad β|.
  Дихотомия Θ19.5: S_w = 0 ∨ |S_w|² = |im|·|rad β| (случаи разводятся тем,
  сужение характерa q_w|_{rad β} тривиально или нет).
  Θ19.7: при pc₃-линейности rad β = im (Θ18.4 как частный случай) => |S_w|² = |im|².

  Проверки (для всех семейств, всех v, всех u ∈ D, всех w ∈ F_2^r):
  RAD  rad β — подгруппа im (замкнутость по ⊕) — ожидание 0 нарушений;
  DIC  дихотомия (Θ19.3+Θ19.4 через прямую сумму): S_w = 0 <=> ∃x∈rad β: q_w(x) ≠ 1
       — ожидание 0 расхождений;
  LAW  при q_w ≡ 1 на rad β: |S_w|² = |im|·|rad β| — ожидание 0 нарушений;
  INT  информационный счётчик промежуточных 0 < |S_w|² < |im|² — они ОЖИДАЕМЫ при
       rad β ⊊ im (|S_w|² = |im|·|rad β|) и являются контрастом классификации (S_Q),
       поэтому в вердикт не входят.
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


def qw_on_rad(r, rad, u, vlow):
    """Qr[w, x] = q_w(x) для всех w ∈ F_2^r, x ∈ rad β."""
    rad_arr = np.array(rad, dtype=np.int64)
    w = np.arange(1 << r, dtype=np.int64)[:, None]
    pcwx = P.popcount_vec(w & rad_arr[None, :])
    pc3x = np.array([(vlow & x & u).bit_count() for x in rad], dtype=np.int64)
    return OMEGA ** ((4 * pcwx + 6 * pc3x[None, :]) % 8).astype(np.complex128)


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    rad_fail = dic_mism = law_viol = inter = 0
    dim_hist = {}
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = P23.PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        card_im = len(im)
        card_im2 = card_im * card_im
        dim_im = int(np.log2(card_im))
        rf = dm = lv = it = 0
        for v in vs:
            vlow = v & mask
            for u in D:
                rad, sub = P23.radical(u, vlow, im)
                if not sub:
                    rf += 1
                    continue
                card_rad = len(rad)
                dim_rad = int(np.log2(card_rad))
                dim_hist[dim_rad - dim_im] = dim_hist.get(dim_rad - dim_im, 0) + 1
                Q = qchar_matrix(r, im, u, vlow)
                S = Q.sum(axis=1)
                Qr = qw_on_rad(r, rad, u, vlow)
                nontriv = np.any(np.abs(Qr - 1.0) > TOL, axis=1)
                zeros = np.abs(S) < TOL
                dm += int(np.count_nonzero(zeros != nontriv))
                sq = np.abs(S) ** 2
                target = card_im * card_rad
                lv += int(np.count_nonzero(
                    np.abs(sq[~zeros] - target) > 1e-6 * max(1.0, target)))
                it += int(np.count_nonzero((sq > TOL) & (sq < card_im2 - TOL)))
        rad_fail += rf
        dic_mism += dm
        law_viol += lv
        inter += it
        print(f"r={r:2d} rank={dim_im} dimD={int(np.log2(len(D)))} "
              f"[rad-подгруппа viol={rf} DIC mism={dm} LAW viol={lv} "
              f"промежуточных |S|²={it} (ожидаемо при rad⊊im)]", flush=True)
    verdict = "OK" if (rad_fail + dic_mism + law_viol) == 0 else \
        f"РАСХОЖДЕНИЯ: rad={rad_fail} dic={dic_mism} law={law_viol}"
    print(f"--- {label}: сдвиги dim rad − dim im: "
          f"{dict(sorted(dim_hist.items()))}; {verdict}", flush=True)
    return rad_fail, dic_mism, law_viol, inter, dim_hist


def main():
    rng = np.random.default_rng(19)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    tr = td = tl = ti = 0
    if which in ("all", "steane"):
        c = real_codes.code_steane()
        res = run_family("Steane[[7,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tr += res[0]; td += res[1]; tl += res[2]; ti += res[3]
    if which in ("all", "shor"):
        c = real_codes.code_shor()
        res = run_family("Shor[[9,1,3]]", c.K, c.n, list(range(1 << c.n)), c.n)
        tr += res[0]; td += res[1]; tl += res[2]; ti += res[3]
    if which in ("all", "rand8"):
        for i in range(4):
            K = P.random_subspace(8, 4, rng)
            res = run_family(f"rand8#{i}", K, 8, list(range(1 << 8)), 8)
            tr += res[0]; td += res[1]; tl += res[2]; ti += res[3]
    if which in ("all", "rand10"):
        for i in range(2):
            K = P.random_subspace(10, 5, rng)
            vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
            res = run_family(f"rand10#{i}", K, 10, vs, 10)
            tr += res[0]; td += res[1]; tl += res[2]; ti += res[3]
    print(f"\nИТОГ: rad β не подгруппа: {tr}; "
          f"дихотомия (S_w=0 <=> ∃x∈rad: q_w(x)≠1) расхождений: {td}; "
          f"закон величины |S_w|²=|im|·|rad β| нарушений: {tl}; "
          f"промежуточных 0<|S_w|²<|im|² (ожидаемо при rad β ⊊ im): {ti}", flush=True)


if __name__ == "__main__":
    main()
