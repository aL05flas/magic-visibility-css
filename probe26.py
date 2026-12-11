"""
Раунд 26: эмпирическая валидация точной фазы квадрата гауссовой суммы (Часть XXI, Θ21).


  S_w = Σ_{a∈im} q_w(a),  q_w(a) = ω^{(4·pc(w&a) + 6·pc3(a)) % 8},  pc3(a) = pc(c&a),
  c = v_low & u;  pc4(a,b) = pc(c&a&b);
  Z = {b ∈ im : ∀ a ∈ im, (pc3(a) + pc4(a,b)) % 2 = 0}  (слой b₀ + rad β).

  Все объекты (rad β, Z, q_w, S_w) зависят от v,u только через c = v_low & u —
  цикл по различным c.

  Проверки (все семейства, все v, все u ∈ D, все w):
  IDZ   (Θ21.MAIN-кандидат): S_w² = |im|·Σ_{b∈Z} q_w(b) — ожидание 0 нарушений;
  ZNE   : Z ≠ ∅ всегда — ожидание 0 нарушений;
  ZCARD : |Z| = |rad β| — ожидание 0 нарушений;
  EXACT : S_w² = |im|·q_w(b₀)·Σ_{r∈rad β} q_w(r) для b₀ = min Z (безусловно) — 0 нарушений;
  PHASE : ζ_w = S_w/|S_w| ∈ μ₈ при S_w ≠ 0 и ζ_w² = q_w(b₀) — 0 нарушений; таблица фаз.
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe23 as P23  # noqa: E402  (тянет probe19/probe19b/probe19c/probe22/real_codes)
import real_codes  # noqa: E402

TOL = 1e-7
OMEGA = np.exp(1j * np.pi / 4)
P = P23.P


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    idz = zne = zcard = exact = phase_bad = 0
    phase_set = set()
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = P23.PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        card_im = len(im)
        w_arr = np.arange(1 << r, dtype=np.int64)
        im_arr = np.array(im, dtype=np.int64)
        cs = sorted(set((v & mask) & u for v in vs for u in D))
        fi = fz = fc = fe = fp = 0
        for c in cs:
            arr = im_arr & np.int64(c)
            pc3a = P.popcount_vec(arr)  # pc3(a) = pc(c&a)
            E = (4 * P.popcount_vec(w_arr[:, None] & im_arr[None, :])
                 + 6 * pc3a[None, :]) % 8
            Q = OMEGA ** E.astype(np.complex128)
            S = Q.sum(axis=1)
            pc3m = pc3a % 2
            pc4m = P.popcount_vec(np.int64(c) & im_arr[:, None] & im_arr[None, :]) % 2
            bad = (pc3m[None, :] + pc4m) % 2
            z_idx = np.nonzero(~np.any(bad.astype(bool), axis=1))[0]
            if len(z_idx) == 0:
                fz += 1
                continue
            Sz = Q[:, z_idx].sum(axis=1)
            lhs = S * S
            if np.any(np.abs(lhs - card_im * Sz) > 1e-6 * max(1.0, card_im * card_im)):
                fi += 1
            if len(z_idx) != len(rad_idx := np.nonzero(np.all(pc4m % 2 == 0, axis=1))[0]):
                fc += 1
            e0 = (4 * P.popcount_vec(w_arr & np.int64(im[z_idx[0]]))
                  + 6 * int(P.popcount_vec(np.int64(c) & np.int64(im[z_idx[0]])))) % 8
            q0 = OMEGA ** e0.astype(np.complex128)
            Srad = Q[:, rad_idx].sum(axis=1)
            target = card_im * q0 * Srad
            if np.any(np.abs(lhs - target) > 1e-6 * max(1.0, card_im * len(rad_idx))):
                fe += 1
            nz = np.abs(S) > TOL
            if np.any(nz):
                mag = 2.0 ** ((int(np.log2(card_im)) + int(np.log2(len(rad_idx)))) / 2.0)
                zeta = S[nz] / mag
                if np.any(np.abs(np.abs(zeta) - 1.0) > TOL):
                    fp += 1
                for z in zeta:
                    k = int(round(np.angle(z) / (np.pi / 4))) % 8
                    if abs(z - OMEGA ** k) > 1e-6:
                        fp += 1
                    else:
                        phase_set.add(k)
                zz = zeta * zeta
                qw0 = q0[nz]
                if np.any(np.abs(zz - qw0) > 1e-6):
                    fp += 1
        idz += fi; zne += fz; zcard += fc; exact += fe; phase_bad += fp
        print(f"r={r:2d} |im|=2^{int(np.log2(card_im))} |D|=2^{int(np.log2(len(D)))} "
              f"|{len(cs)} c| [IDZ={fi} ZNE={fz} ZCARD={fc} EXACT={fe} PHASE={fp}]",
              flush=True)
    print(f"--- {label}: фазы ζ (k в ω^k): {sorted(phase_set)}", flush=True)
    return idz, zne, zcard, exact, phase_bad, phase_set


def main():
    rng = np.random.default_rng(19)
    tot = [0, 0, 0, 0, 0]
    allph = set()

    def fam(label, K, n, vs, rmax):
        res = run_family(label, K, n, vs, rmax)
        for j in range(5):
            tot[j] += res[j]
        allph.update(res[5])

    fam("Steane[[7,1,3]]", real_codes.code_steane().K, 7, list(range(1 << 7)), 7)
    fam("Shor[[9,1,3]]", real_codes.code_shor().K, 9, list(range(1 << 9)), 9)
    for i in range(4):
        fam(f"rand8#{i}", P.random_subspace(8, 4, rng), 8, list(range(1 << 8)), 8)
    for i in range(2):
        vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
        fam(f"rand10#{i}", P.random_subspace(10, 5, rng), 10, vs, 10)
    print(f"\nИТОГ: IDZ (S²=|im|·Σ_Z q) нарушений: {tot[0]}; Z=∅ случаев: {tot[1]}; "
          f"|Z|≠|rad β|: {tot[2]}; EXACT (S²=|im|·q(b₀)·Σ_rad q) нарушений: {tot[3]}; "
          f"PHASE (ζ∈μ₈, ζ²=q(b₀)) нарушений: {tot[4]}", flush=True)
    print(f"Набор фаз ζ по всем семействам (k, ζ=ω^k): {sorted(allph)}", flush=True)


if __name__ == "__main__":
    main()
