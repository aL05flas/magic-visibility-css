"""
Раунд 27: эмпирическая валидация фазы самого S — Brown-инвариант (Часть XXII, Θ22).

  S_w = С_{aв(im)} q_w(a),  q_w(a) = щ^{(4·pc(w&a) + 6·pc3(a)) % 8},  pc3(a) = pc(c&a);
  Z = {b в im : ∀aв(im), (pc3(a) + pc4(a,b)) % 2 = 0};  b0 = min Z;
  j0(b) = (4·pc(w&b) + 6·pc3(b)) % 8.

Все вычисления в Z[щ] — ТОЧНАЯ целочисленная арифметика (никаких float):
элемент = (a0,a1,a2,a3) := a0 + a1·щ + a2·щ^2 + a3·щ^3, щ^4 = −1, щ^5 = −щ,
щ^6 = −щ^2, щ^7 = −щ^3. S_w восстанавливается по подсчёту фаз слагаемых.

Проверки (все семейства, все v, все u в D, все w):
  BEXP  (Θ22.4/22.5): S_w ≠ 0 => существует единственный Br в 0..7:
        S_w·щ^(−Br) = m  (d = log2|im| + log2|rad β| чётно, m = 2^(d/2)),
        S_w·щ^(−Br) = m·√2 = m(щ−щ³)  (d нечётно, m = 2^((d−1)/2)) — 0 нарушений;
  SQ    (Θ22.7): (2·Br) % 8 = j0(b0) % 8 — уточнение C44 — 0 нарушений;
  ARF   (Θ22.8): Br % 2 = pc3(b0) % 2 — Arf-связка — 0 нарушений;
  ZCONST(Θ22.9): при S_w ≠ 0 фаза q_w постоянна на Z — 0 нарушений;
  UNIF  (Θ22.11): вырожденный случай c = 0, w = 0 => S = |im|, Br = 0 — 0 нарушений;
  BW    : Σ_w S_w = 2^r в Z[щ] (Walsh) — 0 нарушений;
  PHASES: таблица распределения Br — ожидание: все 8 значений.
"""
import sys
import numpy as np

sys.path.insert(0, ".")
import probe23 as P23  # noqa: E402
import real_codes  # noqa: E402

P = P23.P

# Z[щ]: щ^k для k = 0..7 в базисе {1, щ, щ^2, щ^3}
OMEGA_POW = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
             (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1)]


def zmul(a, b):
    r = [0, 0, 0, 0]
    for i in range(4):
        if a[i] == 0:
            continue
        for j in range(4):
            if b[j] == 0:
                continue
            k = (i + j) % 8
            if k < 4:
                r[k] += a[i] * b[j]
            else:
                r[k - 4] -= a[i] * b[j]
    return tuple(r)


def is_pos_int(t):
    return t[1] == 0 and t[2] == 0 and t[3] == 0 and t[0] > 0


def run_family(label, K, n, vs, rmax):
    print(f"=== {label} n={n} |K|=2^{int(np.log2(len(K)))} ===", flush=True)
    bexp = sq_bad = arf = zconst = unif = bw = 0
    phase_count = {k: 0 for k in range(8)}
    br_seen = set()
    for r in range(rmax + 1):
        mask = (1 << r) - 1
        D = P23.PB.kernel_D(K, r)
        im = sorted(set(int(x) & mask for x in K))
        card_im = len(im)
        w_arr = np.arange(1 << r, dtype=np.int64)
        im_arr = np.array(im, dtype=np.int64)
        cs = sorted(set((v & mask) & u for v in vs for u in D))
        fb = fs = fa = fz = fu = fw = 0
        for c in cs:
            pc3a = P.popcount_vec(im_arr & np.int64(c))
            pc4m = P.popcount_vec(np.int64(c) & im_arr[:, None] & im_arr[None, :]) % 2
            rad_idx = np.nonzero(np.all(pc4m % 2 == 0, axis=1))[0]
            bad = (pc3a[None, :] % 2 + pc4m) % 2
            z_idx = np.nonzero(~np.any(bad.astype(bool), axis=1))[0]
            if len(z_idx) == 0:
                continue
            b0 = im[z_idx[0]]
            pc3b0 = int(P.popcount_vec(np.int64(c) & np.int64(b0)))
            j0 = (4 * P.popcount_vec(w_arr & np.int64(b0)) + 6 * pc3b0) % 8
            E = (4 * P.popcount_vec(w_arr[:, None] & im_arr[None, :])
                 + 6 * pc3a[None, :]) % 8
            cnt = np.stack([(E == k).sum(axis=1) for k in range(8)], axis=1)
            S0 = cnt[:, 0] - cnt[:, 4]
            S1 = cnt[:, 1] - cnt[:, 5]
            S2 = cnt[:, 2] - cnt[:, 6]
            S3 = cnt[:, 3] - cnt[:, 7]
            d_dr = int(np.log2(card_im)) + int(np.log2(len(rad_idx)))
            m_exp = 2 ** (d_dr // 2)
            for wi in range(1 << r):
                S = (int(S0[wi]), int(S1[wi]), int(S2[wi]), int(S3[wi]))
                if S == (0, 0, 0, 0):
                    continue
                good = []
                for cc in range(8):
                    t = zmul(S, OMEGA_POW[(8 - cc) % 8])
                    if d_dr % 2 == 0:
                        if t[1] == 0 and t[2] == 0 and t[3] == 0 and t[0] == m_exp:
                            good.append(cc)
                    else:
                        if t == (0, m_exp, 0, -m_exp):
                            good.append(cc)
                if len(good) != 1:
                    fb += 1
                    continue
                br = good[0]
                br_seen.add(br)
                phase_count[br] += 1
                if (2 * br) % 8 != int(j0[wi]) % 8:
                    fs += 1
                if br % 2 != pc3b0 % 2:
                    fa += 1
                if not np.all(E[wi, z_idx] == E[wi, z_idx[0]]):
                    fz += 1
                if c == 0 and wi == 0 and (S != (card_im, 0, 0, 0) or br != 0):
                    fu += 1
            tot = (0, 0, 0, 0)
            for wi in range(1 << r):
                tot = (tot[0] + int(S0[wi]), tot[1] + int(S1[wi]),
                       tot[2] + int(S2[wi]), tot[3] + int(S3[wi]))
            if tot != (1 << r, 0, 0, 0):
                fw += 1
        bexp += fb; sq_bad += fs; arf += fa; zconst += fz; unif += fu; bw += fw
        print(f"r={r:2d} |im|=2^{int(np.log2(card_im))} |D|=2^{int(np.log2(len(D)))} "
              f"|{len(cs)} c| [BEXP={fb} SQ={fs} ARF={fa} ZCONST={fz} UNIF={fu} BW={fw}]",
              flush=True)
    print(f"--- {label}: распределение Br (по (c,w), S!=0): "
          f"{ {k: phase_count[k] for k in range(8)} }", flush=True)
    return bexp, sq_bad, arf, zconst, unif, bw, br_seen


def main():
    rng = np.random.default_rng(19)
    tot = [0, 0, 0, 0, 0, 0]
    allbr = set()

    def fam(label, K, n, vs, rmax):
        res = run_family(label, K, n, vs, rmax)
        for j in range(6):
            tot[j] += res[j]
        allbr.update(res[6])

    fam("Steane[[7,1,3]]", real_codes.code_steane().K, 7, list(range(1 << 7)), 7)
    fam("Shor[[9,1,3]]", real_codes.code_shor().K, 9, list(range(1 << 9)), 9)
    for i in range(4):
        fam(f"rand8#{i}", P.random_subspace(8, 4, rng), 8, list(range(1 << 8)), 8)
    for i in range(2):
        vs = [int(x) for x in rng.integers(0, 1 << 10, size=128)]
        fam(f"rand10#{i}", P.random_subspace(10, 5, rng), 10, vs, 10)
    print(f"\nИТОГ: BEXP (S=m·щ^Br, единственность) нарушений: {tot[0]}; "
          f"SQ (2Br=j0 mod 8) нарушений: {tot[1]}; "
          f"ARF (Br=pc3(b0) mod 2) нарушений: {tot[2]}; "
          f"ZCONST (q_w пост. на Z при S!=0) нарушений: {tot[3]}; "
          f"UNIF (c=0,w=0: S=|im|, Br=0) нарушений: {tot[4]}; "
          f"BW (Σ_w S_w=2^r) нарушений: {tot[5]}", flush=True)
    print(f"Набор значений Br (Brown-инвариант) по всем семействам: {sorted(allbr)}", flush=True)


if __name__ == "__main__":
    main()
