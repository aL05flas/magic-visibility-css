# -*- coding: utf-8 -*-
"""
Раунд 13 (продолжение), пункт 1 плана: «обратная сторона Гросса» —
стабилизатор => N=0, своё доказательство (без цитаты Гросса).

КАНОНИЧЕСКАЯ КОНВЕНЦИЯ (раунд 13; Θ-конвенция ω^{+wt(v&u)} численно
опровергнута в черновой версии этого скрипта):
    P~(u,w) = i^{par(u&w)} X^u Z^w          (канонический Поливов);
    л~(u,w) = i^{par(u&w)} * omega^{-wt(v&u)}  in {±1} на G.
Модельный P(u,w) из conj11 (pauli_matrix) = i^{uw} Z^w X^u = (−i)^{uw} X^u Z^w,
поэтому <P~_canon> = (−1)^{uw} * M_conj7, где M_conj7 = <P(u,w)> из conj7.

Цепочка C30:
  (S) => |G| = 2^n                    (round-11 критерий; руки+эмпирика)
  (S) => <P~(u,w)> = л~(u,w)*[(u,w) in G]   (операторная лемма; руки)
  л~|_G — {±1}-характер G             (руки + полная эмпирика)
  W(ksi) = 2^{-2n} Sum_{eta in G} л~(eta) chi(ksi,eta) = 2^{-n}*[ksi in Л]
                                      (дихотомия скрученного характера;
                                       Lean Часть X: Θ13.1–Θ13.2)
  Sum_ksi W = 1, W >= 0 => N = 0      (Lean Θ13.3–Θ13.4)

Здесь (часть A): все (S)-v всех 6 кодов — каждое звено.
Часть B: дихотомия Θ13.1+Θ13.2 на ВСЕХ v всех кодов (не только (S)):
  G = S_v — всегда подгруппа (раунд 12), л~ in {±1} на G (из критерия
  стабилизатора при y=u), S(ksi) in {|G|, 0}, S(ksi)=|G| <=> ksi in Л.
Часть C (sanity, n<=4): Sum_{(u,w) in G} lam~(u,w)*P~(u,w) = 2^n * |psi_v><psi_v| (для v с |G|=2^n)
на явных матрицах.
"""
import sys
import time

import numpy as np

from css_core import CSS, popcount_vec
from real_codes import code_steane, code_shor
from conj7_wigner import WignerCalc, wht_axes
from conj10_wigner import critS, basis_coords, counterexample_n9
from conj11_pauli import stab_w_mask, gvec, pauli_matrix

OMEGA = np.exp(1j * np.pi / 4)
TOL = 1e-9


def pc(x):
    return bin(int(x)).count("1")


def lam_canon(v, u, w):
    """л~(u,w) = i^{par(u&w)} * omega^{-wt(v&u)} (каноническая конвенция)."""
    return (1j ** (pc(u & w) % 4)) * OMEGA ** (-(pc(v & u) % 8))


def lam_canon_vec(v, uu, ww):
    par = popcount_vec(uu & ww) % 2
    wt = popcount_vec(v & uu) % 8
    return (1j ** par) * OMEGA ** ((8 - wt) % 8)


def gf2_span_basis(pairs, width):
    piv = {}
    for val in pairs:
        v = int(val)
        while v:
            p = v.bit_length() - 1
            if p in piv:
                v ^= piv[p]
            else:
                piv[p] = v
                break
    return [piv[p] for p in sorted(piv, reverse=True)]


def gf2_nullspace_full(row_ints, width):
    piv = {}
    for r0 in row_ints:
        r = int(r0)
        while r:
            p = r.bit_length() - 1
            if p in piv:
                r ^= piv[p]
            else:
                piv[p] = r
                break
    for p in sorted(piv):
        for q in sorted(piv):
            if q < p and (piv[q] >> p) & 1:
                piv[q] ^= piv[p]
    free = [c for c in range(width) if c not in piv]
    basis = []
    for f in free:
        vec = 1 << f
        for p, r in piv.items():
            if (r >> f) & 1:
                vec |= 1 << p
        basis.append(vec)
    return basis


def solve_gf2_rows(eq_rows, rhs, n):
    """Частное решение s: s*row = b (mod 2) для всех (row,b); свободные = 0."""
    piv = {}
    rows = [(int(r) & ((1 << n) - 1), int(b) & 1) for r, b in zip(eq_rows, rhs)]
    for idx, (r, b) in enumerate(rows):
        if b == 0:
            continue
        while r:
            p = r.bit_length() - 1
            if p in piv:
                r ^= piv[p][0]
                b ^= piv[p][1]
            else:
                piv[p] = (r, b)
                break
        if b == 1 and r == 0:
            return None
    s = 0
    for p, (r, b) in piv.items():
        if b:
            s |= 1 << p
    return s


class GroupCalc:
    """Быстрое построение G = S_v = {(u,w): u in K, w стабилизирует}.

    Эквивалентно stab_w_mask по каждому u, но через линейную алгебру:
    (u,w) стабилизирует <=> T=wt(y&(v&u)) чётно по всем y in K и
    b=(T>>1)&1 линеен на K; тогда {w} = s_u + K^perp.
    """

    def __init__(self, wc):
        self.wc = wc
        n, m = wc.n, wc.m
        self.n, self.m = n, m
        self.basis_rows, self.C = basis_coords(wc.Kidx)
        self.CT = self.C.T
        self.dimK = len(self.basis_rows)
        kp = [0]
        for bb in gf2_nullspace_full(
                [int(wc.Kidx[r]) for r in self.basis_rows], n):
            kp += [e ^ int(bb) for e in kp]
        self.Kperp = kp
        # частные решения для всех 2^dimK паттернов b на базисе
        self.Psol = np.zeros(1 << self.dimK, dtype=np.int64)
        kb = [int(wc.Kidx[r]) for r in self.basis_rows]
        for key in range(1 << self.dimK):
            rhs = [(key >> j) & 1 for j in range(self.dimK)]
            s = solve_gf2_rows(kb, rhs, n)
            assert s is not None
            self.Psol[key] = s
        # кэш знаков (−1)^{x*u} для дихотомии
        self.varr = np.arange(1 << n, dtype=np.int64)

    def group(self, v):
        """(u_arr, w_arr) группы G=S_v; u_arr in Kidx-индексах."""
        n, m = self.n, self.m
        Kidx = self.wc.Kidx
        T2 = popcount_vec((v & Kidx)[:, None] & Kidx[None, :])   # (m,m)
        even = (T2 % 2 == 0).all(axis=1)
        b = (T2 >> 1) & 1
        PRED = (b[:, self.basis_rows] @ self.CT) % 2
        lin = (PRED == b).all(axis=1)
        qual = np.nonzero(even & lin)[0]
        us, ws = [], []
        perp = np.array(self.Kperp, dtype=np.int64)
        assert len(perp) == (1 << (n - self.dimK))
        for ui in qual:
            key = 0
            for j, r in enumerate(self.basis_rows):
                key |= int(b[ui, r]) << j
            s = int(self.Psol[key])
            us.append(np.full(len(perp), ui, dtype=np.int64))
            ws.append(s ^ perp)
        if not us:
            z = np.zeros(0, dtype=np.int64)
            return z, z
        return np.concatenate(us), np.concatenate(ws)


def Mmat_canon(wc, v):
    """<P~_canon(u,w)> = (−1)^{par(u&w)} * <P(u,w)>_conj7, u in K (m x 2^n)."""
    n, m = wc.n, wc.m
    nd = popcount_vec(wc.Kidx & v) % 8
    G = np.exp(1j * np.pi / 4 * nd.astype(float))
    Hm = G[wc.pos]
    M0 = (Hm * np.conj(G)[None, :]) @ wc.F / m
    M7 = M0 * (1j ** wc.uph)
    return M7 * (1 - 2 * wc.uph)


def wigner_canon(wc, v):
    """Вигнер-функция в канонической конвенции:
    W~(q,p) = 2^{-2n} Sum_{u in K, w} (-1)^{q*u + p*w} <P~_canon(u,w)>.
    (Это НЕ wc.wigner — там конвенция conj7 P = i^{uw} Z^w X^u.)"""
    n = wc.n
    Mc = Mmat_canon(wc, v)
    im = np.abs(Mc.imag).max()
    assert im < 1e-7, f"<P~> не вещественно: {im}"
    T = wc.S_R.astype(np.float64) @ Mc.real
    norm = 2.0 ** (-2 * n)
    Wrows = np.empty((wc.R, 1 << n), dtype=np.float64)
    for j in range(wc.R):
        Wr = wht_axes(T[j].reshape((2,) * n)) * norm
        Wrows[j] = Wr.reshape(-1).real
    mult = len(wc.SZarr)
    total = mult * Wrows.sum()
    neg = mult * np.abs(Wrows).sum() - 1.0
    return Wrows, total, neg


# ---------------------------------------------------------------- часть A ----

def lam_mask_check(wc, gc, u_arr, w_arr, lam):
    return (np.abs(lam.imag) < TOL).all() and \
        np.abs(np.abs(lam.real) - 1.0).max() < TOL


def run_code_A(name, c):
    n = c.n
    wc = WignerCalc(c)
    gc = GroupCalc(wc)
    varr = np.arange(1 << n, dtype=np.int64)
    t0 = time.time()
    nS = 0
    mult = len(wc.SZarr)
    bad = {"size": 0, "mD": 0, "lam2": 0, "lammul": 0, "wval": 0,
           "supp": 0, "Lform": 0, "N": 0, "dich": 0}
    sup_sizes = []
    rng = np.random.default_rng(20260513)
    for v in range(1 << n):
        if not critS(wc, gc.basis_rows, gc.CT, v):
            continue
        nS += 1
        u_arr, w_arr = gc.group(v)
        u_int = wc.Kidx[u_arr] if len(u_arr) else u_arr
        if len(u_arr) == 0 or len(u_arr) != (1 << n):
            bad["size"] += 1
            print(f"  !! {name} v={v}: |G|={len(u_arr)} != 2^n", flush=True)
            continue
        keys = u_int.astype(np.int64) | (w_arr.astype(np.int64) << n)
        lam = lam_canon_vec(v, u_int, w_arr)
        # л~ in {±1}
        if not lam_mask_check(wc, gc, u_int, w_arr, lam):
            bad["mD"] += 1
            print(f"  !! {name} v={v}: л~ not in {{±1}}", flush=True)
            continue
        # Лемма D': <P~_canon> = л~ на G, 0 вне G
        Mc = Mmat_canon(wc, v)
        Gmask = np.zeros_like(Mc, dtype=bool)
        Gmask[u_arr, w_arr] = True
        ok = np.abs(Mc[u_arr, w_arr] - lam).max() <= TOL
        if ok and (~Gmask).any():
            ok = np.abs(Mc[~Gmask]).max() <= TOL
        if not ok:
            bad["mD"] += 1
            print(f"  !! {name} v={v}: Лемма D' (каноническая) нарушена", flush=True)
            continue
        # мультипликативность л~ на G (полная или выборка)
        order = np.argsort(keys)
        sk, slam = keys[order], lam[order]
        if len(keys) <= 1024:
            k1 = sk[:, None] ^ sk[None, :]
            pos = np.searchsorted(sk, k1)
            prod = slam[:, None] * slam[None, :]
            if np.abs(slam[pos] - prod).max() > TOL:
                bad["lammul"] += 1
                print(f"  !! {name} v={v}: л~ не характер G", flush=True)
                continue
        else:
            i1 = rng.integers(0, len(sk), size=5000)
            i2 = rng.integers(0, len(sk), size=5000)
            kk = sk[i1] ^ sk[i2]
            pos = np.searchsorted(sk, kk)
            if np.abs(slam[pos] - slam[i1] * slam[i2]).max() > TOL:
                bad["lammul"] += 1
                print(f"  !! {name} v={v}: л~ не характер G (выборка)", flush=True)
                continue
        # W: значения, supp, N (каноническая конвенция)
        Wrows, total, neg = wigner_canon(wc, v)
        wv = Wrows.reshape(-1)
        wmin = float(wv.min())
        supp = wv > 1e-12
        ssz = int(supp.sum()) * mult
        sup_sizes.append(ssz)
        dev = np.abs(np.where(supp, wv * (1 << n) - 1.0, wv)).max()
        if abs(total - 1.0) > 1e-6 or wmin < -1e-9 or dev > 1e-9 \
                or ssz != (1 << n) or abs(neg) > 1e-9:
            bad["wval"] += 1
            bad["supp"] += int(ssz != (1 << n))
            bad["N"] += int(abs(neg) > 1e-9)
            print(f"  !! {name} v={v}: minW={wmin:.3e}, dev={dev:.2e}, "
                  f"|supp|={ssz}, N={neg:.3e}  <<< ОПРОВЕРЖЕНИЕ", flush=True)
            continue
        # замкнутая форма: supp == Л = {ksi: л~(eta)*chi(ksi,eta)=1 forall eta}
        Gb = gf2_span_basis(keys, 2 * n)
        uu = np.array([g & ((1 << n) - 1) for g in Gb], dtype=np.int64)
        ww = np.array([g >> n for g in Gb], dtype=np.int64)
        order2 = np.argsort(keys)
        ll = lam[order2][np.searchsorted(keys[order2], uu | (ww << n))].real
        A = (popcount_vec(varr[:, None] & uu[None, :]) % 2).astype(bool)
        B = (popcount_vec(varr[:, None] & ww[None, :]) % 2).astype(bool)
        Lmask = np.ones((1 << n, 1 << n), dtype=bool)
        for j in range(len(Gb)):
            Lmask &= ((A[:, j][:, None] == B[:, j][None, :])
                      == bool(ll[j] > 0))
        S = supp.reshape(Wrows.shape)[wc.rep_of, :]
        if not np.array_equal(S, Lmask):
            bad["Lform"] += 1
            print(f"  !! {name} v={v}: supp != Л (каноническая замкнутая форма)",
                  flush=True)
            continue
        # дихотомия (абстрактная, выборка 64 ksi)
        xs = rng.integers(0, 1 << n, size=64)
        ysw = rng.integers(0, 1 << n, size=64)
        chi = (1 - 2 * ((popcount_vec(xs[:, None] & u_int[None, :]) +
                         popcount_vec(ysw[:, None] & w_arr[None, :])) % 2)).astype(float)
        Sv = chi @ lam
        inL = (((1 - 2 * ((popcount_vec(xs[:, None] & uu[None, :]) +
                          popcount_vec(ysw[:, None] & ww[None, :])) % 2)).astype(float)
                * ll[None, :]) == 1.0).all(axis=1)
        want = np.where(inL, float(len(keys)), 0.0)
        if np.abs(Sv - want).max() > 1e-6:
            bad["dich"] += 1
            print(f"  !! {name} v={v}: дихотомия S(ksi) in {{|G|,0}} нарушена",
                  flush=True)
    print(f"== A/{name}: n={n}, |K|={wc.m}, (S)-v: {nS} [{time.time()-t0:.1f}s]",
          flush=True)
    print(f"   |supp|: {sorted(set(sup_sizes)) if sup_sizes else '-'} "
          f"(ожидание {{2^n = {1 << n}}})", flush=True)
    print(f"   нарушения: {bad if any(bad.values()) else 'НЕТ'}", flush=True)
    return bad, nS


# ---------------------------------------------------------------- часть B ----

def run_code_B(name, c, direct_limit=200_000_000):
    n = c.n
    wc = WignerCalc(c)
    gc = GroupCalc(wc)
    varr = gc.varr
    t0 = time.time()
    nv = 0
    bad = {"lam2": 0, "lammul": 0, "dich": 0, "card": 0}
    sizes = {}
    rng = np.random.default_rng(97531)
    perp = np.array(gc.Kperp, dtype=np.int64)
    for v in range(1 << n):
        nv += 1
        Kidx = wc.Kidx
        T2 = popcount_vec((v & Kidx)[:, None] & Kidx[None, :])
        even = (T2 % 2 == 0).all(axis=1)
        b = (T2 >> 1) & 1
        PRED = (b[:, gc.basis_rows] @ gc.CT) % 2
        lin = (PRED == b).all(axis=1)
        qual = np.nonzero(even & lin)[0]
        if len(qual) == 0:
            sizes[0] = sizes.get(0, 0) + 1
            continue
        keys_b = np.zeros(len(qual), dtype=np.int64)
        for j, r in enumerate(gc.basis_rows):
            keys_b |= b[qual, r].astype(np.int64) << j
        su = gc.Psol[keys_b]
        u_arr = np.repeat(qual, len(perp))
        w_arr = (su[:, None] ^ perp[None, :]).reshape(-1)
        u_int = Kidx[u_arr]
        lam = lam_canon_vec(v, u_int, w_arr)
        if np.abs(lam.imag).max() > TOL or \
                np.abs(np.abs(lam.real) - 1.0).max() > TOL:
            bad["lam2"] += 1
            print(f"  !! B {name} v={v}: л~ not in {{±1}} на G", flush=True)
            continue
        card = float(len(u_arr))
        sizes[int(card)] = sizes.get(int(card), 0) + 1
        # мультипликативность (выборка)
        order = np.argsort(u_int | (w_arr << n))
        sk = (u_int | (w_arr << n))[order]
        slam = lam[order]
        ns = min(512, len(sk))
        i1 = rng.integers(0, len(sk), size=ns)
        i2 = rng.integers(0, len(sk), size=ns)
        pos = np.searchsorted(sk, sk[i1] ^ sk[i2])
        if np.abs(slam[pos] - slam[i1] * slam[i2]).max() > TOL:
            bad["lammul"] += 1
            print(f"  !! B {name} v={v}: л~ не характер (выборка)", flush=True)
            continue
        # дихотомия: S(ksi) in {|G|, 0}, S=|G| <=> ksi in Л
        Gb = gf2_span_basis(sk, 2 * n)
        uu = np.array([g & ((1 << n) - 1) for g in Gb], dtype=np.int64)
        ww = np.array([g >> n for g in Gb], dtype=np.int64)
        ppos = np.searchsorted(sk, uu | (ww << n))
        ll = slam[ppos].real
        eb = (ll < 0).astype(np.int64)
        sol0 = solve_gf2_rows(Gb, eb, 2 * n)
        if sol0 is None:
            bad["card"] += 1
            print(f"  !! B {name} v={v}: л~ не характер G (е не линейна на G)",
                  flush=True)
            continue
        cardL = (1 << (2 * n)) >> len(Gb)
        par_u = 1 - 2 * (popcount_vec(varr[:, None] & uu[None, :]) % 2)
        par_w = 1 - 2 * (popcount_vec(varr[:, None] & ww[None, :]) % 2)

        def sval(xq, yp):
            chi = ((1 - 2 * (popcount_vec(xq[:, None] & u_int[None, :]) % 2))
                   * (1 - 2 * (popcount_vec(yp[:, None] & w_arr[None, :]) % 2))
                   ).astype(float)
            return chi @ lam

        def inLval(xq, yp):
            pu = (popcount_vec(xq[:, None] & uu[None, :]) % 2).astype(bool)
            pw = (popcount_vec(yp[:, None] & ww[None, :]) % 2).astype(bool)
            return ((pu ^ pw) == eb.astype(bool)[None, :]).all(axis=1)

        full = (1 << (2 * n)) * len(u_arr) <= direct_limit
        if full:
            S = np.zeros((1 << n, 1 << n), dtype=np.complex128)
            for uk in np.unique(u_arr):
                sel = u_arr == uk
                wu = w_arr[sel]
                lu = lam[sel]
                F = (1 - 2 * (popcount_vec(varr[:, None] & wu[None, :]) % 2)
                     ).astype(float)
                Fu = F @ lu
                xu = (1 - 2 * (popcount_vec(varr & int(Kidx[uk])) % 2)
                      ).astype(float)
                S += xu[:, None] * Fu[None, :]
            Sf = S.reshape(-1)
            nzmask = np.abs(Sf) > 1e-9
            if np.abs(np.abs(Sf) - np.where(nzmask, card, 0.0)).max() > 1e-6:
                bad["dich"] += 1
                print(f"  !! B {name} v={v}: дихотомия (полная) нарушена",
                      flush=True)
                continue
            supp_idx = np.nonzero(nzmask)[0]
            if len(supp_idx) != cardL:
                bad["card"] += 1
                print(f"  !! B {name} v={v}: |supp S|={len(supp_idx)} != "
                      f"|Л|={cardL}", flush=True)
                continue
            sxq = supp_idx >> n
            syp = supp_idx & ((1 << n) - 1)
            if not inLval(sxq, syp).all():
                bad["dich"] += 1
                print(f"  !! B {name} v={v}: supp S не лежит в Л",
                      flush=True)
                continue
        else:
            xs = rng.integers(0, 1 << n, size=128)
            ysw = rng.integers(0, 1 << n, size=128)
            Sv = sval(xs, ysw)
            want = np.where(inLval(xs, ysw), card, 0.0)
            if np.abs(Sv - want).max() > 1e-6:
                bad["dich"] += 1
                print(f"  !! B {name} v={v}: дихотомия (выборка) нарушена",
                      flush=True)
                continue
        # контроль по косету Л: случайные ksi = ksi0 + k, k из ker(Gb)
        if len(Gb) < 2 * n:
            kerB = gf2_nullspace_full(Gb, 2 * n)
            ksel = rng.integers(0, len(kerB), size=16)
            kvec = np.array([kerB[int(t)] for t in ksel], dtype=np.int64)
            cq = (sol0 ^ kvec) & ((1 << n) - 1)
            cp = (sol0 ^ kvec) >> n
            SvL = sval(cq, cp)
            if np.abs(SvL - card).max() > 1e-6 or not inLval(cq, cp).all():
                bad["dich"] += 1
                print(f"  !! B {name} v={v}: S(ksi) != |G| на косете Л",
                      flush=True)
                continue
    dt = time.time() - t0
    top = sorted(sizes.items(), key=lambda kv: -kv[1])[:8]
    print(f"== B/{name}: n={n}, v: {nv} [{dt:.1f}s]; |S_v| (топ-8): {top}",
          flush=True)
    print(f"   нарушения: {bad if any(bad.values()) else 'НЕТ'}", flush=True)
    return bad


# ---------------------------------------------------------------- часть C ----

def run_code_C(name, c):
    n = c.n
    wc = WignerCalc(c)
    gc = GroupCalc(wc)
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    t0 = time.time()
    nchk = 0
    nskip = 0
    bad = 0
    for v in range(1 << n):
        u_arr, w_arr = gc.group(v)
        if len(u_arr) != N:
            nskip += 1
            continue
        psi = np.zeros(N, dtype=np.complex128)
        psi[wc.Kidx] = gvec(n, v, wc.Kidx)
        nrm = np.linalg.norm(psi)
        if nrm < 1e-12:
            nskip += 1
            continue
        psi = psi / nrm
        rho = np.outer(psi, np.conj(psi))
        acc = np.zeros((N, N), dtype=np.complex128)
        for i in range(len(u_arr)):
            u = int(wc.Kidx[u_arr[i]])
            w = int(w_arr[i])
            lam = lam_canon(v, u, w)
            assert abs(lam.imag) < 1e-9 and abs(lam.real) > 1e-9
            sign = 1 - 2 * (pc(u & w) % 2)
            acc += lam.real * sign * pauli_matrix(n, u, w)
        if np.abs(acc - (1 << n) * rho).max() > 1e-9:
            bad += 1
            print(f"  !! C {name} v={v}: Sum lam~*P~ != 2^n |psi><psi| "
                  f"(err {np.abs(acc - (1 << n) * rho).max():.2e})", flush=True)
            continue
        nchk += 1
    print(f"== C/{name}: n={n}, проверено v: {nchk} (|G|<2^n пропущено: {nskip}) "
          f"[{time.time()-t0:.1f}s]; нарушения: {bad if bad else 'НЕТ'}", flush=True)
    return bad


# ---------------------------------------------------------------- main -------

def codes():
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]
    bits = lambda s: sum(1 << i for i in s)
    return [
        ("[[2,1]]", CSS(2, [], [0b11], "[[2,1]]")),
        ("[[4,2,2]] iceberg", CSS(4, [0b1111], [0b1111], "iceberg")),
        ("[[7,1,3]] Steane", code_steane()),
        ("[[9,1,3]] Shor", code_shor()),
        ("n=9 контрпример", counterexample_n9()),
        ("[[12,4]] STARS/FACES",
         CSS(12, [bits(s) for s in STARS], [bits(f) for f in FACES],
             "[[12,4]]")),
    ]


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    only = int(sys.argv[2]) if len(sys.argv) > 2 else None
    dlim = int(sys.argv[3]) if len(sys.argv) > 3 else None
    cs = codes()
    sel = cs if only is None else [cs[only]]
    if dlim is None:
        run_B = lambda nm, c: run_code_B(nm, c)
    else:
        run_B = lambda nm, c: run_code_B(nm, c, direct_limit=dlim)
    # перекрёстная проверка GroupCalc.group против stab_w_mask (один раз)
    if part in ("X", "all"):
        print("------- Перекрёстная проверка GroupCalc vs stab_w_mask -------",
              flush=True)
        xbad = 0
        for name, c in cs:
            wc = WignerCalc(c)
            gc = GroupCalc(wc)
            for v in range(0, 1 << c.n, max(1, (1 << c.n) // 7)):
                u_arr, w_arr = gc.group(v)
                u_int = wc.Kidx[u_arr] if len(u_arr) else u_arr
                got = set(zip(u_int.tolist(), w_arr.tolist()))
                want = set()
                for ui in range(wc.m):
                    uu = int(wc.Kidx[ui])
                    msk = stab_w_mask(c.n, wc.Kidx, v, uu)
                    for wv in np.nonzero(msk)[0]:
                        want.add((uu, int(wv)))
                if got != want:
                    xbad += 1
                    print(f"  !! {name} v={v}: GroupCalc {len(got)} != "
                          f"stab_w_mask {len(want)}", flush=True)
        print(f"   расхождений: {xbad if xbad else 'НЕТ'}", flush=True)
    total = {}
    if part in ("A", "all"):
        print("---------- Часть A: все (S)-v, каноническая конвенция ----------",
              flush=True)
        for name, c in sel:
            bad, _ = run_code_A(name, c)
            for k, val in bad.items():
                total["A." + k] = total.get("A." + k, 0) + val
    if part in ("B", "all"):
        print("------- Часть B: дихотомия на ВСЕХ v (все коды) -------",
              flush=True)
        for name, c in sel:
            bad = run_B(name, c)
            for k, val in bad.items():
                total["B." + k] = total.get("B." + k, 0) + val
    if part in ("C", "all"):
        print("------- Часть C: sanity Sum lam~*P~ = 2^n |psi><psi| (n<=4) -------",
              flush=True)
        for name, c in sel:
            if c.n <= 4:
                bad = run_code_C(name, c)
                total["C"] = total.get("C", 0) + bad
    print(f"\nИТОГО ({part}): нарушения: "
          f"{total if any(total.values()) else 'НЕТ'}", flush=True)
    print("Готово.", flush=True)
