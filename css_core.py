"""css_core: локальное ядро pixel-модели CSS-кодов.

Точная реализация определений из пакета «Видимость магии в CSS-кодах»
(MAGIC_VISIBILITY_V2 / MagicWedge.lean, раунды 1-3):

  V := Fin n -> ZMod 2;  K := ker H_Z;  J := ker H_X;
  subA(A) = {v : v|_{A^c} = 0};  K_A := K & subA(A);
  wSet(u,u') = { w <= A^c : u+w in K, u'+w in K };
  entryDelta g u u' = sum_{w in wSet} ( g(u+w) conj g(u'+w) - 1 );
  Delta_A = (1/|K|) * || entryDeltaMatrix ||_F.

Критерии видимости:
  crit_new    (Теорема 1'):     exists k in K_A, exists x in K: g(x) != g(x+k)
  crit_omega  (Теорема omega):  exists k in K_A, exists x in K:
                                (2*|v&x&k|) % 8 != |v&k| % 8
  crit_ccz    (Теорема CCZ'):   exists k in K_A, exists x in K: cczDelta(k,x) = 1
  crit_old    (ложный, v1):     exists j in supp(v), exists k in K_A: <Zbar_j, k> = 1
"""
import numpy as np
from itertools import combinations

TOL = 1e-9


def parity(x):
    return bin(x).count("1") & 1


def popcount(x):
    return bin(x).count("1")


def rref(rows):
    piv = {}
    for r in rows:
        v = int(r)
        while v:
            p = v.bit_length() - 1
            if p in piv:
                v ^= piv[p]
            else:
                piv[p] = v
                break
    return piv


def rank(rows):
    return len(rref(rows))


def span_set(rows):
    piv = list(rref(rows).values())
    s = {0}
    for b in piv:
        s |= {e ^ b for e in s}
    return s


def in_span(v, rows):
    piv = rref(rows)
    w = v
    while w:
        p = w.bit_length() - 1
        if p in piv:
            w ^= piv[p]
        else:
            return False
    return True


def kernel_bits(rows, n):
    return [x for x in range(1 << n) if all(parity(r & x) == 0 for r in rows)]


def quotient_basis(vectors, subspace_rows):
    basis = []
    rows = list(subspace_rows)
    for v in sorted(set(vectors)):
        if not in_span(v, rows + basis):
            basis.append(v)
    return basis


def dual_combos(pair_cols, ntargets):
    """Ише dual-комбинации: из матрицы пар (бит i = <Xbar_i, cand_j>)
    возвращает t_j-комбинации ZBAR с parity(Xbar_i & Zbar_j) = (i == j)."""
    basis = []
    for j, c in enumerate(pair_cols):
        v, cmb = c, 1 << j
        while v and any((v.bit_length() - 1) == (bv.bit_length() - 1) for bv, _ in basis):
            for bv, bc in basis:
                if v and (v.bit_length() - 1) == (bv.bit_length() - 1):
                    v ^= bv
                    cmb ^= bc
                    break
        if v:
            basis.append((v, cmb))
    out = []
    for i in range(ntargets):
        v, cmb = 1 << i, 0
        while v:
            p = v.bit_length() - 1
            for bv, bc in basis:
                if bv.bit_length() - 1 == p:
                    v ^= bv
                    cmb ^= bc
                    break
            else:
                raise ValueError("с парирование впридачу")
        out.append(cmb)
    return out


class CSS:
    def __init__(self, n, hz, hx, name):
        self.n, self.name = n, name
        self.hz, self.hx = list(hz), list(hx)
        assert all(parity(a & b) == 0 for a in self.hz for b in self.hx), "CSS"
        self.K = kernel_bits(self.hz, n)
        self.J = kernel_bits(self.hx, n)
        self.SZ = span_set(self.hz)
        self.SX = span_set(self.hx)
        self.r_z, self.r_x = rank(self.hz), rank(self.hx)
        self.k_log = n - self.r_z - self.r_x
        assert len(self.K) == (1 << (n - self.r_z))
        xbar = quotient_basis(self.K, self.SX)
        zcand = quotient_basis(self.J, self.SZ)
        assert len(xbar) == len(zcand) == self.k_log
        pair = [sum(parity(x & z) << i for i, x in enumerate(xbar)) for z in zcand]
        self.ZBAR = []
        for t in dual_combos(pair, self.k_log):
            v = 0
            for j in range(self.k_log):
                if (t >> j) & 1:
                    v ^= zcand[j]
            self.ZBAR.append(v)
        for i in range(self.k_log):
            for j in range(self.k_log):
                assert parity(xbar[i] & self.ZBAR[j]) == (i == j), "dual"
        self.Kidx = np.array(self.K, dtype=np.int64)
        self.Karr = np.zeros(1 << n, dtype=bool)
        self.Karr[self.Kidx] = True
        self.xbar, self.zcand = xbar, zcand

    # ---- гейты -----------------------------------------------------------
    def gate_T(self, subset):
        v = 0
        for j in subset:
            v ^= self.ZBAR[j]
        return self.gate_omega(v)

    def gate_omega(self, v):
        x = np.arange(1 << self.n, dtype=np.int64)
        nd = popcount_vec(x & v)
        g = np.exp(1j * np.pi / 4 * (nd % 8).astype(float))
        return g, v

    def gate_ccz(self, triple, c=4):
        x = np.arange(1 << self.n, dtype=np.int64)
        m0, m1, m2 = (self.ZBAR[j] for j in triple)
        q = (popcount_vec(x & m0) & 1) * (popcount_vec(x & m1) & 1) * (popcount_vec(x & m2) & 1)
        g = np.exp(2j * np.pi / 8 * ((c * q) % 8).astype(float))
        return g, (m0, m1, m2)

    # ---- критерии --------------------------------------------------------
    def crit_new(self, g, m):
        Kidx = self.Kidx
        KA = Kidx[(Kidx & ~m) == 0]
        if len(KA) == 0:
            return False
        gx = g[Kidx]
        for k in KA:
            if np.any(gx != g[Kidx ^ k]):
                return True
        return False

    def crit_omega(self, v, m):
        Kidx = self.Kidx
        KA = Kidx[(Kidx & ~m) == 0]
        if len(KA) == 0:
            return False
        for k in KA:
            nd_k = popcount(k & v) % 8
            nd3 = popcount_vec(Kidx & k & v) % 8
            if np.any((2 * nd3) % 8 != nd_k):
                return True
        return False

    def crit_ccz(self, zb, m, c=4):
        Kidx = self.Kidx
        KA = Kidx[(Kidx & ~m) == 0]
        if len(KA) == 0:
            return False
        zx = [(popcount_vec(Kidx & z) & 1).astype(np.int64) for z in zb]
        for k in KA:
            zk = [parity(k & z) for z in zb]
            z0k, z1k, z2k = zk
            zx0, zx1, zx2 = zx
            d = (z0k * zx1 * zx2 + z1k * zx0 * zx2 + z2k * zx0 * zx1
                 + z0k * z1k * zx2 + z0k * zx1 * z2k + zx0 * z1k * z2k
                 + z0k * z1k * z2k) % 2
            if np.any(d == 1):
                return True
        return False

    def crit_old(self, supp, m):
        Kidx = self.Kidx
        KA = Kidx[(Kidx & ~m) == 0]
        for j in supp:
            for k in KA:
                if parity(self.ZBAR[j] & k) == 1:
                    return True
        return False

    # ---- Delta_A ---------------------------------------------------------
    def delta_frobenius(self, g, m):
        n = self.n
        U = [u for u in range(1 << n) if (u & ~m) == 0]
        W = np.array([w for w in range(1 << n) if (w & m) == 0], dtype=np.int64)
        U = np.array(U, dtype=np.int64)
        XW = U[:, None] ^ W[None, :]
        inK = self.Karr[XW]
        C = np.where(inK, g[XW], 0.0 + 0.0j)
        B = inK.astype(complex)
        ED = C @ C.conj().T - B @ B.conj().T
        return np.linalg.norm(ED, "fro") / len(self.K)


def popcount_vec(a):
    a = a.astype(np.int64).copy()
    c = np.zeros_like(a)
    for _ in range(20):
        c += a & 1
        a >>= 1
        if not a.any():
            break
    return c
