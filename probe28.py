#!/usr/bin/env python3
# probe28: razmykanie svobodnogo bita Br (raund 28).
# Tochnaya arifmetika v Z[zeta_8]: element (a,b,c,d) = a + b*z + c*z^2 + d*z^3.
# Verifikatsiya:
#  (A) tozhdestvo razbieniya S(V,w) = S(U,w) + q_w(v1)*S(U,w')
#  (B) rekursivnaya formula dlya Br (4 sluchaya) so vpadaet s priamym Br iz S
#  (C) sluchay oba!=0: delta' = (B2 + e(v1) - B1) mod 8 in {0,2,6}
#  (D) (Br - Br0) mod 8 in {0,4}; 2*Br = e(b0) mod 8 dlya vseh b0 in Z (Theta22.sq)
import itertools, random, sys

Z = lambda *t: tuple(t)

def mul(x, y):
    a, b, c, d = x; e, f, g, h = y
    # distribute: z*(p,q,r,s) = (-s, p, q, r); z^2*(p,q,r,s) = (-r,-s,p,q); z^3*(...) = (-q,-r,-s,p)
    def sh1(t): p, q, r, s = t; return (-s, p, q, r)
    def sh2(t): p, q, r, s = t; return (-r, -s, p, q)
    def sh3(t): p, q, r, s = t; return (-q, -r, -s, p)
    ax = tuple(a*t for t in y)
    bx = sh1(tuple(b*t for t in y))
    cx = sh2(tuple(c*t for t in y))
    dx = sh3(tuple(d*t for t in y))
    return tuple(sum(t) for t in zip(ax, bx, cx, dx))

def conj(x):
    a, b, c, d = x
    return (a, -d, -c, -b)

def add(x, y):
    return tuple(a + b for a, b in zip(x, y))

ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
# omega^k table
OMEGA = [ONE]
for k in range(7):
    OMEGA.append(mul(OMEGA[-1], (0, 1, 0, 0)))
assert OMEGA[4] == (-1, 0, 0, 0)
assert OMEGA[2] == (0,0,1,0)

def is_pos_real(x):
    # veschestvennye elementy Z[zeta8]: a + b*sqrt2 (c=0, d=-b); polozhitelnye: >0
    a, b, c, d = x
    return c == 0 and d == -b and (a > 0 or (a == 0 and b > 0))

def is_zero(x):
    return all(t == 0 for t in x)

def norm2(x):
    return mul(x, conj(x))

# --- GF(2) linear algebra ---
def gf2_span(gens, n):
    basis = []  # list of (pivot, vector tuple)
    for g in gens:
        g = list(g)
        for piv, bv in basis:
            if g[piv]:
                g = [x ^ y for x, y in zip(g, bv)]
        pivs = [i for i in range(n) if g[i]]
        if pivs:
            p = pivs[0]
            basis = [(pv, bv) for pv, bv in basis if pv != p]
            basis.append((p, tuple(g)))
            basis.sort()
    elems = {tuple([0] * n)}
    for _, v in basis:
        elems |= {tuple(x ^ y for x, y in zip(e, v)) for e in elems}
    return frozenset(elems)

def gf2_rank(gens, n):
    basis = []
    for g in gens:
        g = list(g)
        for piv, bv in basis:
            if g[piv]:
                g = [x ^ y for x, y in zip(g, bv)]
        pivs = [i for i in range(n) if g[i]]
        if pivs:
            basis.append((pivs[0], tuple(g)))
    return len(basis)

def span_gens(elems):
    """vse elementy podprostranstva -> porozhdayuschiy nabor (dlya K)"""
    return list(elems)

# --- model' ///
def natdot(w, a):
    return sum(w[i] * a[i] for i in range(len(w)))

def natdot3(v, a, u):
    return sum(v[i] * a[i] * u[i] for i in range(len(a)))

def pc3(vr, u, a):
    return sum(vr[i] * u[i] * a[i] for i in range(len(a)))

def pc4(vr, u, a, x):
    return sum(vr[i] * u[i] * a[i] * x[i] for i in range(len(a)))

def e_exp(w, vr, u, a):
    return (4 * natdot(w, a) + 6 * natdot3(vr, a, u)) % 8

def qchar(w, vr, u, a):
    return OMEGA[e_exp(w, vr, u, a)]

def S_of(V, w, vr, u):
    s = ZERO
    for a in V:
        s = add(s, qchar(w, vr, u, a))
    return s

def Br_of(S):
    for k in range(8):
        if is_pos_real(mul(S, conj(OMEGA[k]))):
            return k
    return None  # S = 0

def zset(V, vr, u):
    return frozenset(b for b in V if all((pc3(vr, u, a) + pc4(vr, u, a, b)) % 2 == 0 for a in V))

def radset(V, vr, u):
    return frozenset(x for x in V if all(pc4(vr, u, a, x) % 2 == 0 for a in V))

# --- rekursivnaya formula (B) ---
def br_recursive(K, w, vr, u, m, r, stats):
    V = frozenset(tuple(x[m + i] for i in range(r)) for x in K)
    z2v = tuple([0] * r)
    if len(V) == 1:
        stats['base'] += 1
        return 0
    z2v = tuple([0] * r)
    v1 = min(v for v in V if v != z2v)
    i0 = next(i for i in range(r) if v1[i] == 1)
    Kp = frozenset(x for x in K if x[m + i0] == 0)
    Up = frozenset(tuple(x[m + i] for i in range(r)) for x in Kp)
    assert len(Up) == len(V) // 2
    w2 = tuple(w[i] ^ (vr[i] * u[i] * v1[i]) for i in range(r))
    S1 = S_of(Up, w, vr, u)
    S2 = S_of(Up, w2, vr, u)
    ev1 = e_exp(w, vr, u, v1)
    z1, z2 = is_zero(S1), is_zero(S2)
    if z1 and z2:
        return None  # S = 0, isklyucheno
    if z1:
        stats['case_S1_0'] += 1
        b2 = br_recursive(Kp, w2, vr, u, m, r, stats)
        return (b2 + ev1) % 8
    if z2:
        stats['case_S2_0'] += 1
        return br_recursive(Kp, w, vr, u, m, r, stats)
    stats['case_both'] += 1
    B1 = br_recursive(Kp, w, vr, u, m, r, stats)
    B2 = br_recursive(Kp, w2, vr, u, m, r, stats)
    dp = (B2 + ev1 - B1) % 8
    if dp not in (0, 2, 6):
        stats['dp_violations'].append(dp)
        return None
    addv = {0: 0, 2: 1, 6: 7}[dp]
    return (B1 + addv) % 8

def check_instance(v, K, u, w, m, r, stats):
    vr = tuple(v[m + i] for i in range(r))
    V = frozenset(tuple(x[m + i] for i in range(r)) for x in K)
    S = S_of(V, w, vr, u)
    if is_zero(S):
        return None
    Br = Br_of(S)
    assert Br is not None
    # (D) Theta22.sq: 2*Br = e(b0) mod 8 for all b0 in Z; |S|^2 = |V||rad|
    Z = zset(V, vr, u)
    rad = radset(V, vr, u)
    n2 = norm2(S)
    assert n2[1] == 0 and n2[2] == 0 and n2[3] == 0, ("|S|^2 ne racionalen", n2)
    N = n2[0]
    assert N == len(V) * len(rad), ("|S|^2 ne |V||rad|", N, len(V), len(rad))
    assert Z, "Z pust pri S != 0"
    e0s = set(e_exp(w, vr, u, b) for b in Z)
    assert all((2 * Br) % 8 == e0 for e0 in e0s), ("Theta22.sq narusheno", e0s, Br)
    Br0 = (2 * natdot(w, min(Z)) + 3 * pc3(vr, u, min(Z))) % 8
    diff = (Br - Br0) % 8
    assert diff in (0, 4), ("(Br-Br0) mod 8 ne 0/4", diff)
    sigma = diff // 4
    # (A) razbienie dlya lyubogo v1
    z2v = tuple([0] * r)
    if len(V) == 1:
        assert Br == 0, ("V={0}: dolzhen byt Br=0", Br)
        stats['ok'] += 1
        return (Br, Br0, sigma)
    v1 = min(v for v in V if v != z2v)
    i0 = next(i for i in range(r) if v1[i] == 1)
    Kp = frozenset(x for x in K if x[m + i0] == 0)
    Up = frozenset(tuple(x[m + i] for i in range(r)) for x in Kp)
    w2 = tuple(w[i] ^ (vr[i] * u[i] * v1[i]) for i in range(r))
    S1 = S_of(Up, w, vr, u)
    S2 = S_of(Up, w2, vr, u)
    rhs = add(S1, mul(qchar(w, vr, u, v1), S2))
    assert rhs == S, ("razbienie narusheno")
    # (B) rekursivnaya formula
    Brrec = br_recursive(K, w, vr, u, m, r, stats)
    assert Brrec is not None and Brrec % 8 == Br, ("rekursiya ne sovpala", Brrec, Br)
    stats['ok'] += 1
    return (Br, Br0, sigma)

def main():
    random.seed(19)
    stats = {'ok': 0, 'base': 0, 'case_S1_0': 0, 'case_S2_0': 0, 'case_both': 0,
             'dp_violations': []}
    sigmas = {0: 0, 1: 0}
    checked = 0
    nonzero = 0
    for trial in range(3000):
        m = random.choice([1, 2, 3])
        r = random.choice([1, 2, 3, 4])
        n = m + r
        v = tuple(random.randint(0, 1) for _ in range(n))
        u = tuple(random.randint(0, 1) for _ in range(r))
        w = tuple(random.randint(0, 1) for _ in range(r))
        k = random.randint(0, min(n, 4))
        gens = [tuple(random.randint(0, 1) for _ in range(n)) for _ in range(k)]
        if all(g == tuple([0] * n) for g in gens):
            gens = [tuple([1 if i == 0 else 0 for i in range(n)])]
        K = gf2_span(gens, n)
        res = check_instance(v, K, u, w, m, r, stats)
        checked += 1
        if res is not None:
            nonzero += 1
            sigmas[res[2]] += 1
    print("provereno instansov:", checked, " s S!=0:", nonzero)
    print("statistika sluchaev:", {k: v for k, v in stats.items() if k != 'dp_violations'})
    print("sigma raspredelenie:", sigmas)
    if stats['dp_violations']:
        print("!! dp narusheniya:", stats['dp_violations'][:10])
        sys.exit(1)
    print("VSE PROVERKI PROSHLI: razbienienie, rekursiya Br, delta' in {0,2,6}, Theta22.sq, |S|^2=|V||rad|")

if __name__ == '__main__':
    main()
