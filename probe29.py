#!/usr/bin/env python3
# probe29: SN-kriterij kak teorema (raund 29, chast XXIV).
# Simvolnaya proverka abstraktnyh teorem na sluchajnyh podgruppah G <= F_2^n:
#  (A) sum W = 1                                  (Theta29.1)
#  (B) Parseval: sum W^2 = (sum lam^2)/|V|        (Theta29.B)
#  (C) N = 2*SN                                   (Theta29.A)
#  (D) W >= 0 vsyudu  <=>  lam = (-1)^{<xi0,.>} na G (характер)  (Theta29.MAIN/Theta29.C)
# Tochnaya arifmetika (drobi Fraction); W deistvitelna po postroeniyu.
import itertools, random
from fractions import Fraction

def dot(x, y):
    return bin(x & y).count('1')

def chars(n, xi, G):
    # (-1)^{<xi,eta>} na G
    return {eta: -1 if dot(xi, eta) % 2 else 1 for eta in G}

def wfun(n, G, lam):
    V = 1 << n
    W = {}
    for xi in range(V):
        s = Fraction(0)
        for eta in G:
            s += lam[eta] * (-1 if dot(xi, eta) % 2 else 1)
        W[xi] = s / V
    return W

def subgroups_dim(n, d, rng, count):
    # sluchajnye podprostranstva razmernosti d v F_2^n (|G| = 2^d, |G|^2 = 2^n => n = 2d)
    out = []
    basis_seen = set()
    tries = 0
    while len(out) < count and tries < 4000:
        tries += 1
        basis = []
        seen = {0}
        for _ in range(d):
            while True:
                v = rng.randrange(1 << n)
                if v not in seen:
                    break
            new = set()
            for b in seen | {v}:
                for c in seen | {v}:
                    pass
            # zamykanie
            span = {0}
            for b in list(seen) + [v]:
                for s in list(span):
                    span.add(s ^ b)
            seen = span
            basis.append(v)
        key = tuple(sorted(seen))
        if key not in basis_seen:
            basis_seen.add(key)
            out.append(frozenset(seen))
    return out

def is_character(n, G, lam):
    # suschestvuet li xi0: lam(eta) = (-1)^{<xi0,eta>} dlya vseh eta in G
    V = 1 << n
    for xi0 in range(V):
        if all(lam[eta] == (-1 if dot(xi0, eta) % 2 else 1) for eta in G):
            return True
    return False

def run_case(n, G, lam, tag, stat):
    V = 1 << n
    W = wfun(n, G, lam)
    # (A) sum W = 1
    if sum(W.values()) != 1:
        print(f"!! A {tag}: sum W = {sum(W.values())}", flush=True)
        stat['bad'] += 1
    # (B) Parseval
    lhs = sum(w * w for w in W.values())
    rhs = sum(Fraction(lam[e]) ** 2 for e in G) / V
    if lhs != rhs:
        print(f"!! B {tag}: Parseval {lhs} != {rhs}", flush=True)
        stat['bad'] += 1
    # (C) N = 2*SN
    N = sum(abs(w) for w in W.values()) - 1
    SN = sum(max(Fraction(0), -w) for w in W.values())
    if N != 2 * SN:
        print(f"!! C {tag}: N={N}, 2SN={2*SN}", flush=True)
        stat['bad'] += 1
    # (D) W >= 0 <=> lam — характер
    nonneg = all(w >= 0 for w in W.values())
    char = is_character(n, G, lam)
    if nonneg != char:
        print(f"!! D {tag}: nonneg={nonneg}, character={char}", flush=True)
        stat['bad'] += 1
    if nonneg:
        stat['char_cases'] += 1
    stat['total'] += 1

def main():
    rng = random.Random(2929)
    stat = {'bad': 0, 'total': 0, 'char_cases': 0}
    # 1) sistematicheski: m=1,2 (n=2,4): VSE lam : G -> {+-1} s lam(0)=1
    for n, d in [(2, 1), (4, 2)]:
        subs = subgroups_dim(n, d, rng, 8)
        for gi, G in enumerate(subs):
            gl = sorted(G)
            others = [g for g in gl if g != 0]
            for bits in range(1 << len(others)):
                lam = {0: 1}
                for i, g in enumerate(others):
                    lam[g] = -1 if (bits >> i) & 1 else 1
                run_case(n, G, lam, f"n={n} G#{gi} lam#{bits}", stat)
    # 2) sluchajnye: n=6, d=3; n=8, d=4
    for n, d, cnt in [(6, 3, 6), (8, 4, 4)]:
        subs = subgroups_dim(n, d, rng, cnt)
        for gi, G in enumerate(subs):
            gl = sorted(g for g in G if g != 0)
            for t in range(60):
                lam = {0: 1}
                for g in gl:
                    lam[g] = rng.choice([-1, 1])
                run_case(n, G, lam, f"n={n} G#{gi} rnd{t}", stat)
    print(f"provereno sluchaev: {stat['total']}  (W>=0, t.e. harakter: {stat['char_cases']})")
    if stat['bad'] == 0:
        print("VSE PROVERKI PROSHLI: sumW=1, Parseval, N=2*SN, W>=0 <=> harakter (Theta29)")
    else:
        print(f"EST NARUSHENIYA: {stat['bad']}")
        sys.exit(1)

import sys
main()
