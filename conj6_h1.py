"""Раунд 6, E1 (conjecture mining): проверка гипотезы H1.

H1 (из методологии AI-refutation): cubic_only ⟹ INV нарушен.
INV: ∀u∈SZ, k∈K: |u&k| ≡ 0 (mod 8) ⟹ u&k = 0.
Контрапозиция H1 (доказуемо, если верна): INV ⟹ код инертен —
это уже теорема (C8); H1 спрашивает, является ли ¬INV *необходимым*.

Кросс-таблица по случайным кодам:
  класс A: INV ok,   cubic_only = 0   (ожидаемо: теорема C8)
  класс B: INV ok,   cubic_only > 0   ← опровергла бы и H1, и C8 (невозможно)
  класс C: INV нарушен, cubic_only = 0 (инертные с нарушенным INV — как [[12,4]])
  класс D: INV нарушен, cubic_only > 0 (cubic_only-коды)
H1 верна ⟺ класс B пуст. Дополнительно проверяем H2: cubic_only ⟹ r_Z ≥ n−3.
"""
import numpy as np
import random
import time

from css_core import CSS, parity
from sweep5 import make_mask, lc_counts, random_code


def inv_violated(c):
    for u in c.SZ:
        for k in c.K:
            s = bin(u & k).count("1")
            if s % 8 == 0 and (u & k) != 0:
                return True
    return False


def code_cubic(c, rng, vlimit):
    vs = list(range(1, 1 << c.n))
    if vlimit and len(vs) > vlimit:
        vs = rng.sample(vs, vlimit)
    Karr_, M = make_mask(c)
    ncases = 0
    ncubic = 0
    for v in vs:
        L, C = lc_counts(c, v, Karr_, M)
        ncubic += int((C[1:] & ~L[1:]).sum())
        ncases += (1 << c.n) - 1
    return ncubic, ncases


def run(rng, n, rz, rx, ncodes, vlimit=0):
    cls = {"A": 0, "B": 0, "C": 0, "D": 0}
    got = tries = 0
    while got < ncodes and tries < ncodes * 30:
        tries += 1
        c = random_code(rng, n, rz, rx)
        if c is None:
            continue
        got += 1
        viol = inv_violated(c)
        nc, _ = code_cubic(c, rng, vlimit)
        cls["B" if (not viol and nc) else "D" if (viol and nc)
            else "C" if viol else "A"] += 1
    return got, cls


if __name__ == "__main__":
    rng = random.Random(4242)
    t0 = time.time()
    print("config; codes; A(inv_ok,inert); B(inv_ok,CUBIC!); C(inv_bad,inert); D(inv_bad,cubic)",
          flush=True)
    tot = {"A": 0, "B": 0, "C": 0, "D": 0}
    configs = [
        (9, 7, 1, 150, 0), (9, 6, 2, 150, 0), (9, 7, 2, 100, 0),
        (10, 8, 1, 100, 0), (10, 7, 2, 100, 0), (10, 8, 2, 80, 0),
        (11, 9, 1, 60, 0), (11, 8, 2, 60, 0), (11, 9, 2, 40, 0),
        (12, 9, 2, 30, 512), (12, 10, 1, 30, 512), (12, 9, 3, 20, 512),
        (12, 8, 3, 20, 512),
        (8, 3, 2, 150, 0), (8, 2, 3, 150, 0), (10, 3, 3, 100, 0), (12, 3, 4, 25, 512),
    ]
    for (n, rz, rx, nc, vl) in configs:
        got, cls = run(rng, n, rz, rx, nc, vl)
        for k in tot:
            tot[k] += cls[k]
        print(f"n={n} r_Z={rz} r_X={rx}: кодов {got}; A={cls['A']} B={cls['B']} "
              f"C={cls['C']} D={cls['D']}  [{time.time()-t0:.0f}s]", flush=True)
    print(f"\nИТОГО: A={tot['A']} B={tot['B']} C={tot['C']} D={tot['D']}", flush=True)
    print("H1 (cubic_only ⟹ ¬INV) " +
          ("ПОДТВЕРЖДЕНА" if tot["B"] == 0 else f"ОПРОВЕРГНУТА ({tot['B']} контрпримеров)"),
          flush=True)
