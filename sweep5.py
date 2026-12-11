"""Раунд 5, E2/E3: рандомный свип CSS-кодов на cubic_only."""
import numpy as np
import random
import time

from css_core import CSS, parity, span_set


def make_mask(c):
    Karr = np.array(sorted(c.K), dtype=np.int64)
    A_all = np.arange(1 << c.n, dtype=np.int64)
    M = ((A_all[:, None] & Karr[None, :]) == Karr[None, :])
    M[0, :] = False
    return Karr, M


def lc_counts(c, v, Karr, M):
    av = np.bitwise_count(Karr & v) % 8
    P = Karr & v
    T = np.bitwise_count(P[:, None] & Karr[None, :])
    badk = (((2 * T) % 8) != av[None, :]).any(axis=0)
    L = (M @ (av != 0).astype(np.uint8)) > 0
    C = (M @ ((av == 0) & badk).astype(np.uint8)) > 0
    return L, C


def random_code(rng, n, r_z, r_x):
    if r_z + r_x > n:
        # X-строки обязаны лежать в (span HZ)⟂ размерности n - r_Z и быть линейно
        # независимыми — при r_Z + r_X > n кода не существует (иначе вечный цикл)
        return None
    for _ in range(200):
        hz = [rng.randrange(1, 1 << n) for _ in range(r_z)]
        if len(span_set(hz)) != 1 << r_z:
            continue
        hx = []
        spanhx = {0}
        tries = 0
        while len(hx) < r_x:
            tries += 1
            if tries > 20000:
                # пространство коммутирующих строк исчерпано (r_Z + r_X > n) — выхода нет
                break
            cand = rng.randrange(1, 1 << n)
            if all(parity(cand & h) == 0 for h in hz) and cand not in spanhx:
                hx.append(cand)
                spanhx |= {e ^ cand for e in spanhx}
        if len(hx) < r_x:
            continue
        if len(spanhx) != 1 << r_x:
            continue
        try:
            return CSS(n, hz, hx, "rand")
        except AssertionError:
            continue
    return None


def sweep(rng, n, r_z, r_x, ncodes, vlimit=0):
    viol_codes = 0
    total_cases = 0
    viol_cases = 0
    ex = None
    got = 0
    tries = 0
    vs = list(range(1, 1 << n))
    if vlimit and len(vs) > vlimit:
        vs = rng.sample(vs, vlimit)
    while got < ncodes and tries < ncodes * 30:
        tries += 1
        c = random_code(rng, n, r_z, r_x)
        if c is None:
            continue
        got += 1
        Karr_, M = make_mask(c)
        cv = 0
        for v in vs:
            L, C = lc_counts(c, v, Karr_, M)
            nv = int((C[1:] & ~L[1:]).sum())
            cv += nv
            if nv and ex is None:
                Ai = int(np.where(C[1:] & ~L[1:])[0][0] + 1)
                ex = (v, Ai, sorted(int(k) for k in c.K))
        total_cases += (1 << n) - 1
        viol_cases += cv
        if cv:
            viol_codes += 1
    return got, viol_codes, viol_cases, total_cases, ex


if __name__ == "__main__":
    rng = random.Random(2026)
    t0 = time.time()
    for (n, rz, rx, nc, vl) in [(8, 2, 2, 300, 0), (8, 3, 2, 300, 0),
                                (8, 2, 3, 300, 0), (9, 2, 3, 200, 0),
                                (9, 3, 3, 200, 0), (10, 3, 3, 120, 0),
                                (10, 2, 4, 120, 0), (11, 3, 3, 60, 0),
                                (12, 3, 4, 25, 512), (12, 4, 3, 25, 512)]:
        got, vc, vcase, tot, ex = sweep(rng, n, rz, rx, nc, vl)
        exs = f"; 1-й пример: v={ex[0]:b}, A={ex[1]:b}" if ex else ""
        print(f"n={n} r_Z={rz} r_X={rx}: кодов {got}, с cubic_only {vc}, "
              f"случаев (v,A) {vcase}/{tot}{exs}  [{time.time()-t0:.0f}s]", flush=True)
