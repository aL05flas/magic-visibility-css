"""
Раунд 7 (б): аналитика r_Z для T4-свидетелей.

Вопросы:
1. Как доля CSS-кодов с T4-свидетелем (cubic_only-способностью при некотором
   (v, A)) зависит от (n, r_Z, r_X)?  Раунд 5 наблюдал границу ~ r_Z >= n - 3.
2. Граница r_Z >= n - 3 — реальный закон или артефакт выборки?
3. Бутылочное горлышко: условие (i) wt(u&k) ≡ 0 (mod 8), u&k ≠ 0.
   Для кодов БЕЗ свидетеля проверяем, есть ли вообще (i)-кандидаты:
   нет кандидатов -> (i) горлышко; есть, но свидетеля нет -> (ii)/(iii).

Переиспользует random_code (sweep5.py) и t4_witness_fast (conj6_e2c.py).
"""
import time

import numpy as np

from css_core import parity
from sweep5 import random_code, span_set
from conj6_e2c import t4_witness_fast


def condition_i_candidates(c):
    """Есть ли (u, k): wt(u&k) ≡ 0 (mod 8), u&k ≠ 0 (условие (i) без (ii)/(iii))?"""
    SZarr = np.array(sorted(c.SZ), dtype=np.int64)
    Karr = np.array(sorted(c.K), dtype=np.int64)
    if len(Karr) * len(SZarr) > 20_000_000:
        return None  # слишком дорого
    W = SZarr[:, None] & Karr[None, :]
    P = np.bitwise_count(W)
    return bool(((P % 8 == 0) & (W != 0)).any())


def sample_codes(rng, n, r_z, r_x, ncodes, max_tries=None):
    got, tries = [], 0
    if max_tries is None:
        max_tries = max(200, ncodes * 60)
    while len(got) < ncodes and tries < max_tries:
        tries += 1
        c = random_code(rng, n, r_z, r_x)
        if c is not None:
            got.append(c)
    return got


def run_config(rng, n, r_z, r_x, ncodes, t_deadline):
    codes = sample_codes(rng, n, r_z, r_x, ncodes)
    wit = 0
    no_i = 0          # нет (i)-кандидатов: условие (i) — горлышко
    i_but_no_w = 0    # (i)-кандидаты есть, свидетеля нет: горлышко (ii)/(iii)
    ex = None
    for c in codes:
        w = t4_witness_fast(c)
        if w is not None:
            wit += 1
            if ex is None:
                ex = w
        else:
            ci = condition_i_candidates(c)
            if ci is False:
                no_i += 1
            elif ci is True:
                i_but_no_w += 1
    tot = len(codes)
    return tot, wit, no_i, i_but_no_w, ex


if __name__ == "__main__":
    rng = __import__("random").Random(20250)
    t0 = time.time()
    T_CAP = 40 * 60  # мягкий лимит 40 минут
    grid = []
    for n in (9, 10, 11, 12):
        for r_z in range(max(1, n - 7), n):
            for r_x in (1, 2, 3):
                grid.append((n, r_z, r_x))
    ncodes_default = {(9, 1): 120, (9, 2): 120, (9, 3): 100,
                      (10, 1): 100, (10, 2): 90, (10, 3): 70,
                      (11, 1): 70, (11, 2): 60, (11, 3): 40,
                      (12, 1): 50, (12, 2): 40, (12, 3): 25}
    print("conj7_rz: сетка (n, r_Z, r_X) -> доля кодов с T4-свидетелем", flush=True)
    print("столбцы: n r_Z r_X | кодов | с T4 | доля | нет-(i) | (i)-но-не-T4 | пример", flush=True)
    rows = []
    for (n, r_z, r_x) in grid:
        if r_z + r_x > n:
            # невозможная конфигурация: пространство X-строк имеет размерность n - r_Z
            print(f"n={n} r_Z={r_z} r_X={r_x} | пропуск (r_Z + r_X > n)", flush=True)
            continue
        if time.time() - t0 > T_CAP:
            print("лимит времени — остановка", flush=True)
            break
        nc = ncodes_default.get((n, r_x), 30)
        tot, wit, no_i, ibw, ex = run_config(rng, n, r_z, r_x, nc, t0 + T_CAP)
        if tot == 0:
            continue
        share = wit / tot
        mark = " <<<" if wit and r_z < n - 3 else ("  (граница)" if r_z == n - 3 else "")
        exs = f"u={ex[0]:b} k={ex[1]:b}" if ex else "-"
        line = (f"n={n} r_Z={r_z} r_X={r_x} | {tot} | {wit} | {share:.3f} | "
                f"{no_i} | {ibw} | {exs}{mark}")
        print(line, flush=True)
        rows.append((n, r_z, r_x, tot, wit, no_i, ibw))
    print(flush=True)
    # Итог: минимальный r_Z, при котором встречается свидетель, по n
    print("Итог по n: минимальный r_Z со свидетелем (и сравнение с n-3):", flush=True)
    for n in (9, 10, 11, 12):
        rs = [r_z for (nn, r_z, r_x, tot, wit, *_ ) in rows
              if nn == n and wit > 0]
        print(f"n={n}: min r_Z со свидетелем = {min(rs) if rs else None} "
              f"(гипотеза: >= n-3 = {n-3})", flush=True)
    print(f"всего времени: {time.time()-t0:.0f}s", flush=True)
