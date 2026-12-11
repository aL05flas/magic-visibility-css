#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Раунд 32: масштабный тест точного критерия на новых семействах больших кодов.

Тезис: на малых кодах (n <= 9) все меры работают; на БОЛЬШИХ семействах конкуренты
(Wigner-негативность/mana, Mermin, (S)) требуют векторы состояния 2^n и таблицы
|K| x 2^n и не помещаются в память, а точный критерий — целочисленная арифметика
на масках — продолжает работать. Теорема T4 ⟺ capability безусловна: работает
для ЛЮБОГО K ⊆ F_2^n, поэтому тест законно гоняет и случайные подпространства.

  ЧАСТЬ A — валидация: fast_visible/fast_P1 (fpc, np.bitwise_count) против
            НЕЗАВИСИМОЙ чисто-питоновской реализации определения (ref_visible/ref_P1,
            popcount = bin().count) на случайных подпространствах: n=16 (4000 v),
            n=24 (500 v) — 0 расхождений + тайминги.
  ЧАСТЬ B — масштаб: n = 32, 48 (int64), 64 (uint64), |K| = 2^16: время exact на
            200 v; таблица памяти конкурентов.
  ЧАСТЬ C — расширенный Голей [[24,12,8]] (самодуальный, |K| = 4096, d = 8,
            759 октад): 759 октад + 2048 случайных v: exact, P1, тайминги;
            Delta-сверка (standalone delta_frobenius) на 100 v с wt<=10.

Маркер нарушений — "!!".
"""
import random as pyrandom
import sys
import time

import numpy as np

TOL = 1e-9


def fpc(a):
    """popcount для массивов int64/uint64 со значениями < 2^63 (uint8 не переполняется)."""
    a = np.asarray(a)
    return np.bitwise_count(a).astype(np.int64)


def popc(x):
    return bin(int(x) & ((1 << 64) - 1)).count("1")


def fast_visible(K, v):
    """Точный критерий (семантика CSS.crit_omega при m = supp(v)), быстрый popcount."""
    v = np.asarray(v, dtype=K.dtype)
    KA = K[(K & ~v) == 0]
    if len(KA) == 0:
        return False
    ndk = fpc(KA) % 8
    for i in range(len(KA)):
        k = KA[i]
        nd_k = int(ndk[i])
        if nd_k & 1:
            return True          # 2*nd3 чётно, nd_k нечётно — нарушение автоматически
        nd3 = fpc(K & k & v) % 8
        if (((2 * nd3) % 8) != nd_k).any():
            return True
    return False


def fast_P1(K, v):
    """P1: exists a,b in K_A: wt(v&a&b) % 4 != 0."""
    v = np.asarray(v, dtype=K.dtype)
    KA = K[(K & ~v) == 0]
    if len(KA) == 0:
        return False
    pairs = KA[:, None] & KA[None, :]
    return bool((fpc(v & pairs.ravel()) % 4 != 0).any())


def ref_visible(Kset, v):
    """Независимая реализация того же критерия, чистый Python (popcount = bin().count)."""
    KA = [k for k in Kset if k & ~v == 0]
    if not KA:
        return False
    for k in KA:
        nd_k = popc(k & v) % 8
        for x in Kset:
            if (2 * popc(v & k & x)) % 8 != nd_k:
                return True
    return False


def ref_P1(Kset, v):
    KA = [k for k in Kset if k & ~v == 0]
    for a in KA:
        for b in KA:
            if popc(v & a & b) % 4:
                return True
    return False


def span_np(gens, dtype=np.int64):
    arr = np.zeros(1, dtype=dtype)
    for g in gens:
        arr = np.concatenate([arr, arr ^ np.asarray(g, dtype=dtype)])
    return np.unique(arr)


def part_a():
    print("=== ЧАСТЬ A: валидация fast_visible/fast_P1 vs независимых ref-версий ===",
          flush=True)
    for (n, logK, nvs) in ((16, 8, 4000), (24, 12, 500)):
        py = pyrandom.Random(3232)
        gens = [py.getrandbits(n) | 1 for _ in range(logK)]
        Kset = sorted(int(x) for x in span_np(gens))
        assert len(Kset) == 1 << logK
        K = np.array(Kset, dtype=np.int64)
        rng = np.random.default_rng(3232)
        vs = [int(x) for x in rng.choice(1 << n, nvs, replace=False)]
        bad = badp1 = 0
        t_ref = t_fast = 0.0
        vis = 0
        for v in vs:
            t0 = time.time()
            r = ref_visible(Kset, v)
            t_ref += time.time() - t0
            t0 = time.time()
            f = fast_visible(K, v)
            t_fast += time.time() - t0
            vis += int(f)
            if r != f:
                bad += 1
            if ref_P1(Kset, v) != fast_P1(K, v):
                badp1 += 1
        print(f"n={n}, |K|=2^{logK}: {nvs} v; visible {vis}; "
              f"расхождений exact {bad}{' !!' if bad else ''}, "
              f"P1 {badp1}{' !!' if badp1 else ''}", flush=True)
        print(f"   время: ref {t_ref / nvs * 1000:.2f} мс/v, "
              f"fast {t_fast / nvs * 1000:.2f} мс/v", flush=True)


def competitor_memory(n, logK):
    V = 1 << n
    K = 1 << logK
    return {
        "вектор состояния (complex128)": 16 * V,
        "Wigner M0 (|K| x 2^n complex128)": 16 * K * V,
        "(S): T-матрица (|K|^2 int64)": 8 * K * K,
    }


def human(b):
    for unit in ("Б", "КиБ", "МиБ", "ГиБ", "ТиБ", "ПиБ", "ЭиБ", "ЗиБ", "ЙиБ"):
        if b < 1024:
            return f"{b:.1f} {unit}"
        b /= 1024
    return f"{b:.1e} Б"


def part_b():
    print("=== ЧАСТЬ B: масштаб n = 32, 48, 64 (|K| = 2^16) ===", flush=True)
    py = pyrandom.Random(3232)
    for n in (32, 48, 64):
        dt = np.uint64 if n == 64 else np.int64
        gens = [py.getrandbits(n) | 1 for _ in range(16)]
        K = span_np(gens, dtype=dt)
        assert len(K) == 1 << 16, (n, len(K))
        vs = [py.getrandbits(n) | 1 for _ in range(200)]
        t0 = time.time()
        vis = sum(int(fast_visible(K, v)) for v in vs)
        t_ex = time.time() - t0
        t0 = time.time()
        for v in vs[:50]:
            fast_P1(K, v)
        t_p1 = (time.time() - t0) / 50
        print(f"n={n}: |K|=2^16, 200 v: exact {t_ex / 200 * 1000:.2f} мс/v "
              f"(visible {vis}), P1 {t_p1 * 1000:.3f} мс/v", flush=True)
        for name, b in competitor_memory(n, 16).items():
            print(f"   конкурент {name}: {human(b)}", flush=True)


def submasks(mask, dtype=np.int64):
    """Все подмаски mask."""
    arr = np.zeros(1, dtype=dtype)
    for b in range(mask.bit_length()):
        if (mask >> b) & 1:
            arr = np.concatenate([arr, arr | np.int64(1 << b)])
    return arr


def part_c():
    print("=== ЧАСТЬ C: расширенный Голей [[24,12,8]] (самодуальный, |K| = 4096) ===",
          flush=True)
    g = 0
    for coef in [11, 9, 7, 6, 5, 1, 0]:   # x^11+x^9+x^7+x^6+x^5+x+1
        g ^= 1 << coef
    C = span_np([(g << i) for i in range(12)])
    assert len(C) == 4096, len(C)
    K = np.unique(C | ((fpc(C) & 1) << np.int64(23)))
    assert len(K) == 4096
    wts = fpc(K)
    dmin = int(wts[wts > 0].min())
    octads = K[wts == 8]
    print(f"|K|={len(K)}, d={dmin} (ожидается 8), октад: {len(octads)} "
          f"(ожидается 759)", flush=True)

    Kset = [int(x) for x in K]
    py = pyrandom.Random(3232)
    rands = [py.getrandbits(24) for _ in range(2048)]

    t0 = time.time()
    vis_oct = sum(int(fast_visible(K, int(v))) for v in octads)
    t_oct = time.time() - t0
    t0 = time.time()
    vis_rand = sum(int(fast_visible(K, v)) for v in rands)
    t_rand = time.time() - t0
    t0 = time.time()
    p1_oct = sum(int(fast_P1(K, int(v))) for v in octads)
    p1_rand = sum(int(fast_P1(K, v)) for v in rands)
    t_p1 = time.time() - t0
    print(f"октады: exact {t_oct / len(octads) * 1000:.2f} мс/v, visible {vis_oct}/759; "
          f"P1 {p1_oct}", flush=True)
    print(f"случайные 2048 v: exact {t_rand / 2048 * 1000:.2f} мс/v, "
          f"visible {vis_rand}; P1 {p1_rand}", flush=True)

    # Delta-сверка (standalone): Delta_A = ||ED||_F / |K| — та же формула, что
    # css_core.delta_frobenius, без CSS-конструктора (kernel_bits на n=24 слишком медленный)
    Karr = np.zeros(1 << 24, dtype=bool)
    Karr[np.array(Kset, dtype=np.int64)] = True
    x = np.arange(1 << 24, dtype=np.int64)
    cands = [v for v in rands if popc(v) <= 10][:100]
    bad = 0
    for v in cands:
        f = fast_visible(K, v)
        gv = np.exp(1j * np.pi / 4 * (fpc(x & v) % 8).astype(float))
        U = submasks(v)
        W = submasks(((1 << 24) - 1) ^ v)
        XW = U[:, None] ^ W[None, :]
        inK = Karr[XW]
        Cm = np.where(inK, gv[XW], 0.0 + 0.0j)
        B = inK.astype(complex)
        ED = Cm @ Cm.conj().T - B @ B.conj().T
        d = float(np.linalg.norm(ED, "fro")) / 4096
        if f != (d > TOL):
            bad += 1
    print(f"Delta-сверка exact ⟺ Delta>0 ({len(cands)} v, wt<=10): "
          f"расхождений {bad}{' !!' if bad else ''}", flush=True)
    for name, b in competitor_memory(24, 12).items():
        print(f"   конкурент {name}: {human(b)}", flush=True)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("a", "all"):
        part_a()
    if part in ("b", "all"):
        part_b()
    if part in ("c", "all"):
        part_c()
    print("Готово.", flush=True)
