#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Раунд 34: закрытие шва «Python ↔ Lean» — исчерпывающая валидация примитивов.

Шов = три звена:
  (1) fpc (np.bitwise_count) = popcount(bin().count) — исчерпывающе на всех
      x < 2^24 + 10^7 случайных x < 2^63 (int64) и x < 2^64 (uint64);
  (2) fast_visible/fast_P1 (зонды probe31/32) = ref_visible/ref_P1 (прямая
      транскрипция Lean-предиката visible_iff_fast, Часть XXV) — исчерпывающе
      на ВСЕХ v для n = 1..12 (случайные подпространства, dim K = ceil(n/2));
  (3) ref_visible = Lean visible_iff_fast — построчная таблица соответствия
      (зафиксирована в REPORT_ROUND34.md; эквивалентность форм — Lean Θ30.main).

После этого шов «numpy-реализация → Lean-предикат» закрыт исчерпывающей
проверкой на всей достижимой области + Lean-теоремой на всей остальной.
Маркер нарушений — "!!".
"""
import random as pyrandom
import sys
import time

import numpy as np


def fpc(a):
    return np.bitwise_count(np.asarray(a)).astype(np.int64)


def popc(x):
    return bin(int(x)).count("1")


def fast_visible(K, v):
    v = np.asarray(v, dtype=K.dtype)
    KA = K[(K & ~v) == 0]
    if len(KA) == 0:
        return False
    ndk = fpc(KA) % 8
    for i in range(len(KA)):
        k = KA[i]
        nd_k = int(ndk[i])
        if nd_k & 1:
            return True
        nd3 = fpc(K & k & v) % 8
        if (((2 * nd3) % 8) != nd_k).any():
            return True
    return False


def fast_P1(K, v):
    v = np.asarray(v, dtype=K.dtype)
    KA = K[(K & ~v) == 0]
    if len(KA) == 0:
        return False
    pairs = KA[:, None] & KA[None, :]
    return bool((fpc(v & pairs.ravel()) % 4 != 0).any())


def ref_visible(Kset, v):
    """Прямая транскрипция Lean visible_iff_fast (Часть XXV):
    линейная ветка: ∃k∈K_A: natdot v k % 8 ≠ 0;
    кубическая (быстрая форма): natdot v k % 2 = 1 ∨ ∃x∈K: natdot3 v x k % 4 ≠ (natdot v k / 2) % 4,
    с чётностным shortcut'ом, доказанным в Θ30.main (x = 0 при нечётности)."""
    KA = [k for k in Kset if k & ~v == 0]
    for k in KA:
        nd = popc(v & k)
        if nd % 8 != 0:
            return True                      # линейная ветка
        if nd % 2 == 1:
            return True                      # кубическая, shortcut Θ30.main
        for x in Kset:
            if popc(v & x & k) % 4 != (nd // 2) % 4:
                return True                  # кубическая, mod 4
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


def part_fpc():
    """Звено 1: fpc = popcount — исчерпывающе до 2^24 + случайные до 2^64."""
    bad = 0
    CHUNK = 1 << 20
    for lo in range(0, 1 << 24, CHUNK):
        xs = np.arange(lo, lo + CHUNK, dtype=np.int64)
        ref = np.array([popc(x) for x in xs], dtype=np.int64)
        d = (fpc(xs) != ref).sum()
        bad += int(d)
        if d:
            print(f"!! fpc расхождения в чанке {lo:#x}: {d}", flush=True)
    print(f"звено 1a: fpc exhaustively [0, 2^24): {1 << 24} значений, "
          f"расхождений {bad}{' !!' if bad else ''}", flush=True)
    py = pyrandom.Random(3434)
    bad2 = 0
    for _ in range(200):
        xs = np.array([py.getrandbits(63) for _ in range(50000)], dtype=np.int64)
        ref = np.array([popc(x) for x in xs], dtype=np.int64)
        bad2 += int((fpc(xs) != ref).sum())
    print(f"звено 1b: fpc случайные int64 < 2^63: 10^7 значений, "
          f"расхождений {bad2}{' !!' if bad2 else ''}", flush=True)
    bad3 = 0
    for _ in range(200):
        xs = np.array([py.getrandbits(64) for _ in range(50000)], dtype=np.uint64)
        ref = np.array([popc(x) for x in xs], dtype=np.int64)
        bad3 += int((fpc(xs) != ref).sum())
    print(f"звено 1в: fpc случайные uint64 < 2^64: 10^7 значений, "
          f"расхождений {bad3}{' !!' if bad3 else ''}", flush=True)
    return bad + bad2 + bad3


def part_fast_ref():
    """Звено 2: fast_visible/fast_P1 = ref_visible/ref_P1 — исчерпывающе n = 1..12."""
    py = pyrandom.Random(3434)
    bad = 0
    for n in range(1, 13):
        logK = (n + 1) // 2
        gens = [py.getrandbits(n) | 1 for _ in range(logK)]
        Kset = sorted(int(x) for x in span_np(gens))
        assert len(Kset) == 1 << logK
        K = np.array(Kset, dtype=np.int64)
        bv = bp = 0
        t0 = time.time()
        for v in range(1 << n):
            if fast_visible(K, v) != ref_visible(Kset, v):
                bv += 1
            if fast_P1(K, v) != ref_P1(Kset, v):
                bp += 1
        bad += bv + bp
        print(f"n={n} (|K|=2^{logK}): все {1 << n} v: расхождений exact {bv}, "
              f"P1 {bp}{' !!' if bv + bp else ''} ({time.time() - t0:.1f} с)",
              flush=True)
    print(f"звено 2 итог: расхождений {bad}{' !!' if bad else ''}", flush=True)
    return bad


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    total = 0
    if part in ("1", "all"):
        total += part_fpc()
    if part in ("2", "all"):
        total += part_fast_ref()
    print(f"ИТОГО нарушений шва: {total}{' !!' if total else ''}", flush=True)
    print("Готово.", flush=True)
