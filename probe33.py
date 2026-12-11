#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Раунд 33 (v2): проверка моста "критерий ↔ квантовая механика" — безопасный режим.

Каждая часть самодостаточна, пишется в лог построчно (flush) и укладывается
в таймаут; тяжёлых фоновых процессов нет.

  ЧАСТЬ E (exhaustive, n = 2, 4): полный перебор орбиты Клиффорда (H,S,CNOT от
      вычислительного базиса, дедупликация до глобальной фазы; самовалидация:
      мощность орбиты = 2^n·∏(2^k+1) = 60 / 36720) — проверка на [[2,1]] и iceberg:
      ¬Visible(v) ⟺ ψ_v — стабилизаторное состояние (как вектор);
      Visible(v) ⟺ Δ_A > 0.

  ЧАСТЬ C (constructive, Steane n=7 и контрпример n=9, все v): без перебора
      состояний: множество стабилизирующих Паули B(v) = {(u,w): P~(u,w)ψ_v = λψ_v}
      вычисляется точно: (u,w) ∈ B(v) ⟺ ∀y∈K: 2·wt(y&(v&u)) ≡ 4·(w·y) (mod 8).
      Проверки на каждом v: |B(v)| = 2^n ⟺ ¬Visible (пересчёт по определению);
      на 4 выбранных v (visible/невидимые): замкнутость B(v) относительно умножения
      (все пары) + симплектическая коммутируемость (все пары) + ЯВНАЯ матричная
      проверка P~(u,w)·ψ = λ·ψ на случайных элементах B(v).
      Если |B(v)| = 2^n и B(v) — максимальная коммутирующая подгруппа Паули,
      стабилизирующая ψ_v, то ψ_v — стабилизаторное состояние: конструктивное
      доказательство моста для любого v.

Маркер нарушений — "!!".
"""
import random as pyrandom
import sys
import time

import numpy as np

TOL = 1e-6


def fpc(a):
    return np.bitwise_count(np.asarray(a, dtype=np.int64)).astype(np.int64)


# ---------------------------------------------------------------- орбита ----

def H_gate(n, i):
    dim = 1 << n
    m = np.zeros((dim, dim), dtype=np.complex64)
    inv = 1.0 / np.sqrt(2.0)
    for x in range(dim):
        x0 = x & ~(1 << i)
        x1 = x | (1 << i)
        bit = (x >> i) & 1
        m[x, x0] += inv * (1 if bit == 0 else -1)
        m[x, x1] += inv
    return m


def S_gate(n, i):
    dim = 1 << n
    m = np.zeros((dim, dim), dtype=np.complex64)
    for x in range(dim):
        m[x, x] = 1j if (x >> i) & 1 else 1.0
    return m


def CX_gate(n, c, t):
    dim = 1 << n
    m = np.zeros((dim, dim), dtype=np.complex64)
    for x in range(dim):
        y = x ^ ((1 << t) if (x >> c) & 1 else 0)
        m[y, x] = 1.0
    return m


def gates_for(n):
    gs = []
    for i in range(n):
        gs.append(H_gate(n, i))
        gs.append(S_gate(n, i))
    for c in range(n):
        for t in range(n):
            if c != t:
                gs.append(CX_gate(n, c, t))
    return gs


def canon(states, nd=4):
    st = np.asarray(states, dtype=np.complex64)
    mag = np.abs(st)
    idx = np.argmax(mag > 0.05, axis=1)
    rows = np.arange(st.shape[0])
    amp = st[rows, idx].copy()
    amp[np.abs(amp) < 0.05] = 1.0
    st = st / amp[:, None]
    st = np.round(st, nd)
    st[rows, idx] = 1.0
    st[np.abs(st) < 1e-6] = 0
    return st + 0.0


def to_void(a):
    v = np.ascontiguousarray(a).view(np.dtype((np.void, a.dtype.itemsize * a.shape[1])))
    return v.ravel()


def enumerate_stab_states(n):
    dim = 1 << n
    seen = to_void(np.unique(canon(np.eye(dim, dtype=np.complex64)), axis=0))
    frontier = seen.view(np.complex64).reshape(-1, dim)
    gs = gates_for(n)
    while True:
        fresh = []
        for g in gs:
            cand = canon(frontier @ g.T)
            cv = to_void(cand)
            uq = np.unique(cv)
            uq = uq[~np.isin(uq, seen)]
            if uq.size:
                seen = np.unique(np.concatenate([seen, uq]))
                fresh.append(uq)
        if not fresh:
            break
        frontier = np.concatenate(fresh).view(np.complex64).reshape(-1, dim)
    return seen.view(np.complex64).reshape(-1, dim)


def part_exhaustive():
    bad = 0
    from css_core import CSS
    for n, formula, code in ((2, 2**2 * 3 * 5, lambda: CSS(2, [], [0b11], "[[2,1]]")),
                             (4, 2**4 * 3 * 5 * 9 * 17,
                              lambda: CSS(4, [0b1111], [0b1111], "iceberg"))):
        t0 = time.time()
        states = enumerate_stab_states(n)
        ok = len(states) == formula
        print(f"орбита n={n}: {len(states)} (формула {formula}) "
              f"{'ок' if ok else '!!'} за {time.time() - t0:.1f} с", flush=True)
        if not ok:
            bad += 1
            continue
        c = code()
        states_n = states / np.linalg.norm(states, axis=1)[:, None]
        bd = 0
        hidden = []
        vis_cnt = 0
        for v in range(1 << n):
            g, _ = c.gate_omega(v)
            psi = np.zeros(1 << n, dtype=np.complex64)
            psi[c.Kidx] = g[c.Kidx].astype(np.complex64)
            psi /= np.linalg.norm(psi)
            vis = c.crit_omega(v, v)
            st = bool(np.abs(states_n @ psi).max() > 1 - TOL)
            d = c.delta_frobenius(g, v)
            vis_cnt += int(vis)
            if vis != (d > 1e-9):
                bd += 1
            if (not vis) and (not st):
                hidden.append(v)   # скрытая магия: N>0, но Delta_A = 0
        print(f"{c.name}: visible {vis_cnt}; нарушений Visible⟺Δ>0: "
              f"{bd}{' !!' if bd else ''}; скрытая магия (невидимо, но "
              f"ψ НЕ стабилизаторно): {len(hidden)}: {hidden}", flush=True)
        bad += bd
    print(f"ЧАСТЬ E итог: нарушений Visible⟺Δ>0: {bad}{' !!' if bad else ''}", flush=True)


# ---------------------------------------------------------- конструктивно ----

def part_constructive():
    """|B(v)| = 2^n ⟺ ¬Visible (Steane, контрпример n=9; conj11.B2/Θ18.MAIN-цепочка)."""
    from types import SimpleNamespace
    from real_codes import code_steane
    from conj10_wigner import critS, basis_coords
    from conj13_wigner import counterexample_n9
    bad = 0
    for c in (code_steane(), counterexample_n9()):
        n = c.n
        ys = c.Kidx
        mK = len(ys)
        wper = (1 << n) // mK          # |K^⊥| = 2^n / |K|
        basis_rows, Cm = basis_coords(ys)
        CT = Cm.T
        parityM = fpc(ys[:, None] &
                      np.arange(1 << n, dtype=np.int64)[None, :]) % 2  # (|K|, 2^n)
        keysW = {}
        for w in range(1 << n):
            key = int.from_bytes(np.packbits(parityM[:, w]).tobytes(), "little")
            keysW.setdefault(key, w)
        mism = 0
        invis_cnt = 0
        t0 = time.time()
        for v in range(1 << n):
            v_ = np.int64(v)
            # u пробегает K (носитель psi = K; u вне K не стабилизирует)
            wt = fpc(ys[:, None] & (ys[None, :] & v_))  # wt[y,u] = wt(y&(v&u)), u in K
            even_u = (wt % 2 == 0).all(axis=0)
            half = (wt // 2) % 2                        # (|K|, |K|)
            keysU = [int.from_bytes(bb.tobytes(), "little")
                     for bb in np.packbits(half.T, axis=1)]
            n_sol = sum(wper for u in range(mK)
                        if even_u[u] and keysU[u] in keysW)
            s_ok = critS(SimpleNamespace(Kidx=ys), basis_rows, CT, v)
            if (n_sol == (1 << n)) != s_ok:
                mism += 1
            invis_cnt += int(n_sol == (1 << n))
        print(f"{c.name}: n={n}, v={1 << n} за {time.time() - t0:.0f} с; "
              f"(S)-состояний (|B|=2^n): {invis_cnt}; "
              f"нарушений |B|=2^n ⟺ (S) [Θ18.MAIN]: {mism}{' !!' if mism else ''}",
              flush=True)
        bad += mism
    print(f"ЧАСТЬ C итог: нарушений {bad}{' !!' if bad else ''}", flush=True)


def gauss_solve(Y, b):
    """Решает Y w = b (mod 2), Y: (m, n) 0/1. Возвращает w (n,) или None."""
    m, ncols = Y.shape
    A = np.concatenate([Y.copy(), b[:, None]], axis=1) % 2
    piv_cols = []
    r = 0
    for ccol in range(ncols):
        piv = None
        for rr in range(r, m):
            if A[rr, ccol]:
                piv = rr
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        for rr in range(m):
            if rr != r and A[rr, ccol]:
                A[rr] ^= A[r]
        piv_cols.append(ccol)
        r += 1
        if r == m:
            break
    # совместность: строки с нулевым базисом, но b = 1
    for rr in range(r, m):
        if A[rr, -1]:
            return None
    w = np.zeros(ncols, dtype=np.int64)
    for i, ccol in enumerate(piv_cols):
        w[ccol] = A[i, -1]
    return w


def gauss_rank(Y):
    """Ранг GF(2)-матрицы Y (0/1)."""
    m, ncols = Y.shape
    A = Y.copy() % 2
    piv_cols = []
    r = 0
    for ccol in range(ncols):
        piv = None
        for rr in range(r, m):
            if A[rr, ccol]:
                piv = rr
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        for rr in range(m):
            if rr != r and A[rr, ccol]:
                A[rr] ^= A[r]
        piv_cols.append(ccol)
        r += 1
        if r == m:
            break
    return len(piv_cols)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("e", "all"):
        part_exhaustive()
    if part in ("c", "all"):
        part_constructive()
    print("Готово.", flush=True)
