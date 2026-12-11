"""
Раунд 9: числовая валидация аналитических теорем Части VI physical.lean
(AXLE 0/0) — все три утверждения теперь ТЕОРЕМЫ, здесь только независимая
числовая перепроверка (0 расхождений = согласие Lean <-> Python).

Т9.1 (deltaA_univ_sq): при A = univ
     Delta^2 = 2 - 2|S|^2/m^2,  S = sum_{k in K} g_v(k),  m = |K|.
Т9.2 (visible_univ): при A = univ
     visible  <=>  exists k in K: natdot(v, k) % 8 != 0.
Т9.3 (cubic_implies_linear_univ): при A = univ кубическая ветка ничего не
     добавляет к линейной: cubic => linear. Объясняет, почему все
     cubic_only-примеры (раунды 5-7) имеют A строго меньше univ.

Исправление C24 (важно): замкнутая форма Т9.1 верна ТОЛЬКО при A = univ.
В conj8_gate.py/CLAIMS C24 была испорчена формулировка: значение 0.5 на
контрпримере n=9 (v = 255) — это Delta при A = supp(v) = 255, а НЕ при
A = univ. При A = univ замкнутая форма даёт 0.736811... и совпадает
с прямой матрицей ED (проверяется ниже).

Коды: [[2,1]], iceberg [[4,2,2]], Steane [[7,1,3]], Shor [[9,1,3]],
контрпример n=9 (cubic_only при A = supp(v)), [[12,4]] STARS/FACES.
"""
import numpy as np

from css_core import CSS, popcount_vec, popcount
from real_codes import code_steane, code_shor, gf2_nullspace
from sweep5 import span_set

TOL = 1e-9


def counterexample_n9():
    """Контрпример раунда 5: K = span{255, 257}, HX = {255}."""
    K9 = span_set([255, 257])
    HZ = gf2_nullspace(sorted(K9), 9)
    return CSS(9, HZ, [255], "n=9 counterexample (cubic_only при A=supp(v))")


def delta_univ_closed(c: CSS, v):
    """Т9.1: sqrt(2 - 2|S|^2/m^2), S = sum_{k in K} g_v(k)."""
    nd = popcount_vec(c.Kidx & v) % 8
    G = np.exp(1j * np.pi / 4 * nd.astype(float))
    S = G.sum()
    m = len(G)
    return float(np.sqrt(max(2.0 - 2.0 * abs(S) ** 2 / m ** 2, 0.0)))


def delta_univ_direct(c: CSS, v):
    """Прямая сумма по определению ED при A = univ (W = {0} по определению):
    ED u u' = g(u) conj g(u') - 1, если u, u' in K, иначе 0;
    Delta^2 = (1/m^2) sum_{u,u' in K} |ED u u'|^2 — без каких-либо
    алгебраических упрощений (независимо от вывода Т9.1)."""
    nd = popcount_vec(c.Kidx & v) % 8
    G = np.exp(1j * np.pi / 4 * nd.astype(float))
    ED = G[:, None] * np.conj(G)[None, :] - 1.0
    m = len(G)
    return float(np.sqrt((np.abs(ED) ** 2).sum()) / m)


def delta_frobenius_univ_ref(c: CSS, v):
    """Эталон css_core.delta_frobenius при A = univ (полная матрица U x U)."""
    g, _ = c.gate_omega(v)
    return c.delta_frobenius(g, (1 << c.n) - 1)


def linear_univ(c: CSS, v):
    """Т9.2, правая часть: exists k in K: natdot(v,k) % 8 != 0."""
    return bool(np.any(popcount_vec(c.Kidx & v) % 8 != 0))


def visible_univ_direct(c: CSS, v):
    """Т9.2, левая часть напрямую: crit_new при A = univ <=> g|_K непостоянна
    (k пробегает K, x in K => x+k in K)."""
    G = np.exp(1j * np.pi / 4 * (popcount_vec(c.Kidx & v) % 8).astype(float))
    return bool(np.any(G != G[0]))


def cubic_univ(c: CSS, v):
    """Кубическая ветка при A = univ: exists k in K, x in K:
    2*wt(x&k&v) % 8 != wt(k&v) % 8 (критерий omega, m = univ)."""
    Ki = c.Kidx
    nd_k = popcount_vec(Ki & v) % 8
    M = Ki[:, None] & Ki[None, :] & v
    nd3 = popcount_vec(M.ravel()) % 8
    fires = np.any((2 * nd3) % 8 != np.repeat(nd_k, len(Ki)))
    return bool(fires)


def codes():
    out = []
    out.append(CSS(2, [], [0b11], "[[2,1]]"))
    out.append(CSS(4, [0b1111], [0b1111], "[[4,2,2]] iceberg"))
    out.append(code_steane())
    out.append(code_shor())
    out.append(counterexample_n9())
    STARS = [[0, 3, 4, 6, 8, 10], [0, 1, 4, 7, 9, 10],
             [1, 2, 5, 7, 9, 11], [2, 3, 5, 6, 8, 11]]
    FACES = [[1, 3, 4, 5], [0, 2, 6, 7], [4, 5, 6, 7],
             [0, 2, 8, 9], [1, 3, 10, 11], [8, 9, 10, 11]]
    bits = lambda s: sum(1 << i for i in s)
    out.append(CSS(12, [bits(s) for s in STARS], [bits(f) for f in FACES],
                   "[[12,4]] STARS/FACES"))
    return out


def main():
    rng = np.random.default_rng(9)
    total_mismatch = 0

    print("=" * 74)
    print("ЧАСТЬ A. Т9.1: замкнутая форма Delta^2 = 2 - 2|S|^2/m^2 при A = univ")
    print("=" * 74)
    for c in codes():
        n, nv = c.n, 1 << c.n
        bad_dd = bad_ref = 0
        ref_idx = set() if nv > 512 else set(range(nv))
        if nv > 512:  # [[12,4]] и n=9-контрпример: эталон на выборке
            ref_idx = set(rng.choice(nv, size=48, replace=False).tolist())
            if c.n == 9:
                ref_idx.add(255)
        for v in range(nv):
            dc = delta_univ_closed(c, v)
            dd = delta_univ_direct(c, v)
            if abs(dc - dd) > TOL:
                bad_dd += 1
            if v in ref_idx and abs(dc - delta_frobenius_univ_ref(c, v)) > TOL:
                bad_ref += 1
        print(f"  {c.name:22s} 2^{n}={nv:5d} v: closed-vs-direct расхождений "
              f"{bad_dd}; closed-vs-etalon (|K|={len(c.K)}, выборка "
              f"{len(ref_idx)}): {bad_ref}")
        total_mismatch += bad_dd + bad_ref

    print("\n  Исправление C24 (контрпример n=9, v = 255):")
    ce = counterexample_n9()
    v = 255
    d_univ = delta_univ_closed(ce, v)
    g, _ = ce.gate_omega(v)
    d_supp = ce.delta_frobenius(g, v)  # A = supp(v) = 255
    print(f"    Delta(A = univ)       = {d_univ:.6f}  (замкнутая форма Т9.1)")
    print(f"    Delta(A = supp(v)=255)= {d_supp:.6f}  (это и есть 0.5 из раунда 5)")
    assert abs(d_univ - 0.736811) < 1e-5 and abs(d_supp - 0.5) < TOL
    print("    => в CLAIMS C24 смешаны две разные величины; форма верна для A = univ.")

    print()
    print("=" * 74)
    print("ЧАСТЬ B. Т9.2: univ-критерий visible <=> exists k in K: wt(v&k) %!= 0 (8)")
    print("=" * 74)
    for c in codes():
        nv = 1 << c.n
        bad = sum(linear_univ(c, v) != visible_univ_direct(c, v)
                  for v in range(nv))
        print(f"  {c.name:22s} 2^{c.n}={nv:5d} v: расхождений {bad}")
        total_mismatch += bad

    print()
    print("=" * 74)
    print("ЧАСТЬ C. Т9.3: cubic => linear при A = univ (cubic_only = 0)")
    print("=" * 74)
    for c in codes():
        nv = 1 << c.n
        co = lin = 0
        for v in range(nv):
            cb, ln = cubic_univ(c, v), linear_univ(c, v)
            if cb and not ln:
                co += 1
            if ln:
                lin += 1
        print(f"  {c.name:22s} 2^{c.n}={nv:5d} v: cubic_only {co} "
              f"(видимых {lin})")
        total_mismatch += co

    print()
    print(f"ИТОГО расхождений: {total_mismatch}")
    assert total_mismatch == 0
    print("Готово.")


if __name__ == "__main__":
    main()
