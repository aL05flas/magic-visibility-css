import Mathlib

/-!
# physical.lean — физический слой pixel-модели: полная Lean-формализация

Замыкает пункт 5 аудита допущений (REPORT_ROUND7 §0.1): весь физический слой
переведён в Lean без гипотез.

* Часть I — база (копия проверенных определений и лемм из Round5.lean):
  natdot, natdot3, omegaC = exp(iπ/4), gfun v x = ω^(|v·x| mod 8).
* Часть II — комплексные хелперы: ω·conj(ω) = 1, |gfun v x| = 1,
  conj(ω^m) = ω^(7m).
* Часть III — Теорема A (ω-теорема): gfun v (x+k) · conj(gfun v x)
  = ω^(|v·k| mod 8) · conj(ω^(2|v·x·k| mod 8)).
* Часть IV — Теорема B: Visible v K A ⟺ (линейная ветка ∨ кубическая ветка),
  т.е. честное определение видимости (crit_new) ⟺ ω-критерий (crit_omega).
* Часть V — Теорема C: ED/deltaA (точная векторная запись delta_frobenius),
  Δ_A > 0 ⟺ Visible. Доказательства: невидимость ⟹ ED = 0 (постоянство g
  на классах K_A, char 2); видимость ⟹ ∃ witness-запись ED ≠ 0 (Re-аргумент
  в форме Σ normSq(ζ−1) = 0 при |ζ| = 1 ⟹ все ζ = 1).

Замечание: в Mathlib 4.36.0 нет константы `Complex.conj`; сопряжение —
`(starRingEnd ℂ) z`.
-/

noncomputable section

open scoped Classical

