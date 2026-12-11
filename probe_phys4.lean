import Mathlib

#check @Complex.mul_conj
#check @Complex.ofReal_sum

-- 1. bare backward mul_conj
example (z : ℂ) : (↑(Complex.normSq z) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [← Complex.mul_conj]

-- 2. bare term-mode
example (z : ℂ) : (↑(Complex.normSq z) : ℂ) = z * (starRingEnd ℂ) z :=
  (Complex.mul_conj z).symm

-- 3. sum-context repro (как в physical.lean)
example {ι : Type} (s : Finset ι) (t : ι → ℂ)
    (hC : ∑ i ∈ s, t i * (starRingEnd ℂ) (t i) = 0) :
    ∑ i ∈ s, Complex.normSq (t i) = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← Complex.mul_conj]
  exact hC

-- 4. sum-context term-mode fallback
example {ι : Type} (s : Finset ι) (t : ι → ℂ)
    (hC : ∑ i ∈ s, t i * (starRingEnd ℂ) (t i) = 0) :
    ∑ i ∈ s, Complex.normSq (t i) = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_zero,
    Finset.sum_congr rfl (fun i _ => (Complex.mul_conj (t i)).symm)]
  exact hC

-- 5. h4: приведение (↑Real.pi / 4) к ofReal-форме
example : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by norm_num

-- 6. cconj_pi4 через h4
example : (starRingEnd ℂ) (Real.pi / 4 * Complex.I) = -(Real.pi / 4 * Complex.I) := by
  have h4 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by norm_num
  rw [h4, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

-- 7. map_div₀-вариант (запасной)
example (a : ℂ) : (starRingEnd ℂ) (a / 4) = (starRingEnd ℂ) a / 4 := by
  rw [map_div₀ (starRingEnd ℂ) (by norm_num : (4:ℂ) ≠ 0)]
