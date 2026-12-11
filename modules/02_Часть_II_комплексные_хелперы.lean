/-! ## Часть II: комплексные хелперы -/

lemma omega_congr {a b : ℕ} (h : a % 8 = b % 8) : omegaC ^ a = omegaC ^ b := by
  conv_lhs => rw [pow_mod8]
  conv_rhs => rw [pow_mod8]
  rw [h]

lemma cconj_mul_I (r : ℝ) : (starRingEnd ℂ) (r * Complex.I) = -(r * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

lemma cconj_pi4 : (starRingEnd ℂ) (Real.pi / 4 * Complex.I) = -(Real.pi / 4 * Complex.I) := by
  have h4 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by norm_num
  rw [h4, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

lemma omega_conj : omegaC * (starRingEnd ℂ) omegaC = 1 := by
  rw [omegaC, ← Complex.exp_conj, ← Complex.exp_add, cconj_pi4, add_neg_cancel,
    Complex.exp_zero]

lemma omega_gabs (m : ℕ) : omegaC ^ m * (starRingEnd ℂ) (omegaC ^ m) = 1 := by
  rw [map_pow (starRingEnd ℂ), ← mul_pow, omega_conj, one_pow]

lemma gabs {n : ℕ} (v x : Fin n → ZMod 2) :
    gfun v x * (starRingEnd ℂ) (gfun v x) = 1 := by
  unfold gfun
  exact omega_gabs _

lemma conj_omega_pow (m : ℕ) : (starRingEnd ℂ) (omegaC ^ m) = omegaC ^ (7 * m) := by
  rw [map_pow (starRingEnd ℂ)]
  have h7 : omegaC ^ 7 * omegaC = 1 := by
    rw [← pow_succ, show (7 : ℕ) + 1 = 8 by norm_num, omega8]
  have h3 : (starRingEnd ℂ) omegaC * omegaC = 1 := by
    rw [mul_comm]; exact omega_conj
  have hc : (starRingEnd ℂ) omegaC = omegaC ^ 7 := by
    have e1 : omegaC ^ 7 = (omegaC : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left h7
    have e2 : (starRingEnd ℂ) omegaC = (omegaC : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left h3
    exact e2.trans e1.symm
  rw [hc, pow_mul]

lemma normSq_gfun {n : ℕ} (v x : Fin n → ZMod 2) : Complex.normSq (gfun v x) = 1 := by
  have hg := gabs v x
  rw [Complex.mul_conj] at hg
  exact Complex.ofReal_injective hg

lemma normSq_gmul {n : ℕ} (v : Fin n → ZMod 2) (a b : Fin n → ZMod 2) :
    Complex.normSq (gfun v a * (starRingEnd ℂ) (gfun v b)) = 1 := by
  rw [Complex.normSq_mul, Complex.normSq_conj, normSq_gfun, normSq_gfun, mul_one]

