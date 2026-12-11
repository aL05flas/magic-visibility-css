/-! ## Часть I: база (из Round5.lean, AXLE 0/0) -/

def natdot {n : ℕ} (v w : Fin n → ZMod 2) : ℕ := ∑ i, (v i).val * (w i).val

def natdot3 {n : ℕ} (v x k : Fin n → ZMod 2) : ℕ :=
  ∑ i, (v i).val * (x i).val * (k i).val

def omegaC : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

def gfun {n : ℕ} (v x : Fin n → ZMod 2) : ℂ := omegaC ^ (natdot v x % 8)

lemma pt_z2 (a b : ZMod 2) : (a + b).val + 2 * a.val * b.val = a.val + b.val := by
  rw [ZMod.val_add]
  have ha := ZMod.val_lt (n := 2) a
  have hb := ZMod.val_lt (n := 2) b
  interval_cases a.val <;> interval_cases b.val <;> norm_num

lemma ptmul (c : ℕ) (a b : ZMod 2) :
    c * (a + b).val + 2 * (c * a.val * b.val) = c * a.val + c * b.val := by
  have h := pt_z2 a b
  calc c * (a + b).val + 2 * (c * a.val * b.val)
      = c * ((a + b).val + 2 * a.val * b.val) := by ring
    _ = c * (a.val + b.val) := by rw [h]
    _ = c * a.val + c * b.val := by ring

lemma natdot_shift {n : ℕ} (v x k : Fin n → ZMod 2) :
    natdot v (x + k) + 2 * natdot3 v x k = natdot v x + natdot v k := by
  unfold natdot natdot3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ptmul (v i).val (x i) (k i)

lemma omega8 : omegaC ^ 8 = 1 := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((8 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma omega4 : omegaC ^ 4 = -1 := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

lemma omega_sq_I : omegaC ^ 2 = Complex.I := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma I_ne_one : Complex.I ≠ 1 := by
  intro h
  have h1 : Complex.I * Complex.I = 1 := by rw [h]; norm_num
  rw [Complex.I_mul_I] at h1
  norm_num at h1

lemma omega_ne_one : omegaC ≠ 1 := by
  intro h
  have h4 := omega4
  rw [h] at h4
  norm_num at h4

lemma pow_mod8 (m : ℕ) : omegaC ^ m = omegaC ^ (m % 8) := by
  have h : m = 8 * (m / 8) + m % 8 := by omega
  conv_lhs => rw [h]
  rw [pow_add, pow_mul, omega8, one_pow, one_mul]

lemma omega_pow_six : omegaC ^ 6 = -Complex.I := by
  have h : (6 : ℕ) = 4 + 2 := by norm_num
  rw [h, pow_add, omega4, omega_sq_I]
  ring

lemma omega_pow_ne_one (d : ℕ) (hd : d % 8 ≠ 0) : omegaC ^ d ≠ 1 := by
  have hlt : d % 8 < 8 := Nat.mod_lt d (by norm_num)
  rw [pow_mod8 d]
  interval_cases d % 8
  · exact absurd rfl hd
  · simpa using omega_ne_one
  · intro h; rw [omega_sq_I] at h; exact I_ne_one h
  · intro h
    have e6 : omegaC ^ 6 = omegaC ^ 3 * omegaC ^ 3 := by
      rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add]
    rw [h, mul_one] at e6
    have h6 := omega_pow_six
    rw [e6] at h6
    have hI : Complex.I * (1 : ℂ) = Complex.I * (-Complex.I) := by rw [h6]
    rw [mul_one, mul_neg, Complex.I_mul_I, neg_neg] at hI
    exact I_ne_one hI
  · intro h
    rw [omega4] at h
    norm_num at h
  · intro h
    have f : omegaC ^ 5 = omegaC ^ 4 * omegaC := by
      rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, pow_one]
    rw [omega4, neg_mul, one_mul] at f
    rw [h] at f
    have hω : omegaC = -1 := by
      have t := congrArg (fun z : ℂ => -z) f
      rw [neg_neg] at t
      exact t.symm
    have h4 : omegaC ^ 4 = 1 := by rw [hω]; norm_num
    rw [omega4] at h4
    norm_num at h4
  · intro h
    have h6 := omega_pow_six
    rw [h] at h6
    have hI : Complex.I * (1 : ℂ) = Complex.I * (-Complex.I) := by rw [h6]
    rw [mul_one, mul_neg, Complex.I_mul_I, neg_neg] at hI
    exact I_ne_one hI
  · intro h
    have g : omegaC ^ 8 = omegaC ^ 7 * omegaC := by
      rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ]
    rw [h, one_mul] at g
    rw [omega8] at g
    exact omega_ne_one g.symm

