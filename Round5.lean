import Mathlib

noncomputable section

def natdot {n : ℕ} (v w : Fin n → ZMod 2) : ℕ := ∑ i, (v i).val * (w i).val

def natdot3 {n : ℕ} (v x k : Fin n → ZMod 2) : ℕ :=
  ∑ i, (v i).val * (x i).val * (k i).val

def omegaC : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

def gfun {n : ℕ} (v x : Fin n → ZMod 2) : ℂ := omegaC ^ (natdot v x % 8)

def vec {n : ℕ} (b : ℕ) : Fin n → ZMod 2 := fun i => ((b >>> i.val) % 2 : ℕ)

def v9 : Fin 9 → ZMod 2 := vec 255

def K9 : Submodule (ZMod 2) (Fin 9 → ZMod 2) := Submodule.span (ZMod 2) {vec 255, vec 257}

def KA9 : Set (Fin 9 → ZMod 2) := {k | k ∈ K9 ∧ ∀ i : Fin 9, 8 ≤ i.val → k i = 0}

lemma val_one_z2 : ((1 : ZMod 2)).val = 1 := by
  have h : ((1 : ZMod 2)) = ((1 : ℕ) : ZMod 2) := rfl
  rw [h, ZMod.val_natCast]

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
  · left
    rwa [ZMod.val_eq_zero] at h0
  · right
    refine ZMod.val_injective 2 ?_
    rw [h1]
    exact val_one_z2.symm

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

lemma omega_ne_pow_seven : omegaC ≠ omegaC ^ 7 := by
  intro h
  have g : omegaC ^ 7 * omegaC = omegaC ^ 2 := by
    rw [← h, pow_two]
  have g8 : omegaC ^ 8 = omegaC ^ 2 := by
    rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ]
    exact g
  rw [omega8, omega_sq_I] at g8
  exact I_ne_one g8.symm

lemma vec_val {n : ℕ} (b : ℕ) (i : Fin n) : (vec b i).val = (b >>> i.val) % 2 := by
  unfold vec
  rw [ZMod.val_natCast]
  omega

lemma val_add_vec {n : ℕ} (a b : ℕ) (i : Fin n) :
    (vec a i + vec b i : ZMod 2).val = ((a >>> i.val) % 2 + (b >>> i.val) % 2) % 2 := by
  rw [ZMod.val_add, vec_val, vec_val]

lemma val_add_z2 (a b : ℕ) :
    (((a : ZMod 2) + (b : ZMod 2) : ZMod 2)).val = (a + b) % 2 := by
  rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast]
  omega

lemma natdot_v9_257 : natdot (v9 : Fin 9 → ZMod 2) (vec 257) = 1 := by
  simp only [natdot, v9, vec_val]
  decide

lemma natdot_v9_sum : natdot (v9 : Fin 9 → ZMod 2) (vec 257 + vec 255) = 7 := by
  simp only [natdot, v9, Pi.add_apply, val_add_vec, vec_val]
  decide

lemma natdot_v9_self : natdot (v9 : Fin 9 → ZMod 2) v9 = 8 := by
  simp only [natdot, v9, vec_val]
  decide

lemma mem_K9_255 : vec 255 ∈ K9 :=
  Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩

lemma mem_K9_257 : vec 257 ∈ K9 :=
  Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩

lemma subA_255 : ∀ i : Fin 9, 8 ≤ i.val → vec 255 i = 0 := by
  intro i hi
  have hlt := i.isLt
  have hi8 : i.val = 8 := by omega
  simp only [vec]
  rw [hi8, Nat.shiftRight_eq_div_pow]
  have hz : (255 / 2 ^ 8) % 2 = 0 := by norm_num
  rw [hz, Nat.cast_zero]

lemma F1 : ∀ k ∈ KA9, natdot (v9 : Fin 9 → ZMod 2) k % 8 = 0 := by
  intro k hk
  have hk' : k ∈ K9 ∧ ∀ i : Fin 9, 8 ≤ i.val → k i = 0 := hk
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hk'.1
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
  · simp at hab
    subst hab
    simp [natdot]
  · simp at hab
    subst hab
    exfalso
    have h8 : (vec 257 : Fin 9 → ZMod 2) ⟨8, by norm_num⟩ = 0 :=
      hk'.2 ⟨8, by norm_num⟩ (by norm_num)
    simp only [vec] at h8
    simp only [Nat.shiftRight_eq_div_pow] at h8
    have h9 : (257 / 2 ^ 8) % 2 = 1 := by norm_num
    rw [h9] at h8
    have h10 := congrArg (fun t : ZMod 2 => t.val) h8
    rw [ZMod.val_natCast, ZMod.val_zero] at h10
    norm_num at h10
  · simp at hab
    subst hab
    simp only [v9, natdot, vec_val]
    decide
  · simp at hab
    subst hab
    exfalso
    have h8 : (vec 255 + vec 257 : Fin 9 → ZMod 2) ⟨8, by norm_num⟩ = 0 :=
      hk'.2 ⟨8, by norm_num⟩ (by norm_num)
    simp only [Pi.add_apply, vec] at h8
    simp only [Nat.shiftRight_eq_div_pow] at h8
    have h9a : (255 / 2 ^ 8) % 2 = 0 := by norm_num
    have h9b : (257 / 2 ^ 8) % 2 = 1 := by norm_num
    rw [h9a, h9b] at h8
    have h10 := congrArg (fun t : ZMod 2 => t.val) h8
    rw [val_add_z2, ZMod.val_zero] at h10
    norm_num at h10

theorem linear_branch {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {v k : Fin n → ZMod 2} (hk : natdot v k % 8 ≠ 0) (hkK : k ∈ K) :
    ∃ k' ∈ K, ∃ x ∈ K, gfun v x ≠ gfun v (x + k') := by
  refine ⟨k, hkK, 0, K.zero_mem, ?_⟩
  intro hcon
  rw [zero_add] at hcon
  unfold gfun at hcon
  have h0 : natdot v 0 = 0 := by simp [natdot]
  rw [h0, Nat.zero_mod, pow_zero] at hcon
  rw [← pow_mod8 (natdot v k)] at hcon
  exact omega_pow_ne_one (natdot v k) hk hcon.symm

theorem linear_silent_9 : ∀ k ∈ KA9, gfun (v9 : Fin 9 → ZMod 2) 0 = gfun v9 k := by
  intro k hk
  unfold gfun
  rw [F1 k hk]
  have h0 : natdot v9 0 = 0 := by simp [natdot]
  rw [h0, Nat.zero_mod]

theorem F2 : gfun (v9 : Fin 9 → ZMod 2) (vec 257) ≠ gfun v9 (vec 257 + vec 255) := by
  unfold gfun
  rw [natdot_v9_257, natdot_v9_sum]
  norm_num
  simpa using omega_ne_pow_seven

theorem round5_counterexample :
    (∀ k ∈ KA9, natdot (v9 : Fin 9 → ZMod 2) k % 8 = 0) ∧
    (∃ k ∈ KA9, ∃ x ∈ K9, gfun v9 x ≠ gfun v9 (x + k)) :=
  ⟨F1, vec 255, ⟨mem_K9_255, subA_255⟩, vec 257, mem_K9_257, F2⟩

end
