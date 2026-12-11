/-! ## Часть IX: групповой слой Поливов (раунд 12) -/

lemma natdot_symm {n : ℕ} (u w : Fin n → ZMod 2) : natdot u w = natdot w u := by
  unfold natdot
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- I^2 = -1. -/
lemma i_sq : (Complex.I : ℂ) ^ 2 = -1 := by
  rw [pow_two, Complex.I_mul_I]

lemma i_pow_two_mul (m : ℕ) : (Complex.I : ℂ) ^ (2 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul, i_sq]

lemma neg_one_eq_I_pow2 (m : ℕ) : (-1 : ℂ) ^ m = (Complex.I : ℂ) ^ (2 * m) := by
  have h : (-1 : ℂ) = (Complex.I : ℂ) ^ 2 := by rw [i_sq]
  rw [h, pow_mul]

lemma I_pow_mod4 (m : ℕ) : (Complex.I : ℂ) ^ m = (Complex.I : ℂ) ^ (m % 4) := by
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + m % 4 := ⟨m / 4, by have := Nat.div_add_mod m 4; omega⟩
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, i_pow_two_mul]
    norm_num
  conv_lhs => rw [hk]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

lemma I_pow_congr {m k : ℕ} (h : m % 4 = k % 4) :
    (Complex.I : ℂ) ^ m = (Complex.I : ℂ) ^ k := by
  rw [I_pow_mod4 m, I_pow_mod4 k, h]

/-- Слияние фаз: (I^p·(-1)^q)·((I^r·(-1)^s)·g) = I^{p+2q+(r+2s)}·g. -/
lemma merge1 (p q r s : ℕ) (g : ℂ) :
    ((Complex.I : ℂ) ^ p * (-1 : ℂ) ^ q) * ((Complex.I : ℂ) ^ r * (-1 : ℂ) ^ s * g)
      = (Complex.I : ℂ) ^ (p + 2 * q + (r + 2 * s)) * g := by
  rw [neg_one_eq_I_pow2, neg_one_eq_I_pow2, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]

lemma merge2 (q p s r : ℕ) (g : ℂ) :
    (((-1 : ℂ) ^ q * (Complex.I : ℂ) ^ p) * ((Complex.I : ℂ) ^ r * (-1 : ℂ) ^ s * g))
      = (Complex.I : ℂ) ^ (p + 2 * q + (r + 2 * s)) * g := by
  rw [mul_comm ((-1 : ℂ) ^ q) ((Complex.I : ℂ) ^ p)]
  exact merge1 p q r s g

lemma pauliAct_const_mul {n : ℕ} (u w : Fin n → ZMod 2) (c : ℂ)
    (f : (Fin n → ZMod 2) → ℂ) :
    pauliAct u w (fun x => c * f x) = fun y => c * pauliAct u w f y := by
  funext y
  rw [pauliAct_apply u w (fun x => c * f x) y, pauliAct_apply u w f y]
  ring

/-- Т12.1: P(u,w) — инволюция: P(u,w)² = Id (без каких-либо гипотез). -/
theorem pauli_involutive {n : ℕ} (u w : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℂ) :
    pauliAct u w (pauliAct u w f) = f := by
  funext y
  rw [pauliAct_apply u w (pauliAct u w f) y, pauliAct_apply u w f (y + u)]
  have hyy : (y + u) + u = y := by rw [add_assoc, pi_add_self, add_zero]
  rw [hyy]
  have hp := natdot_shift w y u
  have hmod2 : (natdot w (y + u) + natdot w y) % 2 = natdot w u % 2 := by omega
  have hi : (Complex.I : ℂ) ^ (natdot u w) * (Complex.I : ℂ) ^ (natdot u w)
      = (-1 : ℂ) ^ (natdot u w) := by
    rw [← pow_add, ← two_mul, i_pow_two_mul]
  have hsg : (-1 : ℂ) ^ (natdot w (y + u)) * (-1 : ℂ) ^ (natdot w y)
      = (-1 : ℂ) ^ (natdot w u) := by
    rw [← pow_add, neg_one_pow_mod2, hmod2, ← neg_one_pow_mod2]
  calc (Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
        * ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w y) * f y)
      = ((Complex.I : ℂ) ^ (natdot u w) * (Complex.I : ℂ) ^ (natdot u w)
          * ((-1 : ℂ) ^ (natdot w (y + u)) * (-1 : ℂ) ^ (natdot w y))) * f y := by ring
    _ = (-1 : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w u) * f y := by rw [hi, hsg]
    _ = f y := by
          rw [natdot_symm u w, ← pow_add, ← two_mul]
          have h2 : (2 * natdot w u) % 2 = 0 := by omega
          rw [neg_one_pow_even _ h2]
          norm_num

/-- natdot (w+w') z + 2·natdot3 z w w' = natdot w z + natdot w' z. -/
lemma natdot_add_left {n : ℕ} (w w' z : Fin n → ZMod 2) :
    natdot (w + w') z + 2 * natdot3 z w w' = natdot w z + natdot w' z := by
  unfold natdot natdot3
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  linear_combination ptmul (z i).val (w i) (w' i)

/-- Покоординатная 4-битная идентичность (точная, в ℕ). -/
lemma quad_z2 (a a' b b' : ZMod 2) :
    (a + a').val * (b + b').val
      + 2 * (a.val * b.val * b'.val + a'.val * b.val * b'.val
        + a.val * a'.val * b.val + a.val * a'.val * b'.val)
      = a.val * b.val + a.val * b'.val + a'.val * b.val + a'.val * b'.val
        + 4 * (a.val * a'.val * b.val * b'.val) := by
  rw [ZMod.val_add, ZMod.val_add]
  have ha := ZMod.val_lt (n := 2) a
  have ha' := ZMod.val_lt (n := 2) a'
  have hb := ZMod.val_lt (n := 2) b
  have hb' := ZMod.val_lt (n := 2) b'
  interval_cases a.val <;> interval_cases a'.val <;> interval_cases b.val
    <;> interval_cases b'.val <;> norm_num

/-- Точное разложение natdot (u+u') (w+w') через попарные и тройные произведения. -/
lemma natdot_mul_expand {n : ℕ} (u u' w w' : Fin n → ZMod 2) :
    natdot (u + u') (w + w')
      + 2 * (natdot3 u w w' + natdot3 u' w w' + natdot3 u u' w + natdot3 u u' w')
      = natdot u w + natdot u w' + natdot u' w + natdot u' w'
        + 4 * ∑ i, (u i).val * (u' i).val * (w i).val * (w' i).val := by
  unfold natdot natdot3
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  linear_combination quad_z2 (u i) (u' i) (w i) (w' i)

/-- Ключевая сравнимость по mod 4 для фазы композиции. -/
lemma pauli_mul_exp {n : ℕ} (u u' w w' y : Fin n → ZMod 2) :
    (natdot u w + 2 * natdot w (y + u) + (natdot u' w' + 2 * natdot w' ((y + u) + u'))) % 4
      = ((natdot u w' + natdot u' w)
          + 2 * (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
          + (natdot (u + u') (w + w') + 2 * natdot (w + w') ((y + u) + u'))) % 4 := by
  have h1 := natdot_mul_expand u u' w w'
  have h2 := natdot_shift w (y + u) u'
  have h3 := natdot_add_left w w' ((y + u) + u')
  have h4 := natdot_symm w u'
  omega

/-- Т12.4: композиция Поливов —
P(u,w)∘P(u',w') = (-1)^{E+ΣG}·i^{E+F}·P(u+u', w+w'),
E = u·w', F = u'·w, ΣG = u·u'·w + u·u'·w' + u·w·w' + u'·w·w'. -/
theorem pauli_mul {n : ℕ} (u u' w w' : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℂ) :
    pauliAct u w (pauliAct u' w' f)
      = fun y => ((-1 : ℂ) ^ (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
          * Complex.I ^ (natdot u w' + natdot u' w))
          * pauliAct (u + u') (w + w') f y := by
  funext y
  rw [pauliAct_apply u w (pauliAct u' w' f) y, pauliAct_apply u' w' f (y + u),
    pauliAct_apply (u + u') (w + w') f y, ← add_assoc y u u']
  have key : (Complex.I : ℂ) ^ (natdot u w + 2 * natdot w (y + u)
        + (natdot u' w' + 2 * natdot w' ((y + u) + u')))
      = (Complex.I : ℂ) ^ ((natdot u w' + natdot u' w)
        + 2 * (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
            + (natdot3 u w w' + natdot3 u' w w')))
        + (natdot (u + u') (w + w') + 2 * natdot (w + w') ((y + u) + u'))) := by
    refine I_pow_congr ?_
    exact pauli_mul_exp u u' w w' y
  calc ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
        * ((Complex.I : ℂ) ^ (natdot u' w') * (-1 : ℂ) ^ (natdot w' ((y + u) + u'))
            * f ((y + u) + u'))
      = (Complex.I : ℂ) ^ (natdot u w + 2 * natdot w (y + u)
          + (natdot u' w' + 2 * natdot w' ((y + u) + u'))) * f ((y + u) + u') :=
        merge1 _ _ _ _ _
    _ = (Complex.I : ℂ) ^ ((natdot u w' + natdot u' w)
          + 2 * (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
          + (natdot (u + u') (w + w') + 2 * natdot (w + w') ((y + u) + u')))
          * f ((y + u) + u') := by rw [key]
    _ = (((-1 : ℂ) ^ (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
            * (Complex.I : ℂ) ^ (natdot u w' + natdot u' w))
          * ((Complex.I : ℂ) ^ (natdot (u + u') (w + w')) * (-1 : ℂ) ^
              (natdot (w + w') ((y + u) + u')) * f ((y + u) + u'))) := (merge2 _ _ _ _ _).symm

/-- Т12.2: замыкание по собственным значениям —
если P(u,w)ψ = c1·ψ и P(u',w')ψ = c2·ψ, то P(u,w)(P(u',w')ψ) = (c1·c2)·ψ. -/
theorem stabilizes_mul {n : ℕ} (u u' w w' : Fin n → ZMod 2) (ψ : (Fin n → ZMod 2) → ℂ)
    (c1 c2 : ℂ) (h1 : ∀ y, pauliAct u w ψ y = c1 * ψ y)
    (h2 : ∀ y, pauliAct u' w' ψ y = c2 * ψ y) :
    ∀ y, pauliAct u w (pauliAct u' w' ψ) y = (c1 * c2) * ψ y := by
  intro y
  calc pauliAct u w (pauliAct u' w' ψ) y
      = ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
          * pauliAct u' w' ψ (y + u) := pauliAct_apply u w (pauliAct u' w' ψ) y
    _ = ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
          * (c2 * ψ (y + u)) := by rw [h2 (y + u)]
    _ = c2 * ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
          * ψ (y + u)) := by ring
    _ = c2 * pauliAct u w ψ y := by rw [pauliAct_apply u w ψ y]
    _ = c2 * (c1 * ψ y) := by rw [h1 y]
    _ = (c1 * c2) * ψ y := by ring

/-- Т12.3: λ² = 1 для собственного значения Полива на ψ_v
(ψ_v(0) = 1 ≠ 0, P² = Id). -/
theorem stabilizes_lambda_sq {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (u w : Fin n → ZMod 2) (c : ℂ)
    (h : ∀ y, pauliAct u w (Psi v K) y = c * Psi v K y) : c * c = 1 := by
  have hf : pauliAct u w (Psi v K) = fun x => c * Psi v K x := funext h
  have h1 : ∀ y, pauliAct u w (pauliAct u w (Psi v K)) y = c * c * Psi v K y := by
    intro y
    have e2 : ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
          * (c * Psi v K (y + u)) = c * pauliAct u w (Psi v K) y := by
      rw [pauliAct_apply u w (Psi v K) y]
      ring
    rw [pauliAct_apply u w (pauliAct u w (Psi v K)) y, h (y + u), e2, h y,
      (mul_assoc c c (Psi v K y)).symm]
  have h4 : c * c * Psi v K 0 = Psi v K 0 :=
    (h1 0).symm.trans (congrFun (pauli_involutive u w (Psi v K)) 0)
  have h5 : Psi v K 0 = 1 := by
    rw [Psi_of_mem v K (Submodule.zero_mem K)]
    exact gfun_zero v
  rw [h5] at h4
  rw [mul_one] at h4
  exact h4
