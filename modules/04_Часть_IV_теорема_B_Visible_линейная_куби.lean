/-! ## Часть IV: теорема B — Visible ⟺ (линейная ∨ кубическая ветка) -/

/-- Честное определение видимости (crit_new): g не постоянна на классах K_A. -/
def Visible {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) : Prop :=
  ∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ ∃ x ∈ K, gfun v x ≠ gfun v (x + k)

lemma natdot_zero {n : ℕ} (v : Fin n → ZMod 2) : natdot v 0 = 0 := by
  unfold natdot
  exact Finset.sum_eq_zero fun i => by simp

lemma gfun_zero {n : ℕ} (v : Fin n → ZMod 2) : gfun v 0 = 1 := by
  unfold gfun
  have h : natdot v 0 % 8 = 0 := by rw [natdot_zero]
  rw [h, pow_zero]

theorem visible_iff {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) :
    Visible v K A ↔
      ((∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ natdot v k % 8 ≠ 0) ∨
       (∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ ∃ x ∈ K, 2 * natdot3 v x k % 8 ≠ natdot v k % 8)) := by
  constructor
  · rintro ⟨k, hk, hA, x, hx, hne⟩
    by_cases hnd : natdot v k % 8 = 0
    · right
      refine ⟨k, hk, hA, x, hx, ?_⟩
      intro heq
      have h2 := omega_theorem v x k
      rw [← heq] at h2
      rw [omega_gabs] at h2
      have hcx : (starRingEnd ℂ) (gfun v x) ≠ 0 := by
        intro hc
        have hg := gabs v x
        rw [hc, mul_zero] at hg
        exact one_ne_zero hg.symm
      exact hne (mul_right_cancel₀ hcx (by rw [h2, gabs v x])).symm
    · left
      exact ⟨k, hk, hA, hnd⟩
  · rintro (⟨k, hk, hA, hnd⟩ | ⟨k, hk, hA, x, hx, hnd⟩)
    · refine ⟨k, hk, hA, 0, Submodule.zero_mem K, ?_⟩
      rw [zero_add, gfun_zero]
      unfold gfun
      have hd8 : (natdot v k % 8) % 8 ≠ 0 := by omega
      exact (omega_pow_ne_one _ hd8).symm
    · refine ⟨k, hk, hA, x, hx, ?_⟩
      intro heq
      have h2 := omega_theorem v x k
      rw [← heq] at h2
      rw [gabs v x] at h2
      rw [conj_omega_pow, ← pow_add, pow_mod8] at h2
      have hE : (natdot v k % 8 + 7 * (2 * natdot3 v x k % 8)) % 8 ≠ 0 := by
        have ha8 : natdot v k % 8 < 8 := Nat.mod_lt _ (by norm_num)
        have hb8 : 2 * natdot3 v x k % 8 < 8 := Nat.mod_lt _ (by norm_num)
        omega
      exact absurd h2.symm (omega_pow_ne_one _ (by omega))

