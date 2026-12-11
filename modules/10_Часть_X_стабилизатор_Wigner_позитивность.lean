/-! ## Часть X: стабилизатор ⟹ Wigner-позитивность ⟹ N = 0 (раунд 13, C30)

Абстрактное ядро цепочки C30. Фазовое пространство — конечная группа V = Fin n → ZMod 2
(в модели V = пары (u,w), т.е. n_lean = 2·n_model); спаривание ⟨ξ,η⟩ = natdot ξ η.
G — конечная подгруппа (0 ∈ G, замкнута по +), lam : V → ℂ — мультипликативна на G
(lam 0 = 1, lam(a+b) = lam a · lam b). Тогда:
  Θ13.1  Σ_{η∈G} lam η·(-1)^{⟨ξ,η⟩} = |G| или 0 (дихотомия скрученного характера);
  Θ13.2  W(ξ) := S(ξ)/|V| ∈ {0, 1/|G|} при |G|² = |V| — поточечно W(ξ) ≥ 0;
  Θ13.3  Σ_ξ W(ξ) = 1 (ортогональность Σ_ξ (-1)^{⟨ξ,η⟩} = |V|·[η=0]);
  Θ13.4  Σ_ξ |W(ξ)| = 1, т.е. Wigner-негативность N = 0.
Связь с моделью (руки): G = {(u,w)} — группа стабилизаторов |ψ_v⟩, lam = λ̃(u,w) =
i^{par(u&w)}·ω^{-wt(v&u)} ∈ {±1} (руки, раунд 13), |G| = 2^{n_model}, |V| = 2^{2·n_model}.
Операторная лемма ⟨ψ_v|P̃(u,w)|ψ_v⟩ = λ̃·[(u,w)∈G] — руки (см. REPORT_ROUND13).
-/

section PartX

variable {n : ℕ}

/-- Θ13.1a: каждый элемент скрученного характера — ±1 (квадрат = 1). -/
lemma twchar_sq (G : Finset (Fin n → ZMod 2))
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (ξ η : Fin n → ZMod 2) (hη : η ∈ G) :
    (lam η * (-1 : ℂ) ^ (natdot ξ η)) * (lam η * (-1 : ℂ) ^ (natdot ξ η)) = 1 := by
  have h1 : lam η * lam η = 1 := by
    have h := hlmul η hη η hη
    rw [pi_add_self, hlam0] at h
    exact h.symm
  have h2 : ((-1 : ℂ) ^ (natdot ξ η)) * ((-1 : ℂ) ^ (natdot ξ η)) = 1 := by
    rw [← pow_add, ← two_mul, neg_one_pow_even]
    omega
  calc (lam η * (-1 : ℂ) ^ (natdot ξ η)) * (lam η * (-1 : ℂ) ^ (natdot ξ η))
      = (lam η * lam η) * ((-1 : ℂ) ^ (natdot ξ η) * (-1 : ℂ) ^ (natdot ξ η)) := by ring
    _ = 1 := by rw [h1, h2, mul_one]

/-- Θ13.1: дихотомия суммы скрученного характера по подгруппе G. -/
theorem twchar_sum_dichotomy (G : Finset (Fin n → ZMod 2))
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (ξ : Fin n → ZMod 2) :
    (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = G.card)
      ∨ (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 0) := by
  by_cases hall : ∀ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 1
  · left
    rw [Finset.sum_congr rfl (fun η hη => by rw [hall η hη])]
    simp
  · right
    push Not at hall
    obtain ⟨η₀, hη₀G, hη₀⟩ := hall
    have hf0 : lam η₀ * (-1 : ℂ) ^ (natdot ξ η₀) = -1 := by
      have hsq := twchar_sq G lam hlam0 hlmul ξ η₀ hη₀G
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exact absurd h hη₀
      · exact h
    have h1 : ∑ η ∈ G, lam (η₀ + η) * (-1 : ℂ) ^ (natdot ξ (η₀ + η))
        = ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) := by
      refine Finset.sum_nbij (fun η => η₀ + η) (fun η hη => hGadd η₀ hη₀G η hη) ?_ ?_
        (fun η _ => rfl)
      · intro x _ y _ hxy
        exact add_left_cancel hxy
      · intro y hy
        refine ⟨η₀ + y, hGadd η₀ hη₀G y hy, ?_⟩
        show η₀ + (η₀ + y) = y
        rw [← add_assoc, pi_add_self, zero_add]
    have h2 : ∑ η ∈ G, lam (η₀ + η) * (-1 : ℂ) ^ (natdot ξ (η₀ + η))
        = ∑ η ∈ G, -(lam η * (-1 : ℂ) ^ (natdot ξ η)) := by
      refine Finset.sum_congr rfl fun η hη => ?_
      have hmul := hlmul η₀ hη₀G η hη
      have hshift := natdot_shift ξ η₀ η
      have hmod : natdot ξ (η₀ + η) % 2 = (natdot ξ η₀ + natdot ξ η) % 2 := by
        omega
      have e1 : (-1 : ℂ) ^ (natdot ξ (η₀ + η))
          = (-1 : ℂ) ^ (natdot ξ η₀) * (-1 : ℂ) ^ (natdot ξ η) := by
        rw [neg_one_pow_mod2, hmod, (neg_one_pow_mod2 (natdot ξ η₀ + natdot ξ η)).symm, pow_add]
      calc lam (η₀ + η) * (-1 : ℂ) ^ (natdot ξ (η₀ + η))
          = (lam η₀ * (-1 : ℂ) ^ (natdot ξ η₀)) * (lam η * (-1 : ℂ) ^ (natdot ξ η)) := by
            rw [hmul, e1]
            ring
        _ = -(lam η * (-1 : ℂ) ^ (natdot ξ η)) := by
            rw [hf0]
            ring
    have h4 : ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η)
        = -∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) := by
      conv_lhs => rw [← h1]
      rw [h2, Finset.sum_neg_distrib]
    have h5 : (2 : ℂ) * ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 0 := by
      have h6 : ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η)
          + ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 0 := by
        nth_rewrite 1 [h4]
        rw [neg_add_cancel]
      rw [two_mul]
      exact h6
    rcases mul_eq_zero.mp h5 with h | h
    · norm_num at h
    · exact h

/-- Θ13.2a: из S = -S следует S = 0 (в ℂ нет 2-кручения). -/
lemma eq_neg_self_imp_zero {S : ℂ} (h : S = -S) : S = 0 := by
  have h' : S - -S = 0 := sub_eq_zero_of_eq h
  have h2 : (2 : ℂ) * S = 0 := by
    have h'' : S + S = 0 := by
      rw [← sub_neg_eq_add]
      exact h'
    rw [two_mul]
    exact h''
  rcases mul_eq_zero.mp h2 with h0 | h0
  · norm_num at h0
  · exact h0

lemma zval_one_of_ne_zero (z : ZMod 2) (h : z ≠ 0) : z.val = 1 := by
  have hlt := ZMod.val_lt (n := 2) z
  have hz : z.val ≠ 0 := by
    intro hc
    exact h (by rw [← ZMod.val_eq_zero]; exact hc)
  omega

/-- Θ13.2b: ортогональность характеров: Σ_ξ (-1)^{⟨ξ,η⟩} = |V|·[η = 0]. -/
lemma char_orth (η : Fin n → ZMod 2) :
    ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η)
      = if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0 := by
  by_cases h0 : η = 0
  · subst h0
    have hite : (if (0 : Fin n → ZMod 2) = 0
        then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0)
        = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) := by simp
    have hp : ∀ ξ : Fin n → ZMod 2, (-1 : ℂ) ^ (natdot ξ 0) = 1 := by
      intro ξ
      rw [natdot_zero]
      simp
    have hsum1 : ∑ ξ ∈ (Finset.univ : Finset (Fin n → ZMod 2)), (1 : ℂ)
        = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) := by simp
    exact ((Finset.sum_congr rfl (fun ξ _ => hp ξ)).trans hsum1).trans hite.symm
  · simp [h0]
    have hex : ∃ j, η j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (by funext i; exact hcon i)
    obtain ⟨j, hj⟩ := hex
    set ej : Fin n → ZMod 2 := fun i => if i = j then (1 : ZMod 2) else 0 with hej
    have hn1 : natdot ej η = 1 := by
      rw [hej]
      unfold natdot
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
        (fun hcon => absurd (Finset.mem_univ j) hcon)]
      have hv1 : ((fun i => if i = j then (1 : ZMod 2) else 0) j) = 1 := by simp
      have hv2 : ((1 : ZMod 2)).val = 1 := rfl
      rw [hv1, hv2, zval_one_of_ne_zero (η j) hj]
    have hej2 : ej + ej = 0 := by
      funext i
      by_cases hii : i = j <;> simp [hii, z2_self]
    have hre : ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η)
        = ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot (ξ + ej) η) := by
      refine Finset.sum_nbij (fun ξ => ξ + ej) (fun ξ _ => Finset.mem_univ _) ?_ ?_
        (fun ξ _ => by
          show (-1 : ℂ) ^ (natdot ξ η) = (-1 : ℂ) ^ (natdot (ξ + ej + ej) η)
          rw [add_assoc, hej2, add_zero])
      · intro x _ y _ hxy
        have hxy' : x + ej = y + ej := hxy
        exact add_right_cancel hxy'
      · intro y _
        refine ⟨y + ej, Finset.mem_univ _, ?_⟩
        show (y + ej) + ej = y
        rw [add_assoc, hej2, add_zero]
    have hflip : ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot (ξ + ej) η)
        = ∑ ξ ∈ Finset.univ, -((-1 : ℂ) ^ (natdot ξ η)) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have h1 := natdot_shift η ξ ej
      rw [natdot_symm η (ξ + ej), natdot_symm η ξ, natdot_symm η ej] at h1
      have hmod : natdot (ξ + ej) η % 2 = (natdot ξ η + 1) % 2 := by
        omega
      rcases Nat.mod_two_eq_zero_or_one (natdot ξ η) with hm | hm
      · rw [neg_one_pow_mod2, hmod, neg_one_pow_even _ hm]
        have hm2 : (natdot ξ η + 1) % 2 = 1 := by omega
        rw [hm2]
        norm_num
      · rw [neg_one_pow_mod2, hmod, neg_one_pow_odd _ hm]
        have hm2 : (natdot ξ η + 1) % 2 = 0 := by omega
        rw [hm2]
        norm_num
    have hS : ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η)
        = -∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η) := by
      conv_lhs => rw [hre]
      rw [hflip, Finset.sum_neg_distrib]
    exact eq_neg_self_imp_zero hS

/-- Каст ℕ → ℂ совпадает с ℕ → ℝ → ℂ. -/
lemma cast_nat_complex (m : ℕ) : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by
  norm_cast

/-- Абстрактная Wigner-функция: W(ξ) = (1/|V|)·Σ_{η∈G} lam η·(-1)^{⟨ξ,η⟩}. -/
def wfun (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℂ)
    (ξ : Fin n → ZMod 2) : ℂ :=
  (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η)) / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)

/-- Θ13.2: поточечно W(ξ) = 0 или W(ξ) = 1/|G| (при |G|² = |V|); в обоих случаях W(ξ) ≥ 0. -/
theorem wfun_pointwise (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (hGsq : ((G.card : ℕ) : ℝ) ^ 2 = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ))
    (ξ : Fin n → ZMod 2) :
    wfun G lam ξ = 0 ∨ wfun G lam ξ = ((1 / (G.card : ℝ) : ℝ) : ℂ) := by
  unfold wfun
  rcases twchar_sum_dichotomy G hGadd lam hlam0 hlmul ξ with h | h
  · right
    rw [h, cast_nat_complex, cast_nat_complex]
    rw [show ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
          = (G.card : ℝ) * (G.card : ℝ) from by
          rw [← pow_two]
          exact hGsq.symm]
    have hcardpos : 0 < (G.card : ℕ) := Finset.card_pos.mpr ⟨0, hG0⟩
    have hne : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR : (G.card : ℝ) / ((G.card : ℝ) * (G.card : ℝ)) = 1 / (G.card : ℝ) := by
      field_simp
    rw [← Complex.ofReal_div]
    exact congrArg Complex.ofReal hR
  · left
    rw [h]
    simp

/-- Θ13.3: Σ_ξ W(ξ) = 1. -/
theorem wfun_sum (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (_hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (_hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b) :
    ∑ ξ ∈ Finset.univ, wfun G lam ξ = 1 := by
  unfold wfun
  have hN0 : ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) ≠ 0 := by
    have h1 : 0 < Fintype.card (Fin n → ZMod 2) := Fintype.card_pos
    have h2 : (Fintype.card (Fin n → ZMod 2) : ℕ) ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr h2
  have hinner : ∀ η ∈ G, ∑ ξ ∈ Finset.univ, lam η * (-1 : ℂ) ^ (natdot ξ η)
      = lam η * (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0) := by
    intro η hη
    rw [← char_orth, ← Finset.mul_sum]
  have hout : ∀ ξ : Fin n → ZMod 2, (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)
      = ∑ η ∈ G, (lam η * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
    fun ξ => Finset.sum_div _ _ _
  have hin : ∀ η : Fin n → ZMod 2, (∑ ξ ∈ Finset.univ, lam η * (-1 : ℂ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)
      = ∑ ξ ∈ Finset.univ, (lam η * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
    fun η => Finset.sum_div _ _ _
  calc ∑ ξ ∈ Finset.univ, (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)
      = ∑ η ∈ G, ∑ ξ ∈ Finset.univ, (lam η * (-1 : ℂ) ^ (natdot ξ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        (Finset.sum_congr rfl (fun ξ _ => hout ξ)).trans Finset.sum_comm
    _ = ∑ η ∈ G, (∑ ξ ∈ Finset.univ, lam η * (-1 : ℂ) ^ (natdot ξ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        Finset.sum_congr rfl (fun η _ => (hin η).symm)
    _ = ∑ η ∈ G, (lam η * (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        Finset.sum_congr rfl (fun η hη => by rw [hinner η hη])
    _ = (lam 0 * (if (0 : Fin n → ZMod 2) = 0
          then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        Finset.sum_eq_single 0 (fun η' _ hη' => by simp [hη']) (fun hcon => absurd hG0 hcon)
    _ = 1 := by
        simp [hlam0]

/-- Θ13.4: Σ_ξ |W(ξ)| = 1 — Wigner-негативность N = Σ_ξ|W| − 1 равна 0. -/
theorem wfun_negativity (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (hGsq : ((G.card : ℕ) : ℝ) ^ 2 = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)) :
    ∑ ξ ∈ Finset.univ, ‖wfun G lam ξ‖ = 1 := by
  have habs : ∀ ξ : Fin n → ZMod 2, ((‖wfun G lam ξ‖ : ℝ) : ℂ) = wfun G lam ξ := by
    intro ξ
    rcases wfun_pointwise G hG0 hGadd lam hlam0 hlmul hGsq ξ with h | h
    · rw [h]
      simp
    · rw [h]
      have hcardpos : 0 < (G.card : ℕ) := Finset.card_pos.mpr ⟨0, hG0⟩
      have hr0 : (0 : ℝ) ≤ 1 / (G.card : ℝ) :=
        div_nonneg (le_of_lt one_pos) (Nat.cast_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hsum := wfun_sum G hG0 hGadd lam hlam0 hlmul
  have h1 : ((∑ ξ ∈ Finset.univ, ‖wfun G lam ξ‖ : ℝ) : ℂ) = (1 : ℂ) :=
    (Complex.ofReal_sum _ _).trans
      ((Finset.sum_congr rfl (fun ξ _ => habs ξ)).trans hsum)
  have h3 : ∑ ξ ∈ Finset.univ, ‖wfun G lam ξ‖ = (1 : ℝ) :=
    Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact h1)
  exact h3

end PartX

