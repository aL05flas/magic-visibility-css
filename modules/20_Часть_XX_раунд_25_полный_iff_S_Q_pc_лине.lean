/-! ## Часть XX: раунд 25 — полный iff: (S_Q) ⟺ pc₃-линейность (C43)

Недостающее ⟹-направление классификации (S_Q): если pc₃ не линейна mod 4 на образе,
то |cospecSum|² принимает промежуточное значение |im|·|rad β| ∉ {0, |im|²}. Механизм —
Walsh-тождество: Σ_{w} (−1)^{w·a} = 2^r при a = 0 и 0 иначе, откуда Σ_w Σ_{a∈im} q_w(a) =
2^r ≠ 0, значит некоторый w₀ несёт S_{w₀} ≠ 0. При ¬pc₃-линейности полярная форма β = 2·pc4
ненулевая на im×im (Θ18.0), т.е. pc4(a,b) нечётен для some a,b ∈ im, значит b ∉ rad β и
|rad β| < |im|; дихотомия Θ19.6 для w₀ даёт |S|² = |im|·|rad β| — промежуточное значение.
Вместе с Θ18.4 (pc₃-линейность ⟹ (S_Q), rad β = im по Θ19.7) получаем главный iff Θ20.MAIN:
QuadCrit ⟺ ∀ u ∈ низ, pc3Linear — классификация (S_Q) замкнута (C41 + C42 + C43).
-/

/-! ### Часть XX, блок 0: Walsh-инфраструктура -/

/-- Сумма по двум точкам ZMod 2: ∑_{b} f b = f 0 + f 1. -/
lemma zmod2_sum_univ {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := by
  classical
  have hmem : ∀ b ∈ (Finset.univ : Finset (ZMod 2)),
      b ∉ ({0, 1} : Finset (ZMod 2)) → f b = 0 := by
    intro b _ hb
    rcases Nat.eq_zero_or_pos b.val with h | h
    · have hb0 : b = 0 := (ZMod.val_eq_zero b).mp h
      subst hb0
      exact absurd (by simp : (0 : ZMod 2) ∈ ({0, 1} : Finset (ZMod 2))) hb
    · have hlt := ZMod.val_lt b
      have hv1 : b.val = 1 := by omega
      have h1v : (1 : ZMod 2).val = 1 := by decide
      have hbb : b = 1 := ZMod.val_injective 2 (by rw [h1v]; exact hv1)
      subst hbb
      exact absurd (by simp : (1 : ZMod 2) ∈ ({0, 1} : Finset (ZMod 2))) hb
  have hsub : ∑ b ∈ ({0, 1} : Finset (ZMod 2)), f b = ∑ b : ZMod 2, f b :=
    Finset.sum_subset (Finset.subset_univ _) hmem
  have hins : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  rw [Finset.sum_insert hins, Finset.sum_singleton] at hsub
  exact hsub.symm

/-- Поточечное разложение Walsh-фазы: (−1)^{w·a} = ∏_i (−1)^{(w i).val·(a i).val}. -/
lemma walsh_pointwise {r : ℕ} (w a : Fin r → ZMod 2) :
    (-1 : ℂ) ^ (natdot w a) = ∏ i, (-1 : ℂ) ^ ((w i).val * (a i).val) := by
  unfold natdot
  rw [Finset.prod_pow_eq_pow_sum]

/-- Walsh-тождество (случай a ≠ 0): Σ_{w : Fin r → ZMod 2} (−1)^{w·a} = 0. -/
lemma walsh_sum_of_ne_zero {r : ℕ} (a : Fin r → ZMod 2) (ha : a ≠ 0) :
    ∑ w : Fin r → ZMod 2, (-1 : ℂ) ^ (natdot w a) = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (funext fun i => hall i)
  have hv : (a i₀).val = 1 := by
    rcases Nat.eq_zero_or_pos (a i₀).val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero _).mp h0) hi₀
    · have hlt := ZMod.val_lt (a i₀)
      omega
  have hpi : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (ZMod 2)))
      = (Finset.univ : Finset (Fin r → ZMod 2)) := by
    ext x
    simp
  have h := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (ZMod 2)))
    (fun i (b : ZMod 2) => (-1 : ℂ) ^ (b.val * (a i).val))
  rw [hpi] at h
  have hstep : (∑ w : Fin r → ZMod 2, (-1 : ℂ) ^ (natdot w a))
      = ∑ w : Fin r → ZMod 2, ∏ i, (-1 : ℂ) ^ ((w i).val * (a i).val) :=
    Finset.sum_congr rfl fun w _ => walsh_pointwise w a
  rw [hstep, ← h]
  have htwo : ∑ b : ZMod 2, (-1 : ℂ) ^ (b.val * (a i₀).val) = 0 := by
    rw [zmod2_sum_univ (fun b => (-1 : ℂ) ^ (b.val * (a i₀).val)), hv, Nat.mul_one]
    have h0v : (0 : ZMod 2).val = 0 := by decide
    have h1v : (1 : ZMod 2).val = 1 := by decide
    rw [h0v, h1v, pow_zero, pow_one]
    norm_num
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) htwo

/-! ### Часть XX, блок 1: Walsh-сумма qchar и существование w₀ с S ≠ 0 -/

/-- Θ20.0: Walsh-сумма кубических фаз по всем w: Σ_w Σ_{a∈im} q_w(a) = 2^r
(вклад даёт только a = 0: q_w(0) = 1; при a ≠ 0 Walsh-сумма обращается в 0). -/
theorem qcharSum_walsh_total {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    ∑ w : Fin r → ZMod 2, ∑ a ∈ RadImFin K, qchar v u w a = (2 : ℂ) ^ r := by
  classical
  have hsplit : ∀ (b w : Fin r → ZMod 2),
      qchar v u w b = (-1 : ℂ) ^ (natdot w b) * omegaC ^ (6 * natdot3 (vR v) b u) := by
    intro b w
    unfold qchar
    rw [← pow_mod8, pow_add, pow_mul, omega4]
  have hq0 : ∀ w : Fin r → ZMod 2, qchar v u w 0 = 1 := by
    intro w
    unfold qchar
    have hz : (4 * natdot w 0 + 6 * natdot3 (vR v) 0 u) % 8 = 0 := by
      rw [natdot_zero, natdot3_zero_left]
    rw [hz, pow_zero]
  have hcard : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by
    rw [Fintype.card_pi]
    simp [show Fintype.card (ZMod 2) = 2 from by decide]
  have hcardC : (((Fintype.card (Fin r → ZMod 2) : ℕ) : ℂ)) = (2 : ℂ) ^ r := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hrest : ∀ b ∈ RadImFin K, b ≠ 0 →
      (∑ w : Fin r → ZMod 2, qchar v u w b) = 0 := by
    intro b hb hne
    have hstep1 : (∑ w : Fin r → ZMod 2, qchar v u w b)
        = ∑ w : Fin r → ZMod 2, ((-1 : ℂ) ^ (natdot w b) * omegaC ^ (6 * natdot3 (vR v) b u)) :=
      Finset.sum_congr rfl (fun w _ => hsplit b w)
    rw [hstep1, ← Finset.sum_mul, walsh_sum_of_ne_zero b hne, zero_mul]
  have h0mem : (0 : Fin r → ZMod 2) ∈ RadImFin K :=
    (mem_RadImFin K).mpr ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩
  have hstep2 : (∑ a ∈ RadImFin K, ∑ w : Fin r → ZMod 2, qchar v u w a)
      = ∑ w : Fin r → ZMod 2, qchar v u w 0 :=
    Finset.sum_eq_single (s := RadImFin K) (f := fun a => ∑ w : Fin r → ZMod 2, qchar v u w a) 0
      hrest (fun h => absurd h0mem h)
  have hmain : (∑ w : Fin r → ZMod 2, qchar v u w 0) = (∑ w : Fin r → ZMod 2, (1 : ℂ)) :=
    Finset.sum_congr rfl (fun w _ => hq0 w)
  rw [Finset.sum_comm, hstep2, hmain, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcardC]

/-- Θ20.1: существует w₀ с S_{w₀} = Σ_{a∈im} q_{w₀}(a) ≠ 0
(из Θ20.0: иначе Σ_w S_w = 0 ≠ 2^r). -/
theorem exists_qcharSum_ne_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    ∃ w : Fin r → ZMod 2, ∑ a ∈ RadImFin K, qchar v u w a ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∑ w : Fin r → ZMod 2, ∑ a ∈ RadImFin K, qchar v u w a = 0 :=
    Finset.sum_eq_zero fun w _ => hall w
  rw [qcharSum_walsh_total v K u] at h0
  exact pow_ne_zero r two_ne_zero h0

/-! ### Часть XX, блок 2: pc₃-линейность ⟹ (S_Q) — сборка -/

/-- Θ20.2: pc₃-линейность для всех u ∈ низ ⟹ (S_Q) (Θ18.4 + квантор по u). -/
theorem quadCrit_of_pc3Linear_full {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (hlin : ∀ u ∈ LowSub K, pc3Linear v K u) : QuadCrit v K := by
  intro u hu w
  exact quadCrit_of_pc3Linear v K (hlin u hu) w

/-! ### Часть XX, блок 3: (S_Q) ⟹ pc₃-линейность и главный iff -/

/-- Θ20.3: (S_Q) ⟹ pc₃-линейность. Contrapositive: при ¬pc₃-линейности полярная форма
β = 2·pc4 ненулевая (Θ18.0), pc4(a,b) нечётен для some a,b ∈ im, значит b ∉ rad β и
|rad β| < |im|; Walsh-тождество Θ20.1 даёт w₀ с S ≠ 0, дихотомия Θ19.6 — промежуточное
значение |S|² = |im|·|rad β| ∉ {0, |im|²}. -/
theorem pc3Linear_of_quadCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    (hQ : QuadCrit v K) (hu : u ∈ LowSub K) : pc3Linear v K u := by
  classical
  have hcje : ∀ x : ℂ, x * (starRingEnd ℂ) x = 0 → x = 0 := by
    intro x hx
    rcases mul_eq_zero.mp hx with hx | hx
    · exact hx
    · have h1 := congrArg (starRingEnd ℂ) hx
      rw [map_zero, starRingEnd_self_apply] at h1
      exact h1
  by_contra hlin
  obtain ⟨a, ha, b, hb, hpol⟩ : ∃ a ∈ RadImFin K, ∃ b ∈ RadImFin K, polar4 v u a b ≠ 0 := by
    by_contra hex
    push Not at hex
    exact hlin ((pc3Linear_iff_polar v K u).mpr hex)
  have hodd : pc4 v u a b % 2 = 1 := by
    have h2 := natdot3_add2 (vR v) a b u
    have hp := hpol
    unfold polar4 at hp
    unfold pc4
    omega
  have hbnot : b ∉ radBetaFin v K u := by
    intro hm
    have h4 := ((mem_radBetaFin v K u b).mp hm).2 a ha
    omega
  have hsub : radBetaFin v K u ⊆ RadImFin K := fun x hx => ((mem_radBetaFin v K u x).mp hx).1
  have hcard : (radBetaFin v K u).card < (RadImFin K).card := by
    have hle := Finset.card_le_card hsub
    have hnef : radBetaFin v K u ≠ RadImFin K := by
      intro he
      exact hbnot (by rw [he]; exact hb)
    have hneq : (radBetaFin v K u).card ≠ (RadImFin K).card := by
      intro he
      exact hnef (Finset.eq_of_subset_of_card_le hsub (le_of_eq he.symm))
    omega
  obtain ⟨w₀, hw₀⟩ := exists_qcharSum_ne_zero v K u
  have hcs : cospecSum v K u w₀ ≠ 0 := by
    rw [cospecSum_qchar v K u w₀]
    refine mul_ne_zero ?_ hw₀
    intro he
    have hg := omega_gabs (natdot (vR v) u % 8)
    rw [he, map_zero, mul_zero] at hg
    exact one_ne_zero hg.symm
  rcases cospecSum_dichotomy_radical v K u w₀ with h | h
  · exact absurd (hcje _ h) hcs
  · have hne : ((RadImFin K).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := radImFin_card_pos K; omega)
    have hne2 : ((radBetaFin v K u).card : ℂ) ≠ ((RadImFin K).card : ℂ) := fun he =>
      hcard.ne (Nat.cast_injective he)
    have hcontra : ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ)
        ≠ ((RadImFin K).card : ℂ) ^ 2 := by
      intro he
      exact hne2 (mul_left_cancel₀ hne (by rw [he, pow_two]))
    rcases hQ u hu w₀ with hz | ht
    · exact absurd (hcje _ hz) hcs
    · exact hcontra (h.symm.trans ht)

/-- Θ20.MAIN (C43): полный iff — (S_Q) ⟺ pc₃-линейность на образе (для всех u ∈ низ).
Классификация (S_Q) замкнута: C41 (ядро ⟸) + C42 (закон величины) + C43 (полный iff). -/
theorem quadCrit_iff_pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    QuadCrit v K ↔ ∀ u ∈ LowSub K, pc3Linear v K u := by
  constructor
  · intro hQ u hu
    exact pc3Linear_of_quadCrit v K u hQ hu
  · exact quadCrit_of_pc3Linear_full v K
