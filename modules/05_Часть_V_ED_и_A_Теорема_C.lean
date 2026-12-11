/-! ## Часть V: ED и Δ_A — Теорема C -/

/-- U = все векторы с носителем в A. -/
def Uset {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun u => ∀ i ∉ A, u i = 0

/-- W = все векторы с носителем вне A. -/
def Wset {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun w => ∀ i ∈ A, w i = 0

/-- Векторная запись entryDeltaMatrix из delta_frobenius:
ED u u' = Σ_{w∈W, u+w∈K, u'+w∈K} (g(u+w)·conj(g(u'+w)) − 1). -/
def ED {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) (u u' : Fin n → ZMod 2) : ℂ :=
  ∑ w ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K),
    (gfun v (u + w) * (starRingEnd ℂ) (gfun v (u' + w)) - 1)

/-- Δ_A = ‖ED‖_F / |K| (в точности delta_frobenius). -/
def deltaA {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) : ℝ :=
  Real.sqrt (∑ u ∈ Uset A, ∑ u' ∈ Uset A, Complex.normSq (ED v K A u u')) / (Nat.card ↥K : ℝ)

lemma z2_self (z : ZMod 2) : z + z = 0 := by
  have h : (z + z).val = 0 := by
    rw [ZMod.val_add]
    omega
  rwa [ZMod.val_eq_zero] at h

lemma pi_add_self {n : ℕ} (w : Fin n → ZMod 2) : w + w = 0 :=
  funext fun i => z2_self (w i)

lemma pi_char2 {n : ℕ} (a b c : Fin n → ZMod 2) : (a + b) + (a + c) = b + c := by
  funext i
  simp only [Pi.add_apply]
  linear_combination z2_self (a i)

/-- Невидимость ⟹ ED = 0: g постоянна на классах K_A ( char 2 ). -/
theorem ED_zero_of_invisible {n : ℕ} {v : Fin n → ZMod 2}
    {K : Submodule (ZMod 2) (Fin n → ZMod 2)} {A : Finset (Fin n)}
    (h : ¬ Visible v K A) {u : Fin n → ZMod 2} (hu : u ∈ Uset A)
    {u' : Fin n → ZMod 2} (hu' : u' ∈ Uset A) : ED v K A u u' = 0 := by
  have hconst : ∀ k ∈ K, (∀ i ∉ A, k i = 0) → ∀ x ∈ K, gfun v x = gfun v (x + k) := by
    intro k hk hAk x hx
    by_contra hne
    exact h ⟨k, hk, hAk, x, hx, hne⟩
  have huA : ∀ i ∉ A, u i = 0 := (Finset.mem_filter.mp hu).2
  have hu'A : ∀ i ∉ A, u' i = 0 := (Finset.mem_filter.mp hu').2
  have hku : ∀ i ∉ A, (u + u') i = 0 := by
    intro i hi
    rw [Pi.add_apply, huA i hi, hu'A i hi]
    norm_num
  unfold ED
  refine Finset.sum_eq_zero fun w hw => ?_
  obtain ⟨_hwW, hc0⟩ := Finset.mem_filter.mp hw
  obtain ⟨hw1, hw2⟩ := hc0
  have hww : w + w = 0 := pi_add_self w
  have h1 : (u + w) + (u' + w) = (u + u') + (w + w) := by abel
  have hkK : u + u' ∈ K := by
    have h2 : (u + w) + (u' + w) = u + u' := by rw [h1, hww, add_zero]
    exact h2 ▸ Submodule.add_mem K hw1 hw2
  have heq1 : (u + w) + (u + u') = u' + w := by
    rw [add_comm (u + w) (u + u')]
    exact pi_char2 u u' w
  have hgx : gfun v (u + w) = gfun v (u' + w) := by
    rw [← heq1]
    exact hconst (u + u') hkK hku (u + w) hw1
  rw [hgx, gabs v (u' + w), sub_self]

/-- Видимость ⟹ ∃ witness-запись с ED ≠ 0
(Re-аргумент в форме Σ normSq(ζ−1) = 0 при |ζ| = 1 ⟹ все ζ = 1). -/
theorem ED_ne_of_visible {n : ℕ} {v : Fin n → ZMod 2}
    {K : Submodule (ZMod 2) (Fin n → ZMod 2)} {A : Finset (Fin n)}
    (h : Visible v K A) : ∃ u ∈ Uset A, ∃ u' ∈ Uset A, ED v K A u u' ≠ 0 := by
  obtain ⟨k, hk, hA, x, hx, hne⟩ := h
  obtain ⟨u, hueq⟩ : ∃ u : Fin n → ZMod 2, u = fun i => if i ∈ A then x i else 0 := ⟨_, rfl⟩
  obtain ⟨w, hweq⟩ : ∃ w : Fin n → ZMod 2, w = fun i => if i ∈ A then 0 else x i := ⟨_, rfl⟩
  obtain ⟨u', hu'eq⟩ : ∃ u' : Fin n → ZMod 2, u' = u + k := ⟨_, rfl⟩
  have hu : u ∈ Uset A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    rw [hueq]
    simp [hi]
  have hu' : u' ∈ Uset A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    rw [hu'eq, Pi.add_apply, hueq]
    simp [hi, hA i hi]
  have hw : w ∈ Wset A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    rw [hweq]
    simp [hi]
  have huw : u + w = x := by
    rw [hueq, hweq]
    funext i
    by_cases hic : i ∈ A <;> simp [hic]
  have hu'w : u' + w = x + k := by
    rw [hu'eq, add_right_comm, huw]
  refine ⟨u, hu, u', hu', ?_⟩
  intro hED0
  unfold ED at hED0
  have hwS : w ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K) := by
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    rw [huw, hu'w]
    exact ⟨hx, Submodule.add_mem K hx hk⟩
  have hsum1 : ∑ w' ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K),
      (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1) = 0 := hED0
  have hsum2 : ∑ w' ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K),
      (starRingEnd ℂ) (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1) = 0 := by
    rw [← map_sum (starRingEnd ℂ), hsum1, map_zero]
  have hsumC : ∑ w' ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K),
      ((gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)
        * (starRingEnd ℂ) (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)) = 0 := by
    have hex : ∀ w' ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K),
        (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)
          * (starRingEnd ℂ) (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)
          = -((gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)
              + (starRingEnd ℂ) (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)) := by
      intro w' _
      set z : ℂ := gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) with hzdef
      have h1 : Complex.normSq (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w'))) = 1 :=
        normSq_gmul v (u + w') (u' + w')
      have hz1 : z * (starRingEnd ℂ) z = 1 := by
        rw [Complex.mul_conj, h1, Complex.ofReal_one]
      have e' : (starRingEnd ℂ) (z - 1) = (starRingEnd ℂ) z - 1 := by
        rw [map_sub, map_one]
      rw [e']
      linear_combination hz1
    rw [Finset.sum_congr rfl (fun w' hw' => hex w' hw')]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hsum1, hsum2, add_zero, neg_zero]
  have hnorm : ∑ w' ∈ (Wset A).filter (fun w => u + w ∈ K ∧ u' + w ∈ K),
      Complex.normSq (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero,
      Finset.sum_congr rfl (fun w' _ =>
        (Complex.mul_conj (gfun v (u + w') * (starRingEnd ℂ) (gfun v (u' + w')) - 1)).symm)]
    exact hsumC
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun w' _ => Complex.normSq_nonneg _)).mp hnorm
  have hone : gfun v (u + w) * (starRingEnd ℂ) (gfun v (u' + w)) = 1 :=
    sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hall w hwS))
  rw [huw, hu'w] at hone
  have h1' : gfun v (x + k) = ((starRingEnd ℂ) (gfun v (x + k)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (gabs v (x + k))
  have h2' : gfun v x = ((starRingEnd ℂ) (gfun v (x + k)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hone
  exact hne (h2'.trans h1'.symm)

/-- Главная теорема физического слоя: Δ_A > 0 ⟺ Visible. -/
theorem delta_visible {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) : 0 < deltaA v K A ↔ Visible v K A := by
  constructor
  · intro hpos
    by_contra h
    have hzero : ∑ u ∈ Uset A, ∑ u' ∈ Uset A, Complex.normSq (ED v K A u u') = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro u' hu'
      rw [Complex.normSq_eq_zero.mpr (ED_zero_of_invisible h hu hu')]
    have hdelta : deltaA v K A = 0 := by
      unfold deltaA
      rw [hzero, Real.sqrt_zero, zero_div]
    exact hpos.ne' hdelta
  · intro h
    obtain ⟨u, hu, u', hu', hne⟩ := ED_ne_of_visible h
    have hpos : 0 < Complex.normSq (ED v K A u u') := Complex.normSq_pos.mpr hne
    have hsum : 0 < ∑ u₀ ∈ Uset A, ∑ u₀' ∈ Uset A, Complex.normSq (ED v K A u₀ u₀') := by
      refine lt_of_lt_of_le hpos ?_
      calc Complex.normSq (ED v K A u u')
          ≤ ∑ u₀' ∈ Uset A, Complex.normSq (ED v K A u u₀') :=
            Finset.single_le_sum (fun u₀' _ => Complex.normSq_nonneg _) hu'
        _ ≤ ∑ u₀ ∈ Uset A, ∑ u₀' ∈ Uset A, Complex.normSq (ED v K A u₀ u₀') :=
            Finset.single_le_sum
              (fun u₀ _ => Finset.sum_nonneg fun u₀' _ => Complex.normSq_nonneg _) hu
    unfold deltaA
    refine div_pos (Real.sqrt_pos.mpr hsum) ?_
    have hneK : Nonempty ↥K := ⟨0, Submodule.zero_mem K⟩
    exact_mod_cast @Nat.card_pos ↥K hneK inferInstance

