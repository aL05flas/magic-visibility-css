/-! ## Часть VI: раунд 9 — замкнутая форма Δ (A = univ) и univ-критерий

При A = univ (W = {0}, U = всё V) матрица ED отлична от нуля только на K × K, и
Δ² = 2 − 2|S|²/m², где S = Σ_{k∈K} g(k), m = |K|. Следствие: при A = univ видимость
⟺ ∃k∈K: |v·k| ≢ 0 (mod 8) — кубическая ветка ничего не добавляет к линейной.
-/

/-- Элементы K как Finset. -/
def Kset {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun k => k ∈ K

/-- Гей-сумма S = Σ_{k∈K} g(k). -/
def Sfun {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℂ :=
  ∑ k ∈ Kset K, gfun v k

lemma mem_Kset {n : ℕ} {K : Submodule (ZMod 2) (Fin n → ZMod 2)} {k : Fin n → ZMod 2} :
    k ∈ Kset K ↔ k ∈ K := by
  simp [Kset]

lemma Kset_card {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Nat.card ↥K : ℝ) = ((Kset K).card : ℝ) := by
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_of_subtype (Kset K) (fun x => mem_Kset)]

/-- Сумма константы в ℝ (обход ℕ-сmul). -/
lemma sum_const_real {ι : Type*} (s : Finset ι) (c : ℝ) :
    (∑ _i ∈ s, c) = c * (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha]
      push_cast
      ring

/-- Сумма единиц в ℂ (обход ℕ-smul). -/
lemma sum_one_cast {ι : Type*} (s : Finset ι) :
    (∑ _i ∈ s, (1 : ℂ)) = (s.card : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha]
      push_cast
      ring

/-- Мост: сумма по всему V сводится к сумме по K, если вне K функция нулевая
(независимо от Decidable-инстансов фильтра). -/
lemma sum_univ_eq_Kset {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (F : (Fin n → ZMod 2) → ℝ) (hF : ∀ x : Fin n → ZMod 2, x ∉ K → F x = 0) :
    (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)), F u) = ∑ u ∈ Kset K, F u := by
  have hfil : (Finset.univ.filter (fun u : Fin n → ZMod 2 => u ∈ K)) = Kset K := by
    ext x
    simp [Kset]
  rw [← hfil]
  symm
  refine Finset.sum_subset (fun x _ => Finset.mem_univ x) (fun x _ hx => ?_)
  exact hF x (fun hc => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩))

/-- |K| > 0 как вещественная Card. -/
lemma cardK_pos {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (0:ℝ) < (Nat.card ↥K : ℝ) := by
  rw [Kset_card]
  have h : 0 < (Kset K).card :=
    Finset.card_pos.mpr ⟨0, mem_Kset.mpr (Submodule.zero_mem K)⟩
  exact_mod_cast h

lemma Uset_univ {n : ℕ} : Uset (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext u
  simp [Uset]

lemma Wset_univ {n : ℕ} : Wset (Finset.univ : Finset (Fin n)) = {0} := by
  ext w
  simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact h i trivial
  · intro h i _
    simp [h]

lemma ED_univ {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (u u' : Fin n → ZMod 2) :
    ED v K Finset.univ u u' =
      if u ∈ K ∧ u' ∈ K then gfun v u * (starRingEnd ℂ) (gfun v u') - 1 else 0 := by
  unfold ED
  rw [Wset_univ]
  by_cases h : u ∈ K ∧ u' ∈ K
  · have hf : ({0} : Finset (Fin n → ZMod 2)).filter
        (fun w => u + w ∈ K ∧ u' + w ∈ K) = {0} := by
      ext w
      constructor
      · intro hc
        simp only [Finset.mem_filter, Finset.mem_singleton] at hc
        exact Finset.mem_singleton.mpr hc.1
      · intro hc
        have hw0 : w = 0 := Finset.mem_singleton.mp hc
        rw [Finset.mem_filter, hw0]
        simp [h]
    rw [hf]
    simp [h]
  · have hf : ({0} : Finset (Fin n → ZMod 2)).filter
        (fun w => u + w ∈ K ∧ u' + w ∈ K) = ∅ := by
      ext w
      constructor
      · intro hc
        simp only [Finset.mem_filter, Finset.mem_singleton] at hc
        obtain ⟨hw0, h1, h2⟩ := hc
        rw [hw0, add_zero] at h1 h2
        exact absurd (⟨h1, h2⟩ : u ∈ K ∧ u' ∈ K) h
      · intro hc
        cases hc
    rw [hf]
    simp [h]

lemma re_sum' {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp [Finset.sum_insert ha, ih, Complex.add_re]

lemma normSq_gmul_sub_one {n : ℕ} (v : Fin n → ZMod 2) (a b : Fin n → ZMod 2) :
    Complex.normSq (gfun v a * (starRingEnd ℂ) (gfun v b) - 1)
      = 2 - 2 * (gfun v a * (starRingEnd ℂ) (gfun v b)).re := by
  have h1 : Complex.normSq (gfun v a * (starRingEnd ℂ) (gfun v b)) = 1 :=
    normSq_gmul v a b
  have h2 := Complex.normSq_sub (gfun v a * (starRingEnd ℂ) (gfun v b)) 1
  rw [h1] at h2
  simp only [map_one, mul_one] at h2
  linarith

lemma re_gmul_le_one {n : ℕ} (v : Fin n → ZMod 2) (a b : Fin n → ZMod 2) :
    (gfun v a * (starRingEnd ℂ) (gfun v b)).re ≤ 1 := by
  have h := Complex.normSq_nonneg (gfun v a * (starRingEnd ℂ) (gfun v b) - 1)
  rw [normSq_gmul_sub_one] at h
  linarith

lemma re_gfun_le_one {n : ℕ} (v : Fin n → ZMod 2) (a : Fin n → ZMod 2) :
    (gfun v a).re ≤ 1 := by
  have h := re_gmul_le_one v a 0
  rw [gfun_zero, map_one, mul_one] at h
  exact h

lemma gfun_eq_one_of_re_eq_one {n : ℕ} {v : Fin n → ZMod 2} {a : Fin n → ZMod 2}
    (h : (gfun v a).re = 1) : gfun v a = 1 := by
  have h4 : Complex.normSq (gfun v a) = 1 := normSq_gfun v a
  have h3 := Complex.normSq_sub (gfun v a) 1
  rw [h4] at h3
  simp only [map_one, mul_one] at h3
  rw [h] at h3
  have h0 : gfun v a - 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  exact eq_of_sub_eq_zero h0

lemma re_lt_one_of_gfun_ne_one {n : ℕ} {v : Fin n → ZMod 2} {a : Fin n → ZMod 2}
    (h : gfun v a ≠ 1) : (gfun v a).re < 1 := by
  by_contra hge
  exact h (gfun_eq_one_of_re_eq_one
    (le_antisymm (re_gfun_le_one v a) (le_of_not_gt hge)))

lemma gfun_eq_one_iff_natdot {n : ℕ} (v a : Fin n → ZMod 2) :
    gfun v a = 1 ↔ natdot v a % 8 = 0 := by
  constructor
  · intro h
    unfold gfun at h
    by_contra hnd
    exact absurd h (omega_pow_ne_one (natdot v a % 8) (by omega))
  · intro h
    unfold gfun
    rw [h, pow_zero]

/-- Развёртка фробениусовой суммы при A = univ: только K × K. -/
lemma frob_univ_expand {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)), ∑ u' ∈ Finset.univ,
        Complex.normSq (ED v K Finset.univ u u'))
      = ∑ k ∈ Kset K, ∑ k' ∈ Kset K,
          Complex.normSq (gfun v k * (starRingEnd ℂ) (gfun v k') - 1) := by
  have step1 : ∀ u : Fin n → ZMod 2,
      (∑ u' ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
          Complex.normSq (ED v K Finset.univ u u'))
        = if u ∈ K then
            ∑ u' ∈ Kset K,
              Complex.normSq (gfun v u * (starRingEnd ℂ) (gfun v u') - 1) else 0 := by
    intro u
    by_cases hu : u ∈ K
    · rw [ite_eq_left hu]
      refine Eq.trans (sum_univ_eq_Kset K
          (fun u' => Complex.normSq (ED v K Finset.univ u u')) ?_) ?_
      · intro x hx
        rw [ED_univ, ite_eq_right (show ¬(u ∈ K ∧ x ∈ K) from fun hc => hx hc.2),
          Complex.normSq_zero]
      · refine Finset.sum_congr rfl (fun u' hu' => ?_)
        rw [ED_univ, ite_eq_left (⟨hu, mem_Kset.mp hu'⟩ : u ∈ K ∧ u' ∈ K)]
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun u' _ => ?_
      rw [ED_univ]
      simp [hu]
  rw [Finset.sum_congr rfl (fun u _ => step1 u)]
  refine Eq.trans (sum_univ_eq_Kset K
      (fun u => if u ∈ K then ∑ u' ∈ Kset K,
        Complex.normSq (gfun v u * (starRingEnd ℂ) (gfun v u') - 1) else 0)
      (fun x hx => by rw [ite_eq_right hx])) ?_
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [ite_eq_left (mem_Kset.mp hk)]

/-- Замкнутая форма фробениусовой суммы: Σ|ζ−1|² = 2m² − 2|S|². -/
lemma frob_univ_sq {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∑ k ∈ Kset K, ∑ k' ∈ Kset K,
        Complex.normSq (gfun v k * (starRingEnd ℂ) (gfun v k') - 1))
      = 2 * ((Kset K).card : ℝ) ^ 2 - 2 * Complex.normSq (Sfun v K) := by
  have hinner : ∀ k ∈ Kset K,
      (∑ k' ∈ Kset K, (gfun v k * (starRingEnd ℂ) (gfun v k')).re)
        = (gfun v k * (starRingEnd ℂ) (Sfun v K)).re := by
    intro k _
    rw [← re_sum']
    have hsum : (∑ k' ∈ Kset K, gfun v k * (starRingEnd ℂ) (gfun v k'))
          = gfun v k * (starRingEnd ℂ) (∑ k' ∈ Kset K, gfun v k') := by
      rw [← Finset.mul_sum, ← map_sum]
    rw [hsum]
    rfl
  have houter :
      (∑ k ∈ Kset K, (gfun v k * (starRingEnd ℂ) (Sfun v K)).re)
        = (Sfun v K * (starRingEnd ℂ) (Sfun v K)).re := by
    rw [← re_sum', ← Finset.sum_mul]
    rfl
  rw [Finset.sum_congr rfl (fun k _ =>
    Finset.sum_congr rfl (fun k' _ => normSq_gmul_sub_one v k k'))]
  have hsplit : ∀ k ∈ Kset K,
      (∑ k' ∈ Kset K, ((2:ℝ) - 2 * (gfun v k * (starRingEnd ℂ) (gfun v k')).re))
        = 2 * ((Kset K).card : ℝ)
          - 2 * (gfun v k * (starRingEnd ℂ) (Sfun v K)).re := by
    intro k hk
    have e1 : (∑ k' ∈ Kset K, ((2:ℝ) - 2 * (gfun v k * (starRingEnd ℂ) (gfun v k')).re))
        = (∑ k' ∈ Kset K, (2:ℝ))
            - ∑ k' ∈ Kset K, (2 * (gfun v k * (starRingEnd ℂ) (gfun v k')).re) := by
      rw [← Finset.sum_sub_distrib]
    rw [e1, sum_const_real, ← Finset.mul_sum, hinner k hk]
  rw [Finset.sum_congr rfl (fun k hk => hsplit k hk)]
  rw [Finset.sum_sub_distrib, sum_const_real, ← Finset.mul_sum, houter]
  have hre : (Sfun v K * (starRingEnd ℂ) (Sfun v K)).re = Complex.normSq (Sfun v K) := by
    have h := Complex.mul_conj (Sfun v K)
    rw [h, Complex.ofReal_re]
  rw [hre]
  ring

/-- Теорема 9.1 (замкнутая форма): при A = univ Δ² = 2 − 2|S|²/m². -/
theorem deltaA_univ_sq {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (deltaA v K Finset.univ) ^ 2
      = 2 - 2 * Complex.normSq (Sfun v K) / ((Kset K).card : ℝ) ^ 2 := by
  unfold deltaA
  rw [Uset_univ]
  have hnonneg : 0 ≤ (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
      ∑ u' ∈ Finset.univ, Complex.normSq (ED v K Finset.univ u u')) :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun u' _ => Complex.normSq_nonneg _))
  have hdiv : (Real.sqrt (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
      ∑ u' ∈ Finset.univ, Complex.normSq (ED v K Finset.univ u u')) /
      (Nat.card ↥K : ℝ)) ^ 2
      = (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
          ∑ u' ∈ Finset.univ, Complex.normSq (ED v K Finset.univ u u'))
        / ((Nat.card ↥K : ℝ) ^ 2) := by
    rw [div_pow, pow_two, Real.mul_self_sqrt hnonneg]
  rw [hdiv, frob_univ_expand, frob_univ_sq, Kset_card]
  have hMne : ((Kset K).card : ℝ) ≠ 0 := by
    have h1 : 0 < (Kset K).card :=
      Finset.card_pos.mpr ⟨0, mem_Kset.mpr (Submodule.zero_mem K)⟩
    exact Nat.cast_ne_zero.mpr (ne_of_gt h1)
  field_simp

/-- Теорема 9.2 (univ-критерий): при A = univ видимость ⟺ ∃k∈K: |v·k| ≢ 0 (mod 8).
Кубическая ветка ничего не добавляет к линейной. -/
theorem visible_univ {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Visible v K Finset.univ ↔ ∃ k ∈ K, natdot v k % 8 ≠ 0 := by
  constructor
  · intro hvis
    have hdpos : 0 < deltaA v K Finset.univ := (delta_visible v K Finset.univ).mpr hvis
    by_contra hex
    have hex' : ∀ k ∈ K, natdot v k % 8 = 0 := by
      intro k hk
      by_contra hne
      exact hex ⟨k, hk, hne⟩
    have hall : ∀ k ∈ Kset K, gfun v k = 1 := by
      intro k hk
      rw [gfun_eq_one_iff_natdot]
      exact hex' k (mem_Kset.mp hk)
    have hS : Sfun v K = ((Kset K).card : ℂ) := by
      unfold Sfun
      rw [Finset.sum_congr rfl (fun k hk => hall k hk)]
      exact sum_one_cast (Kset K)
    have hSn : Complex.normSq (Sfun v K) = ((Kset K).card : ℝ) ^ 2 := by
      rw [hS, Complex.normSq_eq_norm_sq, Complex.norm_natCast]
    have h0 : (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
        ∑ u' ∈ Finset.univ, Complex.normSq (ED v K Finset.univ u u')) = 0 := by
      rw [frob_univ_expand, frob_univ_sq, hSn]
      ring
    have hdelta : deltaA v K Finset.univ = 0 := by
      unfold deltaA
      rw [Uset_univ, h0, Real.sqrt_zero, zero_div]
    exact ne_of_gt hdpos hdelta
  · rintro ⟨k₀, hk₀, hnd⟩
    have hg : gfun v k₀ ≠ 1 := fun h => hnd ((gfun_eq_one_iff_natdot v k₀).mp h)
    have hre : (gfun v k₀).re < 1 := re_lt_one_of_gfun_ne_one hg
    have hk₀K : k₀ ∈ Kset K := mem_Kset.mpr hk₀
    have h0K : (0 : Fin n → ZMod 2) ∈ Kset K :=
      mem_Kset.mpr (Submodule.zero_mem K)
    have hterm : 0 < Complex.normSq (gfun v k₀ * (starRingEnd ℂ) (gfun v 0) - 1) := by
      rw [normSq_gmul_sub_one, gfun_zero, map_one, mul_one]
      linarith
    have hinner : 0 < ∑ k' ∈ Kset K,
        Complex.normSq (gfun v k₀ * (starRingEnd ℂ) (gfun v k') - 1) := by
      have hle : Complex.normSq (gfun v k₀ * (starRingEnd ℂ) (gfun v 0) - 1) ≤
          ∑ k' ∈ Kset K,
            Complex.normSq (gfun v k₀ * (starRingEnd ℂ) (gfun v k') - 1) :=
        Finset.single_le_sum
          (f := fun k' => Complex.normSq (gfun v k₀ * (starRingEnd ℂ) (gfun v k') - 1))
          (fun k' _ => Complex.normSq_nonneg _) h0K
      exact lt_of_lt_of_le hterm hle
    have hX : 0 < (∑ u ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
        ∑ u' ∈ Finset.univ, Complex.normSq (ED v K Finset.univ u u')) := by
      rw [frob_univ_expand]
      have hle : (∑ k' ∈ Kset K,
          Complex.normSq (gfun v k₀ * (starRingEnd ℂ) (gfun v k') - 1)) ≤
          ∑ k ∈ Kset K, ∑ k' ∈ Kset K,
            Complex.normSq (gfun v k * (starRingEnd ℂ) (gfun v k') - 1) :=
        Finset.single_le_sum
          (f := fun k => ∑ k' ∈ Kset K,
            Complex.normSq (gfun v k * (starRingEnd ℂ) (gfun v k') - 1))
          (fun k _ => Finset.sum_nonneg
            (fun k' _ => Complex.normSq_nonneg _)) hk₀K
      exact lt_of_lt_of_le hinner hle
    have hpos : 0 < deltaA v K Finset.univ := by
      unfold deltaA
      rw [Uset_univ]
      exact div_pos (Real.sqrt_pos.mpr hX) (cardK_pos K)
    exact (delta_visible v K Finset.univ).mp hpos

/-- Следствие 9.3: при A = univ кубическая ветка ⟹ линейная ветка. -/
theorem cubic_implies_linear_univ {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hcub : ∃ k ∈ K, ∃ x ∈ K, 2 * natdot3 v x k % 8 ≠ natdot v k % 8) :
    ∃ k ∈ K, natdot v k % 8 ≠ 0 := by
  obtain ⟨k, hk, x, hx, hnd⟩ := hcub
  have hv : Visible v K Finset.univ := by
    refine (visible_iff v K Finset.univ).mpr (Or.inr ⟨k, hk, ?_, x, hx, hnd⟩)
    intro i hi
    exact absurd (Finset.mem_univ i) hi
  exact (visible_univ v K).mp hv

