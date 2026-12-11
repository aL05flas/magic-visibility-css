/-! ## Часть XXIV: раунд 29 — SN-критерий как теорема (C47)

Абстрактная теорема Гросса в обе стороны для Wigner-функции
W(ξ) = (1/|V|)·Σ_{η∈G} lam(η)·(−1)^{⟨ξ,η⟩} на группе G ≤ F₂ⁿ:

  (A) N = 2·SN, где N = Σ|W| − 1 (негативность), SN = Σ max(0, −W)
      (sum-negativity, мера контекстуальности) — из Σ W = 1;
  (B) Парсеваль: Σ W² = (Σ_{η∈G} lam(η)²)/|V|;
  (C) ГЛАВНОЕ (обратная теорема Гросса): lam ∈ {±1} на G, lam 0 = 1, |G|² = |V|,
      W ≥ 0 всюду (SN = 0) ⟹ ∃ξ₀: lam = (−1)^{⟨ξ₀,·⟩} — характер
      (Парсеваль + Коши–Буняковский + вырождение носителя);
  (D) SN-критерий: SN = 0 ↔ lam — характер вида (−1)^{⟨ξ₀,·⟩}.

Тем самым эмпирика C33 (SN = N/2; связь контекстуальности со стабилизерностью
фазовой функции) поднята до теорем. Валидация: probe29.py. -/

section PartXXIV

/-! ### Часть XXIV, блок 0: вещественные характеры -/

/-- (−1:ℝ)ⁿ = 1 при чётном n. -/
lemma negOneR_even (n : ℕ) (h : n % 2 = 0) : (-1 : ℝ) ^ n = 1 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show (k + k : ℕ) = 2 * k from (Nat.two_mul k).symm, pow_mul]
    have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [h2, one_pow]
  · exact absurd h (by omega)

/-- (−1:ℝ)ⁿ = −1 при нечётном n. -/
lemma negOneR_odd (n : ℕ) (h : n % 2 = 1) : (-1 : ℝ) ^ n = -1 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact absurd h (by omega)
  · rw [hk, pow_succ]
    have he : (-1 : ℝ) ^ (2 * k) = 1 := negOneR_even _ (by omega)
    rw [he, one_mul]

/-- (−1:ℝ)ⁿ определяется чётностью n. -/
lemma negOneR_mod2 (n : ℕ) : (-1 : ℝ) ^ n = if n % 2 = 0 then 1 else -1 := by
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h, negOneR_even n h]
  · have h1 : n % 2 = 1 := by omega
    rw [ite_eq_right h, negOneR_odd n h1]

/-- (−1:ℝ)ⁿ = ±1. -/
lemma negOneR_pm1 (n : ℕ) : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
  by_cases h : n % 2 = 0
  · left; rw [negOneR_mod2, ite_eq_left h]
  · right; rw [negOneR_mod2, ite_eq_right h]

/-- Равенство показателей по модулю 2 даёт равенство степеней (−1). -/
lemma powR_eq_of_mod2_eq (n m : ℕ) (h : n % 2 = m % 2) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ m := by
  rw [negOneR_mod2, negOneR_mod2, h]

/-- Мультипликативность (−1:ℝ)ⁿ по сложению показателей. -/
lemma negOneR_add (a b : ℕ) : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  have e1 : (-1 : ℝ) ^ (a + b) = if (a + b) % 2 = 0 then 1 else -1 := negOneR_mod2 _
  have e2 : (-1 : ℝ) ^ a = if a % 2 = 0 then 1 else -1 := negOneR_mod2 _
  have e3 : (-1 : ℝ) ^ b = if b % 2 = 0 then 1 else -1 := negOneR_mod2 _
  rw [e1, e2, e3, show (a + b) % 2 = (a % 2 + b % 2) % 2 from by omega]
  by_cases ha : a % 2 = 0
  · by_cases hb : b % 2 = 0
    · rw [ha, hb]; norm_num
    · have hb1 : b % 2 = 1 := by omega
      rw [ha, hb1]; norm_num
  · have ha1 : a % 2 = 1 := by omega
    by_cases hb : b % 2 = 0
    · rw [ha1, hb]; norm_num
    · have hb1 : b % 2 = 1 := by omega
      rw [ha1, hb1]; norm_num

/-- Аддитивность natdot по второму аргументу mod 2. -/
lemma natdot_add_mod2 {n : ℕ} (ξ a b : Fin n → ZMod 2) :
    natdot ξ (a + b) % 2 = (natdot ξ a + natdot ξ b) % 2 := by
  have h1 := natdot_add_left a b ξ
  rw [natdot_symm (a + b) ξ, natdot_symm a ξ, natdot_symm b ξ] at h1
  omega

/-- Характер (−1)^{⟨ξ₀,·⟩} мультипликативен. -/
lemma neg_one_pow_natdot_add {n : ℕ} (ξ₀ a b : Fin n → ZMod 2) :
    (-1 : ℝ) ^ (natdot ξ₀ (a + b))
      = (-1 : ℝ) ^ (natdot ξ₀ a) * (-1 : ℝ) ^ (natdot ξ₀ b) := by
  have h := natdot_add_mod2 ξ₀ a b
  rw [powR_eq_of_mod2_eq _ _ h, negOneR_add]

/-- a + b = 0 ↔ a = b в F₂-векторах. -/
lemma pi_add_eq_zero_iff {n : ℕ} (a b : Fin n → ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := by rw [add_zero]
      _ = a + (a + b) := by rw [← h]
      _ = (a + a) + b := by rw [add_assoc]
      _ = 0 + b := by rw [pi_add_self]
      _ = b := zero_add b
  · intro h
    rw [h, pi_add_self]

/-- Вещественная ортогональность характеров: Σ_ξ (−1)^{⟨ξ,η⟩} = |V|·[η = 0]. -/
lemma char_orthR (η : Fin n → ZMod 2) :
    ∑ ξ ∈ Finset.univ, (-1 : ℝ) ^ (natdot ξ η)
      = if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0 := by
  have h1 : (Complex.ofReal (∑ ξ ∈ Finset.univ, (-1 : ℝ) ^ (natdot ξ η)))
      = ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η) :=
    (Complex.ofReal_sum _ _).trans
      (Finset.sum_congr rfl (fun ξ _ => by rw [Complex.ofReal_pow]; norm_num))
  have h2 : (Complex.ofReal (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0))
      = if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0 := by
    by_cases h0 : η = 0 <;> simp [h0]
  have h3 := char_orth η
  rw [← h1, ← h2] at h3
  exact Complex.ofReal_injective h3

/-! ### Часть XXIV, блок 1: вещественная Wigner-функция, SN и N -/

/-- Вещественная абстрактная Wigner-функция: W(ξ) = (1/|V|)·Σ_{η∈G} lam η·(−1)^{⟨ξ,η⟩}. -/
def wfunR (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℝ)
    (ξ : Fin n → ZMod 2) : ℝ :=
  (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η)) / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)

/-- Вещественная W-функция — сужение комплексной. -/
lemma wfunR_eq_wfun (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℝ)
    (ξ : Fin n → ZMod 2) :
    ((wfunR G lam ξ : ℝ) : ℂ) = wfun G (fun η => (lam η : ℂ)) ξ := by
  have h1 : Complex.ofReal ((∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ))
      = (∑ η ∈ G, (lam η : ℂ) * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) := by
    have hterm : ∀ η : Fin n → ZMod 2, Complex.ofReal (lam η * (-1 : ℝ) ^ (natdot ξ η))
        = (lam η : ℂ) * (-1 : ℂ) ^ (natdot ξ η) := by
      intro η
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      norm_num
    rw [Complex.ofReal_div, Complex.ofReal_sum, cast_nat_complex,
      Finset.sum_congr rfl (fun η _ => hterm η)]
  unfold wfunR wfun
  exact h1

/-- Θ29.1: Σ_ξ W(ξ) = 1 (вещественная версия Θ13.3). -/
theorem wfunR_sum (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (_hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℝ) (hlam0 : lam 0 = 1) :
    ∑ ξ ∈ Finset.univ, wfunR G lam ξ = 1 := by
  unfold wfunR
  have hV0 : ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) ≠ 0 := by
    have h1 : 0 < Fintype.card (Fin n → ZMod 2) := Fintype.card_pos
    have h2 : (Fintype.card (Fin n → ZMod 2) : ℕ) ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr h2
  have hinner : ∀ η ∈ G, ∑ ξ ∈ Finset.univ, lam η * (-1 : ℝ) ^ (natdot ξ η)
      = lam η * (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) := by
    intro η hη
    rw [← char_orthR, ← Finset.mul_sum]
  have hout : ∀ ξ : Fin n → ZMod 2, (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
      = ∑ η ∈ G, (lam η * (-1 : ℝ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) :=
    fun ξ => Finset.sum_div _ _ _
  have hin : ∀ η : Fin n → ZMod 2, (∑ ξ ∈ Finset.univ, lam η * (-1 : ℝ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
      = ∑ ξ ∈ Finset.univ, (lam η * (-1 : ℝ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) :=
    fun η => Finset.sum_div _ _ _
  calc ∑ ξ ∈ Finset.univ, (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
      = ∑ η ∈ G, ∑ ξ ∈ Finset.univ, (lam η * (-1 : ℝ) ^ (natdot ξ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) :=
        (Finset.sum_congr rfl (fun ξ _ => hout ξ)).trans Finset.sum_comm
    _ = ∑ η ∈ G, (∑ ξ ∈ Finset.univ, lam η * (-1 : ℝ) ^ (natdot ξ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun η _ => (hin η).symm)
    _ = ∑ η ∈ G, (lam η * (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun η hη => by rw [hinner η hη])
    _ = (lam 0 * (if (0 : Fin n → ZMod 2) = 0
          then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) :=
        Finset.sum_eq_single 0 (fun η' _ hη' => by simp [hη']) (fun hcon => absurd hG0 hcon)
    _ = 1 := by simp [hlam0]

/-- Сумма-негативность (мера контекстуальности): SN = Σ_ξ max(0, −W(ξ)). -/
def snFun (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ ξ ∈ Finset.univ, max 0 (-wfunR G lam ξ)

/-- Негативность Вигнера: N = Σ_ξ |W(ξ)| − 1. -/
def negFun (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ ξ ∈ Finset.univ, |wfunR G lam ξ| - 1

/-- Θ29.A: N = 2·SN, т.е. SN = N/2 — было эмпирикой A1/A2 в C33. -/
theorem neg_eq_two_sn (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℝ) (hlam0 : lam 0 = 1) :
    negFun G lam = 2 * snFun G lam := by
  classical
  unfold snFun negFun
  set W := wfunR G lam with hW
  set p : (Fin n → ZMod 2) → Prop := fun ξ => 0 ≤ W ξ with hp
  have hsum := wfunR_sum G hG0 hGadd lam hlam0
  have hw : ∑ ξ ∈ Finset.univ, W ξ = 1 := hsum
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → ZMod 2)) p W
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → ZMod 2)) p
    (fun ξ => |W ξ|)
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → ZMod 2)) p
    (fun ξ => max 0 (-W ξ))
  set A := ∑ x ∈ Finset.univ.filter p, W x with hA
  set B := ∑ x ∈ Finset.univ.filter (fun x => ¬p x), W x with hB
  have hwsplit : ∑ ξ ∈ Finset.univ, W ξ = A + B := h1.symm
  have habshneg : ∀ x ∈ Finset.univ.filter (fun x => ¬p x), |W x| = -W x := by
    intro x hx
    have hx' : ¬p x := (Finset.mem_filter.mp hx).2
    exact abs_of_neg (lt_of_not_ge hx')
  have habsmax : ∀ x ∈ Finset.univ.filter p, max 0 (-W x) = 0 := by
    intro x hx
    have hx' : p x := (Finset.mem_filter.mp hx).2
    exact max_eq_left (neg_nonpos.mpr hx')
  have habsmax2 : ∀ x ∈ Finset.univ.filter (fun x => ¬p x), max 0 (-W x) = -W x := by
    intro x hx
    have hx' : ¬p x := (Finset.mem_filter.mp hx).2
    exact max_eq_right (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hx')))
  have habsval : ∑ ξ ∈ Finset.univ, |W ξ| = A - B := by
    have h2' := h2
    have e1 : ∑ x ∈ Finset.univ.filter p, |W x| = A := by
      rw [hA]
      exact Finset.sum_congr rfl fun x hx => abs_of_nonneg ((Finset.mem_filter.mp hx).2)
    have e2 : ∑ x ∈ Finset.univ.filter (fun x => ¬p x), |W x| = -B := by
      rw [hB, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx => habshneg x hx
    rw [e1, e2] at h2'
    rw [sub_eq_add_neg]
    exact h2'.symm
  have hsnval : ∑ ξ ∈ Finset.univ, max 0 (-W ξ) = -B := by
    have h3' := h3
    have e3 : ∑ x ∈ Finset.univ.filter p, max 0 (-W x) = 0 := by
      refine Finset.sum_eq_zero ?_
      exact fun x hx => habsmax x hx
    have e4 : ∑ x ∈ Finset.univ.filter (fun x => ¬p x), max 0 (-W x) = -B := by
      rw [hB, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx => habsmax2 x hx
    rw [e3, e4] at h3'
    linarith
  have hab : A + B = 1 := by rw [← hwsplit]; exact hsum
  rw [habsval, hsnval]
  linarith

/-! ### Часть XXIV, блок 2: Парсеваль -/

/-- Θ29.B: Парсеваль для Wigner-функции: Σ W² = (Σ_{η∈G} lam(η)²)/|V|. -/
theorem parseval_wfun (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℝ) :
    ∑ ξ ∈ Finset.univ, (wfunR G lam ξ) ^ 2
      = (∑ η ∈ G, (lam η) ^ 2) / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := by
  classical
  have hV0 : ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) ≠ 0 := by
    have h1 : 0 < Fintype.card (Fin n → ZMod 2) := Fintype.card_pos
    have h2 : (Fintype.card (Fin n → ZMod 2) : ℕ) ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr h2
  have hW : ∀ ξ : Fin n → ZMod 2, wfunR G lam ξ
      = (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := fun _ => rfl
  have step1 : ∑ ξ ∈ Finset.univ, (wfunR G lam ξ) ^ 2
      = (∑ ξ ∈ Finset.univ, (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η)) ^ 2)
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun ξ _ => by rw [hW ξ, div_pow])]
    rw [← Finset.sum_div]
  have expand : ∀ ξ : Fin n → ZMod 2, (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η)) ^ 2
      = ∑ η ∈ G, ∑ η' ∈ G, lam η * lam η' * (-1 : ℝ) ^ (natdot ξ (η + η')) := by
    intro ξ
    calc (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η)) ^ 2
        = (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η)) *
            (∑ η' ∈ G, lam η' * (-1 : ℝ) ^ (natdot ξ η')) := by rw [pow_two]
      _ = ∑ η ∈ G, ∑ η' ∈ G, (lam η * (-1 : ℝ) ^ (natdot ξ η)) *
            (lam η' * (-1 : ℝ) ^ (natdot ξ η')) := by rw [Finset.sum_mul_sum]
      _ = ∑ η ∈ G, ∑ η' ∈ G, lam η * lam η' * (-1 : ℝ) ^ (natdot ξ (η + η')) := by
          refine Finset.sum_congr rfl fun η _ => ?_
          refine Finset.sum_congr rfl fun η' _ => ?_
          rw [mul_mul_mul_comm, ← pow_add]
          rw [(powR_eq_of_mod2_eq _ _ (natdot_add_mod2 ξ η η')).symm]
  have stepB : ∑ ξ ∈ Finset.univ, ∑ η ∈ G, ∑ η' ∈ G,
      lam η * lam η' * (-1 : ℝ) ^ (natdot ξ (η + η'))
    = ∑ η ∈ G, ∑ η' ∈ G, lam η * lam η' * ∑ ξ ∈ Finset.univ,
        (-1 : ℝ) ^ (natdot ξ (η + η')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [← Finset.mul_sum]
  have stepC1 : ∀ η ∈ G, ∑ η' ∈ G, lam η * lam η' * ∑ ξ ∈ Finset.univ,
      (-1 : ℝ) ^ (natdot ξ (η + η'))
    = lam η * lam η * ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := by
    intro η hη
    have hstep : ∀ η' ∈ G, lam η * lam η' * ∑ ξ ∈ Finset.univ,
        (-1 : ℝ) ^ (natdot ξ (η + η'))
      = lam η * lam η' * (if η + η' = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) := by
      intro η' _
      rw [char_orthR]
    rw [Finset.sum_congr rfl (fun η' hη' => hstep η' hη')]
    have hzero1 : ∀ η' ∈ G, η' ≠ η →
        lam η * lam η' * (if η + η' = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) = 0 := by
      intro η' _ hne
      have hne0 : ¬ (η + η' = 0) := fun h0 => hne ((pi_add_eq_zero_iff η η').mp h0).symm
      rw [ite_eq_right hne0]
      ring
    calc ∑ η' ∈ G, lam η * lam η' * (if η + η' = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0)
        = lam η * lam η * (if η + η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) :=
          (Finset.sum_eq_single_of_mem η hη hzero1)
      _ = lam η * lam η * ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := by
          rw [ite_eq_left (by rw [pi_add_self])]
  have stepD : ∑ η ∈ G, lam η * lam η * ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
      = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) * ∑ η ∈ G, (lam η) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => by rw [pow_two]; ring
  have step2 : ∑ ξ ∈ Finset.univ, (∑ η ∈ G, lam η * (-1 : ℝ) ^ (natdot ξ η)) ^ 2
      = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) * ∑ η ∈ G, (lam η) ^ 2 := by
    rw [Finset.sum_congr rfl (fun ξ _ => expand ξ), stepB,
      Finset.sum_congr rfl (fun η hη => stepC1 η hη), stepD]
  rw [step1, step2]
  field_simp

/-! ### Часть XXIV, блок 3: обратная теорема Гросса (W >= 0 => характер) -/

set_option maxHeartbeats 2000000 in
/-- Обратная теорема Гросса (Theta29.MAIN): lam : G -> {±1}, lam 0 = 1, |G|² = |V|,
W >= 0 всюду (SN = 0) ==> lam — характер (-1)^{<ξ₀,·>}. -/
theorem wfun_nonneg_character (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℝ) (hlam0 : lam 0 = 1)
    (hpm1 : ∀ η ∈ G, lam η = 1 ∨ lam η = -1)
    (hGsq : ((G.card : ℕ) : ℝ) ^ 2 = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ))
    (hw : ∀ ξ : Fin n → ZMod 2, 0 ≤ wfunR G lam ξ) :
    ∃ ξ₀ : Fin n → ZMod 2, ∀ η ∈ G, lam η = (-1 : ℝ) ^ (natdot ξ₀ η) := by
  classical
  have hV0 : ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) ≠ 0 := by
    have h1 : 0 < Fintype.card (Fin n → ZMod 2) := Fintype.card_pos
    have h2 : (Fintype.card (Fin n → ZMod 2) : ℕ) ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr h2
  have hsum := wfunR_sum G hG0 hGadd lam hlam0
  have hsq1 : ∀ η ∈ G, (lam η) ^ 2 = 1 := by
    intro η hη
    rcases hpm1 η hη with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hparse := parseval_wfun G lam
  have hparse2 : ∑ ξ ∈ Finset.univ, (wfunR G lam ξ) ^ 2 = 1 / (G.card : ℝ) := by
    have h1 : ∑ η ∈ G, (lam η) ^ 2 = (G.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun η hη => by rw [hsq1 η hη]), Finset.sum_const]
      simp
    have h2 : (∑ η ∈ G, (lam η) ^ 2) / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
        = 1 / (G.card : ℝ) := by
      rw [h1]
      have hVval : ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
          = (G.card : ℝ) * (G.card : ℝ) := by
        rw [← pow_two]
        exact hGsq.symm
      rw [hVval]
      field_simp
    rw [hparse]
    exact h2
  have hPne : ∃ ξ : Fin n → ZMod 2, wfunR G lam ξ ≠ 0 := by
    by_contra hc
    push Not at hc
    have hzero : ∑ ξ ∈ Finset.univ, wfunR G lam ξ = 0 := by
      rw [Finset.sum_congr rfl (fun ξ _ => by rw [hc ξ]), Finset.sum_const_zero]
    exact absurd (hsum.symm.trans hzero) (by norm_num)
  obtain ⟨ξ₀, hx₀⟩ := hPne
  have hinv : ∀ η ∈ G, ∑ ζ ∈ Finset.univ, wfunR G lam ζ * (-1 : ℝ) ^ (natdot ζ η)
      = lam η := by
    intro η hη
    have hWopen : ∀ ζ : Fin n → ZMod 2, wfunR G lam ζ
        = (∑ η' ∈ G, lam η' * (-1 : ℝ) ^ (natdot ζ η'))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := fun _ => rfl
    have step1 : ∑ ζ ∈ Finset.univ, wfunR G lam ζ * (-1 : ℝ) ^ (natdot ζ η)
        = (∑ ζ ∈ Finset.univ, (∑ η' ∈ G, lam η' * (-1 : ℝ) ^ (natdot ζ η'))
            * (-1 : ℝ) ^ (natdot ζ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (fun ζ _ => by rw [hWopen ζ, div_mul_eq_mul_div])]
      rw [← Finset.sum_div]
    have step2 : ∀ ζ : Fin n → ZMod 2, (∑ η' ∈ G, lam η' * (-1 : ℝ) ^ (natdot ζ η'))
        * (-1 : ℝ) ^ (natdot ζ η)
        = ∑ η' ∈ G, lam η' * (-1 : ℝ) ^ (natdot ζ (η' + η)) := by
      intro ζ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [mul_assoc, ← pow_add,
        (powR_eq_of_mod2_eq _ _ (natdot_add_mod2 ζ η' η)).symm]
    have hstep3 : ∀ η' : Fin n → ZMod 2,
        ∑ ζ ∈ Finset.univ, lam η' * (-1 : ℝ) ^ (natdot ζ (η' + η))
        = lam η' * (if η' + η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) := by
      intro η'
      rw [← Finset.mul_sum, char_orthR]
    rw [step1, Finset.sum_congr rfl (fun ζ _ => step2 ζ), Finset.sum_comm,
      Finset.sum_congr rfl (fun η' _ => hstep3 η')]
    have hzero : ∀ η' ∈ G, η' ≠ η →
        lam η' * (if η' + η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) = 0 := by
      intro η' _ hne
      have hne0 : ¬ (η' + η = 0) := fun h0 => hne (pi_add_eq_zero_iff η' η |>.mp h0)
      rw [ite_eq_right hne0]
      ring
    have hsingle : ∑ η' ∈ G,
        lam η' * (if η' + η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0)
        = lam η * ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := by
      calc ∑ η' ∈ G, lam η' * (if η' + η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0)
          = lam η * (if η + η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) else 0) :=
            (Finset.sum_eq_single_of_mem η hη hzero)
        _ = lam η * ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ) := by
            rw [ite_eq_left (by rw [pi_add_self])]
    rw [hsingle]
    field_simp
  have key : ∀ η ∈ G, ∀ ζ : Fin n → ZMod 2, wfunR G lam ζ ≠ 0 →
      lam η = (-1 : ℝ) ^ (natdot ζ η) := by
    intro η hη ζ hx
    have hT : ∑ ζ' ∈ Finset.univ,
        wfunR G lam ζ' * (1 - lam η * (-1 : ℝ) ^ (natdot ζ' η)) = 0 := by
      have hterm : ∀ ζ' : Fin n → ZMod 2,
          wfunR G lam ζ' * (1 - lam η * (-1 : ℝ) ^ (natdot ζ' η))
          = wfunR G lam ζ' - lam η * (wfunR G lam ζ' * (-1 : ℝ) ^ (natdot ζ' η)) := by
        intro ζ'
        ring
      have expand : ∑ ζ' ∈ Finset.univ,
          wfunR G lam ζ' * (1 - lam η * (-1 : ℝ) ^ (natdot ζ' η))
          = ∑ ζ' ∈ Finset.univ, wfunR G lam ζ'
            - lam η * ∑ ζ' ∈ Finset.univ, wfunR G lam ζ' * (-1 : ℝ) ^ (natdot ζ' η) := by
        rw [Finset.sum_congr rfl (fun ζ' _ => hterm ζ'), Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      have h2 : lam η * lam η = 1 := by
        have hsq := hsq1 η hη
        rw [pow_two] at hsq
        exact hsq
      rw [expand, hinv η hη, h2, hsum]
      norm_num
    have hnonneg : ∀ ζ' ∈ Finset.univ,
        0 ≤ wfunR G lam ζ' * (1 - lam η * (-1 : ℝ) ^ (natdot ζ' η)) := by
      intro ζ' _
      have hsign : 0 ≤ 1 - lam η * (-1 : ℝ) ^ (natdot ζ' η) := by
        rcases hpm1 η hη with h | h
        · rw [h]
          rcases negOneR_pm1 (natdot ζ' η) with h1 | h1 <;> rw [h1] <;> norm_num
        · rw [h]
          rcases negOneR_pm1 (natdot ζ' η) with h1 | h1 <;> rw [h1] <;> norm_num
      exact mul_nonneg (hw ζ') hsign
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hT ζ (Finset.mem_univ _)
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h hx
    · rcases negOneR_pm1 (natdot ζ η) with h1 | h1
      · rw [h1] at h; rw [h1]; linarith
      · rw [h1] at h; rw [h1]; linarith
  exact ⟨ξ₀, fun η hη => key η hη ξ₀ hx₀⟩

/-! ### Часть XXIV, блок 4: SN-критерий (iff) -/

/-- Θ29.C (SN-критерий): SN = 0 ↔ lam — характер вида (-1)^{<ξ₀,·>}.
Контекстуальность (SN > 0) ⟺ фазовая функция — не характер. -/
theorem sn_zero_iff_character (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℝ) (hlam0 : lam 0 = 1)
    (hpm1 : ∀ η ∈ G, lam η = 1 ∨ lam η = -1)
    (hGsq : ((G.card : ℕ) : ℝ) ^ 2 = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)) :
    snFun G lam = 0 ↔ ∃ ξ₀ : Fin n → ZMod 2, ∀ η ∈ G, lam η = (-1 : ℝ) ^ (natdot ξ₀ η) := by
  constructor
  · intro hsn
    have hnn : ∀ ξ : Fin n → ZMod 2, 0 ≤ wfunR G lam ξ := by
      intro ξ
      have hnonneg : ∀ ζ ∈ Finset.univ, 0 ≤ max 0 (-wfunR G lam ζ) :=
        fun ζ _ => le_max_left 0 (-wfunR G lam ζ)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsn ξ (Finset.mem_univ _)
      have hle : -wfunR G lam ξ ≤ 0 := by
        by_cases hp : -wfunR G lam ξ ≤ 0
        · exact hp
        · exfalso
          have hpos : 0 < -wfunR G lam ξ := lt_of_not_ge hp
          rw [max_eq_right (le_of_lt hpos)] at hz
          rw [hz] at hpos
          norm_num at hpos
      linarith
    exact wfun_nonneg_character G hG0 hGadd lam hlam0 hpm1 hGsq hnn
  · rintro ⟨ξ₀, hchar⟩
    have hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b := by
      intro a ha b hb
      rw [hchar a ha, hchar b hb, ← neg_one_pow_natdot_add]
      rw [hchar (a + b) (hGadd a ha b hb)]
    have hpt : ∀ ξ, wfunR G lam ξ = 0 ∨ wfunR G lam ξ = 1 / (G.card : ℝ) := by
      intro ξ
      have hlam0' : (fun η => (lam η : ℂ)) 0 = 1 := by
        show (lam 0 : ℂ) = 1
        rw [hlam0]
        norm_num
      have hlmul' : ∀ a ∈ G, ∀ b ∈ G, (fun η => (lam η : ℂ)) (a + b)
          = (fun η => (lam η : ℂ)) a * (fun η => (lam η : ℂ)) b := by
        intro a ha b hb
        show (lam (a + b) : ℂ) = (lam a : ℂ) * (lam b : ℂ)
        rw [hlmul a ha b hb, Complex.ofReal_mul]
      have h := wfun_pointwise G hG0 hGadd (fun η => (lam η : ℂ)) hlam0' hlmul' hGsq ξ
      rcases h with h | h
      · left
        have h2 := wfunR_eq_wfun G lam ξ
        rw [h] at h2
        exact Complex.ofReal_injective (h2.trans Complex.ofReal_zero.symm)
      · right
        have h2 := wfunR_eq_wfun G lam ξ
        rw [h] at h2
        exact Complex.ofReal_injective h2
    have hcardpos : 0 < (G.card : ℝ) := by
      have h1 : 0 < G.card := Finset.card_pos.mpr ⟨0, hG0⟩
      exact Nat.cast_pos.mpr h1
    unfold snFun
    refine Finset.sum_eq_zero (fun ξ _ => ?_)
    rcases hpt ξ with h | h
    · rw [h]; norm_num
    · rw [h]
      have hpos : 0 < 1 / (G.card : ℝ) := div_pos one_pos hcardpos
      rw [max_eq_left (neg_nonpos.mpr (le_of_lt hpos))]

end PartXXIV
