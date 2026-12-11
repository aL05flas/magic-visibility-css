/-! ## Часть XVII: раунд 22 — полный точный L3-критерий: стабилизерность ρ_R ⟺ (S_Q)

Контекст C37/C39: критерий (S_R) («pc(a&δ&v_low) ≡ 0 mod 4») достаточен, но не необходим —
113 расхождений. Здесь замыкается iff. Паули излучения: P(u,w) = Z^w X^u,
  ⟨x|P(u,w)|y⟩ = i^{uw}·(−1)^{w·y}·[x = y+u],  i^{uw} = ω^{2·uw}.
Матричный элемент ⟨P(u,w)⟩ = Tr(P(u,w)·ρ_R) называется radExp. Носитель ρ_R живёт на
разностях из D = LowSub K (Θ17.1): при u ∉ LowSub K все ⟨P(u,w)⟩ = 0. При u ∈ LowSub K
(Θ17.2): ⟨P(u,w)⟩ = ω^{2·uw}·(|ker|/|K|)·Σ_{a∈im}(−1)^{w·a}·W_u(a) — косплект с
квадратично-знаковой фазой Θ16.2. Отсюда (Θ17.3) главный iff раунда:
  StabR v K ⟺ QuadCrit v K,
где StabR — стабилизерность ρ_R (|⟨P(u,w)⟩| ∈ {0,1} для всех Паули — точный критерий
чистого стабилизерного состояния), а QuadCrit — квадратично-знаковый критерий (S_Q):
  ∀ u ∈ LowSub K, ∀ w: |Σ_{a∈im}(−1)^{w·a}·W_u(a)| ∈ {0, |im|}
(гауссова дихотомия косплекта). Наконец (Θ17.4/Θ17.5): (S_R) ⟹ (S_Q) ⟹ StabR —
первый Lean-доказанный критерий достаточности (S_R) для L3: при (S_R) фаза сдвига
W_u(a) = ω^{pc(u&v_low)} постоянна по a (6·pc(a&u&v_low) ≡ 0 mod 8), и (S_Q) сводится
к дихотомии скрученного характера Θ13.1 (lam ≡ 1): сумма знаков по подгруппе im равна
|im| или 0.
-/

/-! ### Часть XVII, блок 1: операторы Паули излучения и их средние -/

/-- Матричный элемент ⟨x|P(u,w)|y⟩ оператора Паули P(u,w) = Z^w X^u:
i^{uw}·(−1)^{w·y}·[x = y+u], где i^{uw} = ω^{2·uw}. -/
noncomputable def radPauliElt {r : ℕ} (u w x y : Fin r → ZMod 2) : ℂ :=
  if x = y + u then omegaC ^ (2 * natdot u w) * (-1 : ℂ) ^ (natdot w y) else 0

/-- ⟨P(u,w)⟩ = Tr(P(u,w)·ρ_R) — среднее Паули по излучению. -/
noncomputable def radExp {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) : ℂ :=
  ∑ x, ∑ y, radPauliElt u w x y * rhoR v K y x

/-- Квадратично-знаковый косплект: Σ_{a∈im}(−1)^{w·a}·W_u(a). -/
noncomputable def cospecSum {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) : ℂ :=
  ∑ a ∈ RadImFin K, (-1 : ℂ) ^ (natdot w a) * Wdelta v a u

/-- (S_R) — критерий раунда 19 (C37): pc(a&δ&v_low) ≡ 0 (mod 4) для всех δ ∈ низ,
a ∈ im (случай δ = 0 автоматичен). -/
def SRCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) : Prop :=
  ∀ u ∈ LowSub K, ∀ a ∈ RadImFin K, natdot3 (vR v) a u % 4 = 0

/-- Стабилизерность ρ_R: |⟨P(u,w)⟩| ∈ {0,1} для всех Паули излучения — точный критерий
чистого стабилизерного состояния (модули коэффициентов разложения по базису Паули). -/
def StabR {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) : Prop :=
  ∀ u w : Fin r → ZMod 2, radExp v K u w * (starRingEnd ℂ) (radExp v K u w) = 0
    ∨ radExp v K u w * (starRingEnd ℂ) (radExp v K u w) = 1

/-- (S_Q) — квадратично-знаковый критерий: гауссова дихотомия косплекта
|Σ_{a∈im}(−1)^{w·a}·W_u(a)| ∈ {0, |im|}. -/
def QuadCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) : Prop :=
  ∀ u ∈ LowSub K, ∀ w : Fin r → ZMod 2,
    cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w) = 0
    ∨ cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w) = (((RadImFin K).card : ℂ) ^ 2)

/-! ### Часть XVII, блок 2: вспомогательные леммы об образе -/

lemma mem_RadImFin_iff_RadSub {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (a : Fin r → ZMod 2) : a ∈ RadImFin K ↔ a ∈ RadSub K := by
  rw [mem_RadImFin, mem_RadSub]

lemma radImFin_add_mem {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a b : Fin r → ZMod 2} (ha : a ∈ RadImFin K) (hb : b ∈ RadImFin K) :
    a + b ∈ RadImFin K := by
  rw [mem_RadImFin_iff_RadSub]
  exact Submodule.add_mem _ ((mem_RadImFin_iff_RadSub K a).mp ha)
    ((mem_RadImFin_iff_RadSub K b).mp hb)

lemma lowSub_mem_radImFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {u : Fin r → ZMod 2} (hlow : u ∈ LowSub K) : u ∈ RadImFin K :=
  (mem_RadImFin K).mpr ⟨0, (mem_LowSub K u).mp hlow⟩

lemma radImFin_card_pos {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    0 < (RadImFin K).card :=
  Finset.card_pos.mpr ⟨0, (mem_RadImFin K).mpr ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩⟩

lemma fiberKer_card_pos {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    0 < (FiberKer K).card :=
  Finset.card_pos.mpr ⟨0, (mem_FiberKer K).mpr (by rw [vecOf_00]; exact K.zero_mem)⟩

/-- Nat-форма |K| = |im|·|ker| (мост от card_K_eq/Kset_card). -/
lemma Kset_card_eq {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    (Kset K).card = (RadImFin K).card * (FiberKer K).card := by
  refine Nat.cast_injective (R := ℝ) ?_
  rw [Nat.cast_mul, ← Kset_card K, card_K_eq K, Nat.cast_mul]

/-- Коэффициент ρ_R: |ker|/|K| = 1/|im|. -/
lemma radCoeff_eq {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    ((FiberKer K).card : ℂ) / ((Kset K).card : ℂ) = (1 : ℂ) / ((RadImFin K).card : ℂ) := by
  have him : ((RadImFin K).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := radImFin_card_pos K; omega)
  have hker : ((FiberKer K).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := fiberKer_card_pos K; omega)
  rw [Kset_card_eq K, Nat.cast_mul]
  field_simp [him, hker]

/-- ω^k·conj(ω^k) = 1 в форме ω^k·ω^{7k} (мост для критериев Θ17.3/Θ17.4). -/
lemma omegaC_mul_pow7 (k : ℕ) : omegaC ^ k * omegaC ^ (7 * k) = 1 := by
  rw [← pow_add]
  rw [omega_congr (show (k + 7 * k) % 8 = (0 : ℕ) % 8 by omega)]
  rw [pow_zero]

/-! ### Часть XVII, блок 3: редукция ⟨P⟩ к косплекту (Θ17.1/Θ17.2) -/

/-- Точная форма ρ_R[y, y+u] при u ∈ LowSub K: носитель ρ_R на разностях из D. -/
lemma rhoR_shift_lowSub {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u y : Fin r → ZMod 2)
    (hlow : u ∈ LowSub K) :
    rhoR v K y (y + u)
      = if y ∈ RadImFin K then (1 : ℂ) / ((RadImFin K).card : ℂ) * Wdelta v y u else 0 := by
  classical
  by_cases hy : y ∈ RadImFin K
  · simp only [hy, ite_true]
    rw [rhoR_shift_phase v K y u hy (radImFin_add_mem K hy
      (lowSub_mem_radImFin K hlow)) hlow, radCoeff_eq K]
    rfl
  · simp only [hy, ite_false]
    rw [rhoR_closed v K y (y + u)]
    split
    · next hcond => exact absurd hcond.1 hy
    · next hcond => rfl

/-- Θ17.1: при u ∉ LowSub K все средние Паули по излучению равны 0 — носитель ρ_R
живёт на разностях из D = LowSub K. -/
theorem radExp_zero_of_notMem_lowSub {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hu : u ∉ LowSub K) : radExp v K u w = 0 := by
  classical
  unfold radExp
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rcases eq_or_ne x (y + u) with hx | hx
  · subst hx
    simp only [radPauliElt, ite_true]
    rw [rhoR_closed v K y (y + u)]
    split
    · next hcond =>
        have hz : vecOf (0 : Fin m → ZMod 2) u ∈ K := by
          have hy2 : y + (y + u) = u := by rw [← add_assoc, pi_add_self, zero_add]
          rw [← hy2]
          exact hcond.2.2
        exact absurd ((mem_LowSub K u).mpr hz) hu
    · next hcond => simp
  · simp only [radPauliElt, hx, ite_false, zero_mul]

/-- Θ17.2: редукция ⟨P⟩ к квадратично-знаковому косплекту: при u ∈ LowSub K
⟨P(u,w)⟩ = ω^{2·uw}·(|ker|/|K|)·Σ_{a∈im}(−1)^{w·a}·W_u(a). -/
theorem radExp_eq_cospec {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hlow : u ∈ LowSub K) :
    radExp v K u w
      = omegaC ^ (2 * natdot u w)
        * ((1 : ℂ) / ((RadImFin K).card : ℂ) * cospecSum v K u w) := by
  classical
  have hstep : ∀ y : Fin r → ZMod 2, (∑ x, radPauliElt u w x y * rhoR v K y x)
      = omegaC ^ (2 * natdot u w) * (-1 : ℂ) ^ (natdot w y) * rhoR v K y (y + u) := by
    intro y
    have hmain : (∑ x : Fin r → ZMod 2, radPauliElt u w x y * rhoR v K y x)
        = radPauliElt u w (y + u) y * rhoR v K y (y + u) :=
      Finset.sum_eq_single (y + u)
        (fun x _ hx => by simp only [radPauliElt, hx, ite_false, zero_mul])
        (fun hc => absurd (Finset.mem_univ _) hc)
    rw [hmain]
    simp only [radPauliElt, ite_true]
  have hnorm : ∀ y : Fin r → ZMod 2,
      (omegaC ^ (2 * natdot u w) * (-1 : ℂ) ^ (natdot w y)
        * (if y ∈ RadImFin K then (1 : ℂ) / ((RadImFin K).card : ℂ) * Wdelta v y u else 0))
      = if y ∈ RadImFin K then
          omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * ((-1 : ℂ) ^ (natdot w y) * Wdelta v y u))
        else 0 := by
    intro y
    by_cases hy : y ∈ RadImFin K
    · simp only [hy, ite_true]; ring
    · simp only [hy, ite_false, mul_zero]
  have hconv : (∑ y : Fin r → ZMod 2, (if y ∈ RadImFin K then
          omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * ((-1 : ℂ) ^ (natdot w y) * Wdelta v y u))
        else (0 : ℂ)))
      = omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
        * ∑ a ∈ RadImFin K, (-1 : ℂ) ^ (natdot w a) * Wdelta v a u) := by
    have h1 : (∑ a ∈ RadImFin K, (if a ∈ RadImFin K then
          omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * ((-1 : ℂ) ^ (natdot w a) * Wdelta v a u))
        else (0 : ℂ)))
        = ∑ a ∈ RadImFin K, omegaC ^ (2 * natdot u w)
          * (((1 : ℂ) / ((RadImFin K).card : ℂ)) * ((-1 : ℂ) ^ (natdot w a) * Wdelta v a u)) :=
      Finset.sum_congr rfl fun a ha => by simp only [ha, ite_true]
    have hsub : ∀ x : Fin r → ZMod 2, x ∈ Finset.univ → x ∉ RadImFin K →
        ((if x ∈ RadImFin K then
          omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * ((-1 : ℂ) ^ (natdot w x) * Wdelta v x u))
        else (0 : ℂ)) = 0) := by
      intro x _ hx
      simp only [hx, ite_false]
    have h2 : (∑ a ∈ RadImFin K, (if a ∈ RadImFin K then
          omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * ((-1 : ℂ) ^ (natdot w a) * Wdelta v a u))
        else (0 : ℂ)))
        = ∑ y : Fin r → ZMod 2, (if y ∈ RadImFin K then
          omegaC ^ (2 * natdot u w) * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * ((-1 : ℂ) ^ (natdot w y) * Wdelta v y u))
        else (0 : ℂ)) :=
      Finset.sum_subset (Finset.subset_univ _) hsub
    rw [← h2, h1]
    rw [Finset.mul_sum, Finset.mul_sum]
  unfold radExp cospecSum
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun y _ => hstep y)]
  rw [Finset.sum_congr rfl (fun y _ => by rw [rhoR_shift_lowSub v K u y hlow])]
  rw [Finset.sum_congr rfl (fun y _ => hnorm y)]
  rw [hconv]

/-! ### Часть XVII, блок 4: iff-критерий StabR ⟺ (S_Q) -/

/-- Θ17.3 (главный iff раунда): стабилизерность ρ_R ⟺ квадратично-знаковый критерий (S_Q).
Полный точный L3 на языке Θ16.2: коэффициенты Паули ρ_R — это (масштабированный на
ω^{2·uw}/|im|) квадратично-знаковый косплект. -/
theorem stabR_iff_quadCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) : StabR v K ↔ QuadCrit v K := by
  classical
  have hA1 : ∀ k : ℕ, omegaC ^ k * (starRingEnd ℂ) (omegaC ^ k) = 1 := fun k => by
    rw [conj_omega_pow]
    exact omegaC_mul_pow7 k
  have hne : ((RadImFin K).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := radImFin_card_pos K; omega)
  have hB : ((1 : ℂ) / ((RadImFin K).card : ℂ)) ≠ 0 := div_ne_zero one_ne_zero hne
  have hconjB : (starRingEnd ℂ) ((1 : ℂ) / ((RadImFin K).card : ℂ))
      = (1 : ℂ) / ((RadImFin K).card : ℂ) := by
    rw [map_div₀, map_one, map_natCast]
  have hBB : ((1 : ℂ) / ((RadImFin K).card : ℂ)) * ((1 : ℂ) / ((RadImFin K).card : ℂ))
      * (((RadImFin K).card : ℂ) ^ 2) = 1 := by
    rw [pow_two, mul_mul_mul_comm, div_mul_cancel₀ _ hne, one_mul]
  have hexp : ∀ (u w : Fin r → ZMod 2), u ∈ LowSub K →
      radExp v K u w * (starRingEnd ℂ) (radExp v K u w)
        = (omegaC ^ (2 * natdot u w) * (starRingEnd ℂ) (omegaC ^ (2 * natdot u w)))
          * (((1 : ℂ) / ((RadImFin K).card : ℂ))
            * (starRingEnd ℂ) ((1 : ℂ) / ((RadImFin K).card : ℂ)))
          * (cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w)) := by
    intro u w hu
    rw [radExp_eq_cospec v K u w hu, map_mul, map_mul, conj_omega_pow, map_div₀, map_one,
      map_natCast]
    ring
  constructor
  · intro hstab u hu w
    rcases hstab u w with h0 | h1
    · left
      rw [hexp u w hu, hA1, one_mul, hconjB] at h0
      rcases mul_eq_zero.mp h0 with hc | hs
      · exact absurd hc (mul_ne_zero hB hB)
      · exact hs
    · right
      rw [hexp u w hu, hA1, one_mul, hconjB] at h1
      exact mul_left_cancel₀ (mul_ne_zero hB hB) (by rw [h1, hBB])
  · intro hquad u w
    by_cases hu : u ∈ LowSub K
    · rcases hquad u hu w with hN0 | hN1
      · left; rw [hexp u w hu, hA1, one_mul, hconjB, hN0, mul_zero]
      · right; rw [hexp u w hu, hA1, one_mul, hconjB, hN1]; exact hBB
    · left; rw [radExp_zero_of_notMem_lowSub v K u w hu, map_zero, zero_mul]

/-! ### Часть XVII, блок 5: (S_R) ⟹ (S_Q) ⟹ StabR -/

/-- Θ17.0: дихотомия знаковой суммы по образу (следствие Θ13.1 при lam ≡ 1). -/
theorem charSum_dichotomy {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (w : Fin r → ZMod 2) :
    (∑ a ∈ RadImFin K, (-1 : ℂ) ^ (natdot w a) = ((RadImFin K).card : ℂ))
      ∨ (∑ a ∈ RadImFin K, (-1 : ℂ) ^ (natdot w a) = 0) := by
  have hadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  rcases twchar_sum_dichotomy (RadImFin K) hadd (fun _ => (1 : ℂ)) rfl
      (fun _ _ _ _ => by simp) w with h | h
  · left; simpa only [one_mul] using h
  · right; simpa only [one_mul] using h

/-- Θ17.4: (S_R) ⟹ (S_Q) — первый Lean-критерий достаточности (S_R) для L3.
При (S_R) фаза сдвига W_u(a) = ω^{pc(u&v_low)} постоянна по a ∈ im
(6·pc(a&u&v_low) ≡ 0 mod 8), и (S_Q) сводится к дихотомии Θ17.0. -/
theorem quadCrit_of_SRCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (hS : SRCrit v K) : QuadCrit v K := by
  classical
  intro u hu w
  have hW : ∀ a ∈ RadImFin K, Wdelta v a u = omegaC ^ (natdot (vR v) u % 8) := by
    intro a ha
    unfold Wdelta
    refine omega_congr ?_
    have h4 := hS u hu a ha
    obtain ⟨k, hk⟩ : ∃ k : ℕ, natdot3 (vR v) a u = 4 * k :=
      ⟨natdot3 (vR v) a u / 4, by omega⟩
    omega
  have hzeta1 : omegaC ^ (natdot (vR v) u % 8) * omegaC ^ (7 * (natdot (vR v) u % 8)) = 1 :=
    omegaC_mul_pow7 (natdot (vR v) u % 8)
  have hz : ∀ a ∈ RadImFin K, (-1 : ℂ) ^ (natdot w a) * Wdelta v a u
      = omegaC ^ (natdot (vR v) u % 8) * (-1 : ℂ) ^ (natdot w a) := by
    intro a ha
    rw [hW a ha, mul_comm]
  unfold cospecSum
  rcases charSum_dichotomy K w with h1 | h1
  · right
    rw [Finset.sum_congr rfl (fun a ha => hz a ha), ← Finset.mul_sum, h1]
    rw [map_mul, conj_omega_pow, map_natCast, mul_mul_mul_comm, hzeta1, one_mul, pow_two]
  · left
    rw [Finset.sum_congr rfl (fun a ha => hz a ha), ← Finset.mul_sum, h1]
    rw [mul_zero, map_zero, mul_zero]

/-- Θ17.5 (MAIN): (S_R) ⟹ StabR — (S_R) достаточен для стабилизерности ρ_R (закон L3). -/
theorem stabR_of_SRCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (hS : SRCrit v K) : StabR v K :=
  (stabR_iff_quadCrit v K).mpr (quadCrit_of_SRCrit v K hS)
