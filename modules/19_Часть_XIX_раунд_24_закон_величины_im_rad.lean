/-! ## Часть XIX: раунд 24 — закон величины |Σ|² = |im|·|rad β| (C42)

Косплект: cospecSum = ω^{pc(u&v_low)}·S, S = Σ_{a∈im} q_w(a). Закон величины:
S·conj S = |im|·Σ_{x∈rad β} conj q_w(x), где rad β = {x ∈ im : pc4(a,x) чётен
для всех a ∈ im}, pc4(a,x) = Σ_i (v·u·a·x) — 4-кратная форма (полярная форма
β(a,x) = 2·pc4(a,x), Θ18.2). Следствия (дихотомия): S = 0 ∨ |S|² = |im|·|rad β|;
S ≠ 0 ⟺ q_w ≡ 1 на rad β (механизм нуля — сдвиг на радикальный x с q_w(x) ≠ 1).
Включает Θ18.4 как случай rad β = im (pc₃-линейность) и уточняет механизм нуля
Θ18.5 (радикал с фазой q_w = −1 ⟹ q_w(x) ≠ 1).
-/

/-! ### Часть XIX, блок 0: 4-кратная форма pc4 и ℕ-инфраструктура -/

/-- 4-кратная форма: pc4(a,x) = Σ_i (v i).val·(u i).val·(a i).val·(x i).val —
половина полярной формы β(a,x) = 2·pc4(a,x) (Θ18.2). -/
def pc4 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a x : Fin r → ZMod 2) : ℕ :=
  ∑ i, (vR v i).val * (u i).val * (a i).val * (x i).val

/-- Аддитивность pc4 по третьему слоту (поточечно: ptmul с c = c_i·(x i).val). -/
lemma pc4_add_left {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a b x : Fin r → ZMod 2) :
    pc4 v u (a + b) x
      + 2 * (∑ i, (vR v i).val * (u i).val * (a i).val * (b i).val * (x i).val)
      = pc4 v u a x + pc4 v u b x := by
  unfold pc4
  simp only [Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ptmul ((vR v i).val * (u i).val * (x i).val) (a i) (b i)

/-- Аддитивность pc4 по четвёртому слоту (поточечно: ptmul с c = c_i·(a i).val). -/
lemma pc4_add_right {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u x a b : Fin r → ZMod 2) :
    pc4 v u x (a + b)
      + 2 * (∑ i, (vR v i).val * (u i).val * (x i).val * (a i).val * (b i).val)
      = pc4 v u x a + pc4 v u x b := by
  unfold pc4
  simp only [Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ptmul ((vR v i).val * (u i).val * (x i).val) (a i) (b i)

/-- pc4 с нулевым третьим слотом. -/
lemma pc4_zero_left {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u x : Fin r → ZMod 2) :
    pc4 v u 0 x = 0 := by
  unfold pc4
  exact Finset.sum_eq_zero fun i => by simp

/-- pc4 с нулевым четвёртым слотом. -/
lemma pc4_zero_right {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a : Fin r → ZMod 2) :
    pc4 v u a 0 = 0 := by
  unfold pc4
  exact Finset.sum_eq_zero fun i => by simp

/-- ω^{4t} = (−1)^t: фактор Θ18.2 веществен (±1). -/
lemma omegaC_pow4 (t : ℕ) : omegaC ^ ((4 * t) % 8) = (-1 : ℂ) ^ (t % 2) := by
  have h : (4 * t) % 8 = 4 * (t % 2) := by omega
  rw [h, pow_mul, omega4]

/-- ω^{4t} вещественно: сопряжение не меняет. -/
lemma conj_omegaC_pow4 (t : ℕ) :
    (starRingEnd ℂ) (omegaC ^ ((4 * t) % 8)) = omegaC ^ ((4 * t) % 8) := by
  have h1 : (starRingEnd ℂ) (-(1 : ℂ)) = -(1 : ℂ) := by rw [map_neg, map_one]
  rw [omegaC_pow4, map_pow, h1]

/-! ### Часть XIX, блок 1: бихарактер bichar и qchar-сопряжение -/

/-- Бихарактер: bichar(a,x) = (−1)^{pc4(a,x)} — вещественный множитель Θ18.2. -/
def bichar {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a x : Fin r → ZMod 2) : ℂ :=
  (-1 : ℂ) ^ (pc4 v u a x)

/-- Бихарактер с нулевым первым аргументом. -/
lemma bichar_zero_left {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u x : Fin r → ZMod 2) :
    bichar v u 0 x = 1 := by
  unfold bichar
  rw [pc4_zero_left, pow_zero]

/-- Мультипликативность бихарактера по первому аргументу. -/
lemma bichar_add_left {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a b x : Fin r → ZMod 2) :
    bichar v u (a + b) x = bichar v u a x * bichar v u b x := by
  unfold bichar
  have h := pc4_add_left v u a b x
  have hmod : pc4 v u (a + b) x % 2 = (pc4 v u a x + pc4 v u b x) % 2 := by omega
  rw [neg_one_pow_mod2, hmod, (neg_one_pow_mod2 (pc4 v u a x + pc4 v u b x)).symm, pow_add]

/-- qchar вещественен по модулю: q·conj q = 1. -/
lemma qchar_conj_self {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) :
    qchar v u w a * (starRingEnd ℂ) (qchar v u w a) = 1 := by
  unfold qchar
  exact omega_gabs _

/-- Θ19.1 (ключевое поточечное тождество): q(a)·conj q(a+x) = conj q(x)·bichar(a,x).
Из Θ18.2: фактор ω^{2D} = ω^{4·pc4} веществен; q(a)·conj q(a) = 1. -/
lemma qchar_conj_add {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a x : Fin r → ZMod 2) :
    qchar v u w a * (starRingEnd ℂ) (qchar v u w (a + x))
      = (starRingEnd ℂ) (qchar v u w x) * bichar v u a x := by
  have hD : (2 * (natdot3 (vR v) a u + natdot3 (vR v) x u
      - natdot3 (vR v) (a + x) u)) % 8 = (4 * pc4 v u a x) % 8 := by
    have h := natdot3_add2 (vR v) a x u
    unfold pc4
    omega
  have h1 : (starRingEnd ℂ) (qchar v u w (a + x))
      = (starRingEnd ℂ) (qchar v u w a) * (starRingEnd ℂ) (qchar v u w x)
        * (starRingEnd ℂ) (omegaC ^ ((4 * pc4 v u a x) % 8)) := by
    rw [qchar_add_polar v u w a x, map_mul, map_mul, hD]
  rw [h1]
  unfold bichar
  rw [neg_one_pow_mod2 (pc4 v u a x), ← omegaC_pow4]
  simp only [conj_omegaC_pow4]
  linear_combination (qchar_conj_self v u w a)
    * ((starRingEnd ℂ) (qchar v u w x) * omegaC ^ ((4 * pc4 v u a x) % 8))

/-! ### Часть XIX, блок 2: радикал rad β и мультипликативность qchar на нём -/

/-- Радикал полярной формы β на образе: rad β = {x ∈ im : pc4(a,x) чётен ∀ a ∈ im}. -/
def radBetaFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    Finset (Fin r → ZMod 2) :=
  (RadImFin K).filter (fun x => ∀ a ∈ RadImFin K, pc4 v u a x % 2 = 0)

/-- Членство в rad β. -/
lemma mem_radBetaFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u x : Fin r → ZMod 2) :
    x ∈ radBetaFin v K u ↔ x ∈ RadImFin K ∧ ∀ a ∈ RadImFin K, pc4 v u a x % 2 = 0 := by
  unfold radBetaFin
  exact Finset.mem_filter

/-- Нуль лежит в rad β. -/
lemma zero_mem_radBetaFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    0 ∈ radBetaFin v K u := by
  refine Finset.mem_filter.mpr
    ⟨(mem_RadImFin K).mpr ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩, fun a _ => ?_⟩
  rw [pc4_zero_right]

/-- rad β — подгруппа im (замкнутость относительно сложения). -/
lemma radBetaFin_add_mem {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {x y : Fin r → ZMod 2} (hx : x ∈ radBetaFin v K u) (hy : y ∈ radBetaFin v K u) :
    x + y ∈ radBetaFin v K u := by
  refine Finset.mem_filter.mpr ⟨radImFin_add_mem K (Finset.mem_filter.mp hx).1
    (Finset.mem_filter.mp hy).1, fun a ha => ?_⟩
  have h1 := pc4_add_right v u a x y
  have h2 := (Finset.mem_filter.mp hx).2 a ha
  have h3 := (Finset.mem_filter.mp hy).2 a ha
  unfold pc4 at h1 h2 h3 ⊢
  omega

/-- Θ19.2: x ∈ rad β ⟹ q_w мультипликативен со сдвигом на x:
q_w(a+x) = q_w(a)·q_w(x) (фактор Θ18.2 = (−1)^{pc4(a,x)} = 1). -/
lemma qchar_mul_of_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    {x : Fin r → ZMod 2} (hxr : x ∈ radBetaFin v K u) {a : Fin r → ZMod 2}
    (ha : a ∈ RadImFin K) :
    qchar v u w (a + x) = qchar v u w a * qchar v u w x := by
  have hz : (2 * (natdot3 (vR v) a u + natdot3 (vR v) x u
      - natdot3 (vR v) (a + x) u)) % 8 = 0 := by
    have h2 := natdot3_add2 (vR v) a x u
    have he := (Finset.mem_filter.mp hxr).2 a ha
    unfold pc4 at he
    omega
  rw [qchar_add_polar v u w a x, hz, pow_zero, mul_one]

/-! ### Часть XIX, блок 3: закон величины Θ19.MAIN -/

/-- Θ19.MAIN (закон величины, C42): S·conj S = |im|·Σ_{x∈rad β} conj q_w(x),
где S = Σ_{a∈im} q_w(a). В частности (блок 4) S = 0 ∨ |S|² = |im|·|rad β|. -/
theorem cospecSum_qchar_sq_radical {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    (∑ a ∈ RadImFin K, qchar v u w a) * (starRingEnd ℂ) (∑ a ∈ RadImFin K, qchar v u w a)
      = ((RadImFin K).card : ℂ)
        * ∑ x ∈ radBetaFin v K u, (starRingEnd ℂ) (qchar v u w x) := by
  classical
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  -- сдвиг на a ∈ im — биекция im → im
  have hreindex : ∀ a ∈ RadImFin K, ∑ x ∈ RadImFin K,
      (starRingEnd ℂ) (qchar v u w (a + x))
      = ∑ x ∈ RadImFin K, (starRingEnd ℂ) (qchar v u w x) := by
    intro a ha
    refine Finset.sum_nbij (fun x => a + x) (fun x hx => hGadd a ha x hx) ?_ ?_
      (fun x _ => rfl)
    · intro x _ y _ hxy
      exact add_left_cancel hxy
    · intro y hy
      refine ⟨a + y, hGadd a ha y hy, ?_⟩
      show a + (a + y) = y
      rw [← add_assoc, pi_add_self, zero_add]
  -- ключ: q(a)·conj S = Σ_x conj q(x)·bichar(a,x)
  have hkey : ∀ a ∈ RadImFin K, qchar v u w a
      * ∑ x ∈ RadImFin K, (starRingEnd ℂ) (qchar v u w x)
      = ∑ x ∈ RadImFin K, (starRingEnd ℂ) (qchar v u w x) * bichar v u a x := by
    intro a ha
    rw [← hreindex a ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => qchar_conj_add v u w a x
  -- перестановка двойной суммы
  have hswapped : (∑ a ∈ RadImFin K, qchar v u w a)
      * (starRingEnd ℂ) (∑ a ∈ RadImFin K, qchar v u w a)
      = ∑ x ∈ RadImFin K, (starRingEnd ℂ) (qchar v u w x)
        * ∑ a ∈ RadImFin K, bichar v u a x := by
    rw [map_sum (starRingEnd ℂ) (fun a => qchar v u w a) (RadImFin K), Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun a ha => hkey a ha)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  -- внутренняя сумма: |im| на rad β, 0 вне rad β
  have hzero : ∀ x ∈ RadImFin K, x ∉ radBetaFin v K u →
      ∑ a ∈ RadImFin K, bichar v u a x = 0 := by
    intro x hx hxr
    have hnpred : ¬ ∀ a ∈ RadImFin K, pc4 v u a x % 2 = 0 :=
      fun hp => hxr (Finset.mem_filter.mpr ⟨hx, hp⟩)
    push Not at hnpred
    obtain ⟨a₀, ha₀G, hodd⟩ := hnpred
    have hb₀ : bichar v u a₀ x = -1 := by
      unfold bichar
      have h1 : pc4 v u a₀ x % 2 = 1 := by omega
      rw [neg_one_pow_mod2, h1, pow_one]
    have hre : ∑ a ∈ RadImFin K, bichar v u a x
        = ∑ a ∈ RadImFin K, bichar v u (a₀ + a) x := by
      refine (Finset.sum_nbij (fun a => a₀ + a) (fun a ha => hGadd a₀ ha₀G a ha) ?_ ?_
        (fun a _ => rfl)).symm
      · intro p _ q _ hpq
        exact add_left_cancel hpq
      · intro y hy
        refine ⟨a₀ + y, hGadd a₀ ha₀G y hy, ?_⟩
        show a₀ + (a₀ + y) = y
        rw [← add_assoc, pi_add_self, zero_add]
    have hneg : ∀ a ∈ RadImFin K, bichar v u (a₀ + a) x = -(bichar v u a x) := by
      intro a ha
      rw [bichar_add_left, hb₀, neg_one_mul]
    have hchi : ∑ a ∈ RadImFin K, bichar v u a x
        = -∑ a ∈ RadImFin K, bichar v u a x := by
      calc ∑ a ∈ RadImFin K, bichar v u a x
          = ∑ a ∈ RadImFin K, bichar v u (a₀ + a) x := hre
        _ = ∑ a ∈ RadImFin K, -(bichar v u a x) :=
              Finset.sum_congr rfl fun a ha => hneg a ha
        _ = -∑ a ∈ RadImFin K, bichar v u a x := by rw [Finset.sum_neg_distrib]
    have h2 : (∑ a ∈ RadImFin K, bichar v u a x)
        + (-(∑ a ∈ RadImFin K, bichar v u a x)) = 0 := add_neg_cancel _
    rw [← hchi] at h2
    have h3 : (∑ a ∈ RadImFin K, bichar v u a x) * 2 = 0 := by
      rw [mul_two]; exact h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (by norm_num)
  have hone : ∀ x ∈ RadImFin K, x ∈ radBetaFin v K u →
      ∑ a ∈ RadImFin K, bichar v u a x = ((RadImFin K).card : ℂ) := by
    intro x hx hxr
    have hsum : ∑ a ∈ RadImFin K, bichar v u a x = ∑ a ∈ RadImFin K, (1 : ℂ) :=
      Finset.sum_congr rfl fun a ha => by
        unfold bichar
        have h1 : pc4 v u a x % 2 = 0 := (Finset.mem_filter.mp hxr).2 a ha
        rw [neg_one_pow_mod2, h1, pow_zero]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- финальная сборка
  calc (∑ a ∈ RadImFin K, qchar v u w a)
        * (starRingEnd ℂ) (∑ a ∈ RadImFin K, qchar v u w a)
      = ∑ x ∈ RadImFin K, (starRingEnd ℂ) (qchar v u w x)
          * ∑ a ∈ RadImFin K, bichar v u a x := hswapped
    _ = ((RadImFin K).card : ℂ)
          * ∑ x ∈ radBetaFin v K u, (starRingEnd ℂ) (qchar v u w x) := by
        unfold radBetaFin
        rw [← Finset.sum_subset (Finset.filter_subset _ _)
          (fun x hxG hxr => by rw [hzero x hxG hxr, mul_zero])]
        rw [Finset.sum_congr rfl (fun x hx => by
          have hxG : x ∈ RadImFin K :=
            Finset.mem_of_subset (Finset.filter_subset _ _) hx
          rw [hone x hxG hx])]
        rw [← Finset.sum_mul, mul_comm]

/-! ### Часть XIX, блок 4: дихотомия и следствия -/

/-- Θ19.3 (механизм нуля, общий случай Θ18.5): если ∃ x ∈ rad β с q_w(x) ≠ 1,
то S = 0 (сдвиг a ↦ a+x: S = q_w(x)·S ⟹ (1 − q_w(x))·S = 0). -/
theorem qcharSum_zero_of_radBeta_ne {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hexists : ∃ x ∈ radBetaFin v K u, qchar v u w x ≠ 1) :
    ∑ a ∈ RadImFin K, qchar v u w a = 0 := by
  obtain ⟨x, hxr, hqx⟩ := hexists
  have hxrG : x ∈ RadImFin K := (Finset.mem_filter.mp hxr).1
  classical
  have hadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hre : ∑ a ∈ RadImFin K, qchar v u w (a + x)
      = ∑ a ∈ RadImFin K, qchar v u w a := by
    refine Finset.sum_nbij (fun a => a + x) (fun a ha => hadd a ha x hxrG) ?_ ?_
      (fun a _ => rfl)
    · intro p _ q _ hpq
      have h2 : p + x = q + x := hpq
      exact add_right_cancel h2
    · intro y hy
      refine ⟨y + x, hadd y hy x hxrG, ?_⟩
      show y + x + x = y
      rw [add_assoc, pi_add_self, add_zero]
  have hS : ∑ a ∈ RadImFin K, qchar v u w a
      = (∑ a ∈ RadImFin K, qchar v u w a) * qchar v u w x := by
    calc ∑ a ∈ RadImFin K, qchar v u w a
        = ∑ a ∈ RadImFin K, qchar v u w (a + x) := hre.symm
      _ = ∑ a ∈ RadImFin K, (qchar v u w a * qchar v u w x) :=
            Finset.sum_congr rfl fun a ha => qchar_mul_of_radBeta v K u w hxr ha
      _ = (∑ a ∈ RadImFin K, qchar v u w a) * qchar v u w x := by
            rw [Finset.sum_mul]
  have hQS : qchar v u w x * ∑ a ∈ RadImFin K, qchar v u w a
      = ∑ a ∈ RadImFin K, qchar v u w a := by
    rw [mul_comm]; exact hS.symm
  have h1 : (1 - qchar v u w x) * (∑ a ∈ RadImFin K, qchar v u w a) = 0 := by
    rw [sub_mul, one_mul, hQS, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (sub_ne_zero.mpr (Ne.symm hqx))
  · exact h

/-- Θ19.4: q_w ≡ 1 на rad β ⟹ |S|² = |im|·|rad β|. -/
theorem qcharSum_sq_of_radBeta_one {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (h1 : ∀ x ∈ radBetaFin v K u, qchar v u w x = 1) :
    (∑ a ∈ RadImFin K, qchar v u w a) * (starRingEnd ℂ) (∑ a ∈ RadImFin K, qchar v u w a)
      = ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ) := by
  rw [cospecSum_qchar_sq_radical]
  rw [Finset.sum_congr rfl (fun x hx => by rw [h1 x hx, map_one])]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Θ19.5 (дихотомия — закон величины): S = 0 ∨ |S|² = |im|·|rad β| -/
theorem cospecSum_qchar_dichotomy {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    (∑ a ∈ RadImFin K, qchar v u w a) * (starRingEnd ℂ) (∑ a ∈ RadImFin K, qchar v u w a) = 0
      ∨ (∑ a ∈ RadImFin K, qchar v u w a) * (starRingEnd ℂ) (∑ a ∈ RadImFin K, qchar v u w a)
          = ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ) := by
  by_cases hall : ∀ x ∈ radBetaFin v K u, qchar v u w x = 1
  · exact Or.inr (qcharSum_sq_of_radBeta_one v K u w hall)
  · push Not at hall
    obtain ⟨x, hxr, hqx⟩ := hall
    left
    rw [qcharSum_zero_of_radBeta_ne v K u w ⟨x, hxr, hqx⟩]
    exact zero_mul _

/-- Θ19.6 (следствие для косплекта): |cospecSum|² = 0 ∨ |cospecSum|² = |im|·|rad β|
(нормировка ω^{pc(u&v_low)} не меняет модуль). -/
theorem cospecSum_dichotomy_radical {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w) = 0
      ∨ cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w)
          = ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ) := by
  rcases cospecSum_qchar_dichotomy v K u w with h | h
  · left
    rw [cospecSum_qchar v K u w, map_mul, conj_omega_pow, mul_mul_mul_comm,
      omegaC_mul_pow7, one_mul, h]
  · right
    rw [cospecSum_qchar v K u w, map_mul, conj_omega_pow, mul_mul_mul_comm,
      omegaC_mul_pow7, one_mul, h]

/-- Θ19.7: pc₃-линейность ⟹ rad β = im (Θ18.4 — частный случай закона величины). -/
lemma radBetaFin_eq_of_pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    (hlin : pc3Linear v K u) : radBetaFin v K u = RadImFin K := by
  refine Finset.ext fun x => ⟨fun hx => (Finset.mem_filter.mp hx).1, fun hx => ?_⟩
  refine Finset.mem_filter.mpr ⟨hx, fun a ha => ?_⟩
  have hp : polar4 v u a x = 0 := (pc3Linear_iff_polar v K u).mp hlin a ha x hx
  have h2 := natdot3_add2 (vR v) a x u
  unfold polar4 at hp
  unfold pc4
  omega

