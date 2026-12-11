/-! ## Часть VIII: слой Поливов — (S) ⟹ |ψ_v⟩ — стабилизаторное состояние (Т10.5/Т10.6)

Физическое состояние: |ψ_v⟩ = (1/√m)·Σ_{x∈K} g_v(x)|x⟩; волновая функция
ψ_v(x) = g_v(x)·[x ∈ K] (нормировка 1/√m опущена — не влияет на собственность).
Полив P(u, w) = i^{u·w}·X^uZ^w действует на базисе как P|x⟩ = i^{u·w}·(−1)^{w·x}|x+u⟩,
на волновые функции: (P f)(y) = i^{u·w}·(−1)^{w·(y+u)}·f(y+u).

Т10.5 (`pauli_stabilizes`): если для u ∈ K функционал s удовлетворяет (S)-условию
(∀y∈K: natdot3 v y u + 2·natdot s y ≡ 0 (mod 4); константа вынужденно 0, т.к. при y = 0
левая часть равна 0), то P(u, s)ψ_v = λ_u·ψ_v, где λ_u = i^{u·s}·(−1)^{s·u}·ω^{u·v},
|λ_u| = 1 (численно подтверждено; в Lean не выписано). Вывод: из ω-теоремы
g(y+u)·conj g(y) = ω^{u·v}·conj(ω^{2·natdot3 v y u}); (S)-условие A + 2B ≡ 0 (mod 4)
даёт 2A + 4B ≡ 0 (mod 8) и −4B ≡ 4B (mod 8), т.е. 2A ≡ 4B (mod 8), значит
conj(ω^{2A}) = ω^{14A} = ω^{4B} = (ω^4)^B = (−1)^B, и g(y+u) = ω^{u·v}·(−1)^{s·y}·g(y).
Подстановка в действие Полива: (−1)^{s·(y+u)} = (−1)^{s·y}(−1)^{s·u} (чётность по
natdot_shift), фаза (−1)^{s·y} гасится квадратом, остаётся константа λ_u.

Т10.6 (`stab_criterion_eigen`): StabCriterion v K ⟹ ∀u∈K ∃w: P(u,w)ψ_v = λ·ψ_v —
|ψ_v⟩ — общий собственный вектор семейства {P(u, s(u)) : u ∈ K} — стабилизаторное
состояние. Вместе с изотропностью и λ-условием группы G = ⟨P(u, s(u))⟩ (REPORT_ROUND10
§3) это замыкает цепочку (S) ⟹ стабилизатор ⟹ N = 0 (Гросс) на уровне Lean.
-/

/-- Волновая функция ω-гейта v: g_v(x) на K, 0 вне K (носитель |ψ_v⟩ — K). -/
def Psi {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℂ := fun x => if x ∈ K then gfun v x else 0

/-- Действие эрмитова Полива P(u, w) = i^{u·w}·X^uZ^w на волновые функции. -/
def pauliAct {n : ℕ} (u w : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℂ) :
    (Fin n → ZMod 2) → ℂ :=
  fun y => Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)) * f (y + u)

lemma pauliAct_apply {n : ℕ} (u w : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℂ)
    (y : Fin n → ZMod 2) : pauliAct u w f y =
    Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)) * f (y + u) := rfl

lemma Psi_of_mem {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ K) : Psi v K x = gfun v x := by
  unfold Psi
  split
  · rfl
  · exact absurd hx (by assumption)

lemma Psi_of_not_mem {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∉ K) : Psi v K x = 0 := by
  unfold Psi
  split
  · exact absurd (by assumption) hx
  · rfl

lemma natdot3_zero_left {n : ℕ} (v u : Fin n → ZMod 2) : natdot3 v 0 u = 0 := by
  unfold natdot3
  exact Finset.sum_eq_zero fun i => by simp

lemma neg_one_pow_even (m : ℕ) (h : m % 2 = 0) : (-1 : ℂ) ^ m = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by have := Nat.div_add_mod m 2; omega⟩
  rw [hk, pow_mul]
  norm_num

lemma neg_one_pow_odd (m : ℕ) (h : m % 2 = 1) : (-1 : ℂ) ^ m = -1 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by have := Nat.div_add_mod m 2; omega⟩
  rw [hk, pow_add, pow_mul]
  norm_num

lemma neg_one_pow_mod2 (m : ℕ) : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [neg_one_pow_even m h, h]
    norm_num
  · rw [neg_one_pow_odd m h, h]
    norm_num

/-- Т10.5: (S)-условие для (u, s) ⟹ P(u, s)ψ_v = λ_u·ψ_v с
λ_u = i^{u·s}·(−1)^{s·u}·ω^{u·v}. -/
theorem pauli_stabilizes {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) {u : Fin n → ZMod 2} (hu : u ∈ K)
    (s : Fin n → ZMod 2)
    (hs : ∀ y ∈ K, (natdot3 v y u + 2 * natdot s y) % 4 = 0) :
    ∀ y, pauliAct u s (Psi v K) y =
      (Complex.I ^ (natdot u s) * (-1 : ℂ) ^ (natdot s u) * omegaC ^ (natdot v u)) *
        Psi v K y := by
  intro y
  by_cases hyK : y ∈ K
  · have hyuK : y + u ∈ K := Submodule.add_mem K hyK hu
    rw [pauliAct_apply, Psi_of_mem v K hyuK, Psi_of_mem v K hyK]
    -- шаг 1: g(y+u) = ω^{u·v}·(−1)^{s·y}·g(y)
    have hA := hs y hyK
    have hconj : (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u))
        = omegaC ^ (4 * natdot s y) := by
      rw [conj_omega_pow]
      refine omega_congr ?_
      omega
    have hpow4 : omegaC ^ (4 * natdot s y) = (-1 : ℂ) ^ (natdot s y) := by
      rw [pow_mul, omega4]
    have hgabs := gabs v y
    have hstep1 : gfun v (y + u)
        = omegaC ^ (natdot v u) * (-1 : ℂ) ^ (natdot s y) * gfun v y := by
      have ht := omega_theorem v y u
      rw [← pow_mod8, ← pow_mod8] at ht
      rw [hconj, hpow4] at ht
      calc gfun v (y + u)
          = gfun v (y + u) * (starRingEnd ℂ) (gfun v y) * gfun v y := by
            rw [mul_assoc, mul_comm ((starRingEnd ℂ) (gfun v y)) (gfun v y), hgabs, mul_one]
        _ = omegaC ^ (natdot v u) * (-1 : ℂ) ^ (natdot s y) * gfun v y := by rw [ht]
    -- шаг 2: (−1)^{s·(y+u)} = (−1)^{s·y}·(−1)^{s·u}
    have hpar := natdot_shift s y u
    have hmod2 : natdot s (y + u) % 2 = (natdot s y + natdot s u) % 2 := by omega
    have hpow2 : (-1 : ℂ) ^ (natdot s (y + u))
        = (-1 : ℂ) ^ (natdot s y) * (-1 : ℂ) ^ (natdot s u) := by
      calc (-1 : ℂ) ^ (natdot s (y + u))
          = (-1 : ℂ) ^ (natdot s (y + u) % 2) := neg_one_pow_mod2 _
        _ = (-1 : ℂ) ^ ((natdot s y + natdot s u) % 2) := by rw [hmod2]
        _ = (-1 : ℂ) ^ (natdot s y + natdot s u) := (neg_one_pow_mod2 _).symm
        _ = (-1 : ℂ) ^ (natdot s y) * (-1 : ℂ) ^ (natdot s u) := pow_add _ _ _
    -- шаг 3: сборка; (−1)^{s·y} гасится квадратом
    have hsq : (-1 : ℂ) ^ (natdot s y) * (-1 : ℂ) ^ (natdot s y) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hstep1, hpow2]
    calc Complex.I ^ (natdot u s) * ((-1 : ℂ) ^ (natdot s y) * (-1 : ℂ) ^ (natdot s u))
          * (omegaC ^ (natdot v u) * (-1 : ℂ) ^ (natdot s y) * gfun v y)
        = Complex.I ^ (natdot u s) * (-1 : ℂ) ^ (natdot s u) * omegaC ^ (natdot v u)
          * ((-1 : ℂ) ^ (natdot s y) * (-1 : ℂ) ^ (natdot s y)) * gfun v y := by ring
      _ = (Complex.I ^ (natdot u s) * (-1 : ℂ) ^ (natdot s u) * omegaC ^ (natdot v u)) *
            gfun v y := by rw [hsq]; ring
  · have hyu_notK : y + u ∉ K := by
      intro h
      apply hyK
      have h2 : (y + u) + u ∈ K := Submodule.add_mem K h hu
      have h3 : (y + u) + u = y := by rw [add_assoc, pi_add_self, add_zero]
      rw [h3] at h2
      exact h2
    rw [pauliAct_apply, Psi_of_not_mem v K hyu_notK, Psi_of_not_mem v K hyK, mul_zero,
      mul_zero]

/-- Т10.6: StabCriterion ⟹ каждый u ∈ K стабилизируется Поливом P(u, s(u)) —
|ψ_v⟩ — общий собственный вектор семейства Поливов (стабилизаторность). -/
theorem stab_criterion_eigen {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (hS : StabCriterion v K) :
    ∀ u ∈ K, ∃ w : Fin n → ZMod 2, ∀ y, pauliAct u w (Psi v K) y =
      (Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w u) * omegaC ^ (natdot v u)) *
        Psi v K y := by
  intro u hu
  obtain ⟨s, c, hc⟩ := hS u hu
  have hc0 : c = 0 := by
    have h := hc 0 (Submodule.zero_mem K)
    rw [natdot3_zero_left, natdot_zero] at h
    norm_num at h
    exact h.symm
  refine ⟨s, fun y => pauli_stabilizes v K hu s (fun z hz => ?_) y⟩
  have h := hc z hz
  rw [hc0] at h
  exact h

