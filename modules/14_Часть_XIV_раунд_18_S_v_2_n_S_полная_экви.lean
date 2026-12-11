/-! ## Часть XIV: раунд 18 — |S_v| = 2^n ⟺ (S): полная эквивалентность (C36)

Схема: (S) ⟹ im π₁ = K (Θ18.3, из Θ10.6) ⟹ |S_v| = |K|·|K⊥| (продуктовая формула Θ18.5)
= 2^n (Θ18.4, линейная алгебра F_2). Обратно: |S_v| = 2^n ⟹ |im π₁| = |K| (из той же
формулы) ⟹ im π₁ = K ⟹ Θ18.2 (обратное к Θ10.5, ω-арифметика с инъективностью ω^d).
Вспомогательное: Θ18.1 ((0,z) ∈ S_v ⟺ z ∈ K⊥), Θ18.D (π₁(S_v) ⊆ K), инъективность ω^d.
-/

/-- Скалярное произведение со значением в ZMod 2. -/
def dot2 {n : ℕ} (z w : Fin n → ZMod 2) : ZMod 2 := ((natdot z w : ℕ) : ZMod 2)

/-- Ортогональное дополнение K⊥ (как множество векторов). -/
def KOrth {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set (Fin n → ZMod 2) := {w | ∀ z ∈ K, dot2 z w = 0}

lemma val_cast_z2 (z : ZMod 2) : ((z.val : ℕ) : ZMod 2) = z := by
  rw [ZMod.natCast_val, ZMod.cast_id]

lemma dot2_eq_sum {n : ℕ} (z w : Fin n → ZMod 2) : dot2 z w = ∑ i, z i * w i := by
  unfold dot2 natdot
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, val_cast_z2, val_cast_z2]

lemma dot2_add_left {n : ℕ} (z z' w : Fin n → ZMod 2) :
    dot2 (z + z') w = dot2 z w + dot2 z' w := by
  rw [dot2_eq_sum, dot2_eq_sum, dot2_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, add_mul]

lemma dot2_add_right {n : ℕ} (z w w' : Fin n → ZMod 2) :
    dot2 z (w + w') = dot2 z w + dot2 z w' := by
  rw [dot2_eq_sum, dot2_eq_sum, dot2_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, mul_add]

lemma natcast_z2_of_even (m : ℕ) (h : m % 2 = 0) : ((m : ℕ) : ZMod 2) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by have := Nat.div_add_mod m 2; omega⟩
  rw [hk, Nat.cast_mul]
  have h2 : (((2 : ℕ) : ZMod 2)) = 0 := by decide
  rw [h2, zero_mul]

lemma natcast_z2_eq_zero_iff (m : ℕ) : ((m : ℕ) : ZMod 2) = 0 ↔ m % 2 = 0 := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact he
    · exfalso
      have hone : ((m : ℕ) : ZMod 2) = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by have := Nat.div_add_mod m 2; omega⟩
        rw [hk, Nat.cast_add, Nat.cast_mul]
        have h2 : (((2 : ℕ) : ZMod 2)) = 0 := by decide
        rw [h2, zero_mul, zero_add, Nat.cast_one]
      rw [hone] at h
      norm_num at h
  · exact natcast_z2_of_even m

lemma natdot_zero_right {n : ℕ} (v : Fin n → ZMod 2) : natdot v 0 = 0 := by
  unfold natdot
  exact Finset.sum_eq_zero (fun i _ => by simp)

lemma gfun_ne_zero {n : ℕ} (v x : Fin n → ZMod 2) : gfun v x ≠ 0 := by
  intro h
  have hg := gabs v x
  rw [h, zero_mul] at hg
  norm_num at hg

/-- ω^d = 1 ⟺ d ≡ 0 (mod 8). -/
theorem omega_pow_eq_one_iff (d : ℕ) : omegaC ^ d = 1 ↔ d % 8 = 0 := by
  constructor
  · intro h
    by_contra hc
    exact omega_pow_ne_one d hc h
  · intro h
    rw [pow_mod8, h]
    norm_num

theorem omega_pow_inj_aux {a b : ℕ} (hle : a % 8 ≤ b % 8)
    (h : omegaC ^ (a % 8) = omegaC ^ (b % 8)) : a % 8 = b % 8 := by
  obtain ⟨d, hd⟩ : ∃ d, b % 8 = a % 8 + d := ⟨b % 8 - a % 8, by omega⟩
  rw [hd, pow_add, mul_comm] at h
  have hnz : omegaC ^ (a % 8) ≠ 0 := by
    intro hz
    have hg := omega_gabs (a % 8)
    rw [hz, zero_mul] at hg
    norm_num at hg
  have h1 : (1 : ℂ) = omegaC ^ d :=
    mul_left_cancel₀ hnz (by rw [mul_one]; exact h.trans (mul_comm _ _))
  have hd8 : d % 8 = 0 := (omega_pow_eq_one_iff d).mp h1.symm
  have hlt : d % 8 < 8 := Nat.mod_lt d (by norm_num)
  omega

/-- Инъективность показателя ω: ω^a = ω^b ⟹ a ≡ b (mod 8). -/
theorem omega_pow_inj {a b : ℕ} (h : omegaC ^ a = omegaC ^ b) : a % 8 = b % 8 := by
  have h1 : omegaC ^ (a % 8) = omegaC ^ (b % 8) := by
    rw [← pow_mod8 a, ← pow_mod8 b, h]
  rcases Nat.le_total (a % 8) (b % 8) with hle | hle
  · exact omega_pow_inj_aux hle h1
  · exact (omega_pow_inj_aux hle h1.symm).symm

/-- Θ18.1: (0, z) ∈ S_v ⟺ ∀ y ∈ K: natdot z y чётно (т.е. z ∈ K⊥). -/
theorem zero_stab_iff_orth {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (z : Fin n → ZMod 2) :
    (0, z) ∈ StabSet v K ↔ ∀ y ∈ K, natdot z y % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hzero : (0 : Fin n → ZMod 2) ∈ K := Submodule.zero_mem K
    have h0 := hc 0
    rw [pauliAct_apply, natdot_zero_left, add_zero, natdot_zero_right,
      Psi_of_mem v K hzero, gfun_zero, mul_one] at h0
    have hc1 : c = 1 := by
      rw [pow_zero] at h0
      norm_num at h0
      exact h0.symm
    intro y hy
    have h1 := hc y
    rw [pauliAct_apply, natdot_zero_left, add_zero, Psi_of_mem v K hy, hc1,
      pow_zero, one_mul, one_mul] at h1
    have hgz : gfun v y ≠ 0 := gfun_ne_zero v y
    have h1' : (-1 : ℂ) ^ (natdot z y) * gfun v y = (1 : ℂ) * gfun v y := by
      rw [one_mul]; exact h1
    have hpow := mul_right_cancel₀ hgz h1'
    rcases Nat.mod_two_eq_zero_or_one (natdot z y) with hm | hm
    · exact hm
    · exfalso
      rw [neg_one_pow_odd _ hm] at hpow
      norm_num at hpow
  · intro h
    refine ⟨1, fun y => ?_⟩
    by_cases hyK : y ∈ K
    · rw [pauliAct_apply, natdot_zero_left, add_zero, Psi_of_mem v K hyK,
        neg_one_pow_even _ (h y hyK), pow_zero, mul_one]
    · rw [pauliAct_apply, natdot_zero_left, add_zero, Psi_of_not_mem v K hyK]
      norm_num

/-- Θ18.D: (u,w) ∈ S_v ⟹ u ∈ K (подстановка y = u: LHS ≠ 0, RHS = 0). -/
theorem stabset_fst_mem {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (p : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hp : p ∈ StabSet v K) : p.1 ∈ K := by
  by_contra hmem
  obtain ⟨c, hc⟩ := hp
  have hzero : (0 : Fin n → ZMod 2) ∈ K := Submodule.zero_mem K
  have hshift : p.1 + p.1 = 0 := pi_add_self p.1
  have h0 := hc p.1
  rw [pauliAct_apply, hshift, natdot_zero_right, Psi_of_mem v K hzero, gfun_zero,
    Psi_of_not_mem v K hmem, mul_zero, pow_zero, mul_one, mul_one] at h0
  exact pow_ne_zero _ Complex.I_ne_zero h0

/-- Θ18.3: (S) ⟹ ∀ u ∈ K ∃ w: (u,w) ∈ S_v (обёртка Θ10.6). -/
theorem stab_of_criterion {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (hS : StabCriterion v K) :
    ∀ u ∈ K, ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K := by
  intro u hu
  obtain ⟨w, hy⟩ := stab_criterion_eigen v K hS u hu
  exact ⟨w, ⟨Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w u) * omegaC ^ (natdot v u),
    fun y => hy y⟩⟩

/-- Θ18.2: (u,w) ∈ S_v ⟹ u ∈ K ⟹ (S)-условие с функционалом s = w и константой 0
(обратное к Θ10.5: собственное значение с точностью до фазы вырождается в 1). -/
theorem mem_stab_implies_criterion {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (u w : Fin n → ZMod 2)
    (huK : u ∈ K) (hp : (u, w) ∈ StabSet v K) :
    ∀ y ∈ K, (natdot3 v y u + 2 * natdot w y) % 4 = 0 := by
  classical
  obtain ⟨c, hc⟩ := hp
  replace hc : ∀ y : Fin n → ZMod 2, pauliAct u w (Psi v K) y = c * Psi v K y :=
    fun y => hc y
  have hzero : (0 : Fin n → ZMod 2) ∈ K := Submodule.zero_mem K
  -- шаг 0: собственное значение c = I^{uw}·(-1)^{wu}·ω^{u·v}
  have h0 := hc 0
  rw [pauliAct_apply, zero_add, Psi_of_mem v K hzero, gfun_zero, mul_one,
    Psi_of_mem v K huK] at h0
  simp only [gfun] at h0
  -- h0 : I^{natdot u w} * (-1)^{natdot w u} * ω^{natdot v u % 8} = c
  intro y hy
  have hyuK : y + u ∈ K := Submodule.add_mem K hy huK
  have h1 := hc y
  rw [pauliAct_apply, Psi_of_mem v K hyuK, Psi_of_mem v K hy] at h1
  -- шаг 1: умножаем на сопряжение g_v(y), применяем ω-теорему
  have hmul2 : Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
      * (gfun v (y + u) * (starRingEnd ℂ) (gfun v y)) = c := by
    calc Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
        * (gfun v (y + u) * (starRingEnd ℂ) (gfun v y))
        = Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)) * gfun v (y + u)
          * (starRingEnd ℂ) (gfun v y) := by ring
      _ = c := by
          rw [h1]
          calc (c * gfun v y) * (starRingEnd ℂ) (gfun v y)
              = c * (gfun v y * (starRingEnd ℂ) (gfun v y)) := by ring
            _ = c := by rw [gabs v y, mul_one]
  rw [omega_theorem v y u] at hmul2
  -- шаг 2: сокращение на ненулевую константу I^{uw}·ω^{u·v}
  have hnzI : Complex.I ^ (natdot u w) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hnzW : omegaC ^ (natdot v u % 8) ≠ 0 := by
    intro hz
    have hg := omega_gabs (natdot v u % 8)
    rw [hz, zero_mul] at hg
    norm_num at hg
  have hres : (-1 : ℂ) ^ (natdot w (y + u))
      * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8)) = (-1 : ℂ) ^ (natdot w u) := by
    have hcomb : Complex.I ^ (natdot u w)
        * (((-1 : ℂ) ^ (natdot w (y + u))
          * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8)))
          * omegaC ^ (natdot v u % 8))
        = Complex.I ^ (natdot u w) * ((-1 : ℂ) ^ (natdot w u)
          * omegaC ^ (natdot v u % 8)) := by
      calc Complex.I ^ (natdot u w)
          * (((-1 : ℂ) ^ (natdot w (y + u))
            * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8)))
            * omegaC ^ (natdot v u % 8))
          = Complex.I ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
            * (omegaC ^ (natdot v u % 8)
              * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))) := by ring
        _ = c := hmul2
        _ = Complex.I ^ (natdot u w) * ((-1 : ℂ) ^ (natdot w u)
            * omegaC ^ (natdot v u % 8)) := by rw [h0.symm]; ring
    exact mul_right_cancel₀ hnzW (mul_left_cancel₀ hnzI hcomb)
  -- шаг 3: чётность: natdot w (y+u) ≡ natdot w y + natdot w u (mod 2)
  have hshift2 : natdot w (y + u) % 2 = (natdot w y + natdot w u) % 2 := by
    have hh := natdot_shift w y u
    omega
  have hpar : (-1 : ℂ) ^ (natdot w (y + u))
      = (-1 : ℂ) ^ (natdot w y) * (-1 : ℂ) ^ (natdot w u) := by
    calc (-1 : ℂ) ^ (natdot w (y + u))
        = (-1 : ℂ) ^ (natdot w (y + u) % 2) := neg_one_pow_mod2 _
      _ = (-1 : ℂ) ^ ((natdot w y + natdot w u) % 2) := by rw [hshift2]
      _ = (-1 : ℂ) ^ (natdot w y + natdot w u) := (neg_one_pow_mod2 _).symm
      _ = (-1 : ℂ) ^ (natdot w y) * (-1 : ℂ) ^ (natdot w u) := pow_add _ _ _
  -- шаг 4: домножение на (-1)^{wu}; квадрат гасится
  have hsq : (-1 : ℂ) ^ (natdot w u) * (-1 : ℂ) ^ (natdot w u) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hkey : (-1 : ℂ) ^ (natdot w y)
      * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8)) = 1 := by
    have h5 : (-1 : ℂ) ^ (natdot w y) * (-1 : ℂ) ^ (natdot w u)
        * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8)) = (-1 : ℂ) ^ (natdot w u) := by
      calc (-1 : ℂ) ^ (natdot w y) * (-1 : ℂ) ^ (natdot w u)
          * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))
          = (-1 : ℂ) ^ (natdot w (y + u))
            * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8)) := by rw [hpar]
        _ = (-1 : ℂ) ^ (natdot w u) := hres
    have h7 : (-1 : ℂ) ^ (natdot w y)
        * ((-1 : ℂ) ^ (natdot w u) * (-1 : ℂ) ^ (natdot w u))
        * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))
        = (-1 : ℂ) ^ (natdot w u) * (-1 : ℂ) ^ (natdot w u) := by
      calc (-1 : ℂ) ^ (natdot w y)
          * ((-1 : ℂ) ^ (natdot w u) * (-1 : ℂ) ^ (natdot w u))
          * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))
          = (-1 : ℂ) ^ (natdot w y) * (-1 : ℂ) ^ (natdot w u)
            * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))
            * (-1 : ℂ) ^ (natdot w u) := by ring
        _ = (-1 : ℂ) ^ (natdot w u) * (-1 : ℂ) ^ (natdot w u) := by rw [h5]
    rw [hsq, mul_one] at h7
    exact h7
  -- шаг 5: (-1)^{w·y} = ω^{2·natdot3 v y u}
  have hB : (-1 : ℂ) ^ (natdot w y) = omegaC ^ (2 * natdot3 v y u % 8) := by
    have hCj := omega_gabs (2 * natdot3 v y u % 8)
    rw [mul_comm] at hCj
    calc (-1 : ℂ) ^ (natdot w y)
        = (-1 : ℂ) ^ (natdot w y) * ((starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))
          * omegaC ^ (2 * natdot3 v y u % 8)) := by rw [hCj, mul_one]
      _ = (-1 : ℂ) ^ (natdot w y) * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v y u % 8))
          * omegaC ^ (2 * natdot3 v y u % 8) := by ring
      _ = 1 * omegaC ^ (2 * natdot3 v y u % 8) := by rw [hkey]
      _ = omegaC ^ (2 * natdot3 v y u % 8) := by rw [one_mul]
  -- шаг 6: (-1)^{w·y} = ω^{4·(w·y)}, инъективность ω^d ⟹ 2A ≡ 4B (mod 8)
  have hL : omegaC ^ (4 * natdot w y) = omegaC ^ (2 * natdot3 v y u % 8) := by
    rw [← hB, pow_mul, omega4]
  have hinj := omega_pow_inj hL
  have hmod : (2 * natdot3 v y u % 8) % 8 = 2 * natdot3 v y u % 8 := Nat.mod_mod _ _
  rw [hmod] at hinj
  omega

/-! ### Часть XIV, блок 3: линейная алгебра |K|·|K⊥| = 2^n -/

lemma card_pi_zmod2 (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  rw [Fintype.card_pi]
  simp [ZMod.card]

lemma exists_functional_dot2 {n : ℕ} (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ w : Fin n → ZMod 2, ∀ z, dot2 z w = ℓ z := by
  refine ⟨fun i => ℓ (Pi.single i (1 : ZMod 2)), fun z => ?_⟩
  have hdecomp : (∑ i, z i • Pi.single i (1 : ZMod 2)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  calc dot2 z (fun i => ℓ (Pi.single i (1 : ZMod 2)))
      = ∑ i, z i * ℓ (Pi.single i (1 : ZMod 2)) := by rw [dot2_eq_sum]
    _ = ℓ (∑ i, z i • Pi.single i (1 : ZMod 2)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    _ = ℓ z := by rw [hdecomp]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hval := val_cast_z2 a
  have hlt : a.val < 2 := ZMod.val_lt a
  interval_cases a.val
  · left
    exact hval.symm.trans Nat.cast_zero
  · right
    exact hval.symm.trans Nat.cast_one

lemma dot2_smul_left {n : ℕ} (a : ZMod 2) (z w : Fin n → ZMod 2) :
    dot2 (a • z) w = a * dot2 z w := by
  rcases zmod2_cases a with rfl | rfl
  · have h0 : (0 : ZMod 2) • z = 0 := by simp
    rw [h0, zero_mul]
    have h1 : dot2 (0 : Fin n → ZMod 2) w = 0 := by
      unfold dot2 natdot
      simp
    rw [h1]
  · have h2 : (1 : ZMod 2) • z = z := by simp
    rw [h2, one_mul]

lemma dot2_smul_right {n : ℕ} (a : ZMod 2) (z w : Fin n → ZMod 2) :
    dot2 z (a • w) = a * dot2 z w := by
  rcases zmod2_cases a with rfl | rfl
  · have h0 : (0 : ZMod 2) • w = 0 := by simp
    rw [h0, zero_mul]
    have h1 : dot2 z (0 : Fin n → ZMod 2) = 0 := by
      unfold dot2 natdot
      simp
    rw [h1]
  · have h2 : (1 : ZMod 2) • w = w := by simp
    rw [h2, one_mul]

def dotF {k : ℕ} (w : Fin k → ZMod 2) : Module.Dual (ZMod 2) (Fin k → ZMod 2) where
  toFun z := dot2 z w
  map_add' := fun x y => dot2_add_left x y w
  map_smul' := fun a z => by
    rw [dot2_smul_left]
    simp [RingHom.id_apply, smul_eq_mul]

lemma dotF_apply {k : ℕ} (w z : Fin k → ZMod 2) : dotF w z = dot2 z w := rfl

lemma card_dual_pi (k : ℕ) : Nat.card (Module.Dual (ZMod 2) (Fin k → ZMod 2)) = 2 ^ k := by
  have hbij : Function.Bijective (fun w : Fin k → ZMod 2 => dotF w) := by
    constructor
    · intro w w' h
      funext i
      have h1 := congrArg (fun f => f (Pi.single i (1 : ZMod 2))) h
      rw [dotF_apply, dotF_apply] at h1
      simpa [dot2_eq_sum, Pi.single_apply] using h1
    · intro ℓ
      obtain ⟨w, hw⟩ := exists_functional_dot2 ℓ
      exact ⟨w, LinearMap.ext fun z => by rw [dotF_apply]; exact hw z⟩
  rw [Nat.card_congr (Equiv.ofBijective (fun w : Fin k → ZMod 2 => dotF w) hbij).symm,
    Nat.card_eq_fintype_card, card_pi_zmod2]

def dotLin {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (↥K →ₗ[ZMod 2] ZMod 2) where
  toFun w := (dotF w).comp K.subtype
  map_add' := by
    intro w w'
    ext z
    simp only [LinearMap.comp_apply, LinearMap.add_apply, dotF_apply]
    exact dot2_add_right _ _ _
  map_smul' := by
    intro a w
    ext z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, dotF_apply,
      smul_eq_mul]
    exact dot2_smul_right a (z : Fin n → ZMod 2) w

lemma dotLin_apply {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (w : Fin n → ZMod 2) (z : ↥K) : dotLin K w z = dot2 (z : Fin n → ZMod 2) w := rfl

lemma ker_dotLin {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ↑(LinearMap.ker (dotLin K)) = KOrth K := by
  ext w
  constructor
  · intro h
    have h2 : dotLin K w = 0 := LinearMap.mem_ker.mp h
    intro z hz
    have hthis := congrArg (fun ℓ => ℓ ⟨z, hz⟩) h2
    simpa [dotLin_apply] using hthis
  · intro h
    refine LinearMap.mem_ker.mpr ?_
    ext z
    simpa [dotLin_apply] using h z z.2

lemma dotLin_zero_of_orth {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) {w : Fin n → ZMod 2}
    (hw : w ∈ KOrth K) : dotLin K w = 0 := by
  ext z
  simpa [dotLin_apply] using hw z z.2

lemma dotLin_surjective {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Function.Surjective (dotLin K) := by
  intro ℓ
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (f := K.subtype)
    (Submodule.ker_subtype K)
  have hsub : ∀ z : ↥K, r (z : Fin n → ZMod 2) = z := by
    intro z
    have h1 := LinearMap.congr_fun hr z
    simpa [LinearMap.comp_apply, Submodule.subtype_apply] using h1
  obtain ⟨w, hw⟩ := exists_functional_dot2 (ℓ.comp r)
  refine ⟨w, ?_⟩
  ext z
  have hrz : r (↑z : Fin n → ZMod 2) = z := hsub z
  calc (dotLin K w) z = dot2 (↑z : Fin n → ZMod 2) w := rfl
    _ = ℓ (r ↑z) := hw _
    _ = ℓ z := by rw [hrz]

lemma card_dual_eq_card_K {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card (Module.Dual (ZMod 2) ↥K) = Nat.card ↥K := by
  have e := Module.finBasis (ZMod 2) (↥K)
  have ev : ↥K ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) ↥K) → ZMod 2) :=
    e.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
      (Fin (Module.finrank (ZMod 2) ↥K)))
  have hK : Nat.card ↥K = 2 ^ Module.finrank (ZMod 2) ↥K := by
    rw [Nat.card_congr ev.toEquiv, Nat.card_eq_fintype_card, card_pi_zmod2]
  have hc : Nat.card (Module.Dual (ZMod 2) (Fin (Module.finrank (ZMod 2) ↥K) → ZMod 2))
      = Nat.card (Module.Dual (ZMod 2) ↥K) := Nat.card_congr ev.dualMap.toEquiv
  have hdual : Nat.card (Module.Dual (ZMod 2) ↥K) = 2 ^ Module.finrank (ZMod 2) ↥K := by
    rw [← hc]
    exact card_dual_pi _
  rw [hdual, hK]

theorem card_K_mul_KOrth {n : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card ↥K * Nat.card ↥(KOrth K) = 2 ^ n := by
  have hsurj := dotLin_surjective K
  choose s hs using hsurj
  have hfinD : Finite (Module.Dual (ZMod 2) ↥K) :=
    Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) ↥K → (↥K → ZMod 2))
      DFunLike.coe_injective
  have hfinD : Finite (Module.Dual (ZMod 2) ↥K) :=
    Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) ↥K → (↥K → ZMod 2))
      DFunLike.coe_injective
  have hfinK : Fintype (Module.Dual (ZMod 2) ↥K) := Fintype.ofFinite (Module.Dual (ZMod 2) ↥K)
  have hfinO : Fintype ↥(KOrth K) := Fintype.ofFinite ↥(KOrth K)
  have eD : Nat.card (Module.Dual (ZMod 2) ↥K) = Fintype.card (Module.Dual (ZMod 2) ↥K) :=
    Nat.card_eq_fintype_card
  have eO : Nat.card ↥(KOrth K) = Fintype.card ↥(KOrth K) := Nat.card_eq_fintype_card
  have eV : Nat.card (Fin n → ZMod 2) = Fintype.card (Fin n → ZMod 2) :=
    Nat.card_eq_fintype_card
  have hmem : ∀ v : Fin n → ZMod 2, v + s (dotLin K v) ∈ KOrth K := by
    intro v
    rw [← ker_dotLin K, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_add,
      hs (dotLin K v)]
    have h2 : dotLin K v + dotLin K v = 0 := by
      ext z
      simpa using z2_self (dotLin K v z)
    exact h2
  have hV : Nat.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, card_pi_zmod2]
  have hle1 : Nat.card (Fin n → ZMod 2)
      ≤ Nat.card (Module.Dual (ZMod 2) ↥K) * Nat.card ↥(KOrth K) := by
    rw [eV, eD, eO, ← Fintype.card_prod]
    refine Fintype.card_le_of_injective
      (fun v => (dotLin K v, ⟨v + s (dotLin K v), hmem v⟩)) ?_
    intro v1 v2 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hs1 : s (dotLin K v1) = s (dotLin K v2) := by rw [h1]
    have h4 : v1 + s (dotLin K v1) = v2 + s (dotLin K v2) := by
      simpa using congrArg Subtype.val h2
    rw [hs1] at h4
    exact add_right_cancel h4
  have hle2 : Nat.card (Module.Dual (ZMod 2) ↥K) * Nat.card ↥(KOrth K)
      ≤ Nat.card (Fin n → ZMod 2) := by
    rw [eV, eD, eO, ← Fintype.card_prod]
    refine Fintype.card_le_of_injective
      (fun p : Module.Dual (ZMod 2) ↥K × ↥(KOrth K) =>
        s p.1 + (p.2 : Fin n → ZMod 2)) ?_
    intro p1 p2 h
    have hR : ∀ p : Module.Dual (ZMod 2) ↥K × ↥(KOrth K),
        dotLin K (s p.1 + (p.2 : Fin n → ZMod 2)) = p.1 := by
      intro p
      rw [LinearMap.map_add, hs]
      have h0 : dotLin K (↑p.2 : Fin n → ZMod 2) = 0 := dotLin_zero_of_orth K p.2.2
      rw [h0, add_zero]
    have h3 : s p1.1 + (p1.2 : Fin n → ZMod 2) = s p2.1 + (p2.2 : Fin n → ZMod 2) := h
    have he1 : dotLin K (s p1.1 + (p1.2 : Fin n → ZMod 2)) = p1.1 := hR p1
    have he2 : dotLin K (s p2.1 + (p2.2 : Fin n → ZMod 2)) = p2.1 := hR p2
    have h4 : p1.1 = p2.1 := by rw [← he1, ← he2, h3]
    have h5 : (p1.2 : Fin n → ZMod 2) = (p2.2 : Fin n → ZMod 2) := by
      rw [h4] at h3
      exact add_left_cancel h3
    exact Prod.ext h4 (Subtype.ext h5)
  have hdual : Nat.card (Module.Dual (ZMod 2) ↥K) = Nat.card ↥K := card_dual_eq_card_K K
  have hkey := le_antisymm hle2 hle1
  calc Nat.card ↥K * Nat.card ↥(KOrth K)
      = Nat.card (Module.Dual (ZMod 2) ↥K) * Nat.card ↥(KOrth K) := by rw [hdual]
    _ = Nat.card (Fin n → ZMod 2) := hkey
    _ = 2 ^ n := hV

/-! ### Часть XIV, блок 4: |S_v| = |im π₁|·|K⊥| и главная эквивалентность Θ18.MAIN -/

/-- Образ первой проекции π₁: im = {u | ∃ w, (u,w) ∈ S_v}. -/
def StabIm {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set (Fin n → ZMod 2) := {u | ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K}

/-- Выбор w₀(u): некоторый w с (u,w) ∈ S_v, если такой есть (иначе 0). -/
noncomputable def w0 {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (u : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  if h : ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K then h.choose else 0

lemma w0_in_stab {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {u : Fin n → ZMod 2} (hu : u ∈ StabIm v K) : (u, w0 v K u) ∈ StabSet v K := by
  unfold w0
  split
  · next h => exact Exists.choose_spec h
  · next h => exact absurd (show ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K from hu) h

/-- (u,w) ∈ S_v ⟹ w + w₀(u) ∈ K⊥ (через замыкание Θ16.1 и Θ18.1). -/
lemma w0_snd_orth {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {u w : Fin n → ZMod 2} (hp : (u, w) ∈ StabSet v K) : w + w0 v K u ∈ KOrth K := by
  have hpair := stabset_closure v K (u, w) (u, w0 v K u) hp (w0_in_stab v K ⟨w, hp⟩)
  have h2 : (u + u, w + w0 v K u) = (0, w + w0 v K u) := by
    rw [pi_add_self u]
  rw [h2] at hpair
  intro y hy
  have h3 := (zero_stab_iff_orth v K (w + w0 v K u)).mp hpair y hy
  rw [show dot2 y (w + w0 v K u) = ((natdot y (w + w0 v K u) : ℕ) : ZMod 2) from rfl,
    natcast_z2_eq_zero_iff, natdot_symm]
  exact h3

/-- z ∈ K⊥ ⟹ (0,z) ∈ S_v (обратное к Θ18.1). -/
lemma orth_to_zero_stab {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {z : Fin n → ZMod 2} (hz : z ∈ KOrth K) : (0, z) ∈ StabSet v K := by
  refine zero_stab_iff_orth v K z |>.mpr ?_
  intro y hy
  have h1 : dot2 y z = 0 := hz y hy
  rw [show dot2 y z = ((natdot y z : ℕ) : ZMod 2) from rfl, natcast_z2_eq_zero_iff,
    natdot_symm] at h1
  exact h1

/-- (u,w₀(u)) ∈ S_v и z ∈ K⊥ ⟹ (u, w₀(u)+z) ∈ S_v. -/
lemma stabim_orth_to_stab {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    {u : Fin n → ZMod 2} (hu : u ∈ StabIm v K) {z : Fin n → ZMod 2} (hz : z ∈ KOrth K) :
    (u, w0 v K u + z) ∈ StabSet v K := by
  have h1 : (u, w0 v K u) ∈ StabSet v K := w0_in_stab v K hu
  have h2 : (0, z) ∈ StabSet v K := orth_to_zero_stab v K hz
  have hcl := stabset_closure v K (u, w0 v K u) (0, z) h1 h2
  have h3 : (u + 0, w0 v K u + z) = (u, w0 v K u + z) := by rw [add_zero]
  rw [← h3]
  exact hcl

set_option maxHeartbeats 1000000 in
/-- Θ18.5: |S_v| = |im π₁| · |K⊥| — формула произведения (выбор w₀, две инъекции). -/
theorem stabset_card_prod {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card ↥(StabSet v K) = Nat.card ↥(StabIm v K) * Nat.card ↥(KOrth K) := by
  classical
  have hfinS : Fintype ↥(StabSet v K) := Fintype.ofFinite ↥(StabSet v K)
  have hfinI : Fintype ↥(StabIm v K) := Fintype.ofFinite ↥(StabIm v K)
  have hfinO : Fintype ↥(KOrth K) := Fintype.ofFinite ↥(KOrth K)
  have eS : Nat.card ↥(StabSet v K) = Fintype.card ↥(StabSet v K) := Nat.card_eq_fintype_card
  have eI : Nat.card ↥(StabIm v K) = Fintype.card ↥(StabIm v K) := Nat.card_eq_fintype_card
  have eO : Nat.card ↥(KOrth K) = Fintype.card ↥(KOrth K) := Nat.card_eq_fintype_card
  have hinj1 : Function.Injective (fun p : ↥(StabSet v K) =>
      ((⟨p.1.1, (⟨p.1.2, p.2⟩ : ∃ w : Fin n → ZMod 2, (p.1.1, w) ∈ StabSet v K)⟩ :
          ↥(StabIm v K)),
       (⟨p.1.2 + w0 v K p.1.1, w0_snd_orth v K p.2⟩ : ↥(KOrth K)))) := by
    intro p q h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hv1 : p.1.1 = q.1.1 := congrArg Subtype.val h1
    rw [hv1] at h2
    exact Subtype.ext (Prod.ext hv1 (add_right_cancel h2))
  have hinj2 : Function.Injective (fun q : ↥(StabIm v K) × ↥(KOrth K) =>
      (⟨(↑q.1, w0 v K ↑q.1 + ↑q.2),
        stabim_orth_to_stab v K q.1.2 q.2.2⟩ : ↥(StabSet v K))) := by
    intro q1 q2 h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (add_left_cancel h2))
  have hle1 : Fintype.card ↥(StabSet v K)
      ≤ Fintype.card ↥(StabIm v K) * Fintype.card ↥(KOrth K) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective _ hinj1
  have hle2 : Fintype.card ↥(StabIm v K) * Fintype.card ↥(KOrth K)
      ≤ Fintype.card ↥(StabSet v K) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective _ hinj2
  have hkey := le_antisymm hle2 hle1
  calc Nat.card ↥(StabSet v K) = Fintype.card ↥(StabSet v K) := eS
    _ = Fintype.card ↥(StabIm v K) * Fintype.card ↥(KOrth K) := hkey.symm
    _ = Nat.card ↥(StabIm v K) * Nat.card ↥(KOrth K) := by rw [eI, eO]

set_option maxHeartbeats 1000000 in
/-- Θ18.MAIN: |S_v| = 2ⁿ ⟺ (S) — полная эквивалентность (C36). -/
theorem stabset_card_iff_criterion {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card ↥(StabSet v K) = 2 ^ n ↔ StabCriterion v K := by
  classical
  constructor
  · -- (⟹): |S_v| = 2ⁿ ⟹ |im| = |K| ⟹ im = K ⟹ Θ18.2 с s = w, c = 0
    intro hmain
    have hfinI : Fintype ↥(StabIm v K) := Fintype.ofFinite ↥(StabIm v K)
    have hfinK : Fintype ↥K := Fintype.ofFinite ↥K
    have hsub : StabIm v K ⊆ (K : Set (Fin n → ZMod 2)) := by
      intro u hu
      obtain ⟨w, hpw⟩ := (show ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K from hu)
      exact stabset_fst_mem v K (u, w) hpw
    have hne : Nonempty ↥(KOrth K) := ⟨0, fun y _ => by
      rw [show dot2 y (0 : Fin n → ZMod 2) = ((natdot y 0 : ℕ) : ZMod 2) from rfl,
        natdot_zero_right, Nat.cast_zero]⟩
    have hnon0 : (0 : ℕ) < Nat.card ↥(KOrth K) := Nat.card_pos
    have hcancel : Nat.card ↥(StabIm v K) * Nat.card ↥(KOrth K)
        = Nat.card ↥K * Nat.card ↥(KOrth K) := by
      calc Nat.card ↥(StabIm v K) * Nat.card ↥(KOrth K) = Nat.card ↥(StabSet v K) :=
          (stabset_card_prod v K).symm
        _ = 2 ^ n := hmain
        _ = Nat.card ↥K * Nat.card ↥(KOrth K) := (card_K_mul_KOrth K).symm
    have himKcard : Nat.card ↥(StabIm v K) = Nat.card ↥K :=
      Nat.eq_of_mul_eq_mul_right hnon0 hcancel
    have himK : StabIm v K = (K : Set (Fin n → ZMod 2)) := by
      refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hsub ?_
      rw [show Nat.card (↑(K : Set (Fin n → ZMod 2))) = Nat.card ↥K from rfl]
      exact himKcard.symm.le
    intro u hu
    obtain ⟨w, hpw⟩ : ∃ w, (u, w) ∈ StabSet v K := by
      have huim : u ∈ StabIm v K := by rw [himK]; exact hu
      obtain ⟨w, hw⟩ := (show ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K from huim)
      exact ⟨w, hw⟩
    refine ⟨w, 0, fun y hy => ?_⟩
    exact mem_stab_implies_criterion v K u w hu hpw y hy
  · -- (⟸): (S) ⟹ im = K (Θ18.3 + Θ18.D) ⟹ |S_v| = |K|·|K⊥| = 2ⁿ
    intro hcrit
    have himK : StabIm v K = (K : Set (Fin n → ZMod 2)) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro u hu
        obtain ⟨w, hpw⟩ := (show ∃ w : Fin n → ZMod 2, (u, w) ∈ StabSet v K from hu)
        exact stabset_fst_mem v K (u, w) hpw
      · intro u hu
        obtain ⟨w, hw⟩ := stab_of_criterion v K hcrit u hu
        exact ⟨w, hw⟩
    have hcardIm : Nat.card ↥(StabIm v K) = Nat.card ↥K := by
      rw [himK]
      rfl
    calc Nat.card ↥(StabSet v K) = Nat.card ↥(StabIm v K) * Nat.card ↥(KOrth K) :=
        stabset_card_prod v K
      _ = Nat.card ↥K * Nat.card ↥(KOrth K) := by rw [hcardIm]
      _ = 2 ^ n := card_K_mul_KOrth K

