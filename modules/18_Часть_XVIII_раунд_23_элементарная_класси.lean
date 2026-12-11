/-! ## Часть XVIII: раунд 23 — элементарная классификация (S_Q): pc₃-линейность и полярная форма

Косплект: cospecSum = ω^{pc(u&v_low)}·Σ_{a∈im} q_w(a), где слагаемое
q_w(a) = ω^{(4·w·a + 6·pc(a&v_low&u)) % 8} принимает значения в {1, i, −1, −i}.
Полярное тождество Θ18.2: q_w(a+a') = q_w(a)·q_w(a')·ω^{2D}, где
D = pc₃(a)+pc₃(a')−pc₃(a+a') — полярная форма β(a,a') (mod 4).
Элементарная классификация: если β ≡ 0 на im×im (pc₃-линейность mod 4), то q_w
мультипликативен на im, и дихотомия скрученного характера Θ13.1 даёт
|Σ| ∈ {0, |im|} — (S_Q) выполнено (Θ18.4). Механизм нуля Θ18.5: если β(r,·) ≡ 0
на im и фаза q_w(r) = ω^4 = −1, то инволюция a ↦ a+r обнуляет сумму.
(S_R) ⟹ pc₃-линейность тривиально (pc₃ ≡ 0 mod 4, Θ18.6); 113 расхождений C37 —
pc₃-линейность с pc₃(a) ≡ 2 mod 4 (кубические ±1-поправки C39).
-/

/-! ### Часть XVIII, блок 0: ℕ-тождества кубического члена -/

/-- Разложение кубического члена на сумме: pc₃(a+a') + 2·Σ(v·u·a·a') = pc₃(a) + pc₃(a')
(поточечно: (x+x').val + 2·x·x' = x.val + x'.val в ZMod 2). -/
lemma natdot3_add2 {n : ℕ} (v x x' u : Fin n → ZMod 2) :
    natdot3 v (x + x') u
      + 2 * (∑ i, (v i).val * (u i).val * (x i).val * (x' i).val)
      = natdot3 v x u + natdot3 v x' u := by
  unfold natdot3
  simp only [Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ptmul ((v i).val * (u i).val) (x i) (x' i)

/-! ### Часть XVIII, блок 1: qchar, полярная форма, pc₃-линейность -/

/-- Фаза слагаемого косплекта: q_w(a) = ω^{(4·w·a + 6·pc(a&v_low&u)) % 8}; значения
в {1, i, −1, −i}, и cospecSum = ω^{pc(u&v_low)}·Σ_{a∈im} q_w(a). -/
noncomputable def qchar {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) : ℂ :=
  omegaC ^ ((4 * natdot w a + 6 * natdot3 (vR v) a u) % 8)

/-- Полярная форма β(a,a') = pc₃(a) + pc₃(a') − pc₃(a+a') (mod 4); ℕ-вычитание
безопасно: pc₃(a+a') ≤ pc₃(a) + pc₃(a') поточечно. -/
def polar4 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a a' : Fin r → ZMod 2) : ℕ :=
  (natdot3 (vR v) a u + natdot3 (vR v) a' u - natdot3 (vR v) (a + a') u) % 4

/-- pc₃-линейность mod 4 на образе: pc₃(a) + pc₃(a') ≡ pc₃(a+a') (mod 4)
для всех a, a' ∈ im — элементарный критерий (S_Q). -/
def pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) : Prop :=
  ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K,
    (natdot3 (vR v) a u + natdot3 (vR v) b u) % 4 = natdot3 (vR v) (a + b) u % 4

/-- pc₃-линейность ⟺ полярная форма β тождественно 0 на im×im. -/
theorem pc3Linear_iff_polar {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    pc3Linear v K u ↔ ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, polar4 v u a b = 0 := by
  constructor
  · intro hlin a ha b hb
    unfold polar4
    have h := natdot3_add2 (vR v) a b u
    have h4 := hlin a ha b hb
    omega
  · intro hp a ha b hb
    have h := natdot3_add2 (vR v) a b u
    have h4 := hp a ha b hb
    unfold polar4 at h4
    omega

/-! ### Часть XVIII, блок 2: редукция косплекта и полярное тождество -/

/-- Θ18.1: косплект = ω^{pc(u&v_low)}·Σ_{a∈im} q_w(a)
((−1)^{w·a}·W_u(a) = ω^{pc(u&v_low)}·q_w(a) поточечно). -/
theorem cospecSum_qchar {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    cospecSum v K u w
      = omegaC ^ (natdot (vR v) u % 8) * ∑ a ∈ RadImFin K, qchar v u w a := by
  classical
  unfold cospecSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : (-1 : ℂ) ^ (natdot w a) = omegaC ^ (4 * natdot w a) := by
    rw [pow_mul, omega4]
  unfold Wdelta qchar
  rw [h1, ← pow_add, ← pow_add]
  refine omega_congr ?_
  omega

/-- Θ18.2 (полярное тождество): q_w(a+a') = q_w(a)·q_w(a')·ω^{2D}, где
D = pc₃(a)+pc₃(a')−pc₃(a+a') ≥ 0 — полярная форма (2D = 4s, ω^{2D} = (−1)^s).
Через natdot_shift и natdot3_add2: разность фаз = −8c − 20t ≡ 4t = 2D (mod 8). -/
theorem qchar_add_polar {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u w a a' : Fin r → ZMod 2) :
    qchar v u w (a + a')
      = qchar v u w a * qchar v u w a'
        * omegaC ^ ((2 * (natdot3 (vR v) a u + natdot3 (vR v) a' u
            - natdot3 (vR v) (a + a') u)) % 8) := by
  classical
  have hn := natdot3_add2 (vR v) a a' u
  have hs := natdot_shift w a a'
  unfold qchar
  rw [← pow_add, ← pow_add]
  refine omega_congr ?_
  have hD : natdot3 (vR v) a u + natdot3 (vR v) a' u
      - natdot3 (vR v) (a + a') u
      = 2 * (∑ i, (vR v i).val * (u i).val * (a i).val * (a' i).val) := by omega
  omega

/-! ### Часть XVIII, блок 3: мультипликативность и главный критерий -/

/-- Θ18.3: pc₃-линейность ⟹ q_w мультипликативен на im
(D ≡ 0 mod 4 ⟹ 2D ≡ 0 mod 8 ⟹ ω^{2D} = 1). -/
theorem qchar_mul_of_pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hlin : pc3Linear v K u) {a b : Fin r → ZMod 2} (ha : a ∈ RadImFin K)
    (hb : b ∈ RadImFin K) :
    qchar v u w (a + b) = qchar v u w a * qchar v u w b := by
  have hz : (2 * (natdot3 (vR v) a u + natdot3 (vR v) b u
      - natdot3 (vR v) (a + b) u)) % 8 = 0 := by
    have h := natdot3_add2 (vR v) a b u
    have h4 := hlin a ha b hb
    omega
  rw [qchar_add_polar v u w a b, hz, pow_zero, mul_one]

/-- Θ18.4 (MAIN): pc₃-линейность для u ⟹ (S_Q) для u: гауссова дихотомия
косплекта |Σ_{a∈im} q_w(a)| ∈ {0, |im|} через Θ13.1 (lam := q_w, ξ := 0). -/
theorem quadCrit_of_pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) {u : Fin r → ZMod 2}
    (hlin : pc3Linear v K u) (w : Fin r → ZMod 2) :
    cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w) = 0
      ∨ cospecSum v K u w * (starRingEnd ℂ) (cospecSum v K u w)
          = (((RadImFin K).card : ℂ) ^ 2) := by
  classical
  have hadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hlam0 : qchar v u w 0 = 1 := by
    unfold qchar
    have hz : (4 * natdot w 0 + 6 * natdot3 (vR v) 0 u) % 8 = 0 := by
      rw [natdot_zero, natdot3_zero_left]
    rw [hz, pow_zero]
  have hlmul : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K,
      qchar v u w (a + b) = qchar v u w a * qchar v u w b := fun a ha b hb =>
    qchar_mul_of_pc3Linear v K u w hlin ha hb
  have hsimpl : ∀ η : Fin r → ZMod 2,
      qchar v u w η * (-1 : ℂ) ^ (natdot 0 η) = qchar v u w η := by
    intro η
    have hd : natdot 0 η = 0 := by
      unfold natdot; simp
    rw [hd, pow_zero, mul_one]
  have hsum : (∑ a ∈ RadImFin K, qchar v u w a = ((RadImFin K).card : ℂ))
      ∨ (∑ a ∈ RadImFin K, qchar v u w a = 0) := by
    rcases twchar_sum_dichotomy (RadImFin K) hadd (qchar v u w) hlam0 hlmul 0 with h1 | h1
    · left
      rw [← h1]
      exact Finset.sum_congr rfl fun η hη => (hsimpl η).symm
    · right
      rw [← h1]
      exact Finset.sum_congr rfl fun η hη => (hsimpl η).symm
  rcases hsum with hS | hS
  · right
    rw [cospecSum_qchar v K u w, map_mul, conj_omega_pow, mul_mul_mul_comm,
      omegaC_mul_pow7, one_mul, hS, map_natCast, pow_two]
  · left
    rw [cospecSum_qchar v K u w, map_mul, conj_omega_pow, mul_mul_mul_comm,
      omegaC_mul_pow7, one_mul, hS, map_zero, zero_mul]

/-! ### Часть XVIII, блок 4: механизм нуля — радикал полярной формы -/

/-- Θ18.5 (механизм нуля): если ∃ r ∈ im с β(a,r) ≡ 0 для всех a ∈ im и
фазой q_w(r) = ω^4 = −1, то инволюция a ↦ a+r даёт Σ q_w(a) = −Σ q_w(a) ⟹
cospecSum = 0. -/
theorem cospecSum_zero_of_radical {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (r : Fin r → ZMod 2) (hr : r ∈ RadImFin K)
    (hpolar : ∀ a ∈ RadImFin K, polar4 v u a r = 0)
    (hphase : (4 * natdot w r + 6 * natdot3 (vR v) r u) % 8 = 4) :
    cospecSum v K u w = 0 := by
  classical
  have hadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hqr : qchar v u w r = -1 := by
    unfold qchar
    rw [hphase, omega4]
  have hneg : ∀ a ∈ RadImFin K, qchar v u w (a + r) = -(qchar v u w a) := by
    intro a ha
    have hp := hpolar a ha
    have hz : (2 * (natdot3 (vR v) a u + natdot3 (vR v) r u
        - natdot3 (vR v) (a + r) u)) % 8 = 0 := by
      unfold polar4 at hp
      omega
    rw [qchar_add_polar v u w a r, hz, pow_zero, mul_one, hqr, mul_neg_one]
  have hreindex : ∑ a ∈ RadImFin K, qchar v u w (a + r)
      = ∑ a ∈ RadImFin K, qchar v u w a := by
    refine Finset.sum_nbij (fun a => a + r)
      (fun a ha => by rw [add_comm a r]; exact hadd r hr a ha) ?_ ?_ (fun a _ => rfl)
    · intro x _ y _ hxy
      have h2 : x + r = y + r := hxy
      exact add_right_cancel h2
    · intro y hy
      refine ⟨y + r, hadd y hy r hr, ?_⟩
      show y + r + r = y
      rw [add_assoc, pi_add_self, add_zero]
  have hS0 : ∑ a ∈ RadImFin K, qchar v u w a
      = -∑ a ∈ RadImFin K, qchar v u w a := by
    calc ∑ a ∈ RadImFin K, qchar v u w a
        = ∑ a ∈ RadImFin K, qchar v u w (a + r) := hreindex.symm
      _ = ∑ a ∈ RadImFin K, -(qchar v u w a) :=
            Finset.sum_congr rfl (fun a ha => hneg a ha)
      _ = -∑ a ∈ RadImFin K, qchar v u w a := by rw [Finset.sum_neg_distrib]
  have hS : ∑ a ∈ RadImFin K, qchar v u w a = 0 := by
    have h2 : (∑ a ∈ RadImFin K, qchar v u w a)
        + (-(∑ a ∈ RadImFin K, qchar v u w a)) = 0 := add_neg_cancel _
    rw [← hS0] at h2
    have h3 : (∑ a ∈ RadImFin K, qchar v u w a) * 2 = 0 := by
      rw [mul_two]; exact h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (by norm_num)
  rw [cospecSum_qchar v K u w, hS, mul_zero]

/-! ### Часть XVIII, блок 5: (S_R) ⟹ pc₃-линейность и новый критерий стабилизерности -/

/-- Θ18.6: (S_R) ⟹ pc₃-линейность для всех u ∈ LowSub K (тривиально: pc₃ ≡ 0 mod 4). -/
theorem pc3Linear_of_SRCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (hS : SRCrit v K)
    (u : Fin r → ZMod 2) (hu : u ∈ LowSub K) : pc3Linear v K u := by
  intro a ha b hb
  have h1 := hS u hu a ha
  have h2 := hS u hu b hb
  have h3 := hS u hu (a + b) (radImFin_add_mem K ha hb)
  omega

/-- Θ18.7 (новый элементарный критерий L3): pc₃-линейность на всём LowSub K ⟹
стабилизерность ρ_R. Строго слабее (S_R): объясняет 113 расхождений C37. -/
theorem stabR_of_pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (hlin : ∀ u ∈ LowSub K, pc3Linear v K u) : StabR v K :=
  (stabR_iff_quadCrit v K).mpr (fun u hu w => quadCrit_of_pc3Linear v K (hlin u hu) w)
