/-! ## Часть XXII: фаза самого S — Brown-инвариант (C45)

При S ≠ 0 гауссова сумма S_w = Σ_{a∈im} q_w(a) раскладывается как
S_w = ‖S_w‖·ω^{Br}, где Br ∈ Z₈ — Brown-инвариант; 2·Br ≡ j₀ (mod 8),
j₀ = 4·w·b₀ + 6·pc₃(b₀) — фаза квадрата из Θ21.MAIN'. Arf-связка:
Br ≡ pc₃(b₀) (mod 2). -/

section PartXXII

/-- ω ≠ 0. -/
lemma omegaC_ne_zero : omegaC ≠ 0 := by
  unfold omegaC
  exact Complex.exp_ne_zero _

/-- Всякий 4-й корень из единицы — степень ω. -/
lemma exists_omegaC_of_pow4 {y : ℂ} (hy : y ^ 4 = 1) : ∃ j : ℕ, y = omegaC ^ j := by
  have h22 : (y ^ 2) ^ 2 = 1 := by
    have h2 : (y ^ 2) ^ 2 = y ^ 4 := by rw [← pow_mul]
    rw [h2, hy]
  rcases sq_eq_one_iff.mp h22 with h2 | h2
  · rcases sq_eq_one_iff.mp h2 with h1 | h1
    · exact ⟨0, h1.trans (pow_zero _).symm⟩
    · exact ⟨4, h1.trans omega4.symm⟩
  · -- y² = −1 = ω⁴: (y/ω²)² = 1, значит y = ±ω²
    have hne2 : omegaC ^ 2 ≠ 0 := by
      intro hz0
      have h1 := omega_gabs 2
      rw [hz0, zero_mul] at h1
      exact zero_ne_one h1
    have hwy : (y / omegaC ^ 2) ^ 2 = 1 := by
      have hp4 : (omegaC ^ 2) ^ 2 = omegaC ^ 4 := by rw [← pow_mul]
      rw [div_pow, hp4, h2, omega4]
      exact div_self (by norm_num)
    rcases sq_eq_one_iff.mp hwy with hw1 | hw1
    · exact ⟨2, ((div_eq_iff hne2).mp hw1).trans (one_mul _)⟩
    · refine ⟨6, ?_⟩
      have hy2 : y = (-1 : ℂ) * omegaC ^ 2 := (div_eq_iff hne2).mp hw1
      rw [hy2, ← omega4, ← pow_add]

/-- Всякий 8-й корень из единицы — степень ω. -/
lemma exists_omegaC_of_pow8 {z : ℂ} (hz : z ^ 8 = 1) : ∃ k : ℕ, z = omegaC ^ k := by
  have h44 : (z ^ 4) ^ 2 = 1 := by
    have h8 : z ^ 8 = (z ^ 4) ^ 2 := by ring
    rw [← h8, hz]
  rcases sq_eq_one_iff.mp h44 with h4 | h4
  · exact exists_omegaC_of_pow4 h4
  · -- z⁴ = −1 = ω⁴: w = z·ω⁷ удовлетворяет w⁴ = 1, и z = w·ω
    have hw : (z * omegaC ^ 7) ^ 4 = 1 := by
      rw [mul_pow, ← pow_mul]
      have h28 : omegaC ^ (7 * 4) = omegaC ^ 4 := omega_congr (by norm_num)
      rw [h28, h4, omega4]
      ring
    obtain ⟨j, hj⟩ := exists_omegaC_of_pow4 hw
    refine ⟨j + 1, ?_⟩
    have hw71 : omegaC ^ 7 * omegaC = 1 := by
      rw [← pow_succ, show (7 : ℕ) + 1 = 8 by norm_num, omega8]
    have hzz : z * (omegaC ^ 7 * omegaC) = omegaC ^ j * omegaC := by
      rw [← mul_assoc, hj]
    rw [hw71, mul_one] at hzz
    rw [pow_succ]
    exact hzz

/-- Корень из ω-степени: z² = ω^{2·Br} ⟹ z = ω^{Br} ∨ z = ω^{Br+4}
(знак ± поглощается сдвигом на 4, так как ω⁴ = −1). -/
lemma eq_or_neg_of_sq_eq_omegaC {Br : ℕ} {z : ℂ} (hz : z ^ 2 = omegaC ^ (2 * Br)) :
    z = omegaC ^ Br ∨ z = omegaC ^ (Br + 4) := by
  have hgg : omegaC ^ Br * (starRingEnd ℂ) (omegaC ^ Br) = 1 := omega_gabs Br
  have hgne : (starRingEnd ℂ) (omegaC ^ Br) ≠ 0 := by
    intro hcon
    rw [hcon, mul_zero] at hgg
    exact zero_ne_one hgg
  have hinv : ((starRingEnd ℂ) (omegaC ^ Br))⁻¹ = omegaC ^ Br := by
    have h1 : (starRingEnd ℂ) (omegaC ^ Br) = (omegaC ^ Br)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hgg)
    rw [h1, inv_inv]
  have h1 : omegaC ^ (2 * Br) = omegaC ^ Br * omegaC ^ Br := by
    rw [two_mul, pow_add]
  have ht : (z * (starRingEnd ℂ) (omegaC ^ Br)) ^ 2 = 1 := by
    rw [mul_pow, hz, h1, pow_two (starRingEnd ℂ (omegaC ^ Br))]
    calc (omegaC ^ Br * omegaC ^ Br)
        * ((starRingEnd ℂ) (omegaC ^ Br) * (starRingEnd ℂ) (omegaC ^ Br))
        = (omegaC ^ Br * (starRingEnd ℂ) (omegaC ^ Br)) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [omega_gabs Br]
      _ = 1 := by norm_num
  have hzz : z = z * (starRingEnd ℂ) (omegaC ^ Br) * ((starRingEnd ℂ) (omegaC ^ Br))⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ hgne, mul_one]
  rcases sq_eq_one_iff.mp ht with ht1 | ht2
  · left
    calc z = z * (starRingEnd ℂ) (omegaC ^ Br) * ((starRingEnd ℂ) (omegaC ^ Br))⁻¹ := hzz
      _ = 1 * ((starRingEnd ℂ) (omegaC ^ Br))⁻¹ := by rw [ht1]
      _ = omegaC ^ Br := by rw [hinv, one_mul]
  · right
    have hzneg : z = -(omegaC ^ Br) := by
      calc z = z * (starRingEnd ℂ) (omegaC ^ Br) * ((starRingEnd ℂ) (omegaC ^ Br))⁻¹ := hzz
        _ = (-1 : ℂ) * ((starRingEnd ℂ) (omegaC ^ Br))⁻¹ := by rw [ht2]
        _ = -(omegaC ^ Br) := by rw [hinv, neg_mul, one_mul]
    rw [hzneg, pow_add, omega4]
    ring

/-- Норма qchar'а равна 1 (значения q_w лежат на единичной окружности). -/
lemma norm_qchar {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) :
    ‖qchar v u w a‖ = 1 := by
  have h1 : qchar v u w a * (starRingEnd ℂ) (qchar v u w a) = 1 := omega_gabs _
  have h2 : Complex.normSq (qchar v u w a) = (1 : ℝ) := Complex.ofReal_inj.mp (by
    rw [← Complex.mul_conj]; exact h1)
  have h3 : ‖qchar v u w a‖ ^ 2 = 1 := by rw [Complex.sq_norm]; exact h2
  have h4 : 0 ≤ ‖qchar v u w a‖ := norm_nonneg _
  rcases sq_eq_one_iff.mp h3 with h6 | h6
  · exact h6
  · linarith

/-- Константа M = |im|·|rad β| — модуль гауссовой суммы. -/
def cardM {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) : ℝ :=
  ((RadImFin K).card : ℝ) * ((radBetaFin v K u).card : ℝ)

lemma cardM_ne_zero (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    cardM v K u ≠ 0 := by
  have h1 : 0 < (RadImFin K).card := radImFin_card_pos K
  have h2 : 0 < (radBetaFin v K u).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_radBetaFin v K u⟩
  unfold cardM
  rw [Ne, mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero]
  exact not_or_intro (Nat.ne_of_gt h1) (Nat.ne_of_gt h2)

set_option maxHeartbeats 1000000 in
/-- Θ22.core: квадрат гауссовой суммы через модуль:
S² = ‖S‖²·ω^{2·Br₀} для b₀ ∈ Z, Br₀ = 2·w·b₀ + 3·pc₃(b₀), при S ≠ 0. -/
theorem qcharSum_sq_norm {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2
          * omegaC ^ (2 * (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u)) := by
  rcases qcharSum_sq_exact v K u w b₀ hb₀ with h0 | h2
  · exact absurd ((sq_eq_zero_iff).mp h0) hS
  have hnormC : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2
      = ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ) := by
    have h1 : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2
        = ↑(‖(∑ a ∈ RadImFin K, qchar v u w a)‖ ^ 2) :=
      (Complex.ofReal_pow _ _).symm
    have h2' : ‖(∑ a ∈ RadImFin K, qchar v u w a)‖ ^ 2
        = ‖(∑ a ∈ RadImFin K, qchar v u w a) ^ 2‖ := (Complex.norm_pow _ _).symm
    rw [h1, h2', h2, Complex.norm_mul, Complex.norm_mul, norm_qchar, mul_one,
      Complex.norm_natCast, Complex.norm_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hq : qchar v u w b₀
      = omegaC ^ (2 * (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u)) := by
    unfold qchar
    exact omega_congr (by omega)
  rw [h2, hnormC, hq]

set_option maxHeartbeats 10000000 in
/-- Θ22.exists: при S ≠ 0 фаза гауссовой суммы — степень ω:
S = ‖S‖·ω^{Br₀} или S = ‖S‖·ω^{Br₀+4}, Br₀ = 2·w·b₀ + 3·pc₃(b₀) для b₀ ∈ Z. -/
theorem exists_brownExp {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    ∃ k : ℕ, (∑ a ∈ RadImFin K, qchar v u w a)
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) * omegaC ^ k := by
  classical
  have hZne : (zsetFin v K u).Nonempty := by
    by_contra hcon
    have hZ : zsetFin v K u = ∅ := by
      by_contra hc
      exact hcon (Finset.nonempty_iff_ne_empty.mpr hc)
    have h2 := qcharSum_sq_zsetFin v K u w
    rw [hZ, Finset.sum_empty, mul_zero] at h2
    exact hS ((sq_eq_zero_iff).mp h2)
  obtain ⟨b₀, hb₀⟩ := hZne
  have hcore := qcharSum_sq_norm v K u w b₀ hb₀ hS
  have hnormne : ‖(∑ a ∈ RadImFin K, qchar v u w a)‖ ≠ 0 := norm_ne_zero_iff.mpr hS
  have hofne : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hnormne
  have hz2 : ((∑ a ∈ RadImFin K, qchar v u w a)
      / ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖) ^ 2
      = omegaC ^ (2 * (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u)) := by
    rw [div_pow, hcore]
    field_simp
  rcases eq_or_neg_of_sq_eq_omegaC hz2 with hz | hz
  · refine ⟨2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u, ?_⟩
    calc (∑ a ∈ RadImFin K, qchar v u w a)
        = (∑ a ∈ RadImFin K, qchar v u w a)
            / ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖
              * ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ := (div_mul_cancel₀ _ hofne).symm
      _ = omegaC ^ (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u)
            * ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ := by rw [hz]
      _ = ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖
            * omegaC ^ (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u) := by ring
  · refine ⟨2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u + 4, ?_⟩
    calc (∑ a ∈ RadImFin K, qchar v u w a)
        = (∑ a ∈ RadImFin K, qchar v u w a)
            / ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖
              * ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ := (div_mul_cancel₀ _ hofne).symm
      _ = omegaC ^ (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u + 4)
            * ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ := by rw [hz]
      _ = ↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖
            * omegaC ^ (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u + 4) := by ring

/-- Brown-экспонента — фаза гауссовой суммы (mod 8). -/
noncomputable def brownExp {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) : ℕ :=
  Classical.choose (exists_brownExp v K u w hS)

/-- Спецификация brownExp. -/
theorem brownExp_spec {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    (∑ a ∈ RadImFin K, qchar v u w a)
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) * omegaC ^ (brownExp v K u w hS) :=
  Classical.choose_spec (exists_brownExp v K u w hS)

set_option maxHeartbeats 1000000 in
/-- Θ22.sq: 2·Br ≡ j₀ = 4·w·b₀ + 6·pc₃(b₀) (mod 8) для любого b₀ ∈ Z. -/
theorem brownExp_sq {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    (2 * brownExp v K u w hS) % 8
      = (4 * natdot w b₀ + 6 * natdot3 (vR v) b₀ u) % 8 := by
  have hcore := qcharSum_sq_norm v K u w b₀ hb₀ hS
  have hspec := brownExp_spec v K u w hS
  have hne : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2 ≠ 0 := by
    intro hzero
    have h1 : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) = 0 :=
      (sq_eq_zero_iff).mp hzero
    rw [Complex.ofReal_eq_zero, norm_eq_zero] at h1
    exact hS h1
  have e1 : (omegaC ^ brownExp v K u w hS) ^ 2
      = omegaC ^ (2 * brownExp v K u w hS) := by
    rw [pow_two, ← pow_add, two_mul]
  have hsq1 : (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
      = ((↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ)
          * omegaC ^ (brownExp v K u w hS)) ^ 2 :=
    congrArg (fun t : ℂ => t ^ 2) hspec
  have hsq2 : ((↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ)
      * omegaC ^ (brownExp v K u w hS)) ^ 2
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2
          * omegaC ^ (2 * brownExp v K u w hS) := by
    rw [mul_pow, e1]
  have heq : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2
      * omegaC ^ (2 * brownExp v K u w hS)
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ^ 2
          * omegaC ^ (2 * (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u)) :=
    (hsq1.trans hsq2).symm.trans hcore
  have hcanc : omegaC ^ (2 * brownExp v K u w hS)
      = omegaC ^ (2 * (2 * natdot w b₀ + 3 * natdot3 (vR v) b₀ u)) :=
    mul_left_cancel₀ hne heq
  have h8 := omega_pow_inj hcanc
  omega

/-- Θ22.arf: Br ≡ pc₃(b₀) (mod 2) — Arf-связка Brown-инварианта. -/
theorem brownExp_arf {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    brownExp v K u w hS % 2 = natdot3 (vR v) b₀ u % 2 := by
  have hmod := brownExp_sq v K u w b₀ hb₀ hS
  omega

end PartXXII
