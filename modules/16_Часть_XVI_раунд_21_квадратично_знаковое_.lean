/-! ## Часть XVI: раунд 21 — квадратично-знаковое уточнение косплекта (ядро точного L3)

Контекст C37: наивный критерий (S_R) («pc(a&δ&v_low) const mod 4 по a ∈ im») достаточен,
но не необходим — 113 расхождений. Здесь фиксируется квадратично-знаковая структура,
стоящая за этим: фаза сдвига матрицы излучения на δ ∈ LowSub K,
  W_δ(a) := ρ_R[a, a+δ]·(ρ_R[a,a])⁻¹,
равна ω^{(pc(δ&v_low) + 6·pc(a&δ&v_low)) mod 8} (Θ16.2): линейный по δ член
pc(δ&v_low) = natdot (vR v) δ несёт квадратичную поправку 6·pc(a&δ&v_low), где
pc(a&δ&v_low) = natdot3 (vR v) a δ — попкаунт тройного И. Её квадрат (Θ16.4):
  W_δ(a)² = ω^{2·pc(δ&v_low) mod 8}·(−1)^{pc(a&δ&v_low)} —
кубические ±1-поправки 4·pc(a&δ&v_low) ∈ {0,4} mod 8 стабилизерно совместимы
(квадратные/гауссовы фазы допустимы), чем объясняется достаточность-не-необходимость
(S_R). При чётном pc(a&δ&v_low) знак сводится к W_δ² = ω^{2·pc(δ&v_low)} независимо
от a (Θ16.5), а (S_R)-условие pc(a&δ&v_low) const mod 4 равносильно постоянству
фазы сдвига вдоль косплекта (Θ16.6).
-/

/-- Фаза сдвига излучения на δ с квадратичной поправкой (тройное И):
W_δ(a) = ω^{(pc(δ&v_low) + 6·pc(a&δ&v_low)) mod 8}. -/
noncomputable def Wdelta {m r : ℕ} (v : Fin (m + r) → ZMod 2) (a δ : Fin r → ZMod 2) : ℂ :=
  omegaC ^ ((natdot (vR v) δ + 6 * natdot3 (vR v) a δ) % 8)

/-- Θ16.1: диагональ ρ_R постоянна на образе: ρ_R[a,a] = |ker|/|K| при a ∈ RadImFin K
(фаза 8·pc = 0 mod 8 тривиальна). -/
theorem rhoR_diag {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) {a : Fin r → ZMod 2}
    (ha : a ∈ RadImFin K) :
    rhoR v K a a = ((FiberKer K).card : ℂ) / ((Kset K).card : ℂ) := by
  have hz : vecOf (0 : Fin m → ZMod 2) (a + a) ∈ K := by
    rw [pi_add_self, vecOf_00]
    exact K.zero_mem
  rw [rhoR_closed v K a a]
  split
  · next hcond =>
      have h8 : (natdot (vR v) a + 7 * natdot (vR v) a) % 8 = 0 := by omega
      rw [h8, pow_zero, mul_one]
  · next hcond => exact absurd ⟨ha, ha, hz⟩ hcond

/-- Θ16.2: точная фаза сдвига: ρ_R[a, a+δ] = (|ker|/|K|)·W_δ(a) при
a, a+δ ∈ RadImFin K, δ ∈ LowSub K — квадратичное уточнение косплекта. -/
theorem rhoR_shift_phase {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (a δ : Fin r → ZMod 2)
    (ha : a ∈ RadImFin K) (haδ : a + δ ∈ RadImFin K) (hlow : δ ∈ LowSub K) :
    rhoR v K a (a + δ)
      = ((FiberKer K).card : ℂ) / ((Kset K).card : ℂ)
        * omegaC ^ ((natdot (vR v) δ + 6 * natdot3 (vR v) a δ) % 8) := by
  have hsum : a + (a + δ) = δ := by rw [← add_assoc, pi_add_self, zero_add]
  have hz : vecOf (0 : Fin m → ZMod 2) (a + (a + δ)) ∈ K := by
    rw [hsum]
    exact (mem_LowSub K δ).mp hlow
  rw [rhoR_closed v K a (a + δ)]
  split
  · next hcond =>
      have hphase : omegaC ^ ((natdot (vR v) (a + δ) + 7 * natdot (vR v) a) % 8)
          = omegaC ^ ((natdot (vR v) δ + 6 * natdot3 (vR v) a δ) % 8) := by
        refine omega_congr ?_
        have hsh := natdot_shift (vR v) a δ
        omega
      rw [hphase]
  · next hcond => exact absurd ⟨ha, haδ, hz⟩ hcond

/-- Θ16.3: квадрат фазы сдвига: W_δ(a)² = ω^{(2·pc(δ&v_low)+4·pc(a&δ&v_low)) mod 8}. -/
theorem Wdelta_sq {m r : ℕ} (v : Fin (m + r) → ZMod 2) (a δ : Fin r → ZMod 2) :
    Wdelta v a δ * Wdelta v a δ
      = omegaC ^ ((2 * natdot (vR v) δ + 4 * natdot3 (vR v) a δ) % 8) := by
  unfold Wdelta
  rw [← pow_two, ← pow_mul]
  refine omega_congr ?_
  omega

/-- Θ16.4: знаковая структура: W_δ(a)² = ω^{2·pc(δ&v_low) mod 8}·(−1)^{pc(a&δ&v_low)} —
кубические ±1-поправки 4·pc(a&δ&v_low) ∈ {0,4} mod 8 (C37). -/
theorem Wdelta_sq_pm1 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (a δ : Fin r → ZMod 2) :
    Wdelta v a δ * Wdelta v a δ
      = omegaC ^ (2 * natdot (vR v) δ % 8) * (-1 : ℂ) ^ (natdot3 (vR v) a δ) := by
  have hsign : (-1 : ℂ) ^ natdot3 (vR v) a δ = omegaC ^ (4 * natdot3 (vR v) a δ % 8) := by
    calc (-1 : ℂ) ^ natdot3 (vR v) a δ
        = (-1 : ℂ) ^ (natdot3 (vR v) a δ % 2) := neg_one_pow_mod2 _
      _ = (omegaC ^ 4) ^ (natdot3 (vR v) a δ % 2) := by rw [omega4]
      _ = omegaC ^ (4 * (natdot3 (vR v) a δ % 2)) := by rw [← pow_mul]
      _ = omegaC ^ (4 * natdot3 (vR v) a δ % 8) := by
            refine omega_congr ?_
            omega
  unfold Wdelta
  rw [← pow_two, ← pow_mul, hsign, ← pow_add]
  refine omega_congr ?_
  omega

/-- Θ16.5: при чётном pc(a&δ&v_low) знак сводится к W_δ² = ω^{2·pc(δ&v_low)} —
независимо от a (формула квадратично-знакового уточнения, HANDOFF §6.3). -/
theorem Wdelta_sq_of_natdot3_even {m r : ℕ} (v : Fin (m + r) → ZMod 2) (a δ : Fin r → ZMod 2)
    (hQ : natdot3 (vR v) a δ % 2 = 0) :
    Wdelta v a δ * Wdelta v a δ = omegaC ^ (2 * natdot (vR v) δ % 8) := by
  have hsign1 : (-1 : ℂ) ^ natdot3 (vR v) a δ = 1 := by
    rw [neg_one_pow_mod2, hQ, pow_zero]
  rw [Wdelta_sq_pm1, hsign1, mul_one]

/-- Θ16.6: (S_R)-уточнение: pc(a&δ&v_low) ≡ pc(a'&δ&v_low) (mod 4) → W_δ(a) = W_δ(a') —
фаза сдвига постоянна вдоль косплекта с точностью до разрешённых ±1-поправок. -/
theorem Wdelta_congr_mod4 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (a a' δ : Fin r → ZMod 2)
    (h : natdot3 (vR v) a δ % 4 = natdot3 (vR v) a' δ % 4) :
    Wdelta v a δ = Wdelta v a' δ := by
  unfold Wdelta
  refine omega_congr ?_
  omega

/-- Θ16.7: мост к матрице плотности: ρ_R[a, a+δ] = ρ_R[a,a]·W_δ(a) — фаза сдвига
реализуется на ρ_R. -/
theorem rhoR_shift_Wdelta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (a δ : Fin r → ZMod 2)
    (ha : a ∈ RadImFin K) (haδ : a + δ ∈ RadImFin K) (hlow : δ ∈ LowSub K) :
    rhoR v K a (a + δ) = rhoR v K a a * Wdelta v a δ := by
  rw [rhoR_diag v K ha, rhoR_shift_phase v K a δ ha haδ hlow]
  rfl
