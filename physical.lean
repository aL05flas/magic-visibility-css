import Mathlib

/-!
# physical.lean — физический слой pixel-модели: полная Lean-формализация

Замыкает пункт 5 аудита допущений (REPORT_ROUND7 §0.1): весь физический слой
переведён в Lean без гипотез.

* Часть I — база (копия проверенных определений и лемм из Round5.lean):
  natdot, natdot3, omegaC = exp(iπ/4), gfun v x = ω^(|v·x| mod 8).
* Часть II — комплексные хелперы: ω·conj(ω) = 1, |gfun v x| = 1,
  conj(ω^m) = ω^(7m).
* Часть III — Теорема A (ω-теорема): gfun v (x+k) · conj(gfun v x)
  = ω^(|v·k| mod 8) · conj(ω^(2|v·x·k| mod 8)).
* Часть IV — Теорема B: Visible v K A ⟺ (линейная ветка ∨ кубическая ветка),
  т.е. честное определение видимости (crit_new) ⟺ ω-критерий (crit_omega).
* Часть V — Теорема C: ED/deltaA (точная векторная запись delta_frobenius),
  Δ_A > 0 ⟺ Visible. Доказательства: невидимость ⟹ ED = 0 (постоянство g
  на классах K_A, char 2); видимость ⟹ ∃ witness-запись ED ≠ 0 (Re-аргумент
  в форме Σ normSq(ζ−1) = 0 при |ζ| = 1 ⟹ все ζ = 1).

Замечание: в Mathlib 4.36.0 нет константы `Complex.conj`; сопряжение —
`(starRingEnd ℂ) z`.
-/

noncomputable section

open scoped Classical

/-! ## Часть I: база (из Round5.lean, AXLE 0/0) -/

def natdot {n : ℕ} (v w : Fin n → ZMod 2) : ℕ := ∑ i, (v i).val * (w i).val

def natdot3 {n : ℕ} (v x k : Fin n → ZMod 2) : ℕ :=
  ∑ i, (v i).val * (x i).val * (k i).val

def omegaC : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

def gfun {n : ℕ} (v x : Fin n → ZMod 2) : ℂ := omegaC ^ (natdot v x % 8)

lemma pt_z2 (a b : ZMod 2) : (a + b).val + 2 * a.val * b.val = a.val + b.val := by
  rw [ZMod.val_add]
  have ha := ZMod.val_lt (n := 2) a
  have hb := ZMod.val_lt (n := 2) b
  interval_cases a.val <;> interval_cases b.val <;> norm_num

lemma ptmul (c : ℕ) (a b : ZMod 2) :
    c * (a + b).val + 2 * (c * a.val * b.val) = c * a.val + c * b.val := by
  have h := pt_z2 a b
  calc c * (a + b).val + 2 * (c * a.val * b.val)
      = c * ((a + b).val + 2 * a.val * b.val) := by ring
    _ = c * (a.val + b.val) := by rw [h]
    _ = c * a.val + c * b.val := by ring

lemma natdot_shift {n : ℕ} (v x k : Fin n → ZMod 2) :
    natdot v (x + k) + 2 * natdot3 v x k = natdot v x + natdot v k := by
  unfold natdot natdot3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ptmul (v i).val (x i) (k i)

lemma omega8 : omegaC ^ 8 = 1 := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((8 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma omega4 : omegaC ^ 4 = -1 := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

lemma omega_sq_I : omegaC ^ 2 = Complex.I := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma I_ne_one : Complex.I ≠ 1 := by
  intro h
  have h1 : Complex.I * Complex.I = 1 := by rw [h]; norm_num
  rw [Complex.I_mul_I] at h1
  norm_num at h1

lemma omega_ne_one : omegaC ≠ 1 := by
  intro h
  have h4 := omega4
  rw [h] at h4
  norm_num at h4

lemma pow_mod8 (m : ℕ) : omegaC ^ m = omegaC ^ (m % 8) := by
  have h : m = 8 * (m / 8) + m % 8 := by omega
  conv_lhs => rw [h]
  rw [pow_add, pow_mul, omega8, one_pow, one_mul]

lemma omega_pow_six : omegaC ^ 6 = -Complex.I := by
  have h : (6 : ℕ) = 4 + 2 := by norm_num
  rw [h, pow_add, omega4, omega_sq_I]
  ring

lemma omega_pow_ne_one (d : ℕ) (hd : d % 8 ≠ 0) : omegaC ^ d ≠ 1 := by
  have hlt : d % 8 < 8 := Nat.mod_lt d (by norm_num)
  rw [pow_mod8 d]
  interval_cases d % 8
  · exact absurd rfl hd
  · simpa using omega_ne_one
  · intro h; rw [omega_sq_I] at h; exact I_ne_one h
  · intro h
    have e6 : omegaC ^ 6 = omegaC ^ 3 * omegaC ^ 3 := by
      rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add]
    rw [h, mul_one] at e6
    have h6 := omega_pow_six
    rw [e6] at h6
    have hI : Complex.I * (1 : ℂ) = Complex.I * (-Complex.I) := by rw [h6]
    rw [mul_one, mul_neg, Complex.I_mul_I, neg_neg] at hI
    exact I_ne_one hI
  · intro h
    rw [omega4] at h
    norm_num at h
  · intro h
    have f : omegaC ^ 5 = omegaC ^ 4 * omegaC := by
      rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, pow_one]
    rw [omega4, neg_mul, one_mul] at f
    rw [h] at f
    have hω : omegaC = -1 := by
      have t := congrArg (fun z : ℂ => -z) f
      rw [neg_neg] at t
      exact t.symm
    have h4 : omegaC ^ 4 = 1 := by rw [hω]; norm_num
    rw [omega4] at h4
    norm_num at h4
  · intro h
    have h6 := omega_pow_six
    rw [h] at h6
    have hI : Complex.I * (1 : ℂ) = Complex.I * (-Complex.I) := by rw [h6]
    rw [mul_one, mul_neg, Complex.I_mul_I, neg_neg] at hI
    exact I_ne_one hI
  · intro h
    have g : omegaC ^ 8 = omegaC ^ 7 * omegaC := by
      rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ]
    rw [h, one_mul] at g
    rw [omega8] at g
    exact omega_ne_one g.symm

/-! ## Часть II: комплексные хелперы -/

lemma omega_congr {a b : ℕ} (h : a % 8 = b % 8) : omegaC ^ a = omegaC ^ b := by
  conv_lhs => rw [pow_mod8]
  conv_rhs => rw [pow_mod8]
  rw [h]

lemma cconj_mul_I (r : ℝ) : (starRingEnd ℂ) (r * Complex.I) = -(r * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

lemma cconj_pi4 : (starRingEnd ℂ) (Real.pi / 4 * Complex.I) = -(Real.pi / 4 * Complex.I) := by
  have h4 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by norm_num
  rw [h4, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

lemma omega_conj : omegaC * (starRingEnd ℂ) omegaC = 1 := by
  rw [omegaC, ← Complex.exp_conj, ← Complex.exp_add, cconj_pi4, add_neg_cancel,
    Complex.exp_zero]

lemma omega_gabs (m : ℕ) : omegaC ^ m * (starRingEnd ℂ) (omegaC ^ m) = 1 := by
  rw [map_pow (starRingEnd ℂ), ← mul_pow, omega_conj, one_pow]

lemma gabs {n : ℕ} (v x : Fin n → ZMod 2) :
    gfun v x * (starRingEnd ℂ) (gfun v x) = 1 := by
  unfold gfun
  exact omega_gabs _

lemma conj_omega_pow (m : ℕ) : (starRingEnd ℂ) (omegaC ^ m) = omegaC ^ (7 * m) := by
  rw [map_pow (starRingEnd ℂ)]
  have h7 : omegaC ^ 7 * omegaC = 1 := by
    rw [← pow_succ, show (7 : ℕ) + 1 = 8 by norm_num, omega8]
  have h3 : (starRingEnd ℂ) omegaC * omegaC = 1 := by
    rw [mul_comm]; exact omega_conj
  have hc : (starRingEnd ℂ) omegaC = omegaC ^ 7 := by
    have e1 : omegaC ^ 7 = (omegaC : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left h7
    have e2 : (starRingEnd ℂ) omegaC = (omegaC : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left h3
    exact e2.trans e1.symm
  rw [hc, pow_mul]

lemma normSq_gfun {n : ℕ} (v x : Fin n → ZMod 2) : Complex.normSq (gfun v x) = 1 := by
  have hg := gabs v x
  rw [Complex.mul_conj] at hg
  exact Complex.ofReal_injective hg

lemma normSq_gmul {n : ℕ} (v : Fin n → ZMod 2) (a b : Fin n → ZMod 2) :
    Complex.normSq (gfun v a * (starRingEnd ℂ) (gfun v b)) = 1 := by
  rw [Complex.normSq_mul, Complex.normSq_conj, normSq_gfun, normSq_gfun, mul_one]

/-! ## Часть III: теорема A (ω-теорема) -/

theorem omega_theorem {n : ℕ} (v x k : Fin n → ZMod 2) :
    gfun v (x + k) * (starRingEnd ℂ) (gfun v x)
      = omegaC ^ (natdot v k % 8) * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v x k % 8)) := by
  have hs := natdot_shift v x k
  unfold gfun
  rw [conj_omega_pow, ← pow_add, conj_omega_pow, ← pow_add]
  refine omega_congr ?_
  omega

/-! ## Часть IV: теорема B — Visible ⟺ (линейная ∨ кубическая ветка) -/

/-- Честное определение видимости (crit_new): g не постоянна на классах K_A. -/
def Visible {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) : Prop :=
  ∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ ∃ x ∈ K, gfun v x ≠ gfun v (x + k)

lemma natdot_zero {n : ℕ} (v : Fin n → ZMod 2) : natdot v 0 = 0 := by
  unfold natdot
  exact Finset.sum_eq_zero fun i => by simp

lemma gfun_zero {n : ℕ} (v : Fin n → ZMod 2) : gfun v 0 = 1 := by
  unfold gfun
  have h : natdot v 0 % 8 = 0 := by rw [natdot_zero]
  rw [h, pow_zero]

theorem visible_iff {n : ℕ} (v : Fin n → ZMod 2) (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A : Finset (Fin n)) :
    Visible v K A ↔
      ((∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ natdot v k % 8 ≠ 0) ∨
       (∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ ∃ x ∈ K, 2 * natdot3 v x k % 8 ≠ natdot v k % 8)) := by
  constructor
  · rintro ⟨k, hk, hA, x, hx, hne⟩
    by_cases hnd : natdot v k % 8 = 0
    · right
      refine ⟨k, hk, hA, x, hx, ?_⟩
      intro heq
      have h2 := omega_theorem v x k
      rw [← heq] at h2
      rw [omega_gabs] at h2
      have hcx : (starRingEnd ℂ) (gfun v x) ≠ 0 := by
        intro hc
        have hg := gabs v x
        rw [hc, mul_zero] at hg
        exact one_ne_zero hg.symm
      exact hne (mul_right_cancel₀ hcx (by rw [h2, gabs v x])).symm
    · left
      exact ⟨k, hk, hA, hnd⟩
  · rintro (⟨k, hk, hA, hnd⟩ | ⟨k, hk, hA, x, hx, hnd⟩)
    · refine ⟨k, hk, hA, 0, Submodule.zero_mem K, ?_⟩
      rw [zero_add, gfun_zero]
      unfold gfun
      have hd8 : (natdot v k % 8) % 8 ≠ 0 := by omega
      exact (omega_pow_ne_one _ hd8).symm
    · refine ⟨k, hk, hA, x, hx, ?_⟩
      intro heq
      have h2 := omega_theorem v x k
      rw [← heq] at h2
      rw [gabs v x] at h2
      rw [conj_omega_pow, ← pow_add, pow_mod8] at h2
      have hE : (natdot v k % 8 + 7 * (2 * natdot3 v x k % 8)) % 8 ≠ 0 := by
        have ha8 : natdot v k % 8 < 8 := Nat.mod_lt _ (by norm_num)
        have hb8 : 2 * natdot3 v x k % 8 < 8 := Nat.mod_lt _ (by norm_num)
        omega
      exact absurd h2.symm (omega_pow_ne_one _ (by omega))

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

/-! ## Часть VII: раунд 10 — стабилизаторный критерий (C27)

Фаза g_v|_K — характер группы K ⟺ ∀x k∈K, natdot3 v x k ≡ 0 (mod 4)
(«квадратичной фазы нет»). По теореме Гросса (дискретный Гудсон) характер ⟹ |ψ_v⟩ —
стабилизатор ⟹ Wigner-позитивность (N = 0); мост к N валидирован численно (conj10_wigner).
Следствия: характер ⟹ все веса wt(v&k) ≡ 0 (mod 4) (Т10.2); при характере видимость
(univ) ⟺ ∃k∈K: wt(v&k) ≡ 4 (mod 8) (Т10.3) — объясняет 63 Wigner-позитивных «исключения»
на контрпримере n=9: вся линейная ветка у них — свидетели веса 4 (Z-тип).
-/

/-- Т10.1а: если квадратичной фазы нет (natdot3 ≡ 0 mod 4), то g мультипликативна на K. -/
theorem gfun_char_of_natdot4 {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : ∀ x ∈ K, ∀ k ∈ K, natdot3 v x k % 4 = 0) :
    ∀ x ∈ K, ∀ k ∈ K, gfun v (x + k) = gfun v x * gfun v k := by
  intro x hx k hk
  have hc := h x hx k hk
  have hd8 : 2 * natdot3 v x k % 8 = 0 := by omega
  have ht := omega_theorem v x k
  have h1 : omegaC ^ (2 * natdot3 v x k % 8) = 1 := by
    rw [hd8]; simp
  rw [h1, map_one, mul_one] at ht
  have hgx' : (starRingEnd ℂ) (gfun v x) * gfun v x = 1 := by
    rw [mul_comm]; exact gabs v x
  calc gfun v (x + k)
      = (gfun v (x + k) * (starRingEnd ℂ) (gfun v x)) * gfun v x := by
        rw [mul_assoc, hgx', mul_one]
    _ = omegaC ^ (natdot v k % 8) * gfun v x := by rw [ht]
    _ = gfun v k * gfun v x := rfl
    _ = gfun v x * gfun v k := by rw [mul_comm]

/-- Т10.1б: мультипликативность g на K влечёт отсутствие квадратичной фазы. -/
theorem natdot4_of_gfun_char {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hchar : ∀ x ∈ K, ∀ k ∈ K, gfun v (x + k) = gfun v x * gfun v k) :
    ∀ x ∈ K, ∀ k ∈ K, natdot3 v x k % 4 = 0 := by
  intro x hx k hk
  have hxk : x + k ∈ K := Submodule.add_mem K hx hk
  have ht := omega_theorem v x k
  rw [hchar x hx k hk] at ht
  have hgx := gabs v x
  have hl : gfun v x * gfun v k * (starRingEnd ℂ) (gfun v x)
      = gfun v k * (gfun v x * (starRingEnd ℂ) (gfun v x)) := by ring
  rw [hl, hgx, mul_one] at ht
  have hnz : omegaC ^ (natdot v k % 8) ≠ 0 := by
    intro hz
    have hg := omega_gabs (natdot v k % 8)
    rw [hz, map_zero] at hg
    norm_num at hg
  have hcz : (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v x k % 8)) = 1 := by
    apply mul_left_cancel₀ hnz
    rw [mul_one]
    exact ht.symm
  have hg := omega_gabs (2 * natdot3 v x k % 8)
  rw [hcz, mul_one] at hg
  have hd8 : 2 * natdot3 v x k % 8 = 0 := by
    by_contra hc0
    have hne := omega_pow_ne_one (2 * natdot3 v x k) hc0
    rw [pow_mod8] at hne
    exact absurd hg hne
  omega

/-- Т10.1: стабилизаторный критерий — g_v|_K характер ⟺ квадратичной фазы нет. -/
theorem gfun_char_iff_natdot4 {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∀ x ∈ K, ∀ k ∈ K, gfun v (x + k) = gfun v x * gfun v k) ↔
      ∀ x ∈ K, ∀ k ∈ K, natdot3 v x k % 4 = 0 :=
  ⟨natdot4_of_gfun_char v K, gfun_char_of_natdot4 v K⟩

/-- Т10.2: характер ⟹ все веса wt(v&k) ≡ 0 (mod 4) (значения фазы ±1). -/
theorem natdot4_of_char {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hchar : ∀ x ∈ K, ∀ k ∈ K, gfun v (x + k) = gfun v x * gfun v k) :
    ∀ k ∈ K, natdot v k % 4 = 0 := by
  intro k hk
  have h1 := hchar k hk k hk
  have h0 : k + k = 0 := pi_add_self k
  rw [h0, gfun_zero] at h1
  have hpow : gfun v k * gfun v k = omegaC ^ (2 * natdot v k % 8) := by
    show omegaC ^ (natdot v k % 8) * omegaC ^ (natdot v k % 8)
        = omegaC ^ (2 * natdot v k % 8)
    rw [← pow_add]
    exact omega_congr (by omega)
  have h1' : omegaC ^ (2 * natdot v k % 8) = 1 := by rw [← hpow]; exact h1.symm
  have hd8 : 2 * natdot v k % 8 = 0 := by
    by_contra hc
    have hne := omega_pow_ne_one (2 * natdot v k) hc
    rw [pow_mod8] at hne
    exact absurd h1' hne
  omega

/-- Т10.3: при характере видимость (univ) ⟺ есть линейный свидетель веса 4 (mod 8). -/
theorem visible_char_iff {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hchar : ∀ x ∈ K, ∀ k ∈ K, gfun v (x + k) = gfun v x * gfun v k) :
    (Visible v K Finset.univ ↔ ∃ k ∈ K, natdot v k % 8 = 4) := by
  constructor
  · intro hvis
    obtain ⟨k0, hk0, hq⟩ := (visible_univ v K).mp hvis
    have h4 : natdot v k0 % 4 = 0 := natdot4_of_char v K hchar k0 hk0
    exact ⟨k0, hk0, by omega⟩
  · intro ⟨k, hk, hq⟩
    exact (visible_univ v K).mpr ⟨k, hk, by omega⟩

/-! ### Часть VII (дополнение): полный стабилизаторный критерий (S)

Численно (conj10_wigner, валидировано матричной диагностикой) установлено:
характер — достаточное, но НЕ необходимое условие Wigner-позитивности. На
контрпримере n=9 есть 28 v с N = 0 вне (A); например v = 6 (фаза i^a, a —
координата вдоль k₁ = 255): |ψ₆⟩ — стабилизаторное состояние с квадратичной
(«кластерной») фазой — 512 стабилизирующих Поливов (матричная проверка).

Полный критерий (S) (выведен из условий на собственные Поливы, C27):
  (S)(v) ⟺ ∀u∈K: t := v&u ∈ K^⊥ (wt(y&t) чётно ∀y∈K) и
             y ↦ wt(y&t)/2 mod 2 линейно на K.
В конгруэнтной форме ниже: ∀u∈K ∃s (линейный функционал natdot s) и константа c,
что natdot3 v y u + 2·natdot s y ≡ c (mod 4) при всех y∈K. При y = 0 левая часть
равна 0, поэтому c = 0 — форма эквивалентна «wt/2 линейно». (S) ⟹ |ψ_v⟩
стабилизатор (группа G = {(u, w(u)+s): u∈K, s∈SZ}, изотропность и λ-условие
автоматичны из симметрии wt(u&v&y) = wt(y&v&u)) ⟹ N = 0 (Гросс, нечётные n).
(A) ⟹ (S) — формализовано ниже (натдот-функционал s = 0).
-/

lemma mul_self_val_z2 (z : ZMod 2) : z.val * z.val = z.val := by
  have h := ZMod.val_lt (n := 2) z
  interval_cases z.val <;> norm_num

/-- natdot3 v u u = natdot v u: (u i)² = u i в ZMod 2. -/
theorem natdot3_self {n : ℕ} (v u : Fin n → ZMod 2) : natdot3 v u u = natdot v u := by
  unfold natdot3 natdot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  exact congrArg (fun c : ℕ => (v i).val * c) (mul_self_val_z2 (u i))

/-- Критерий (S): ∀u∈K сдвиг-фаза натянута на линейный функционал.
При y = 0 константа вынужденно равна 0, т.е. форма эквивалентна:
(i) natdot3 v y u чётно по y∈K (t = v&u ∈ K^⊥), (ii) y ↦ wt(y&t)/2 линейно на K. -/
def StabCriterion {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ u ∈ K, ∃ s : Fin n → ZMod 2, ∃ c : ℕ,
    ∀ y ∈ K, (natdot3 v y u + 2 * natdot s y) % 4 = c

/-- (A) ⟹ (S): характер — «линейный случай» стабилизаторного критерия
(функционал s = 0, константа c = 0). -/
theorem natdot4_implies_stab {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : ∀ x ∈ K, ∀ k ∈ K, natdot3 v x k % 4 = 0) : StabCriterion v K := by
  intro u hu
  refine ⟨0, 0, fun y hy => ?_⟩
  have hz : natdot 0 y = 0 := by
    unfold natdot
    exact Finset.sum_eq_zero fun i => by simp
  have hy := h y hy u hu
  rw [hz]
  omega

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

/-! ## Часть IX: групповой слой Поливов (раунд 12) -/

lemma natdot_symm {n : ℕ} (u w : Fin n → ZMod 2) : natdot u w = natdot w u := by
  unfold natdot
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- I^2 = -1. -/
lemma i_sq : (Complex.I : ℂ) ^ 2 = -1 := by
  rw [pow_two, Complex.I_mul_I]

lemma i_pow_two_mul (m : ℕ) : (Complex.I : ℂ) ^ (2 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul, i_sq]

lemma neg_one_eq_I_pow2 (m : ℕ) : (-1 : ℂ) ^ m = (Complex.I : ℂ) ^ (2 * m) := by
  have h : (-1 : ℂ) = (Complex.I : ℂ) ^ 2 := by rw [i_sq]
  rw [h, pow_mul]

lemma I_pow_mod4 (m : ℕ) : (Complex.I : ℂ) ^ m = (Complex.I : ℂ) ^ (m % 4) := by
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + m % 4 := ⟨m / 4, by have := Nat.div_add_mod m 4; omega⟩
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, i_pow_two_mul]
    norm_num
  conv_lhs => rw [hk]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

lemma I_pow_congr {m k : ℕ} (h : m % 4 = k % 4) :
    (Complex.I : ℂ) ^ m = (Complex.I : ℂ) ^ k := by
  rw [I_pow_mod4 m, I_pow_mod4 k, h]

/-- Слияние фаз: (I^p·(-1)^q)·((I^r·(-1)^s)·g) = I^{p+2q+(r+2s)}·g. -/
lemma merge1 (p q r s : ℕ) (g : ℂ) :
    ((Complex.I : ℂ) ^ p * (-1 : ℂ) ^ q) * ((Complex.I : ℂ) ^ r * (-1 : ℂ) ^ s * g)
      = (Complex.I : ℂ) ^ (p + 2 * q + (r + 2 * s)) * g := by
  rw [neg_one_eq_I_pow2, neg_one_eq_I_pow2, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]

lemma merge2 (q p s r : ℕ) (g : ℂ) :
    (((-1 : ℂ) ^ q * (Complex.I : ℂ) ^ p) * ((Complex.I : ℂ) ^ r * (-1 : ℂ) ^ s * g))
      = (Complex.I : ℂ) ^ (p + 2 * q + (r + 2 * s)) * g := by
  rw [mul_comm ((-1 : ℂ) ^ q) ((Complex.I : ℂ) ^ p)]
  exact merge1 p q r s g

lemma pauliAct_const_mul {n : ℕ} (u w : Fin n → ZMod 2) (c : ℂ)
    (f : (Fin n → ZMod 2) → ℂ) :
    pauliAct u w (fun x => c * f x) = fun y => c * pauliAct u w f y := by
  funext y
  rw [pauliAct_apply u w (fun x => c * f x) y, pauliAct_apply u w f y]
  ring

/-- Т12.1: P(u,w) — инволюция: P(u,w)² = Id (без каких-либо гипотез). -/
theorem pauli_involutive {n : ℕ} (u w : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℂ) :
    pauliAct u w (pauliAct u w f) = f := by
  funext y
  rw [pauliAct_apply u w (pauliAct u w f) y, pauliAct_apply u w f (y + u)]
  have hyy : (y + u) + u = y := by rw [add_assoc, pi_add_self, add_zero]
  rw [hyy]
  have hp := natdot_shift w y u
  have hmod2 : (natdot w (y + u) + natdot w y) % 2 = natdot w u % 2 := by omega
  have hi : (Complex.I : ℂ) ^ (natdot u w) * (Complex.I : ℂ) ^ (natdot u w)
      = (-1 : ℂ) ^ (natdot u w) := by
    rw [← pow_add, ← two_mul, i_pow_two_mul]
  have hsg : (-1 : ℂ) ^ (natdot w (y + u)) * (-1 : ℂ) ^ (natdot w y)
      = (-1 : ℂ) ^ (natdot w u) := by
    rw [← pow_add, neg_one_pow_mod2, hmod2, ← neg_one_pow_mod2]
  calc (Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
        * ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w y) * f y)
      = ((Complex.I : ℂ) ^ (natdot u w) * (Complex.I : ℂ) ^ (natdot u w)
          * ((-1 : ℂ) ^ (natdot w (y + u)) * (-1 : ℂ) ^ (natdot w y))) * f y := by ring
    _ = (-1 : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w u) * f y := by rw [hi, hsg]
    _ = f y := by
          rw [natdot_symm u w, ← pow_add, ← two_mul]
          have h2 : (2 * natdot w u) % 2 = 0 := by omega
          rw [neg_one_pow_even _ h2]
          norm_num

/-- natdot (w+w') z + 2·natdot3 z w w' = natdot w z + natdot w' z. -/
lemma natdot_add_left {n : ℕ} (w w' z : Fin n → ZMod 2) :
    natdot (w + w') z + 2 * natdot3 z w w' = natdot w z + natdot w' z := by
  unfold natdot natdot3
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  linear_combination ptmul (z i).val (w i) (w' i)

/-- Покоординатная 4-битная идентичность (точная, в ℕ). -/
lemma quad_z2 (a a' b b' : ZMod 2) :
    (a + a').val * (b + b').val
      + 2 * (a.val * b.val * b'.val + a'.val * b.val * b'.val
        + a.val * a'.val * b.val + a.val * a'.val * b'.val)
      = a.val * b.val + a.val * b'.val + a'.val * b.val + a'.val * b'.val
        + 4 * (a.val * a'.val * b.val * b'.val) := by
  rw [ZMod.val_add, ZMod.val_add]
  have ha := ZMod.val_lt (n := 2) a
  have ha' := ZMod.val_lt (n := 2) a'
  have hb := ZMod.val_lt (n := 2) b
  have hb' := ZMod.val_lt (n := 2) b'
  interval_cases a.val <;> interval_cases a'.val <;> interval_cases b.val
    <;> interval_cases b'.val <;> norm_num

/-- Точное разложение natdot (u+u') (w+w') через попарные и тройные произведения. -/
lemma natdot_mul_expand {n : ℕ} (u u' w w' : Fin n → ZMod 2) :
    natdot (u + u') (w + w')
      + 2 * (natdot3 u w w' + natdot3 u' w w' + natdot3 u u' w + natdot3 u u' w')
      = natdot u w + natdot u w' + natdot u' w + natdot u' w'
        + 4 * ∑ i, (u i).val * (u' i).val * (w i).val * (w' i).val := by
  unfold natdot natdot3
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  linear_combination quad_z2 (u i) (u' i) (w i) (w' i)

/-- Ключевая сравнимость по mod 4 для фазы композиции. -/
lemma pauli_mul_exp {n : ℕ} (u u' w w' y : Fin n → ZMod 2) :
    (natdot u w + 2 * natdot w (y + u) + (natdot u' w' + 2 * natdot w' ((y + u) + u'))) % 4
      = ((natdot u w' + natdot u' w)
          + 2 * (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
          + (natdot (u + u') (w + w') + 2 * natdot (w + w') ((y + u) + u'))) % 4 := by
  have h1 := natdot_mul_expand u u' w w'
  have h2 := natdot_shift w (y + u) u'
  have h3 := natdot_add_left w w' ((y + u) + u')
  have h4 := natdot_symm w u'
  omega

/-- Т12.4: композиция Поливов —
P(u,w)∘P(u',w') = (-1)^{E+ΣG}·i^{E+F}·P(u+u', w+w'),
E = u·w', F = u'·w, ΣG = u·u'·w + u·u'·w' + u·w·w' + u'·w·w'. -/
theorem pauli_mul {n : ℕ} (u u' w w' : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℂ) :
    pauliAct u w (pauliAct u' w' f)
      = fun y => ((-1 : ℂ) ^ (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
          * Complex.I ^ (natdot u w' + natdot u' w))
          * pauliAct (u + u') (w + w') f y := by
  funext y
  rw [pauliAct_apply u w (pauliAct u' w' f) y, pauliAct_apply u' w' f (y + u),
    pauliAct_apply (u + u') (w + w') f y, ← add_assoc y u u']
  have key : (Complex.I : ℂ) ^ (natdot u w + 2 * natdot w (y + u)
        + (natdot u' w' + 2 * natdot w' ((y + u) + u')))
      = (Complex.I : ℂ) ^ ((natdot u w' + natdot u' w)
        + 2 * (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
            + (natdot3 u w w' + natdot3 u' w w')))
        + (natdot (u + u') (w + w') + 2 * natdot (w + w') ((y + u) + u'))) := by
    refine I_pow_congr ?_
    exact pauli_mul_exp u u' w w' y
  calc ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
        * ((Complex.I : ℂ) ^ (natdot u' w') * (-1 : ℂ) ^ (natdot w' ((y + u) + u'))
            * f ((y + u) + u'))
      = (Complex.I : ℂ) ^ (natdot u w + 2 * natdot w (y + u)
          + (natdot u' w' + 2 * natdot w' ((y + u) + u'))) * f ((y + u) + u') :=
        merge1 _ _ _ _ _
    _ = (Complex.I : ℂ) ^ ((natdot u w' + natdot u' w)
          + 2 * (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
          + (natdot (u + u') (w + w') + 2 * natdot (w + w') ((y + u) + u')))
          * f ((y + u) + u') := by rw [key]
    _ = (((-1 : ℂ) ^ (natdot u w' + (natdot3 u u' w + natdot3 u u' w'
              + (natdot3 u w w' + natdot3 u' w w')))
            * (Complex.I : ℂ) ^ (natdot u w' + natdot u' w))
          * ((Complex.I : ℂ) ^ (natdot (u + u') (w + w')) * (-1 : ℂ) ^
              (natdot (w + w') ((y + u) + u')) * f ((y + u) + u'))) := (merge2 _ _ _ _ _).symm

/-- Т12.2: замыкание по собственным значениям —
если P(u,w)ψ = c1·ψ и P(u',w')ψ = c2·ψ, то P(u,w)(P(u',w')ψ) = (c1·c2)·ψ. -/
theorem stabilizes_mul {n : ℕ} (u u' w w' : Fin n → ZMod 2) (ψ : (Fin n → ZMod 2) → ℂ)
    (c1 c2 : ℂ) (h1 : ∀ y, pauliAct u w ψ y = c1 * ψ y)
    (h2 : ∀ y, pauliAct u' w' ψ y = c2 * ψ y) :
    ∀ y, pauliAct u w (pauliAct u' w' ψ) y = (c1 * c2) * ψ y := by
  intro y
  calc pauliAct u w (pauliAct u' w' ψ) y
      = ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
          * pauliAct u' w' ψ (y + u) := pauliAct_apply u w (pauliAct u' w' ψ) y
    _ = ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
          * (c2 * ψ (y + u)) := by rw [h2 (y + u)]
    _ = c2 * ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u))
          * ψ (y + u)) := by ring
    _ = c2 * pauliAct u w ψ y := by rw [pauliAct_apply u w ψ y]
    _ = c2 * (c1 * ψ y) := by rw [h1 y]
    _ = (c1 * c2) * ψ y := by ring

/-- Т12.3: λ² = 1 для собственного значения Полива на ψ_v
(ψ_v(0) = 1 ≠ 0, P² = Id). -/
theorem stabilizes_lambda_sq {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (u w : Fin n → ZMod 2) (c : ℂ)
    (h : ∀ y, pauliAct u w (Psi v K) y = c * Psi v K y) : c * c = 1 := by
  have hf : pauliAct u w (Psi v K) = fun x => c * Psi v K x := funext h
  have h1 : ∀ y, pauliAct u w (pauliAct u w (Psi v K)) y = c * c * Psi v K y := by
    intro y
    have e2 : ((Complex.I : ℂ) ^ (natdot u w) * (-1 : ℂ) ^ (natdot w (y + u)))
          * (c * Psi v K (y + u)) = c * pauliAct u w (Psi v K) y := by
      rw [pauliAct_apply u w (Psi v K) y]
      ring
    rw [pauliAct_apply u w (pauliAct u w (Psi v K)) y, h (y + u), e2, h y,
      (mul_assoc c c (Psi v K y)).symm]
  have h4 : c * c * Psi v K 0 = Psi v K 0 :=
    (h1 0).symm.trans (congrFun (pauli_involutive u w (Psi v K)) 0)
  have h5 : Psi v K 0 = 1 := by
    rw [Psi_of_mem v K (Submodule.zero_mem K)]
    exact gfun_zero v
  rw [h5] at h4
  rw [mul_one] at h4
  exact h4
/-! ## Часть X: стабилизатор ⟹ Wigner-позитивность ⟹ N = 0 (раунд 13, C30)

Абстрактное ядро цепочки C30. Фазовое пространство — конечная группа V = Fin n → ZMod 2
(в модели V = пары (u,w), т.е. n_lean = 2·n_model); спаривание ⟨ξ,η⟩ = natdot ξ η.
G — конечная подгруппа (0 ∈ G, замкнута по +), lam : V → ℂ — мультипликативна на G
(lam 0 = 1, lam(a+b) = lam a · lam b). Тогда:
  Θ13.1  Σ_{η∈G} lam η·(-1)^{⟨ξ,η⟩} = |G| или 0 (дихотомия скрученного характера);
  Θ13.2  W(ξ) := S(ξ)/|V| ∈ {0, 1/|G|} при |G|² = |V| — поточечно W(ξ) ≥ 0;
  Θ13.3  Σ_ξ W(ξ) = 1 (ортогональность Σ_ξ (-1)^{⟨ξ,η⟩} = |V|·[η=0]);
  Θ13.4  Σ_ξ |W(ξ)| = 1, т.е. Wigner-негативность N = 0.
Связь с моделью (руки): G = {(u,w)} — группа стабилизаторов |ψ_v⟩, lam = λ̃(u,w) =
i^{par(u&w)}·ω^{-wt(v&u)} ∈ {±1} (руки, раунд 13), |G| = 2^{n_model}, |V| = 2^{2·n_model}.
Операторная лемма ⟨ψ_v|P̃(u,w)|ψ_v⟩ = λ̃·[(u,w)∈G] — руки (см. REPORT_ROUND13).
-/

section PartX

variable {n : ℕ}

/-- Θ13.1a: каждый элемент скрученного характера — ±1 (квадрат = 1). -/
lemma twchar_sq (G : Finset (Fin n → ZMod 2))
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (ξ η : Fin n → ZMod 2) (hη : η ∈ G) :
    (lam η * (-1 : ℂ) ^ (natdot ξ η)) * (lam η * (-1 : ℂ) ^ (natdot ξ η)) = 1 := by
  have h1 : lam η * lam η = 1 := by
    have h := hlmul η hη η hη
    rw [pi_add_self, hlam0] at h
    exact h.symm
  have h2 : ((-1 : ℂ) ^ (natdot ξ η)) * ((-1 : ℂ) ^ (natdot ξ η)) = 1 := by
    rw [← pow_add, ← two_mul, neg_one_pow_even]
    omega
  calc (lam η * (-1 : ℂ) ^ (natdot ξ η)) * (lam η * (-1 : ℂ) ^ (natdot ξ η))
      = (lam η * lam η) * ((-1 : ℂ) ^ (natdot ξ η) * (-1 : ℂ) ^ (natdot ξ η)) := by ring
    _ = 1 := by rw [h1, h2, mul_one]

/-- Θ13.1: дихотомия суммы скрученного характера по подгруппе G. -/
theorem twchar_sum_dichotomy (G : Finset (Fin n → ZMod 2))
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (ξ : Fin n → ZMod 2) :
    (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = G.card)
      ∨ (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 0) := by
  by_cases hall : ∀ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 1
  · left
    rw [Finset.sum_congr rfl (fun η hη => by rw [hall η hη])]
    simp
  · right
    push Not at hall
    obtain ⟨η₀, hη₀G, hη₀⟩ := hall
    have hf0 : lam η₀ * (-1 : ℂ) ^ (natdot ξ η₀) = -1 := by
      have hsq := twchar_sq G lam hlam0 hlmul ξ η₀ hη₀G
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exact absurd h hη₀
      · exact h
    have h1 : ∑ η ∈ G, lam (η₀ + η) * (-1 : ℂ) ^ (natdot ξ (η₀ + η))
        = ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) := by
      refine Finset.sum_nbij (fun η => η₀ + η) (fun η hη => hGadd η₀ hη₀G η hη) ?_ ?_
        (fun η _ => rfl)
      · intro x _ y _ hxy
        exact add_left_cancel hxy
      · intro y hy
        refine ⟨η₀ + y, hGadd η₀ hη₀G y hy, ?_⟩
        show η₀ + (η₀ + y) = y
        rw [← add_assoc, pi_add_self, zero_add]
    have h2 : ∑ η ∈ G, lam (η₀ + η) * (-1 : ℂ) ^ (natdot ξ (η₀ + η))
        = ∑ η ∈ G, -(lam η * (-1 : ℂ) ^ (natdot ξ η)) := by
      refine Finset.sum_congr rfl fun η hη => ?_
      have hmul := hlmul η₀ hη₀G η hη
      have hshift := natdot_shift ξ η₀ η
      have hmod : natdot ξ (η₀ + η) % 2 = (natdot ξ η₀ + natdot ξ η) % 2 := by
        omega
      have e1 : (-1 : ℂ) ^ (natdot ξ (η₀ + η))
          = (-1 : ℂ) ^ (natdot ξ η₀) * (-1 : ℂ) ^ (natdot ξ η) := by
        rw [neg_one_pow_mod2, hmod, (neg_one_pow_mod2 (natdot ξ η₀ + natdot ξ η)).symm, pow_add]
      calc lam (η₀ + η) * (-1 : ℂ) ^ (natdot ξ (η₀ + η))
          = (lam η₀ * (-1 : ℂ) ^ (natdot ξ η₀)) * (lam η * (-1 : ℂ) ^ (natdot ξ η)) := by
            rw [hmul, e1]
            ring
        _ = -(lam η * (-1 : ℂ) ^ (natdot ξ η)) := by
            rw [hf0]
            ring
    have h4 : ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η)
        = -∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) := by
      conv_lhs => rw [← h1]
      rw [h2, Finset.sum_neg_distrib]
    have h5 : (2 : ℂ) * ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 0 := by
      have h6 : ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η)
          + ∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η) = 0 := by
        nth_rewrite 1 [h4]
        rw [neg_add_cancel]
      rw [two_mul]
      exact h6
    rcases mul_eq_zero.mp h5 with h | h
    · norm_num at h
    · exact h

/-- Θ13.2a: из S = -S следует S = 0 (в ℂ нет 2-кручения). -/
lemma eq_neg_self_imp_zero {S : ℂ} (h : S = -S) : S = 0 := by
  have h' : S - -S = 0 := sub_eq_zero_of_eq h
  have h2 : (2 : ℂ) * S = 0 := by
    have h'' : S + S = 0 := by
      rw [← sub_neg_eq_add]
      exact h'
    rw [two_mul]
    exact h''
  rcases mul_eq_zero.mp h2 with h0 | h0
  · norm_num at h0
  · exact h0

lemma zval_one_of_ne_zero (z : ZMod 2) (h : z ≠ 0) : z.val = 1 := by
  have hlt := ZMod.val_lt (n := 2) z
  have hz : z.val ≠ 0 := by
    intro hc
    exact h (by rw [← ZMod.val_eq_zero]; exact hc)
  omega

/-- Θ13.2b: ортогональность характеров: Σ_ξ (-1)^{⟨ξ,η⟩} = |V|·[η = 0]. -/
lemma char_orth (η : Fin n → ZMod 2) :
    ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η)
      = if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0 := by
  by_cases h0 : η = 0
  · subst h0
    have hite : (if (0 : Fin n → ZMod 2) = 0
        then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0)
        = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) := by simp
    have hp : ∀ ξ : Fin n → ZMod 2, (-1 : ℂ) ^ (natdot ξ 0) = 1 := by
      intro ξ
      rw [natdot_zero]
      simp
    have hsum1 : ∑ ξ ∈ (Finset.univ : Finset (Fin n → ZMod 2)), (1 : ℂ)
        = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) := by simp
    exact ((Finset.sum_congr rfl (fun ξ _ => hp ξ)).trans hsum1).trans hite.symm
  · simp [h0]
    have hex : ∃ j, η j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (by funext i; exact hcon i)
    obtain ⟨j, hj⟩ := hex
    set ej : Fin n → ZMod 2 := fun i => if i = j then (1 : ZMod 2) else 0 with hej
    have hn1 : natdot ej η = 1 := by
      rw [hej]
      unfold natdot
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
        (fun hcon => absurd (Finset.mem_univ j) hcon)]
      have hv1 : ((fun i => if i = j then (1 : ZMod 2) else 0) j) = 1 := by simp
      have hv2 : ((1 : ZMod 2)).val = 1 := rfl
      rw [hv1, hv2, zval_one_of_ne_zero (η j) hj]
    have hej2 : ej + ej = 0 := by
      funext i
      by_cases hii : i = j <;> simp [hii, z2_self]
    have hre : ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η)
        = ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot (ξ + ej) η) := by
      refine Finset.sum_nbij (fun ξ => ξ + ej) (fun ξ _ => Finset.mem_univ _) ?_ ?_
        (fun ξ _ => by
          show (-1 : ℂ) ^ (natdot ξ η) = (-1 : ℂ) ^ (natdot (ξ + ej + ej) η)
          rw [add_assoc, hej2, add_zero])
      · intro x _ y _ hxy
        have hxy' : x + ej = y + ej := hxy
        exact add_right_cancel hxy'
      · intro y _
        refine ⟨y + ej, Finset.mem_univ _, ?_⟩
        show (y + ej) + ej = y
        rw [add_assoc, hej2, add_zero]
    have hflip : ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot (ξ + ej) η)
        = ∑ ξ ∈ Finset.univ, -((-1 : ℂ) ^ (natdot ξ η)) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have h1 := natdot_shift η ξ ej
      rw [natdot_symm η (ξ + ej), natdot_symm η ξ, natdot_symm η ej] at h1
      have hmod : natdot (ξ + ej) η % 2 = (natdot ξ η + 1) % 2 := by
        omega
      rcases Nat.mod_two_eq_zero_or_one (natdot ξ η) with hm | hm
      · rw [neg_one_pow_mod2, hmod, neg_one_pow_even _ hm]
        have hm2 : (natdot ξ η + 1) % 2 = 1 := by omega
        rw [hm2]
        norm_num
      · rw [neg_one_pow_mod2, hmod, neg_one_pow_odd _ hm]
        have hm2 : (natdot ξ η + 1) % 2 = 0 := by omega
        rw [hm2]
        norm_num
    have hS : ∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η)
        = -∑ ξ ∈ Finset.univ, (-1 : ℂ) ^ (natdot ξ η) := by
      conv_lhs => rw [hre]
      rw [hflip, Finset.sum_neg_distrib]
    exact eq_neg_self_imp_zero hS

/-- Каст ℕ → ℂ совпадает с ℕ → ℝ → ℂ. -/
lemma cast_nat_complex (m : ℕ) : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by
  norm_cast

/-- Абстрактная Wigner-функция: W(ξ) = (1/|V|)·Σ_{η∈G} lam η·(-1)^{⟨ξ,η⟩}. -/
def wfun (G : Finset (Fin n → ZMod 2)) (lam : (Fin n → ZMod 2) → ℂ)
    (ξ : Fin n → ZMod 2) : ℂ :=
  (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η)) / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)

/-- Θ13.2: поточечно W(ξ) = 0 или W(ξ) = 1/|G| (при |G|² = |V|); в обоих случаях W(ξ) ≥ 0. -/
theorem wfun_pointwise (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (hGsq : ((G.card : ℕ) : ℝ) ^ 2 = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ))
    (ξ : Fin n → ZMod 2) :
    wfun G lam ξ = 0 ∨ wfun G lam ξ = ((1 / (G.card : ℝ) : ℝ) : ℂ) := by
  unfold wfun
  rcases twchar_sum_dichotomy G hGadd lam hlam0 hlmul ξ with h | h
  · right
    rw [h, cast_nat_complex, cast_nat_complex]
    rw [show ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)
          = (G.card : ℝ) * (G.card : ℝ) from by
          rw [← pow_two]
          exact hGsq.symm]
    have hcardpos : 0 < (G.card : ℕ) := Finset.card_pos.mpr ⟨0, hG0⟩
    have hne : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR : (G.card : ℝ) / ((G.card : ℝ) * (G.card : ℝ)) = 1 / (G.card : ℝ) := by
      field_simp
    rw [← Complex.ofReal_div]
    exact congrArg Complex.ofReal hR
  · left
    rw [h]
    simp

/-- Θ13.3: Σ_ξ W(ξ) = 1. -/
theorem wfun_sum (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (_hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (_hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b) :
    ∑ ξ ∈ Finset.univ, wfun G lam ξ = 1 := by
  unfold wfun
  have hN0 : ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) ≠ 0 := by
    have h1 : 0 < Fintype.card (Fin n → ZMod 2) := Fintype.card_pos
    have h2 : (Fintype.card (Fin n → ZMod 2) : ℕ) ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr h2
  have hinner : ∀ η ∈ G, ∑ ξ ∈ Finset.univ, lam η * (-1 : ℂ) ^ (natdot ξ η)
      = lam η * (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0) := by
    intro η hη
    rw [← char_orth, ← Finset.mul_sum]
  have hout : ∀ ξ : Fin n → ZMod 2, (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)
      = ∑ η ∈ G, (lam η * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
    fun ξ => Finset.sum_div _ _ _
  have hin : ∀ η : Fin n → ZMod 2, (∑ ξ ∈ Finset.univ, lam η * (-1 : ℂ) ^ (natdot ξ η))
      / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)
      = ∑ ξ ∈ Finset.univ, (lam η * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
    fun η => Finset.sum_div _ _ _
  calc ∑ ξ ∈ Finset.univ, (∑ η ∈ G, lam η * (-1 : ℂ) ^ (natdot ξ η))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ)
      = ∑ η ∈ G, ∑ ξ ∈ Finset.univ, (lam η * (-1 : ℂ) ^ (natdot ξ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        (Finset.sum_congr rfl (fun ξ _ => hout ξ)).trans Finset.sum_comm
    _ = ∑ η ∈ G, (∑ ξ ∈ Finset.univ, lam η * (-1 : ℂ) ^ (natdot ξ η))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        Finset.sum_congr rfl (fun η _ => (hin η).symm)
    _ = ∑ η ∈ G, (lam η * (if η = 0 then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0))
          / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        Finset.sum_congr rfl (fun η hη => by rw [hinner η hη])
    _ = (lam 0 * (if (0 : Fin n → ZMod 2) = 0
          then ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) else 0))
        / ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℂ) :=
        Finset.sum_eq_single 0 (fun η' _ hη' => by simp [hη']) (fun hcon => absurd hG0 hcon)
    _ = 1 := by
        simp [hlam0]

/-- Θ13.4: Σ_ξ |W(ξ)| = 1 — Wigner-негативность N = Σ_ξ|W| − 1 равна 0. -/
theorem wfun_negativity (G : Finset (Fin n → ZMod 2))
    (hG0 : (0 : Fin n → ZMod 2) ∈ G)
    (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (lam : (Fin n → ZMod 2) → ℂ) (hlam0 : lam 0 = 1)
    (hlmul : ∀ a ∈ G, ∀ b ∈ G, lam (a + b) = lam a * lam b)
    (hGsq : ((G.card : ℕ) : ℝ) ^ 2 = ((Fintype.card (Fin n → ZMod 2) : ℕ) : ℝ)) :
    ∑ ξ ∈ Finset.univ, ‖wfun G lam ξ‖ = 1 := by
  have habs : ∀ ξ : Fin n → ZMod 2, ((‖wfun G lam ξ‖ : ℝ) : ℂ) = wfun G lam ξ := by
    intro ξ
    rcases wfun_pointwise G hG0 hGadd lam hlam0 hlmul hGsq ξ with h | h
    · rw [h]
      simp
    · rw [h]
      have hcardpos : 0 < (G.card : ℕ) := Finset.card_pos.mpr ⟨0, hG0⟩
      have hr0 : (0 : ℝ) ≤ 1 / (G.card : ℝ) :=
        div_nonneg (le_of_lt one_pos) (Nat.cast_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hsum := wfun_sum G hG0 hGadd lam hlam0 hlmul
  have h1 : ((∑ ξ ∈ Finset.univ, ‖wfun G lam ξ‖ : ℝ) : ℂ) = (1 : ℂ) :=
    (Complex.ofReal_sum _ _).trans
      ((Finset.sum_congr rfl (fun ξ _ => habs ξ)).trans hsum)
  have h3 : ∑ ξ ∈ Finset.univ, ‖wfun G lam ξ‖ = (1 : ℝ) :=
    Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact h1)
  exact h3

end PartX

/-! ## Часть XI: C25-аналитика — структура нарушителей (ii) (раунд 14, C32)

Модель (руки): кандидат (i) — (u, k), u — строка H_Z, k ∈ K, wt(u&k) =: s ≡ 0 (mod 8),
u&k ≠ 0; t := u&k; L := K_W = {k' ∈ K : k' ⊆ k} — подпространство K, dim L = e;
нарушители (ii): x ∈ L с wt(u&x) = wt(t&x) ≢ 0 (mod 8); V(u,k) = их число.

Абстрактное ядро (Lean): t : Fin n → ZMod 2 с natdot t t = 8 («вес t = 8»);
S — конечное множество-подпространство — в модели L = K_W; meet t x i := t i · x i,
natdot (meet t x) (meet t x) = wt(t&x).
  Θ14.1 (minv_dichotomy): natdot t x % 8 = 0 ↔ meet t x = 0 ∨ meet t x = t
    (0 ≤ wt(t&x) ≤ wt(t) = 8, %8 = 0 оставляет {0, 8});
  Θ14.2 (minv_partition): #{x ∈ S : viol} + #{x ∈ S : meet = 0} + #{x ∈ S : meet = t} = |S|;
    следствие (minv_card_eq): #{viol} = |S| − |A| − |B|;
  Θ14.3 (minv_coset): {meet = t} ≃ {meet = 0} при непустом B (сдвиг на y),
    т.е. |B| ∈ {0, |A|}; итог (руки): V = 2^e − 2^c·(1 + [𝟙 ∈ π(L)]),
    c = dim A = dim ker(проекции на supp t);
  Θ14.4 (minv_zero_iff): V = 0 ↔ ∀ x ∈ S, meet t x ∈ {0, t}
    — «проекция подкуба на supp(u&k) лежит в {0, 𝟙}» — горлышко (ii).
Оценка minV ≥ (63/64)·2^{d+8−n} и закон ×2 — руки + эмпирика (REPORT_ROUND14).
-/

/-- Покоординатное «И»: (meet t x) i = t i · x i. -/
def meet {n : ℕ} (t x : Fin n → ZMod 2) : Fin n → ZMod 2 := fun i => t i * x i

lemma val_le_one2 (z : ZMod 2) : z.val ≤ 1 := by
  have h := ZMod.val_lt (n := 2) z
  omega

lemma mul_self_eq_mul_of_vals01 {n : ℕ} (t x : Fin n → ZMod 2) (i : Fin n) :
    (t i).val * (x i).val * ((t i).val * (x i).val) = (t i).val * (x i).val := by
  have hx := ZMod.val_lt (n := 2) (x i)
  have ht := ZMod.val_lt (n := 2) (t i)
  interval_cases (x i).val <;> interval_cases (t i).val <;> norm_num

lemma val_meet_eq {n : ℕ} (t x : Fin n → ZMod 2) (i : Fin n) :
    (meet t x i).val = (t i).val * (x i).val := by
  unfold meet
  rw [ZMod.val_mul]
  have ht := ZMod.val_lt (n := 2) (t i)
  have hx := ZMod.val_lt (n := 2) (x i)
  interval_cases (t i).val <;> interval_cases (x i).val <;> norm_num

lemma zero_of_val_eq_zero (z : ZMod 2) (h : z.val = 0) : z = 0 := by
  rw [← ZMod.val_eq_zero]
  exact h

lemma eq_of_val_eq_z2 {a b : ZMod 2} (h : a.val = b.val) : a = b := by
  have h2 : (a + b).val = 0 := by
    have hpt := pt_z2 a b
    have ha := ZMod.val_lt (n := 2) a
    have hb := ZMod.val_lt (n := 2) b
    interval_cases a.val <;> interval_cases b.val <;> omega
  have hab : a + b = 0 := zero_of_val_eq_zero _ h2
  have e1 : a + (b + b) = (a + b) + b := (add_assoc a b b).symm
  rw [z2_self b, add_zero, hab, zero_add] at e1
  exact e1

/-- natdot(meet t x, meet t x) = natdot t x: вес «И» = natdot. -/
lemma natdot_meet_self {n : ℕ} (t x : Fin n → ZMod 2) :
    natdot (meet t x) (meet t x) = natdot t x := by
  unfold natdot
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [val_meet_eq t x i]
  exact mul_self_eq_mul_of_vals01 t x i

/-- wt(meet t x) ≤ wt(t). -/
lemma natdot_meet_le {n : ℕ} (t x : Fin n → ZMod 2) :
    natdot (meet t x) (meet t x) ≤ natdot t t := by
  have h1 : natdot (meet t x) (meet t x) = natdot t x := natdot_meet_self t x
  have h2 : natdot t x = ∑ i, (t i).val * (x i).val := rfl
  have h3 : natdot t t = ∑ i, (t i).val * (t i).val := rfl
  have h4 : ∑ i, (t i).val * (t i).val = ∑ i, (t i).val :=
    Finset.sum_congr rfl (fun i _ => mul_self_val_z2 (t i))
  rw [h1, h2, h3, h4]
  have hpt : ∀ i : Fin n, (t i).val * (x i).val ≤ (t i).val := by
    intro i
    rcases Nat.eq_zero_or_pos (t i).val with h0 | hp
    · rw [h0]; norm_num
    · have hlt := ZMod.val_lt (n := 2) (t i)
      have ht1 : (t i).val = 1 := by omega
      rw [ht1, one_mul]
      exact val_le_one2 (x i)
  exact Finset.sum_le_sum (fun i _ => hpt i)

/-- Поточечное ≤ + равенство весов с собой ⟹ равенство векторов. -/
lemma eq_of_pointwise_le_of_natdot_self {n : ℕ} (a b : Fin n → ZMod 2)
    (hle : ∀ i, (a i).val ≤ (b i).val) (h : natdot a a = natdot b b) : a = b := by
  have ha : natdot a a = ∑ i, (a i).val := by
    unfold natdot
    exact Finset.sum_congr rfl (fun i _ => mul_self_val_z2 (a i))
  have hb : natdot b b = ∑ i, (b i).val := by
    unfold natdot
    exact Finset.sum_congr rfl (fun i _ => mul_self_val_z2 (b i))
  have hsum : ∑ i, (b i).val = ∑ i, (a i).val := by
    rw [← hb, ← ha]; exact h.symm
  have hsplit : ∑ i, (b i).val = ∑ i, ((b i).val - (a i).val) + ∑ i, (a i).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Nat.sub_add_cancel (hle i)).symm)
  have hzero : ∑ i, ((b i).val - (a i).val) = 0 := by omega
  have hall : ∀ i : Fin n, (b i).val - (a i).val = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp hzero i
      (Finset.mem_univ i)
  funext i
  have hva : (a i).val = (b i).val := by
    have hsub := hall i
    have hlei := hle i
    omega
  exact eq_of_val_eq_z2 hva

lemma meet_add {n : ℕ} (t a b : Fin n → ZMod 2) :
    meet t (a + b) = meet t a + meet t b := by
  funext i
  simp only [meet, Pi.add_apply, mul_add]

/-- Θ14.1: дихотомия при wt(t) = 8. -/
theorem minv_dichotomy {n : ℕ} (t : Fin n → ZMod 2) (ht : natdot t t = 8)
    (x : Fin n → ZMod 2) :
    natdot t x % 8 = 0 ↔ meet t x = 0 ∨ meet t x = t := by
  have hle2 : natdot (meet t x) (meet t x) ≤ natdot t t := natdot_meet_le t x
  have hval : natdot t x ≤ 8 := by rw [← natdot_meet_self]; omega
  constructor
  · intro h8
    have h0 : natdot t x = 0 ∨ natdot t x = 8 := by omega
    rcases h0 with h | h
    · left
      funext i
      have hz : (meet t x i).val = 0 := by
        have hsum0 : natdot (meet t x) (meet t x) = 0 := by
          rw [natdot_meet_self]; exact h
        unfold natdot at hsum0
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Nat.zero_le _)).mp hsum0
        rcases Nat.mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h' | h'
        · exact h'
        · exact h'
      exact zero_of_val_eq_zero _ hz
    · right
      have hEq : natdot (meet t x) (meet t x) = natdot t t := by
        rw [natdot_meet_self, h, ht]
      have hpt : ∀ i, (meet t x i).val ≤ (t i).val := by
        intro i
        rw [val_meet_eq]
        rcases Nat.eq_zero_or_pos (t i).val with h0 | hp
        · rw [h0]; norm_num
        · have hlt := ZMod.val_lt (n := 2) (t i)
          have ht1 : (t i).val = 1 := by omega
          rw [ht1, one_mul]
          exact val_le_one2 (x i)
      exact eq_of_pointwise_le_of_natdot_self _ _ hpt hEq
  · intro hme
    rcases hme with h | h
    · rw [← natdot_meet_self, h, natdot_zero]
    · have hv : natdot t x = natdot t t := by rw [← natdot_meet_self, h]
      rw [hv, ht]

/-- Θ14.2: разбиение S на нарушителей, A = {meet = 0}, B = {meet = t}. -/
theorem minv_partition {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (t : Fin n → ZMod 2) (ht : natdot t t = 8) :
    (S.filter fun x => natdot t x % 8 ≠ 0).card
      + (S.filter fun x => meet t x = 0).card
      + (S.filter fun x => meet t x = t).card = S.card := by
  have ht0 : t ≠ 0 := by
    intro hz
    have h8 : natdot t t = 8 := ht
    rw [hz, natdot_zero] at h8
    norm_num at h8
  have hAB : Disjoint (S.filter fun x => meet t x = 0)
      (S.filter fun x => meet t x = t) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_filter] at hx hx2
    exact ht0 (by rw [← hx2.2]; exact hx.2)
  have hWAB : Disjoint (S.filter fun x => natdot t x % 8 ≠ 0)
      ((S.filter fun x => meet t x = 0) ∪ (S.filter fun x => meet t x = t)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_union] at hx2
    rcases hx2 with h | h
    · rw [Finset.mem_filter] at hx h
      have h1 : natdot t x = 0 := by
        rw [← natdot_meet_self, h.2]
        exact natdot_zero 0
      exact hx.2 (by omega)
    · rw [Finset.mem_filter] at hx h
      have h1 : natdot t x = 8 := by
        rw [← natdot_meet_self, h.2]
        exact ht
      exact hx.2 (by omega)
  have hcov : (S.filter fun x => natdot t x % 8 ≠ 0)
      ∪ ((S.filter fun x => meet t x = 0) ∪ (S.filter fun x => meet t x = t)) = S := by
    ext x
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    constructor
    · intro hx
      rcases hx with h | h | h
      · exact h.1
      · exact h.1
      · exact h.1
    · intro hx
      by_cases h8 : natdot t x % 8 = 0
      · rcases (minv_dichotomy t ht x).mp h8 with h | h
        · exact Or.inr (Or.inl ⟨hx, h⟩)
        · exact Or.inr (Or.inr ⟨hx, h⟩)
      · exact Or.inl ⟨hx, h8⟩
  have hcard : ((S.filter fun x => natdot t x % 8 ≠ 0)
      ∪ ((S.filter fun x => meet t x = 0) ∪ (S.filter fun x => meet t x = t))).card
      = S.card := by rw [hcov]
  rw [Finset.card_union_of_disjoint hWAB, Finset.card_union_of_disjoint hAB] at hcard
  omega

/-- Следствие Θ14.2: #{viol} = |S| − |A| − |B| (натуральная разность). -/
theorem minv_card_eq {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (t : Fin n → ZMod 2) (ht : natdot t t = 8) :
    (S.filter fun x => natdot t x % 8 ≠ 0).card
      = S.card - (S.filter fun x => meet t x = 0).card
        - (S.filter fun x => meet t x = t).card := by
  have := minv_partition S t ht
  omega

/-- Θ14.3: B ≠ ∅ ⟹ |B| = |A| (сдвиг на y). -/
theorem minv_coset {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (t : Fin n → ZMod 2) (_ht : natdot t t = 8)
    (hSadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (y : Fin n → ZMod 2) (hyS : y ∈ S) (hy : meet t y = t) :
    Fintype.card { x : Fin n → ZMod 2 // x ∈ S ∧ meet t x = t }
      = Fintype.card { x : Fin n → ZMod 2 // x ∈ S ∧ meet t x = 0 } := by
  have hyy : y + y = 0 := pi_add_self y
  refine Fintype.card_congr (Equiv.mk
    (fun x : { x : Fin n → ZMod 2 // x ∈ S ∧ meet t x = t } =>
      ⟨(x : Fin n → ZMod 2) + y,
        ⟨hSadd _ x.2.1 _ hyS, by rw [meet_add, x.2.2, hy, pi_add_self]⟩⟩)
    (fun z : { x : Fin n → ZMod 2 // x ∈ S ∧ meet t x = 0 } =>
      ⟨(z : Fin n → ZMod 2) + y,
        ⟨hSadd _ z.2.1 _ hyS, by rw [meet_add, z.2.2, hy, zero_add]⟩⟩)
    (fun x => Subtype.ext (by
      have h2 : ((x : Fin n → ZMod 2) + y) + y = (x : Fin n → ZMod 2) := by
        rw [add_assoc, hyy, add_zero]
      exact h2))
    (fun z => Subtype.ext (by
      have h2 : ((z : Fin n → ZMod 2) + y) + y = (z : Fin n → ZMod 2) := by
        rw [add_assoc, hyy, add_zero]
      exact h2)))

/-- Θ14.4: V = 0 ⟺ meet t x ∈ {0, t} на всём S — горлышко (ii). -/
theorem minv_zero_iff {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (t : Fin n → ZMod 2) (ht : natdot t t = 8) :
    (∀ x ∈ S, natdot t x % 8 = 0) ↔ ∀ x ∈ S, meet t x = 0 ∨ meet t x = t := by
  constructor
  · intro h x hx
    exact (minv_dichotomy t ht x).mp (h x hx)
  · intro h x hx
    rcases h x hx with h | h
    · rw [← natdot_meet_self, h, natdot_zero]
    · have hv : natdot t x = natdot t t := by rw [← natdot_meet_self, h]
      rw [hv, ht]
/-! ## Часть XII: раунд 15 — лемма о слиянии и нисходящая корректность

Контекст (conj15, части A/B/C — 0 нарушений): нисходящая процедура для T4-запретов.
Над четырьмя вершинами u (s = wt(u&k) = 8) кубическая ветка g(x&k)−g(x) в направлении k
тривиальна, поэтому проверка «вниз по уровням» корректна тогда и только тогда, когда
слияние тетромино сохраняет нулевые встречи. Формализация:
  Θ15.1 (merge_zero): meet t x = 0 ⟹ natdot (t+t') x ≡ natdot t' x (mod 8) —
        слияние тетромино t' поверх t не меняет фазу на x (перекрёстный член
        natdot3 x t t' = 0, т.к. supp t ∩ supp x = ∅);
  Θ15.2 (extend_step): meet (t+t') x = meet t' x при meet t x = 0 —
        нулевые встречи сохраняются поточечно;
  Θ15.3 (extend_invariant): множество нулевых встреч не меняется при слиянии;
  Θ15.4 (top_down_set): нулевые встречи на S сохраняются для (t+t') —
        индуктивный шаг вниз по уровням;
  Θ15.5 (merge_weight8): следствие — natdot (t+t') x ≡ 0 (mod 8) при natdot t' x ≡ 0.
Эмпирика: conj15 (A/B/C, 0 нарушений), агрегат conj15_context.
-/

/-- Поточечное слияние по первому аргументу: meet (a+b) t = meet a t + meet b t. -/
lemma meet_add_left {n : ℕ} (t a b : Fin n → ZMod 2) :
    meet (a + b) t = meet a t + meet b t := by
  funext i
  simp only [meet, Pi.add_apply, add_mul]

/-- Θ15.1: лемма о слиянии — meet t x = 0 ⟹ фаза на x не меняется (mod 8). -/
theorem merge_zero {n : ℕ} (t t' x : Fin n → ZMod 2)
    (_hself : natdot t t = 8) (hx : meet t x = 0) :
    natdot (t + t') x % 8 = natdot t' x % 8 := by
  have h1 : natdot (t + t') x + 2 * natdot3 x t t' = natdot t x + natdot t' x :=
    natdot_add_left t t' x
  have h2 : natdot t x = 0 := by rw [← natdot_meet_self, hx, natdot_zero]
  have h3 : natdot3 x t t' = 0 := by
    unfold natdot3
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hz : (meet t x i).val = 0 := by
      rw [congrFun hx i]
      norm_num
    rw [val_meet_eq] at hz
    rw [Nat.mul_comm (x i).val (t i).val, hz, zero_mul]
  rw [h3, h2] at h1
  omega

/-- Θ15.2: нулевая встреча сохраняется поточечно при слиянии. -/
theorem extend_step {n : ℕ} (t t' y x : Fin n → ZMod 2)
    (_hself : natdot t t = 8) (_hy : natdot (meet t y) (meet t y) = 8)
    (_hx : meet t x = 0) :
    meet (t + t') x = meet t' x := by
  rw [meet_add_left, _hx, zero_add]

/-- Θ15.3: множество нулевых встреч инвариантно относительно слияния. -/
theorem extend_invariant {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (t t' y : Fin n → ZMod 2) (hself : natdot t t = 8)
    (hy : natdot (meet t y) (meet t y) = 8)
    (hzero : ∀ x ∈ S, meet t x = 0) :
    ∀ x ∈ S, meet (t + t') x = meet t' x :=
  fun x hx => extend_step t t' y x hself hy (hzero x hx)

/-- Θ15.4: нисходящий шаг — (t, S) с нулевыми встречами ⟹ (t+t', S) тоже. -/
theorem top_down_set {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (t t' : Fin n → ZMod 2) (hself : natdot t t = 8)
    (hzero : ∀ x ∈ S, meet t x = 0) :
    ∀ x ∈ S, natdot (t + t') x % 8 = natdot t' x % 8 :=
  fun x hx => merge_zero t t' x hself (hzero x hx)

/-- Θ15.5: следствие — слияние сохраняет нулевую фазу (mod 8). -/
theorem merge_weight8 {n : ℕ} (t t' x : Fin n → ZMod 2)
    (hself : natdot t t = 8) (hx : meet t x = 0)
    (h8 : natdot t' x % 8 = 0) :
    natdot (t + t') x % 8 = 0 := by
  have h := merge_zero t t' x hself hx
  omega
/-! ## Часть XIII: раунд 16 — S_v — подгруппа для любого v (Lean-генерализация C29)

Контекст (conj12, 0 нарушений на 5 кодах): множество стабилизирующих Паули
S_v = {(u,w) : P(u,w)ψ_v = λψ_v} — подгруппа группы (F_2^{2n}, +), и |S_v| — степень 2.
Раунд 12 дал Θ12.1–Θ12.4 (фазовая арифметика) для конкретных пар; здесь — генерализация:
  Θ16.1 (stabset_closure): p, q ∈ S_v ⟹ p+q ∈ S_v — замыкание для ЛЮБОГО v, K
        (через Θ12.4: P(u,w)P(u',w') = фаза·P(u+u',w+w'), фаза ≠ 0);
  Θ16.2 (stabset_zero): (0,0) ∈ S_v (тождественный оператор);
  Θ16.3 (stabset_neg): p ∈ S_v ⟹ −p ∈ S_v (в char 2 −p = p — инволютивность Θ12.1);
  Θ16.4 (stabset_addSub): S_v — аддитивная подгруппа F_2^{2n} для любого v, K —
        пункт 4 плана «∀v, S_v — подгруппа» теперь теорема;
  Θ16.5 (stabset_card_pow2): |S_v| делит 2^{2n} (Лагранж), значит |S_v| = 2^k —
        «|S_v| — степень 2» — теорема.
Частный случай |S_v| = 2^n ⟺ (S) — эмпирика conj12 (0 расхождений).
-/

/-- natdot с нулевым первым аргументом. -/
lemma natdot_zero_left {n : ℕ} (w : Fin n → ZMod 2) : natdot 0 w = 0 := by
  unfold natdot
  exact Finset.sum_eq_zero (fun i _ => by simp)

/-- Множество стабилизирующих Паули S_v. -/
def StabSet {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  {p | ∃ c : ℂ, ∀ y, pauliAct p.1 p.2 (Psi v K) y = c * Psi v K y}

/-- −p = p в (F_2^n)². -/
lemma prod_neg_self {n : ℕ} (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : -p = p := by
  cases p with
  | mk a b =>
      have ha : -a = a := (eq_neg_of_add_eq_zero_left (pi_add_self a)).symm
      have hb : -b = b := (eq_neg_of_add_eq_zero_left (pi_add_self b)).symm
      simp [ha, hb]

set_option maxHeartbeats 1000000 in
/-- Θ16.1: замыкание S_v по сложению — для любого v, K. -/
theorem stabset_closure {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hp : p ∈ StabSet v K) (hq : q ∈ StabSet v K) :
    (p.1 + q.1, p.2 + q.2) ∈ StabSet v K := by
  obtain ⟨c1, h1⟩ := hp
  obtain ⟨c2, h2⟩ := hq
  have hqfun : pauliAct q.1 q.2 (Psi v K) = fun y => c2 * Psi v K y := funext h2
  have step1 : ∀ z, pauliAct p.1 p.2 (pauliAct q.1 q.2 (Psi v K)) z
      = c2 * (c1 * Psi v K z) := fun z => by
    simp only [hqfun, pauliAct_const_mul, h1]
  have step2 : ∀ z, pauliAct p.1 p.2 (pauliAct q.1 q.2 (Psi v K)) z
      = (-1 : ℂ) ^ (natdot p.1 q.2 + (natdot3 p.1 q.1 p.2 + natdot3 p.1 q.1 q.2
          + (natdot3 p.1 p.2 q.2 + natdot3 q.1 p.2 q.2)))
        * Complex.I ^ (natdot p.1 q.2 + natdot q.1 p.2)
        * pauliAct (p.1 + q.1) (p.2 + q.2) (Psi v K) z :=
    fun z => congrFun (pauli_mul p.1 q.1 p.2 q.2 (Psi v K)) z
  have hnz : (-1 : ℂ) ^ (natdot p.1 q.2 + (natdot3 p.1 q.1 p.2 + natdot3 p.1 q.1 q.2
      + (natdot3 p.1 p.2 q.2 + natdot3 q.1 p.2 q.2)))
      * Complex.I ^ (natdot p.1 q.2 + natdot q.1 p.2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ Complex.I_ne_zero
  obtain ⟨ph, hph⟩ : ∃ ph : ℂ, ph = (-1 : ℂ) ^ (natdot p.1 q.2
      + (natdot3 p.1 q.1 p.2 + natdot3 p.1 q.1 q.2
        + (natdot3 p.1 p.2 q.2 + natdot3 q.1 p.2 q.2)))
      * Complex.I ^ (natdot p.1 q.2 + natdot q.1 p.2) := ⟨_, rfl⟩
  refine ⟨(c1 * c2) / ph, fun z => ?_⟩
  have hnz2 : ph ≠ 0 := by rw [hph]; exact hnz
  have key : c2 * (c1 * Psi v K z)
      = ph * pauliAct (p.1 + q.1) (p.2 + q.2) (Psi v K) z := by
    rw [hph, ← step2 z, step1 z]
  calc pauliAct (p.1 + q.1) (p.2 + q.2) (Psi v K) z
      = ph⁻¹ * (ph * pauliAct (p.1 + q.1) (p.2 + q.2) (Psi v K) z) :=
        (inv_mul_cancel_left₀ hnz2 _).symm
    _ = ph⁻¹ * (c2 * (c1 * Psi v K z)) := by rw [key]
    _ = (c1 * c2) / ph * Psi v K z := by
        rw [div_eq_inv_mul]
        ring

/-- Θ16.2: (0,0) ∈ S_v. -/
theorem stabset_zero {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) : (0, 0) ∈ StabSet v K := by
  refine ⟨1, fun y => ?_⟩
  rw [pauliAct_apply]
  rw [natdot_zero_left, natdot_zero_left]
  norm_num [add_zero]

/-- Θ16.3: замкнутость относительно противоположного (−p = p). -/
theorem stabset_neg {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (p : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hp : p ∈ StabSet v K) : -p ∈ StabSet v K := by
  rw [prod_neg_self]
  exact hp

/-- Θ16.4: S_v — аддитивная подгруппа F_2^{2n} для любого v, K. -/
theorem stabset_addSub {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ s : AddSubgroup ((Fin n → ZMod 2) × (Fin n → ZMod 2)), ↑s = StabSet v K := by
  refine ⟨⟨⟨⟨StabSet v K, ?_⟩, stabset_zero v K⟩, ?_⟩, rfl⟩
  · intro a b ha hb
    exact stabset_closure v K a b ha hb
  · intro a ha
    rw [prod_neg_self]
    exact ha

/-- Вся группа: (F_2^n)² имеет порядок 2^{2n}. -/
lemma card_prod_two_pow {n : ℕ} :
    Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 ^ (2 * n) := by
  rw [Fintype.card_prod, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  rw [show (2 : ℕ) * n = n + n by ring, ← pow_add]

set_option linter.style.haveILetI false in
/-- Θ16.5: |S_v| = 2^k — степень двойки (Лагранж: |S_v| делит 2^{2n}). -/
theorem stabset_card_pow2 {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ s : AddSubgroup ((Fin n → ZMod 2) × (Fin n → ZMod 2)), ↑s = StabSet v K ∧
      ∃ k : ℕ, Nat.card ↥s = 2 ^ k := by
  classical
  obtain ⟨s, hs⟩ := stabset_addSub v K
  haveI : Fintype ↥s := Fintype.ofFinite _
  have hmul : AddSubgroup.index s * Nat.card ↥s
      = Nat.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    AddSubgroup.index_mul_card s
  have hcardG : Nat.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 ^ (2 * n) := by
    rw [Nat.card_eq_fintype_card]
    exact card_prod_two_pow
  have hdvd : Nat.card ↥s ∣ 2 ^ (2 * n) :=
    ⟨AddSubgroup.index s, by
      calc 2 ^ (2 * n) = Nat.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := hcardG.symm
        _ = AddSubgroup.index s * Nat.card ↥s := hmul.symm
        _ = Nat.card ↥s * AddSubgroup.index s := mul_comm _ _⟩
  refine ⟨s, hs, ?_⟩
  obtain ⟨k, _, hk⟩ := Iff.mp (Nat.dvd_prime_pow Nat.prime_two) hdvd
  exact ⟨k, hk⟩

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

/-! ## Часть XV: раунд 20 — испарение: точная структура излучения (C38)

Полное пространство V = Fin (m + r) → ZMod 2: первые m координат — чёрная дыра (B),
последние r — излучение (R). Испарение = частичный след по B:
rhoR v K a a' = (1/|K|)·Σ_b conj ψ(b,a)·ψ(b,a').
-/

/-- Пара (b, a): чёрная дыра b, излучение a. -/
def vecOf {m r : ℕ} (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) : Fin (m + r) → ZMod 2 :=
  fun j => if h : j.val < m then b ⟨j.val, h⟩ else a ⟨j.val - m, by omega⟩

lemma vecOf_lt {m r : ℕ} (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) {j : Fin (m + r)}
    (h : j.val < m) : vecOf b a j = b ⟨j.val, h⟩ := by
  unfold vecOf
  split
  · next hj => exact congrArg b (Fin.ext rfl)
  · next hj => exact False.elim (absurd h hj)

lemma vecOf_ge {m r : ℕ} (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) {j : Fin (m + r)}
    (h : ¬ j.val < m) : vecOf b a j = a ⟨j.val - m, by omega⟩ := by
  unfold vecOf
  split
  · next hj => exact False.elim (absurd hj h)
  · next hj => exact congrArg a (Fin.ext rfl)

lemma vecOf_castAdd {m r : ℕ} (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) (i : Fin m) :
    vecOf b a (Fin.castAdd r i) = b i := by
  unfold vecOf
  split
  · next hj => exact congrArg b (Fin.ext (by rw [Fin.val_castAdd]))
  · next hj => exact False.elim (absurd i.isLt hj)

lemma vecOf_natAdd {m r : ℕ} (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) (i : Fin r) :
    vecOf b a (Fin.natAdd m i) = a i := by
  unfold vecOf
  split
  · next hj => exact False.elim (absurd hj (by rw [Fin.val_natAdd]; omega))
  · next hj =>
      have hv : (Fin.natAdd m i).val = m + i.val := Fin.val_natAdd m i
      refine congrArg a (Fin.ext ?_)
      show (Fin.natAdd m i).val - m = i.val
      omega

lemma vecOf_inj {m r : ℕ} {b₁ b₂ : Fin m → ZMod 2} {a₁ a₂ : Fin r → ZMod 2}
    (h : vecOf b₁ a₁ = vecOf b₂ a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · funext i
    have h1 := congrFun h (Fin.natAdd m i)
    rw [vecOf_natAdd, vecOf_natAdd] at h1
    exact h1
  · funext i
    have h1 := congrFun h (Fin.castAdd r i)
    rw [vecOf_castAdd, vecOf_castAdd] at h1
    exact h1

lemma vecOf_add {m r : ℕ} (b₁ b₂ : Fin m → ZMod 2) (a₁ a₂ : Fin r → ZMod 2) :
    vecOf b₁ a₁ + vecOf b₂ a₂ = vecOf (b₁ + b₂) (a₁ + a₂) := by
  funext j
  by_cases h : j.val < m
  · simp only [Pi.add_apply]
    rw [vecOf_lt b₁ a₁ h, vecOf_lt b₂ a₂ h, vecOf_lt (b₁ + b₂) (a₁ + a₂) h]
    simp only [Pi.add_apply]
  · simp only [Pi.add_apply]
    rw [vecOf_ge b₁ a₁ h, vecOf_ge b₂ a₂ h, vecOf_ge (b₁ + b₂) (a₁ + a₂) h]
    simp only [Pi.add_apply]

lemma vecOf_00 {m r : ℕ} : vecOf (0 : Fin m → ZMod 2) (0 : Fin r → ZMod 2) = 0 := by
  funext j
  by_cases h : j.val < m
  · rw [vecOf_lt _ _ h]; simp
  · rw [vecOf_ge _ _ h]; simp

lemma vecOf_smul {m r : ℕ} (c : ZMod 2) (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) :
    c • vecOf b a = vecOf (c • b) (c • a) := by
  rcases zmod2_cases c with hc | hc
  · subst hc
    have h1 : (0 : ZMod 2) • b = 0 := by simp
    have h2 : (0 : ZMod 2) • a = 0 := by simp
    rw [h1, h2, vecOf_00]
    simp
  · subst hc
    have h1 : (1 : ZMod 2) • b = b := by simp
    have h2 : (1 : ZMod 2) • a = a := by simp
    rw [h1, h2]
    simp

lemma vecOf_zero_smul {m r : ℕ} (c : ZMod 2) (a : Fin r → ZMod 2) :
    vecOf (0 : Fin m → ZMod 2) (c • a) = c • vecOf (0 : Fin m → ZMod 2) a := by
  rcases zmod2_cases c with hc | hc
  · subst hc; simp [vecOf_00]
  · subst hc; simp

/-- Проекция на чёрную дыру (первые m координат). -/
def bhProj {m r : ℕ} (x : Fin (m + r) → ZMod 2) : Fin m → ZMod 2 := fun i => x (Fin.castAdd r i)

/-- Проекция на излучение (последние r координат) — линейное отображение. -/
def radProj {m r : ℕ} : (Fin (m + r) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) where
  toFun x := fun i => x (Fin.natAdd m i)
  map_add' := by
    intro x y
    funext i
    simp
  map_smul' := by
    intro c x
    funext i
    simp

lemma radProj_apply {m r : ℕ} (x : Fin (m + r) → ZMod 2) (i : Fin r) :
    radProj x i = x (Fin.natAdd m i) := rfl

lemma vecOf_split {m r : ℕ} (x : Fin (m + r) → ZMod 2) :
    vecOf (bhProj x) (radProj x) = x := by
  funext j
  by_cases h : j.val < m
  · rw [vecOf_lt _ _ h]
    exact congrArg x (Fin.ext rfl)
  · rw [vecOf_ge _ _ h]
    refine congrArg x (Fin.ext ?_)
    have hv : (Fin.natAdd m (⟨j.val - m, by omega⟩ : Fin r) : Fin (m + r)).val = j.val := by
      rw [Fin.val_natAdd]
      show m + (j.val - m) = j.val
      omega
    exact hv

lemma radProj_vecOf {m r : ℕ} (b : Fin m → ZMod 2) (a : Fin r → ZMod 2) :
    radProj (vecOf b a) = a := by
  funext i
  show vecOf b a (Fin.natAdd m i) = a i
  exact vecOf_natAdd b a i

/-! ### Часть XV, блок 1: подмодули RadSub/LowSub и сечение secRval -/

/-- Подмодуль излучения: образ radProj на K. -/
def RadSub {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    Submodule (ZMod 2) (Fin r → ZMod 2) := Submodule.map radProj K

lemma mem_RadSub {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (a : Fin r → ZMod 2) : a ∈ RadSub K ↔ ∃ b : Fin m → ZMod 2, vecOf b a ∈ K := by
  constructor
  · intro h
    obtain ⟨x, hx, hxa⟩ := Submodule.mem_map.mp h
    refine ⟨bhProj x, ?_⟩
    rw [← hxa, vecOf_split]
    exact hx
  · rintro ⟨b, hb⟩
    exact Submodule.mem_map.mpr ⟨vecOf b a, hb, radProj_vecOf b a⟩

/-- Низовое подмодуль: {a | vecOf 0 a ∈ K}. -/
def LowSub {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    Submodule (ZMod 2) (Fin r → ZMod 2) where
  carrier := {a | vecOf (0 : Fin m → ZMod 2) a ∈ K}
  add_mem' := by
    intro a₁ a₂ h₁ h₂
    show vecOf (0 : Fin m → ZMod 2) (a₁ + a₂) ∈ K
    have h : vecOf (0 : Fin m → ZMod 2) (a₁ + a₂)
        = vecOf (0 : Fin m → ZMod 2) a₁ + vecOf (0 : Fin m → ZMod 2) a₂ := by
      rw [vecOf_add, add_zero]
    rw [h]
    exact K.add_mem h₁ h₂
  zero_mem' := by
    show vecOf (0 : Fin m → ZMod 2) (0 : Fin r → ZMod 2) ∈ K
    rw [vecOf_00]
    exact K.zero_mem
  smul_mem' := by
    intro c a h
    show vecOf (0 : Fin m → ZMod 2) (c • a) ∈ K
    rcases zmod2_cases c with hc | hc
    · subst hc
      have hz : (0 : ZMod 2) • a = 0 := by simp
      rw [hz, vecOf_00]
      exact K.zero_mem
    · subst hc
      have hz : (1 : ZMod 2) • a = a := by simp
      rw [hz]
      exact h

lemma mem_LowSub {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (a : Fin r → ZMod 2) : a ∈ LowSub K ↔ vecOf (0 : Fin m → ZMod 2) a ∈ K := Iff.rfl

/-- Сечение: для a из образа выбираем b с vecOf b a ∈ K (значение зависит только от a). -/
noncomputable def secRval {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (a : Fin r → ZMod 2) : Fin m → ZMod 2 :=
  if h : ∃ b : Fin m → ZMod 2, vecOf b a ∈ K then h.choose else 0

lemma secRval_spec {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a : Fin r → ZMod 2} (ha : ∃ b : Fin m → ZMod 2, vecOf b a ∈ K) :
    vecOf (secRval K a) a ∈ K := by
  unfold secRval
  split
  · next h => exact h.choose_spec
  · next h => exact False.elim (absurd ha h)

/-! ### Часть XV, блок 2: Finset'ы FiberKer/LowFin/RadImFin и формула |K| = |im|·|ker| -/

/-- Ядро слоя: {β | vecOf β 0 ∈ K}. -/
def FiberKer {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    Finset (Fin m → ZMod 2) := Finset.univ.filter fun β => vecOf β (0 : Fin r → ZMod 2) ∈ K

/-- Низовой Finset: {a | vecOf 0 a ∈ K}. -/
def LowFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    Finset (Fin r → ZMod 2) := Finset.univ.filter fun a => vecOf (0 : Fin m → ZMod 2) a ∈ K

/-- Образ излучения: {a | ∃ b, vecOf b a ∈ K}. -/
def RadImFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    Finset (Fin r → ZMod 2) :=
  Finset.univ.filter fun a => ∃ b : Fin m → ZMod 2, vecOf b a ∈ K

lemma mem_FiberKer {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {β : Fin m → ZMod 2} : β ∈ FiberKer K ↔ vecOf β (0 : Fin r → ZMod 2) ∈ K := by
  simp [FiberKer]

lemma mem_LowFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a : Fin r → ZMod 2} : a ∈ LowFin K ↔ vecOf (0 : Fin m → ZMod 2) a ∈ K := by
  simp [LowFin]

lemma mem_RadImFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a : Fin r → ZMod 2} : a ∈ RadImFin K ↔ ∃ b : Fin m → ZMod 2, vecOf b a ∈ K := by
  simp [RadImFin]

lemma mem_RadSub_of_mem_RadImFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a : Fin r → ZMod 2} (ha : a ∈ RadImFin K) : a ∈ RadSub K :=
  (mem_RadSub K a).mpr ((mem_RadImFin K).mp ha)

lemma mem_RadImFin_of_mem_RadSub {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a : Fin r → ZMod 2} (ha : a ∈ RadSub K) : a ∈ RadImFin K :=
  (mem_RadImFin K).mpr ((mem_RadSub K a).mp ha)

lemma LowFin_subset_RadImFin {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a : Fin r → ZMod 2} (ha : a ∈ LowFin K) : a ∈ RadImFin K :=
  (mem_RadImFin K).mpr ⟨0, (mem_LowFin K).mp ha⟩

lemma RadImFin_add {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {a₁ a₂ : Fin r → ZMod 2} (h₁ : a₁ ∈ RadImFin K) (h₂ : a₂ ∈ RadImFin K) :
    a₁ + a₂ ∈ RadImFin K :=
  mem_RadImFin_of_mem_RadSub K
    ((RadSub K).add_mem (mem_RadSub_of_mem_RadImFin K h₁) (mem_RadSub_of_mem_RadImFin K h₂))

lemma vecOf_radProj_zero {m r : ℕ} {x : Fin (m + r) → ZMod 2} (h : radProj x = 0) :
    vecOf (bhProj x) (0 : Fin r → ZMod 2) = x := by
  rw [← h]
  exact vecOf_split x

/-- Слой x относительно сечения: bhProj (x + vecOf (secRval) (radProj x)). -/
noncomputable def fibPart {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (x : ↥K) : Fin m → ZMod 2 :=
  bhProj ((x : Fin (m + r) → ZMod 2)
    + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
        (radProj (x : Fin (m + r) → ZMod 2)))

/-- Разложение x = vecOf (fibPart + secRval) (radProj x). -/
lemma decompose {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (x : ↥K) :
    (x : Fin (m + r) → ZMod 2)
      = vecOf (fibPart K x + secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2)) := by
  unfold fibPart
  have hy0 : radProj ((x : Fin (m + r) → ZMod 2)
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2))) = 0 := by
    rw [LinearMap.map_add, radProj_vecOf, pi_add_self]
  have h1 : vecOf (bhProj ((x : Fin (m + r) → ZMod 2)
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2)))) (0 : Fin r → ZMod 2)
      = (x : Fin (m + r) → ZMod 2)
        + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
            (radProj (x : Fin (m + r) → ZMod 2)) := vecOf_radProj_zero hy0
  have hc : (x : Fin (m + r) → ZMod 2)
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2))
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2))
      = (x : Fin (m + r) → ZMod 2) := by
    rw [add_assoc, pi_add_self, add_zero]
  calc (x : Fin (m + r) → ZMod 2)
      = (x : Fin (m + r) → ZMod 2)
          + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
              (radProj (x : Fin (m + r) → ZMod 2))
        + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
            (radProj (x : Fin (m + r) → ZMod 2)) := hc.symm
    _ = vecOf (bhProj ((x : Fin (m + r) → ZMod 2)
          + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
              (radProj (x : Fin (m + r) → ZMod 2)))) (0 : Fin r → ZMod 2)
          + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
              (radProj (x : Fin (m + r) → ZMod 2)) := by rw [h1]
    _ = vecOf (bhProj ((x : Fin (m + r) → ZMod 2)
          + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
              (radProj (x : Fin (m + r) → ZMod 2)))
        + secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2)) := by rw [vecOf_add, zero_add]

lemma fibPart_mem {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (x : ↥K) :
    vecOf (fibPart K x) (0 : Fin r → ZMod 2) ∈ K := by
  have hx : ∃ b : Fin m → ZMod 2, vecOf b (radProj (x : Fin (m + r) → ZMod 2)) ∈ K :=
    ⟨bhProj (x : Fin (m + r) → ZMod 2),
      by rw [vecOf_split]; exact x.2⟩
  have hsec : vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
      (radProj (x : Fin (m + r) → ZMod 2)) ∈ K := secRval_spec K hx
  have hyK : (x : Fin (m + r) → ZMod 2)
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2)) ∈ K := K.add_mem x.2 hsec
  have hy0 : radProj ((x : Fin (m + r) → ZMod 2)
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2))) = 0 := by
    rw [LinearMap.map_add, radProj_vecOf, pi_add_self]
  show vecOf (bhProj ((x : Fin (m + r) → ZMod 2)
      + vecOf (secRval K (radProj (x : Fin (m + r) → ZMod 2)))
          (radProj (x : Fin (m + r) → ZMod 2)))) (0 : Fin r → ZMod 2) ∈ K
  rw [vecOf_radProj_zero hy0]
  exact hyK

lemma x_eq_of_radProj_fibPart {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    {x₁ x₂ : ↥K}
    (h1 : radProj (x₁ : Fin (m + r) → ZMod 2) = radProj (x₂ : Fin (m + r) → ZMod 2))
    (h2 : fibPart K x₁ = fibPart K x₂) :
    (x₁ : Fin (m + r) → ZMod 2) = (x₂ : Fin (m + r) → ZMod 2) := by
  rw [decompose K x₁, decompose K x₂, h1, h2]

set_option maxHeartbeats 1000000 in
/-- Θ15.2: |K| = |im излучения| · |ядро слоя|. -/
theorem card_K_eq {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    Nat.card ↥K = (RadImFin K).card * (FiberKer K).card := by
  classical
  have hfinK : Fintype ↥K := Fintype.ofFinite ↥K
  have hfinR : Fintype {a // a ∈ RadSub K} := Fintype.ofFinite _
  have hfinF : Fintype {β // vecOf β (0 : Fin r → ZMod 2) ∈ K} := Fintype.ofFinite _
  have hRsub : ∀ x : ↥K, radProj (x : Fin (m + r) → ZMod 2) ∈ RadSub K := fun x =>
    Submodule.mem_map.mpr ⟨x, x.2, rfl⟩
  have hinj1 : Function.Injective (fun x : ↥K =>
      Prod.mk (⟨radProj (x : Fin (m + r) → ZMod 2), hRsub x⟩ : {a // a ∈ RadSub K})
        (⟨fibPart K x, fibPart_mem K x⟩ : {β // vecOf β (0 : Fin r → ZMod 2) ∈ K})) := by
    intro x₁ x₂ hp
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hp
    exact Subtype.ext (x_eq_of_radProj_fibPart K hp.1 hp.2)
  have hmem2 : ∀ q : {a // a ∈ RadSub K} × {β // vecOf β (0 : Fin r → ZMod 2) ∈ K},
      vecOf ((q.2 : Fin m → ZMod 2) + secRval K (q.1 : Fin r → ZMod 2))
        (q.1 : Fin r → ZMod 2) ∈ K := by
    intro q
    have hv : vecOf ((q.2 : Fin m → ZMod 2) + secRval K (q.1 : Fin r → ZMod 2))
        (q.1 : Fin r → ZMod 2)
        = vecOf (q.2 : Fin m → ZMod 2) (0 : Fin r → ZMod 2)
          + vecOf (secRval K (q.1 : Fin r → ZMod 2)) (q.1 : Fin r → ZMod 2) := by
      rw [vecOf_add, zero_add]
    rw [hv]
    exact K.add_mem q.2.2 (secRval_spec K ((mem_RadSub K _).mp q.1.2))
  have hinj2 : Function.Injective (fun q : {a // a ∈ RadSub K}
      × {β // vecOf β (0 : Fin r → ZMod 2) ∈ K} =>
      (⟨vecOf ((q.2 : Fin m → ZMod 2) + secRval K (q.1 : Fin r → ZMod 2))
        (q.1 : Fin r → ZMod 2), hmem2 q⟩ : ↥K)) := by
    rintro ⟨⟨a₁, h₁⟩, ⟨β₁, k₁⟩⟩ ⟨⟨a₂, h₂⟩, ⟨β₂, k₂⟩⟩ hp
    simp only [Subtype.mk.injEq] at hp
    have harad : radProj (vecOf (β₁ + secRval K a₁) a₁)
        = radProj (vecOf (β₂ + secRval K a₂) a₂) := congrArg radProj hp
    rw [radProj_vecOf, radProj_vecOf] at harad
    have hav : a₁ = a₂ := harad
    have hco : ∀ j : Fin m, ((β₁ + secRval K a₁) j) = ((β₂ + secRval K a₂) j) := by
      intro j
      have hcc := congrFun hp (Fin.castAdd r j)
      rw [vecOf_castAdd, vecOf_castAdd] at hcc
      exact hcc
    have hfun : (β₁ + secRval K a₁) = (β₂ + secRval K a₂) := funext hco
    have hvec : vecOf (β₁ + secRval K a₁) a₁ = vecOf (β₂ + secRval K a₂) a₂ := by
      rw [hfun, hav]
    have hs : secRval K a₁ = secRval K a₂ := by rw [hav]
    rw [hs] at hfun
    have hbeta : β₁ = β₂ := add_right_cancel hfun
    exact Prod.ext (Subtype.ext hav) (Subtype.ext hbeta)
  have hle1 : Fintype.card ↥K
      ≤ Fintype.card {a // a ∈ RadSub K} * Fintype.card {β // vecOf β (0 : Fin r → ZMod 2) ∈ K} := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective _ hinj1
  have hle2 : Fintype.card {a // a ∈ RadSub K}
      * Fintype.card {β // vecOf β (0 : Fin r → ZMod 2) ∈ K} ≤ Fintype.card ↥K := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective _ hinj2
  have hkey := le_antisymm hle2 hle1
  have hR2F : Fintype.card {a // a ∈ RadSub K} = (RadImFin K).card :=
    Fintype.card_of_subtype (RadImFin K)
      (fun x => Iff.trans (mem_RadImFin K) (mem_RadSub K x).symm)
  have hF2 : Fintype.card {β // vecOf β (0 : Fin r → ZMod 2) ∈ K} = (FiberKer K).card :=
    Fintype.card_of_subtype (FiberKer K) (fun x => mem_FiberKer K)
  calc Nat.card ↥K = Fintype.card ↥K := Nat.card_eq_fintype_card
    _ = Fintype.card {a // a ∈ RadSub K} * Fintype.card {β // vecOf β (0 : Fin r → ZMod 2) ∈ K} :=
        hkey.symm
    _ = (RadImFin K).card * (FiberKer K).card := by rw [hR2F, hF2]

/-! ### Часть XV, блок 3: замкнутая форма матрицы плотности излучения ρ_R -/

/-- Блочные компоненты вектора-гейта: vB — «дыра» (первые m координат), vR — излучение (последние r). -/
def vB {m r : ℕ} (v : Fin (m + r) → ZMod 2) : Fin m → ZMod 2 := fun i => v (Fin.castAdd r i)

def vR {m r : ℕ} (v : Fin (m + r) → ZMod 2) : Fin r → ZMod 2 := fun i => v (Fin.natAdd m i)

/-- natdot распадается по блокам дыра+излучение. -/
lemma natdot_vecOf {m r : ℕ} (v : Fin (m + r) → ZMod 2) (b : Fin m → ZMod 2)
    (a : Fin r → ZMod 2) :
    natdot v (vecOf b a) = natdot (vB v) b + natdot (vR v) a := by
  unfold natdot
  show (∑ i, (v i).val * (vecOf b a i).val)
      = (∑ i : Fin m, (v (Fin.castAdd r i)).val * (b i).val)
        + ∑ i : Fin r, (v (Fin.natAdd m i)).val * (a i).val
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [vecOf_castAdd]
  · exact Finset.sum_congr rfl fun i _ => by rw [vecOf_natAdd]

/-- Сопряжение Ψ-значения на vecOf b a: фаза 7·natdot mod 8. -/
lemma conj_gfun_vecOf {m r : ℕ} (v : Fin (m + r) → ZMod 2) (b : Fin m → ZMod 2)
    (a : Fin r → ZMod 2) :
    (starRingEnd ℂ) (gfun v (vecOf b a)) = omegaC ^ (7 * (natdot v (vecOf b a) % 8)) := by
  unfold gfun
  exact conj_omega_pow _

/-- Ключевое произведение ⟨ψ(b,a)|ψ(b,a')⟩: фаза зависит только от a, a' (b выпадает mod 8). -/
lemma psiPair {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (b : Fin m → ZMod 2)
    (a a' : Fin r → ZMod 2) (ha : vecOf b a ∈ K) (ha' : vecOf b a' ∈ K) :
    (starRingEnd ℂ) (Psi v K (vecOf b a)) * Psi v K (vecOf b a')
    = omegaC ^ ((natdot (vR v) a' + 7 * natdot (vR v) a) % 8) := by
  rw [Psi_of_mem v K ha, Psi_of_mem v K ha']
  unfold gfun
  rw [conj_omega_pow, natdot_vecOf, natdot_vecOf, ← pow_add]
  refine omega_congr ?_
  omega

/-- Матрица плотности излучения: ρ_R[a,a'] = (1/|K|)·Σ_b conj ψ(b,a)·ψ(b,a'). -/
noncomputable def rhoR {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (a a' : Fin r → ZMod 2) : ℂ :=
  (1 : ℂ) / ((Kset K).card : ℂ)
    * ∑ b : Fin m → ZMod 2, (starRingEnd ℂ) (Psi v K (vecOf b a)) * Psi v K (vecOf b a')

set_option maxHeartbeats 1000000 in
/-- Точная замкнутая форма ρ_R (L1-структура излучения). -/
theorem rhoR_closed {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (a a' : Fin r → ZMod 2) :
    rhoR v K a a' = if a ∈ RadImFin K ∧ a' ∈ RadImFin K ∧ vecOf (0 : Fin m → ZMod 2) (a + a') ∈ K
      then ((FiberKer K).card : ℂ) / ((Kset K).card : ℂ)
        * omegaC ^ ((natdot (vR v) a' + 7 * natdot (vR v) a) % 8)
      else 0 := by
  classical
  unfold rhoR
  split
  · next hcond =>
      obtain ⟨hb, hbmem⟩ := (mem_RadImFin K).mp hcond.1
      have hD : vecOf (0 : Fin m → ZMod 2) (a + a') ∈ K := hcond.2.2
      have hasec : vecOf (secRval K a) a ∈ K := secRval_spec K ⟨hb, hbmem⟩
      have hsec2 : vecOf (secRval K a) a' ∈ K := by
        have h1 : vecOf (secRval K a) a + vecOf (0 : Fin m → ZMod 2) (a + a')
            = vecOf (secRval K a) a' := by
          rw [vecOf_add, add_zero, ← add_assoc, pi_add_self, zero_add]
        rw [← h1]
        exact K.add_mem hasec hD
      have hzero : ∀ b : Fin m → ZMod 2, ¬(vecOf b a ∈ K ∧ vecOf b a' ∈ K) →
          (starRingEnd ℂ) (Psi v K (vecOf b a)) * Psi v K (vecOf b a') = 0 := by
        intro b hnot
        rcases not_and_or.mp hnot with h | h
        · rw [Psi_of_not_mem v K h, map_zero (starRingEnd ℂ), zero_mul]
        · rw [Psi_of_not_mem v K h, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun b => vecOf b a ∈ K ∧ vecOf b a' ∈ K))
          (fun b _ hb => hzero b (by simpa using hb))]
      have himg : Finset.univ.filter (fun b => vecOf b a ∈ K ∧ vecOf b a' ∈ K)
          = (FiberKer K).image (fun β => β + secRval K a) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_FiberKer]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨b + secRval K a, ?_, ?_⟩
          · rw [show vecOf (b + secRval K a) (0 : Fin r → ZMod 2)
                = vecOf b a + vecOf (secRval K a) a from by rw [vecOf_add, pi_add_self]]
            exact K.add_mem h1 hasec
          · rw [show (b + secRval K a) + secRval K a = b
                from by rw [add_assoc, pi_add_self, add_zero]]
        · rintro ⟨β, hβ, heq⟩
          subst heq
          refine ⟨?_, ?_⟩
          · rw [show vecOf (β + secRval K a) a
                = vecOf β (0 : Fin r → ZMod 2) + vecOf (secRval K a) a
                from by rw [vecOf_add, zero_add]]
            exact K.add_mem hβ hasec
          · rw [show vecOf (β + secRval K a) a'
                = vecOf β (0 : Fin r → ZMod 2) + vecOf (secRval K a) a'
                from by rw [vecOf_add, zero_add]]
            exact K.add_mem hβ hsec2
      rw [himg, Finset.sum_image]
      · rw [Finset.sum_congr rfl (fun β hβF => psiPair v K (β + secRval K a) a a'
            (by rw [show vecOf (β + secRval K a) a
                  = vecOf β (0 : Fin r → ZMod 2) + vecOf (secRval K a) a
                  from by rw [vecOf_add, zero_add]]
                exact K.add_mem ((mem_FiberKer K).mp hβF) hasec)
            (by rw [show vecOf (β + secRval K a) a'
                  = vecOf β (0 : Fin r → ZMod 2) + vecOf (secRval K a) a'
                  from by rw [vecOf_add, zero_add]]
                exact K.add_mem ((mem_FiberKer K).mp hβF) hsec2))]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      · intro β _ β' _ h
        exact add_right_cancel h
  · next hcond =>
      have hz : ∀ b : Fin m → ZMod 2, b ∈ (Finset.univ : Finset (Fin m → ZMod 2)) →
          (starRingEnd ℂ) (Psi v K (vecOf b a)) * Psi v K (vecOf b a') = 0 := by
        intro b _
        by_cases h1 : vecOf b a ∈ K
        · by_cases h2 : vecOf b a' ∈ K
          · exact absurd ⟨(mem_RadImFin K).mpr ⟨b, h1⟩, (mem_RadImFin K).mpr ⟨b, h2⟩,
              by rw [show vecOf (0 : Fin m → ZMod 2) (a + a') = vecOf b a + vecOf b a'
                    from by rw [vecOf_add, pi_add_self]]; exact K.add_mem h1 h2⟩ hcond
          · rw [Psi_of_not_mem v K h2, mul_zero]
        · rw [Psi_of_not_mem v K h1, map_zero (starRingEnd ℂ), zero_mul]
      rw [Finset.sum_eq_zero hz, mul_zero]

/-! ### Часть XV, блок 4: L1 (чистота) и L2 (no-hair) для ρ_R -/

/-- Норма фазового множителя: |ω^k|² = 1. -/
lemma normSq_omega (k : ℕ) : Complex.normSq (omegaC ^ k) = 1 := by
  have h : (omegaC ^ k : ℂ) * (starRingEnd ℂ) (omegaC ^ k)
      = ((Complex.normSq (omegaC ^ k) : ℝ) : ℂ) := Complex.mul_conj _
  rw [omega_gabs] at h
  exact Complex.ofReal_inj.mp h.symm

set_option maxHeartbeats 1000000 in
/-- Вклад одной строки: Σ_{a'} |ρ_R[a,a']|² = |низ|·(|ker|/|K|)² при a ∈ im, иначе 0. -/
lemma inner_sum_normSq {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (a : Fin r → ZMod 2) :
    (∑ a' ∈ Finset.univ, Complex.normSq (rhoR v K a a') : ℝ)
      = if a ∈ RadImFin K
        then ((LowFin K).card : ℝ) * (((FiberKer K).card : ℝ) ^ 2 / ((Kset K).card : ℝ) ^ 2)
        else 0 := by
  classical
  split
  · next ha =>
      obtain ⟨hb, hbmem⟩ := (mem_RadImFin K).mp ha
      have hsub : (∑ a' ∈ Finset.univ, Complex.normSq (rhoR v K a a') : ℝ)
          = ∑ a' ∈ RadImFin K, Complex.normSq (rhoR v K a a') := by
        rw [← Finset.sum_subset (Finset.subset_univ (RadImFin K)) (fun a' _ ha' => by
          rw [rhoR_closed]
          split
          · next hc => exact absurd hc (fun hc' => ha' hc'.2.1)
          · rw [Complex.normSq_zero])]
      rw [hsub]
      have h1 : Complex.normSq (((FiberKer K).card : ℂ))
          = ((FiberKer K).card : ℝ) * ((FiberKer K).card : ℝ) :=
        Complex.normSq_ofReal _
      have h2 : Complex.normSq (((Kset K).card : ℂ))
          = ((Kset K).card : ℝ) * ((Kset K).card : ℝ) :=
        Complex.normSq_ofReal _
      have hterm2 : ∀ a' ∈ RadImFin K, Complex.normSq (rhoR v K a a')
          = if vecOf (0 : Fin m → ZMod 2) (a + a') ∈ K
            then ((FiberKer K).card : ℝ) ^ 2 / ((Kset K).card : ℝ) ^ 2 else 0 := by
        intro a' ha'
        rw [rhoR_closed]
        split
        · next hc =>
            split
            · rw [Complex.normSq_mul, normSq_omega, mul_one, Complex.normSq_div, h1, h2,
                pow_two, pow_two]
            · next h3 => exact absurd hc.2.2 h3
        · next hc =>
            split
            · next h3 => exact absurd ⟨ha, ha', h3⟩ hc
            · rw [Complex.normSq_zero]
      rw [Finset.sum_congr rfl (fun a' ha' => hterm2 a' ha')]
      rw [← Finset.sum_filter (fun a' => vecOf (0 : Fin m → ZMod 2) (a + a') ∈ K)
        (fun _ => ((FiberKer K).card : ℝ) ^ 2 / ((Kset K).card : ℝ) ^ 2)]
      have hS : (RadImFin K).filter (fun a' => vecOf (0 : Fin m → ZMod 2) (a + a') ∈ K)
          = (LowFin K).image (fun δ => a + δ) := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_image, mem_LowFin, mem_RadImFin]
        constructor
        · rintro ⟨⟨b, hba⟩, hK⟩
          exact ⟨a + a', hK, by rw [← add_assoc, pi_add_self, zero_add]⟩
        · rintro ⟨δ, hδ, heq⟩
          subst heq
          refine ⟨⟨hb, ?_⟩, ?_⟩
          · rw [show vecOf hb (a + δ) = vecOf hb a + vecOf (0 : Fin m → ZMod 2) δ
                from by rw [vecOf_add, add_zero]]
            exact K.add_mem hbmem hδ
          · rw [← add_assoc, pi_add_self, zero_add]
            exact hδ
      rw [hS, Finset.sum_image]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro δ _ δ' _ h
        exact add_left_cancel h
  · next ha =>
      have hz : ∀ a' ∈ (Finset.univ : Finset (Fin r → ZMod 2)),
          Complex.normSq (rhoR v K a a') = 0 := by
        intro a' _
        rw [rhoR_closed]
        split
        · next hc => exact absurd hc (fun hc' => ha hc'.1)
        · rw [Complex.normSq_zero]
      rw [Finset.sum_eq_zero hz]

set_option maxHeartbeats 1000000 in
/-- L1 (чистота излучения): Tr ρ_R² = |низ|/|im|. -/
theorem purity_L1 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    (∑ a ∈ Finset.univ, ∑ a' ∈ Finset.univ, Complex.normSq (rhoR v K a a') : ℝ)
      = ((LowFin K).card : ℝ) / ((RadImFin K).card : ℝ) := by
  classical
  have hRK : ((Kset K).card : ℝ) = ((RadImFin K).card : ℝ) * ((FiberKer K).card : ℝ) := by
    rw [← Kset_card K, card_K_eq K]
    push_cast
    ring
  have hR0 : ((RadImFin K).card : ℝ) ≠ 0 := by
    have h := Finset.card_pos.mpr ⟨0,
      (mem_RadImFin K).mpr ⟨0, by rw [vecOf_00]; exact Submodule.zero_mem K⟩⟩
    exact_mod_cast Nat.pos_iff_ne_zero.mp h
  have hF0 : ((FiberKer K).card : ℝ) ≠ 0 := by
    have h := Finset.card_pos.mpr ⟨0,
      (mem_FiberKer K).mpr (by rw [vecOf_00]; exact Submodule.zero_mem K)⟩
    exact_mod_cast Nat.pos_iff_ne_zero.mp h
  have hK0 : ((Kset K).card : ℝ) ≠ 0 := by
    have h := Finset.card_pos.mpr ⟨0, mem_Kset.mpr (Submodule.zero_mem K)⟩
    exact_mod_cast Nat.pos_iff_ne_zero.mp h
  rw [Finset.sum_congr rfl (fun a _ => inner_sum_normSq v K a)]
  rw [← Finset.sum_subset (Finset.subset_univ (RadImFin K)) (fun a _ ha => by
    split
    · next hc => exact absurd hc (fun hc' => ha hc')
    · rfl)]
  rw [Finset.sum_congr rfl (fun a ha => by
    split
    · rfl
    · exact absurd ha (by assumption)), Finset.sum_const, nsmul_eq_mul]
  field_simp [hRK]
  rw [hRK]
  ring

/-- L2 (no-hair): ρ_R зависит только от излучательной части vR вектора-гейта. -/
lemma rhoR_no_hair {m r : ℕ} (v v' : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (hv : vR v = vR v')
    (a a' : Fin r → ZMod 2) :
    rhoR v K a a' = rhoR v' K a a' := by
  rw [rhoR_closed, rhoR_closed, hv]

/-! ### Часть XV, блок 5: L4 — степени двойки -/

/-- Размер любого подпространства в ZMod 2-векторном пространстве — степень двойки. -/
theorem sub_card_pow2 {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ k : ℕ, Nat.card ↥S = 2 ^ k := by
  have ev : ↥S ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) ↥S) → ZMod 2) :=
    (Module.finBasis (ZMod 2) ↥S).repr.trans
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
        (Fin (Module.finrank (ZMod 2) ↥S)))
  refine ⟨Module.finrank (ZMod 2) ↥S, ?_⟩
  rw [Nat.card_congr ev.toEquiv, Nat.card_eq_fintype_card, card_pi_zmod2]

/-- L4: |низ| и |im| — степени двойки, и |низ| делит |im|. -/
theorem lowRad_powers {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    ∃ k₁ k₂ : ℕ, Nat.card ↥(LowSub K) = 2 ^ k₁ ∧ Nat.card ↥(RadSub K) = 2 ^ k₂
      ∧ Nat.card ↥(LowSub K) ∣ Nat.card ↥(RadSub K) := by
  classical
  obtain ⟨k₁, hk₁⟩ := sub_card_pow2 (LowSub K)
  obtain ⟨k₂, hk₂⟩ := sub_card_pow2 (RadSub K)
  refine ⟨k₁, k₂, hk₁, hk₂, ?_⟩
  have hsubmem : ∀ x : Fin r → ZMod 2, x ∈ LowSub K → x ∈ RadSub K := by
    intro x hx
    exact (mem_RadSub K x).mpr ⟨0, (mem_LowSub K x).mp hx⟩
  have hinj : Function.Injective
      (fun x : ↥(LowSub K) => (⟨x.1, hsubmem x.1 x.2⟩ : ↥(RadSub K))) :=
    fun x y h => Subtype.ext (by simpa using h)
  have hfinL : Fintype ↥(LowSub K) := Fintype.ofFinite _
  have hfinR : Fintype ↥(RadSub K) := Fintype.ofFinite _
  have hle : Nat.card ↥(LowSub K) ≤ Nat.card ↥(RadSub K) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ hinj
  have hkeq : k₁ ≤ k₂ := by
    have h1 : 2 ^ k₁ ≤ 2 ^ k₂ := by rw [← hk₁, ← hk₂]; exact hle
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  rw [hk₁, hk₂]
  exact Nat.pow_dvd_pow 2 hkeq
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

/-! ## Часть XX: раунд 25 — полный iff: (S_Q) ⟺ pc₃-линейность (C43)

Недостающее ⟹-направление классификации (S_Q): если pc₃ не линейна mod 4 на образе,
то |cospecSum|² принимает промежуточное значение |im|·|rad β| ∉ {0, |im|²}. Механизм —
Walsh-тождество: Σ_{w} (−1)^{w·a} = 2^r при a = 0 и 0 иначе, откуда Σ_w Σ_{a∈im} q_w(a) =
2^r ≠ 0, значит некоторый w₀ несёт S_{w₀} ≠ 0. При ¬pc₃-линейности полярная форма β = 2·pc4
ненулевая на im×im (Θ18.0), т.е. pc4(a,b) нечётен для some a,b ∈ im, значит b ∉ rad β и
|rad β| < |im|; дихотомия Θ19.6 для w₀ даёт |S|² = |im|·|rad β| — промежуточное значение.
Вместе с Θ18.4 (pc₃-линейность ⟹ (S_Q), rad β = im по Θ19.7) получаем главный iff Θ20.MAIN:
QuadCrit ⟺ ∀ u ∈ низ, pc3Linear — классификация (S_Q) замкнута (C41 + C42 + C43).
-/

/-! ### Часть XX, блок 0: Walsh-инфраструктура -/

/-- Сумма по двум точкам ZMod 2: ∑_{b} f b = f 0 + f 1. -/
lemma zmod2_sum_univ {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := by
  classical
  have hmem : ∀ b ∈ (Finset.univ : Finset (ZMod 2)),
      b ∉ ({0, 1} : Finset (ZMod 2)) → f b = 0 := by
    intro b _ hb
    rcases Nat.eq_zero_or_pos b.val with h | h
    · have hb0 : b = 0 := (ZMod.val_eq_zero b).mp h
      subst hb0
      exact absurd (by simp : (0 : ZMod 2) ∈ ({0, 1} : Finset (ZMod 2))) hb
    · have hlt := ZMod.val_lt b
      have hv1 : b.val = 1 := by omega
      have h1v : (1 : ZMod 2).val = 1 := by decide
      have hbb : b = 1 := ZMod.val_injective 2 (by rw [h1v]; exact hv1)
      subst hbb
      exact absurd (by simp : (1 : ZMod 2) ∈ ({0, 1} : Finset (ZMod 2))) hb
  have hsub : ∑ b ∈ ({0, 1} : Finset (ZMod 2)), f b = ∑ b : ZMod 2, f b :=
    Finset.sum_subset (Finset.subset_univ _) hmem
  have hins : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  rw [Finset.sum_insert hins, Finset.sum_singleton] at hsub
  exact hsub.symm

/-- Поточечное разложение Walsh-фазы: (−1)^{w·a} = ∏_i (−1)^{(w i).val·(a i).val}. -/
lemma walsh_pointwise {r : ℕ} (w a : Fin r → ZMod 2) :
    (-1 : ℂ) ^ (natdot w a) = ∏ i, (-1 : ℂ) ^ ((w i).val * (a i).val) := by
  unfold natdot
  rw [Finset.prod_pow_eq_pow_sum]

/-- Walsh-тождество (случай a ≠ 0): Σ_{w : Fin r → ZMod 2} (−1)^{w·a} = 0. -/
lemma walsh_sum_of_ne_zero {r : ℕ} (a : Fin r → ZMod 2) (ha : a ≠ 0) :
    ∑ w : Fin r → ZMod 2, (-1 : ℂ) ^ (natdot w a) = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (funext fun i => hall i)
  have hv : (a i₀).val = 1 := by
    rcases Nat.eq_zero_or_pos (a i₀).val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero _).mp h0) hi₀
    · have hlt := ZMod.val_lt (a i₀)
      omega
  have hpi : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (ZMod 2)))
      = (Finset.univ : Finset (Fin r → ZMod 2)) := by
    ext x
    simp
  have h := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (ZMod 2)))
    (fun i (b : ZMod 2) => (-1 : ℂ) ^ (b.val * (a i).val))
  rw [hpi] at h
  have hstep : (∑ w : Fin r → ZMod 2, (-1 : ℂ) ^ (natdot w a))
      = ∑ w : Fin r → ZMod 2, ∏ i, (-1 : ℂ) ^ ((w i).val * (a i).val) :=
    Finset.sum_congr rfl fun w _ => walsh_pointwise w a
  rw [hstep, ← h]
  have htwo : ∑ b : ZMod 2, (-1 : ℂ) ^ (b.val * (a i₀).val) = 0 := by
    rw [zmod2_sum_univ (fun b => (-1 : ℂ) ^ (b.val * (a i₀).val)), hv, Nat.mul_one]
    have h0v : (0 : ZMod 2).val = 0 := by decide
    have h1v : (1 : ZMod 2).val = 1 := by decide
    rw [h0v, h1v, pow_zero, pow_one]
    norm_num
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) htwo

/-! ### Часть XX, блок 1: Walsh-сумма qchar и существование w₀ с S ≠ 0 -/

/-- Θ20.0: Walsh-сумма кубических фаз по всем w: Σ_w Σ_{a∈im} q_w(a) = 2^r
(вклад даёт только a = 0: q_w(0) = 1; при a ≠ 0 Walsh-сумма обращается в 0). -/
theorem qcharSum_walsh_total {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    ∑ w : Fin r → ZMod 2, ∑ a ∈ RadImFin K, qchar v u w a = (2 : ℂ) ^ r := by
  classical
  have hsplit : ∀ (b w : Fin r → ZMod 2),
      qchar v u w b = (-1 : ℂ) ^ (natdot w b) * omegaC ^ (6 * natdot3 (vR v) b u) := by
    intro b w
    unfold qchar
    rw [← pow_mod8, pow_add, pow_mul, omega4]
  have hq0 : ∀ w : Fin r → ZMod 2, qchar v u w 0 = 1 := by
    intro w
    unfold qchar
    have hz : (4 * natdot w 0 + 6 * natdot3 (vR v) 0 u) % 8 = 0 := by
      rw [natdot_zero, natdot3_zero_left]
    rw [hz, pow_zero]
  have hcard : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by
    rw [Fintype.card_pi]
    simp [show Fintype.card (ZMod 2) = 2 from by decide]
  have hcardC : (((Fintype.card (Fin r → ZMod 2) : ℕ) : ℂ)) = (2 : ℂ) ^ r := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hrest : ∀ b ∈ RadImFin K, b ≠ 0 →
      (∑ w : Fin r → ZMod 2, qchar v u w b) = 0 := by
    intro b hb hne
    have hstep1 : (∑ w : Fin r → ZMod 2, qchar v u w b)
        = ∑ w : Fin r → ZMod 2, ((-1 : ℂ) ^ (natdot w b) * omegaC ^ (6 * natdot3 (vR v) b u)) :=
      Finset.sum_congr rfl (fun w _ => hsplit b w)
    rw [hstep1, ← Finset.sum_mul, walsh_sum_of_ne_zero b hne, zero_mul]
  have h0mem : (0 : Fin r → ZMod 2) ∈ RadImFin K :=
    (mem_RadImFin K).mpr ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩
  have hstep2 : (∑ a ∈ RadImFin K, ∑ w : Fin r → ZMod 2, qchar v u w a)
      = ∑ w : Fin r → ZMod 2, qchar v u w 0 :=
    Finset.sum_eq_single (s := RadImFin K) (f := fun a => ∑ w : Fin r → ZMod 2, qchar v u w a) 0
      hrest (fun h => absurd h0mem h)
  have hmain : (∑ w : Fin r → ZMod 2, qchar v u w 0) = (∑ w : Fin r → ZMod 2, (1 : ℂ)) :=
    Finset.sum_congr rfl (fun w _ => hq0 w)
  rw [Finset.sum_comm, hstep2, hmain, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcardC]

/-- Θ20.1: существует w₀ с S_{w₀} = Σ_{a∈im} q_{w₀}(a) ≠ 0
(из Θ20.0: иначе Σ_w S_w = 0 ≠ 2^r). -/
theorem exists_qcharSum_ne_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    ∃ w : Fin r → ZMod 2, ∑ a ∈ RadImFin K, qchar v u w a ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∑ w : Fin r → ZMod 2, ∑ a ∈ RadImFin K, qchar v u w a = 0 :=
    Finset.sum_eq_zero fun w _ => hall w
  rw [qcharSum_walsh_total v K u] at h0
  exact pow_ne_zero r two_ne_zero h0

/-! ### Часть XX, блок 2: pc₃-линейность ⟹ (S_Q) — сборка -/

/-- Θ20.2: pc₃-линейность для всех u ∈ низ ⟹ (S_Q) (Θ18.4 + квантор по u). -/
theorem quadCrit_of_pc3Linear_full {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (hlin : ∀ u ∈ LowSub K, pc3Linear v K u) : QuadCrit v K := by
  intro u hu w
  exact quadCrit_of_pc3Linear v K (hlin u hu) w

/-! ### Часть XX, блок 3: (S_Q) ⟹ pc₃-линейность и главный iff -/

/-- Θ20.3: (S_Q) ⟹ pc₃-линейность. Contrapositive: при ¬pc₃-линейности полярная форма
β = 2·pc4 ненулевая (Θ18.0), pc4(a,b) нечётен для some a,b ∈ im, значит b ∉ rad β и
|rad β| < |im|; Walsh-тождество Θ20.1 даёт w₀ с S ≠ 0, дихотомия Θ19.6 — промежуточное
значение |S|² = |im|·|rad β| ∉ {0, |im|²}. -/
theorem pc3Linear_of_quadCrit {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    (hQ : QuadCrit v K) (hu : u ∈ LowSub K) : pc3Linear v K u := by
  classical
  have hcje : ∀ x : ℂ, x * (starRingEnd ℂ) x = 0 → x = 0 := by
    intro x hx
    rcases mul_eq_zero.mp hx with hx | hx
    · exact hx
    · have h1 := congrArg (starRingEnd ℂ) hx
      rw [map_zero, starRingEnd_self_apply] at h1
      exact h1
  by_contra hlin
  obtain ⟨a, ha, b, hb, hpol⟩ : ∃ a ∈ RadImFin K, ∃ b ∈ RadImFin K, polar4 v u a b ≠ 0 := by
    by_contra hex
    push Not at hex
    exact hlin ((pc3Linear_iff_polar v K u).mpr hex)
  have hodd : pc4 v u a b % 2 = 1 := by
    have h2 := natdot3_add2 (vR v) a b u
    have hp := hpol
    unfold polar4 at hp
    unfold pc4
    omega
  have hbnot : b ∉ radBetaFin v K u := by
    intro hm
    have h4 := ((mem_radBetaFin v K u b).mp hm).2 a ha
    omega
  have hsub : radBetaFin v K u ⊆ RadImFin K := fun x hx => ((mem_radBetaFin v K u x).mp hx).1
  have hcard : (radBetaFin v K u).card < (RadImFin K).card := by
    have hle := Finset.card_le_card hsub
    have hnef : radBetaFin v K u ≠ RadImFin K := by
      intro he
      exact hbnot (by rw [he]; exact hb)
    have hneq : (radBetaFin v K u).card ≠ (RadImFin K).card := by
      intro he
      exact hnef (Finset.eq_of_subset_of_card_le hsub (le_of_eq he.symm))
    omega
  obtain ⟨w₀, hw₀⟩ := exists_qcharSum_ne_zero v K u
  have hcs : cospecSum v K u w₀ ≠ 0 := by
    rw [cospecSum_qchar v K u w₀]
    refine mul_ne_zero ?_ hw₀
    intro he
    have hg := omega_gabs (natdot (vR v) u % 8)
    rw [he, map_zero, mul_zero] at hg
    exact one_ne_zero hg.symm
  rcases cospecSum_dichotomy_radical v K u w₀ with h | h
  · exact absurd (hcje _ h) hcs
  · have hne : ((RadImFin K).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := radImFin_card_pos K; omega)
    have hne2 : ((radBetaFin v K u).card : ℂ) ≠ ((RadImFin K).card : ℂ) := fun he =>
      hcard.ne (Nat.cast_injective he)
    have hcontra : ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ)
        ≠ ((RadImFin K).card : ℂ) ^ 2 := by
      intro he
      exact hne2 (mul_left_cancel₀ hne (by rw [he, pow_two]))
    rcases hQ u hu w₀ with hz | ht
    · exact absurd (hcje _ hz) hcs
    · exact hcontra (h.symm.trans ht)

/-- Θ20.MAIN (C43): полный iff — (S_Q) ⟺ pc₃-линейность на образе (для всех u ∈ низ).
Классификация (S_Q) замкнута: C41 (ядро ⟸) + C42 (закон величины) + C43 (полный iff). -/
theorem quadCrit_iff_pc3Linear {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) :
    QuadCrit v K ↔ ∀ u ∈ LowSub K, pc3Linear v K u := by
  constructor
  · intro hQ u hu
    exact pc3Linear_of_quadCrit v K u hQ hu
  · exact quadCrit_of_pc3Linear_full v K
/-! ## Часть XXI: раунд 26 — фаза квадрата косплекта: Z-слой и точное значение S² (C44)

Раунд 24 дал закон величины S·conj S = |im|·Σ_{x∈rad β} conj q_w(x), но фаза самого
квадрата S² оставалась неизвестной («знак Σ = ±2^{(dim im + dim rad β)/2}»). Ключ
раунда: подстановка b = a + x в двойную сумму S² = Σ_{a,x∈im} q_w(a)·q_w(a+x) с
нетривиальным (без сопряжения) полярным тождеством Θ21.1 даёт

  S² = |im|·Σ_{b∈Z} q_w(b),  Z = {b ∈ im : ∀ a ∈ im, (pc₃(a) + pc4(a,b)) % 2 = 0},

где Z — вычислимый Finset-слой (сдвиг b₀ + rad β: |Z| = |rad β|). На rad β характер
q_w мультипликативен и q_w(r)² = 1 (Θ21.3), поэтому Σ_{b∈Z} q_w(b)
= q_w(b₀)·Σ_{r∈rad β} q_w(r), и по дихотомии Θ19.6

  S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀)  (Θ21.MAIN', C44) —

точное комплексное значение квадрата: фаза S² ∈ μ₄ задаётся значением q_w(b₀) на
Z-слое (Arf-данные квадратичной формы), а не только модуль. Для физического
косплекта cospecSum² = ω^{2·pc(u&v_low)}·S² (Θ21.7). Валидация probe26 (numpy,
seed 19, 8 семейств): IDZ/ZNE/ZCARD/EXACT/PHASE — 0 нарушений; фазы ζ = S/|S|
пробегают все 8 корней μ₈ и ζ² = q_w(b₀). -/

/-! ### Часть XXI, блок 0: симметрия pc4, квадрат и полярное тождество qchar -/

/-- pc4 симметричен по последним двум слотам. -/
lemma pc4_symm {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a x : Fin r → ZMod 2) :
    pc4 v u a x = pc4 v u x a := by
  unfold pc4
  exact Finset.sum_congr rfl fun i _ => by ring

/-- q_w(0) = 1. -/
lemma qchar_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w : Fin r → ZMod 2) :
    qchar v u w 0 = 1 := by
  unfold qchar
  have h1 : natdot w 0 = 0 := natdot_zero w
  have h2 : natdot3 (vR v) 0 u = 0 := by
    unfold natdot3
    exact Finset.sum_eq_zero fun i => by simp
  rw [h1, h2]
  rw [show (4 * 0 + 6 * 0) % 8 = 0 from by omega, pow_zero]

/-- q_w(a) ≠ 0 (значения — корни из единицы). -/
lemma qchar_ne_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) :
    qchar v u w a ≠ 0 := by
  unfold qchar
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

/-- Θ21.0: q_w(a)² = (−1)^{pc₃(a)} — квадрат фазы не зависит от w
(ω^{2·(4w·a + 6pc₃)} = ω^{4pc₃}). -/
theorem qchar_sq {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) :
    qchar v u w a ^ 2 = (-1 : ℂ) ^ (natdot3 (vR v) a u % 2) := by
  unfold qchar
  have h1 : (omegaC ^ ((4 * natdot w a + 6 * natdot3 (vR v) a u) % 8)) ^ 2
      = omegaC ^ ((2 * (4 * natdot w a + 6 * natdot3 (vR v) a u)) % 8) := by
    rw [pow_two, ← pow_add]
    exact omega_congr (by omega)
  rw [h1, show (2 * (4 * natdot w a + 6 * natdot3 (vR v) a u)) % 8
      = (4 * natdot3 (vR v) a u) % 8 from by omega, omegaC_pow4]

/-- Θ21.1 (полярное тождество без сопряжения): q_w(a)·q_w(a+a')
= q_w(a)²·q_w(a')·(−1)^{pc4(a,a')} — из Θ18.2 (2D = 4pc4) и Θ21.0. -/
theorem qchar_polar_noconj {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u w a a' : Fin r → ZMod 2) :
    qchar v u w a * qchar v u w (a + a')
      = qchar v u w a ^ 2 * qchar v u w a' * (-1 : ℂ) ^ (pc4 v u a a' % 2) := by
  have hD : natdot3 (vR v) a u + natdot3 (vR v) a' u - natdot3 (vR v) (a + a') u
      = 2 * pc4 v u a a' := by
    have h2 := natdot3_add2 (vR v) a a' u
    unfold pc4
    omega
  rw [qchar_add_polar v u w a a', hD,
    show (2 * (2 * pc4 v u a a')) % 8 = (4 * pc4 v u a a') % 8 from by omega, omegaC_pow4]
  ring

/-- (−1)^{(m+n) % 2} = (−1)^{m % 2}·(−1)^{n % 2}. -/
lemma neg_one_pow_add_mod2 (m n : ℕ) :
    (-1 : ℂ) ^ ((m + n) % 2) = (-1 : ℂ) ^ (m % 2) * (-1 : ℂ) ^ (n % 2) := by
  have h1 : (-1 : ℂ) ^ ((m + n) % 2) = (-1 : ℂ) ^ (m + n) := (neg_one_pow_mod2 (m + n)).symm
  rw [h1, pow_add, neg_one_pow_mod2 m, neg_one_pow_mod2 n]

/-- Θ21.2: χ_x(a) = (−1)^{pc₃(a) mod 2}·(−1)^{pc4(a,x) mod 2} — характер im:
χ_x(a+a') = χ_x(a)·χ_x(a') (линейность pc₃ и pc4 по a с чётной поправкой). -/
theorem charsq_add_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u x a a' : Fin r → ZMod 2) :
    (-1 : ℂ) ^ (natdot3 (vR v) (a + a') u % 2) * (-1 : ℂ) ^ (pc4 v u (a + a') x % 2)
      = ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2))
        * ((-1 : ℂ) ^ (natdot3 (vR v) a' u % 2) * (-1 : ℂ) ^ (pc4 v u a' x % 2)) := by
  have h1 := natdot3_add2 (vR v) a a' u
  have h2 := pc4_add_left v u a a' x
  have e1 : natdot3 (vR v) (a + a') u % 2 = (natdot3 (vR v) a u + natdot3 (vR v) a' u) % 2 := by
    omega
  have e2 : pc4 v u (a + a') x % 2 = (pc4 v u a x + pc4 v u a' x) % 2 := by
    omega
  rw [e1, e2, neg_one_pow_add_mod2, neg_one_pow_add_mod2]
  ring

/-! ### Часть XXI, блок 1: Z-слой и его сдвиговая структура -/

/-- Z-слой: b ∈ im с (pc₃(a) + pc4(a,b)) % 2 = 0 для всех a ∈ im — вычислимый
Finset (слой сдвига b₀ + rad β; зонд probe26: Z ≠ ∅, |Z| = |rad β|). -/
def zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    Finset (Fin r → ZMod 2) :=
  (RadImFin K).filter (fun b => ∀ a ∈ RadImFin K,
    (natdot3 (vR v) a u + pc4 v u a b) % 2 = 0)

/-- Членство в Z-слое. -/
lemma mem_zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u b : Fin r → ZMod 2) :
    b ∈ zsetFin v K u ↔ b ∈ RadImFin K ∧ ∀ a ∈ RadImFin K,
      (natdot3 (vR v) a u + pc4 v u a b) % 2 = 0 := by
  unfold zsetFin
  exact Finset.mem_filter

/-- Сдвиг Z-слоя: b₀ ∈ Z, x ∈ rad β ⟹ b₀ + x ∈ Z. -/
lemma zsetFin_shift_mem {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u)
    {x : Fin r → ZMod 2} (hx : x ∈ radBetaFin v K u) :
    b₀ + x ∈ zsetFin v K u := by
  obtain ⟨hb₀im, hb₀pred⟩ := (mem_zsetFin v K u b₀).mp hb₀
  have hxim : x ∈ RadImFin K := (Finset.mem_filter.mp hx).1
  refine (mem_zsetFin v K u (b₀ + x)).mpr ⟨radImFin_add_mem K hb₀im hxim, fun a ha => ?_⟩
  have h1 := hb₀pred a ha
  have h2 := (Finset.mem_filter.mp hx).2 a ha
  have h3 := pc4_add_right v u a b₀ x
  omega

/-- Обратный сдвиг: b₀ ∈ Z, b ∈ Z ⟹ b + b₀ ∈ rad β. -/
lemma zsetFin_shift_inv {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u)
    {b : Fin r → ZMod 2} (hb : b ∈ zsetFin v K u) :
    b + b₀ ∈ radBetaFin v K u := by
  obtain ⟨hbim, hb₀pred⟩ := (mem_zsetFin v K u b₀).mp hb₀
  obtain ⟨hbir, hbpred⟩ := (mem_zsetFin v K u b).mp hb
  refine Finset.mem_filter.mpr ⟨radImFin_add_mem K hbir hbim, fun a ha => ?_⟩
  have h1 := hb₀pred a ha
  have h2 := hbpred a ha
  have h3 := pc4_add_right v u a b b₀
  omega

/-- Θ21.3: r ∈ rad β ⟹ q_w(r)² = 1 (мультипликативность Θ19.2: q(r+r) = q(r)²,
r + r = 0, q_w(0) = 1). -/
lemma qchar_sq_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    {x : Fin r → ZMod 2} (hx : x ∈ radBetaFin v K u) :
    qchar v u w x * qchar v u w x = 1 := by
  have hxim : x ∈ RadImFin K := (Finset.mem_filter.mp hx).1
  have hmul := qchar_mul_of_radBeta v K u w hx hxim
  have hzero : x + x = 0 := pi_add_self x
  rw [hzero] at hmul
  rw [qchar_zero v u w] at hmul
  exact hmul.symm

/-! ### Часть XXI, блок 2: дихотомия χ-суммы и суммы по rad β -/

/-- Θ21.4a: x ∈ Z ⟹ Σ_{a∈im} χ_x(a) = |im| (все слагаемые равны 1). -/
lemma charsq_sum_eq_card {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u x : Fin r → ZMod 2)
    (hx : x ∈ zsetFin v K u) :
    ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = ((RadImFin K).card : ℂ) := by
  have hall : ∀ a ∈ RadImFin K,
      (-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2) = 1 := by
    intro a ha
    have hz := ((mem_zsetFin v K u x).mp hx).2 a ha
    rw [← pow_add, neg_one_pow_mod2,
      show (natdot3 (vR v) a u % 2 + pc4 v u a x % 2) % 2 = 0 from by omega, pow_zero]
  rw [Finset.sum_congr rfl (fun a ha => hall a ha), Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Θ21.4b: x ∈ im, x ∉ Z ⟹ Σ_{a∈im} χ_x(a) = 0 (сдвиг a₀: S = −S). -/
lemma charsq_sum_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u x : Fin r → ZMod 2)
    (hxG : x ∈ RadImFin K) (hx : x ∉ zsetFin v K u) :
    ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = 0 := by
  classical
  have hnpred : ¬ ∀ a ∈ RadImFin K, (natdot3 (vR v) a u + pc4 v u a x) % 2 = 0 :=
    fun hp => hx ((mem_zsetFin v K u x).mpr ⟨hxG, hp⟩)
  push Not at hnpred
  obtain ⟨a₀, ha₀G, hodd⟩ := hnpred
  have hm1 : (-1 : ℂ) ^ (natdot3 (vR v) a₀ u % 2) * (-1 : ℂ) ^ (pc4 v u a₀ x % 2) = -1 := by
    rw [← pow_add, neg_one_pow_mod2,
      show (natdot3 (vR v) a₀ u % 2 + pc4 v u a₀ x % 2) % 2 = 1 from by omega, pow_one]
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hre : ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) (a₀ + a) u % 2)
        * (-1 : ℂ) ^ (pc4 v u (a₀ + a) x % 2))
      = ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
          * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    refine Finset.sum_nbij (fun a => a₀ + a) (fun a ha => hGadd a₀ ha₀G a ha) ?_ ?_
      (fun a _ => rfl)
    · intro p _ q _ hpq
      exact add_left_cancel hpq
    · intro y hy
      refine ⟨a₀ + y, hGadd a₀ ha₀G y hy, ?_⟩
      show a₀ + (a₀ + y) = y
      rw [← add_assoc, pi_add_self, zero_add]
  have hneg : ∀ a ∈ RadImFin K,
      (-1 : ℂ) ^ (natdot3 (vR v) (a₀ + a) u % 2) * (-1 : ℂ) ^ (pc4 v u (a₀ + a) x % 2)
        = -((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    intro a ha
    rw [charsq_add_mod2 v u x a₀ a, hm1, neg_one_mul]
  have hchi : ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = -∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
          * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    calc ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
        = ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) (a₀ + a) u % 2)
            * (-1 : ℂ) ^ (pc4 v u (a₀ + a) x % 2)) := hre.symm
      _ = ∑ a ∈ RadImFin K, -((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) :=
            Finset.sum_congr rfl fun a ha => hneg a ha
      _ = -∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) := Finset.sum_neg_distrib _
  have h2 : (∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2)))
      + (-∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
          * (-1 : ℂ) ^ (pc4 v u a x % 2))) = 0 := add_neg_cancel _
  rw [← hchi] at h2
  have h3 : (∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))) * 2 = 0 := by
    rw [mul_two]; exact h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h (by norm_num)

/-- Θ21.5a: ∃ r₀ ∈ rad β с q_w(r₀) ≠ 1 ⟹ Σ_{r∈rad β} q_w(r) = 0
(механизм Θ19.3 внутри rad β). -/
lemma radBeta_sum_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hexists : ∃ x ∈ radBetaFin v K u, qchar v u w x ≠ 1) :
    ∑ x ∈ radBetaFin v K u, qchar v u w x = 0 := by
  obtain ⟨x, hxr, hqx⟩ := hexists
  have hxrG : x ∈ RadImFin K := (Finset.mem_filter.mp hxr).1
  classical
  have hadd : ∀ a ∈ radBetaFin v K u, ∀ b ∈ radBetaFin v K u, a + b ∈ radBetaFin v K u :=
    fun a ha b hb => radBetaFin_add_mem v K u ha hb
  have hre : ∑ a ∈ radBetaFin v K u, qchar v u w (a + x)
      = ∑ a ∈ radBetaFin v K u, qchar v u w a := by
    refine Finset.sum_nbij (fun a => a + x) (fun a ha => hadd a ha x hxr) ?_ ?_
      (fun a _ => rfl)
    · intro p _ q _ hpq
      exact add_right_cancel hpq
    · intro y hy
      refine ⟨y + x, hadd y hy x hxr, ?_⟩
      show y + x + x = y
      rw [add_assoc, pi_add_self, add_zero]
  have hS : ∑ a ∈ radBetaFin v K u, qchar v u w a
      = (∑ a ∈ radBetaFin v K u, qchar v u w a) * qchar v u w x := by
    calc ∑ a ∈ radBetaFin v K u, qchar v u w a
        = ∑ a ∈ radBetaFin v K u, qchar v u w (a + x) := hre.symm
      _ = ∑ a ∈ radBetaFin v K u, (qchar v u w a * qchar v u w x) :=
            Finset.sum_congr rfl fun a ha => qchar_mul_of_radBeta v K u w hxr
              (Finset.mem_of_subset (Finset.filter_subset _ _) ha)
      _ = (∑ a ∈ radBetaFin v K u, qchar v u w a) * qchar v u w x := by
            rw [Finset.sum_mul]
  have hQS : qchar v u w x * ∑ a ∈ radBetaFin v K u, qchar v u w a
      = ∑ a ∈ radBetaFin v K u, qchar v u w a := by
    rw [mul_comm]; exact hS.symm
  have h1 : (1 - qchar v u w x) * (∑ a ∈ radBetaFin v K u, qchar v u w a) = 0 := by
    rw [sub_mul, one_mul, hQS, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (sub_ne_zero.mpr (Ne.symm hqx))
  · exact h

/-- Θ21.5b: q_w ≡ 1 на rad β ⟹ Σ_{r∈rad β} q_w(r) = |rad β|. -/
lemma radBeta_sum_eq_card {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (h1 : ∀ x ∈ radBetaFin v K u, qchar v u w x = 1) :
    ∑ x ∈ radBetaFin v K u, qchar v u w x = ((radBetaFin v K u).card : ℂ) := by
  rw [Finset.sum_congr rfl (fun x hx => by rw [h1 x hx]), Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-! ### Часть XXI, блок 3: сумма по Z-слою и мощность -/

/-- Θ21.4: b₀ ∈ Z ⟹ Σ_{b∈Z} q_w(b) = q_w(b₀)·Σ_{r∈rad β} q_w(r)
(биекция r ↦ b₀ + r; на rad β поправка (−1)^{pc4(b₀,r)} = (−1)^{pc₃(r)} = 1). -/
theorem zsetFin_sum_eq_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u) :
    ∑ b ∈ zsetFin v K u, qchar v u w b
      = qchar v u w b₀ * ∑ x ∈ radBetaFin v K u, qchar v u w x := by
  classical
  obtain ⟨hb₀im, hb₀pred⟩ := (mem_zsetFin v K u b₀).mp hb₀
  have hmap : ∀ x ∈ radBetaFin v K u, b₀ + x ∈ zsetFin v K u :=
    fun x hx => zsetFin_shift_mem v K u hb₀ hx
  have hre : ∑ x ∈ radBetaFin v K u, qchar v u w (b₀ + x)
      = ∑ b ∈ zsetFin v K u, qchar v u w b := by
    refine Finset.sum_nbij (fun x => b₀ + x) (fun x hx => hmap x hx) ?_ ?_
      (fun x _ => rfl)
    · intro p _ q _ hpq
      exact add_left_cancel hpq
    · intro y hy
      refine ⟨y + b₀, zsetFin_shift_inv v K u hb₀ hy, ?_⟩
      show b₀ + (y + b₀) = y
      rw [add_comm y b₀, ← add_assoc, pi_add_self, zero_add]
  have hqmul : ∀ x ∈ radBetaFin v K u,
      qchar v u w b₀ * qchar v u w x = qchar v u w (b₀ + x) := by
    intro x hx
    have hxim : x ∈ RadImFin K := (Finset.mem_filter.mp hx).1
    have hsq1 : qchar v u w x * qchar v u w x = 1 := qchar_sq_radBeta v K u w hx
    have hp : (-1 : ℂ) ^ (natdot3 (vR v) x u % 2) = 1 := by
      have hq := qchar_sq v u w x
      rw [pow_two, hsq1] at hq
      exact hq.symm
    have hp0 : natdot3 (vR v) x u % 2 = 0 := by
      rcases Nat.eq_zero_or_pos (natdot3 (vR v) x u % 2) with h | h
      · exact h
      · have h11 : natdot3 (vR v) x u % 2 = 1 := by omega
        rw [h11, pow_one] at hp
        exact absurd hp (by norm_num)
    have hzx := hb₀pred x hxim
    have hsymm : pc4 v u x b₀ = pc4 v u b₀ x := pc4_symm v u x b₀
    have hs : (-1 : ℂ) ^ (pc4 v u b₀ x % 2) = 1 := by
      rw [neg_one_pow_mod2, show pc4 v u b₀ x % 2 = 0 from by omega, pow_zero]
    have hpol := qchar_polar_noconj v u w b₀ x
    rw [hs, mul_one] at hpol
    have hq0 : qchar v u w b₀ ≠ 0 := qchar_ne_zero v u w b₀
    exact mul_left_cancel₀ hq0 (by rw [hpol]; ring)
  calc ∑ b ∈ zsetFin v K u, qchar v u w b
      = ∑ x ∈ radBetaFin v K u, qchar v u w (b₀ + x) := hre.symm
    _ = ∑ x ∈ radBetaFin v K u, qchar v u w b₀ * qchar v u w x :=
        Finset.sum_congr rfl fun x hx => (hqmul x hx).symm
    _ = qchar v u w b₀ * ∑ x ∈ radBetaFin v K u, qchar v u w x :=
        (Finset.mul_sum (radBetaFin v K u) (fun x => qchar v u w x)
          (qchar v u w b₀)).symm

/-- Θ21.6: b₀ ∈ Z ⟹ |Z| = |rad β| (Z — слой сдвига b₀ + rad β). -/
lemma zsetFin_card_eq_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u) :
    (zsetFin v K u).card = (radBetaFin v K u).card := by
  refine Finset.card_nbij (fun b => b + b₀)
    (fun b hb => zsetFin_shift_inv v K u hb₀ hb) ?_ ?_
  · intro b _ c _ hbc
    have hbc' : b + b₀ = c + b₀ := hbc
    exact add_right_cancel hbc'
  · intro y hy
    refine ⟨y + b₀, ?_, ?_⟩
    · show y + b₀ ∈ zsetFin v K u
      have h1 := zsetFin_shift_mem v K u hb₀ hy
      rwa [add_comm b₀ y] at h1
    · show y + b₀ + b₀ = y
      rw [add_assoc, pi_add_self, add_zero]

/-! ### Часть XXI, блок 4: главная теорема — точная фаза квадрата (C44) -/

/-- Θ21.MAIN: S² = |im|·Σ_{b∈Z} q_w(b), S = Σ_{a∈im} q_w(a) — точная фаза квадрата
гaussовой суммы через Z-слой (без сопряжения; уточняет Θ19.MAIN). -/
theorem qcharSum_sq_zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
      = ((RadImFin K).card : ℂ) * ∑ b ∈ zsetFin v K u, qchar v u w b := by
  classical
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hreindex : ∀ a ∈ RadImFin K, ∑ x ∈ RadImFin K, qchar v u w (a + x)
      = ∑ x ∈ RadImFin K, qchar v u w x := by
    intro a ha
    refine Finset.sum_nbij (fun x => a + x) (fun x hx => hGadd a ha x hx) ?_ ?_
      (fun x _ => rfl)
    · intro p _ q _ hpq
      exact add_left_cancel hpq
    · intro y hy
      refine ⟨a + y, hGadd a ha y hy, ?_⟩
      show a + (a + y) = y
      rw [← add_assoc, pi_add_self, zero_add]
  have hkey : ∀ a ∈ RadImFin K, qchar v u w a * ∑ x ∈ RadImFin K, qchar v u w x
      = ∑ x ∈ RadImFin K, qchar v u w a * qchar v u w (a + x) := by
    intro a ha
    rw [← hreindex a ha, Finset.mul_sum]
  have hterm : ∀ a ∈ RadImFin K, ∀ x ∈ RadImFin K,
      qchar v u w a * qchar v u w (a + x)
        = qchar v u w x * ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    intro a ha x hx
    rw [qchar_polar_noconj v u w a x, qchar_sq v u w a]
    ring
  have hinner : ∀ x ∈ RadImFin K,
      ∑ a ∈ RadImFin K, qchar v u w a * qchar v u w (a + x)
        = qchar v u w x * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
              * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    intro x hx
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => hterm a ha x hx
  have hswapped : (∑ a ∈ RadImFin K, qchar v u w a)
      * ∑ a ∈ RadImFin K, qchar v u w a
      = ∑ x ∈ RadImFin K, qchar v u w x * ∑ a ∈ RadImFin K,
          ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun a ha => hkey a ha)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => hinner x hx
  have honZ : ∀ x ∈ RadImFin K, x ∈ zsetFin v K u →
      qchar v u w x * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
        = ((RadImFin K).card : ℂ) * qchar v u w x := by
    intro x hxG hxZ
    rw [charsq_sum_eq_card v K u x hxZ]
    ring
  have hoffZ : ∀ x ∈ RadImFin K, x ∉ zsetFin v K u →
      qchar v u w x * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
        = 0 := by
    intro x hxG hxZ
    rw [charsq_sum_zero v K u x hxG hxZ, mul_zero]
  have hsplit : ∑ x ∈ RadImFin K, qchar v u w x
        * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = ∑ x ∈ zsetFin v K u, qchar v u w x
        * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) :=
    (Finset.sum_subset (Finset.filter_subset _ _)
      (fun x hxG hxZ => by rw [hoffZ x hxG hxZ])).symm
  calc (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
      = ∑ x ∈ RadImFin K, qchar v u w x * ∑ a ∈ RadImFin K,
          ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
        rw [pow_two, hswapped]
    _ = ((RadImFin K).card : ℂ) * ∑ b ∈ zsetFin v K u, qchar v u w b := by
        rw [hsplit]
        rw [Finset.sum_congr rfl (fun x hx =>
          honZ x ((mem_zsetFin v K u x).mp hx).1 hx)]
        rw [← Finset.mul_sum]

/-- Θ21.MAIN' (C44): точная фаза квадрата — S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀)
для любого b₀ ∈ Z. Фаза квадрата ∈ μ₄ задаётся значением q_w на Z-слое. -/
theorem qcharSum_sq_exact {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u) :
    (∑ a ∈ RadImFin K, qchar v u w a) ^ 2 = 0
      ∨ (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
          = ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ) * qchar v u w b₀ := by
  rw [qcharSum_sq_zsetFin v K u w, zsetFin_sum_eq_radBeta v K u w hb₀]
  by_cases hall : ∀ x ∈ radBetaFin v K u, qchar v u w x = 1
  · right
    rw [radBeta_sum_eq_card v K u w hall]
    ring
  · push Not at hall
    obtain ⟨x, hxr, hqx⟩ := hall
    left
    rw [radBeta_sum_zero v K u w ⟨x, hxr, hqx⟩]
    ring

/-- Θ21.7: cospecSum² = ω^{2·pc(u&v_low)}·|im|·Σ_{b∈Z} q_w(b)
(нормировка Θ18.1 переносится в квадрат). -/
theorem cospecSum_sq_zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    cospecSum v K u w ^ 2
      = omegaC ^ (2 * (natdot (vR v) u % 8))
          * (((RadImFin K).card : ℂ) * ∑ b ∈ zsetFin v K u, qchar v u w b) := by
  rw [cospecSum_qchar, mul_pow, qcharSum_sq_zsetFin v K u w]
  have hsq : (omegaC ^ (natdot (vR v) u % 8)) ^ 2
      = omegaC ^ (2 * (natdot (vR v) u % 8)) := by
    rw [pow_two, ← pow_add]
    exact omega_congr (by omega)
  rw [hsq]

/-- Θ21.8: cospecSum² = 0 ∨ cospecSum² = ω^{2·pc(u&v_low)}·|im|·|rad β|·q_w(b₀)
— физическая форма точной фазы квадрата косплекта (C44). -/
theorem cospecSum_sq_exact {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u) :
    cospecSum v K u w ^ 2 = 0
      ∨ cospecSum v K u w ^ 2
          = omegaC ^ (2 * (natdot (vR v) u % 8))
              * (((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ)
                * qchar v u w b₀) := by
  have hsq2 : (omegaC ^ (natdot (vR v) u % 8)) ^ 2
      = omegaC ^ (2 * (natdot (vR v) u % 8)) := by
    rw [pow_two, ← pow_add]
    exact omega_congr (by omega)
  rcases qcharSum_sq_exact v K u w b₀ hb₀ with h | h
  · left
    rw [cospecSum_qchar, mul_pow, h, mul_zero]
  · right
    rw [cospecSum_qchar, mul_pow, h, hsq2]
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
/-! ## Часть XXIII: раунд 28 — замыкание свободного бита Br (C46)

Рекурсивное определение фазы гауссовой суммы по гиперплоскостному разбиению.
Для v₁ ≠ 0 в образе V = RadImFin K и координаты i₀ с v₁ i₀ = 1:
U = V ∩ {a | a (m+i₀) = 0}, V = U ⊔ (v₁ + U), и

  S(v,K,u,w) = S(U,w) + q_w(v₁) · S(U, w'),

где w' = w + ε∘v₁ (поглощение знака (−1)^{pc4(a,v₁)} в линейную часть).
Три случая (S(U,w) = 0 / S(U,w') = 0 / оба ≠ 0) дают явную рекурсию для
brownExp mod 8 — тем самым свободный бит Br ↦ Br+4 замкнут формулой от
(v,K,u,w). Валидация: probe28.py (точная арифметика ℤ[ζ₈], 3000 инстансов). -/

section PartXXIII

/-! ### Часть XXIII, блок 0: сдвиг w и поглощение знака -/

/-- Значение произведения в ZMod 2 равно произведению значений (нет переносов). -/
lemma val_mul_zmod2 (a b : ZMod 2) : (a * b).val = a.val * b.val := by
  have ha := ZMod.val_lt (n := 2) a
  have hb := ZMod.val_lt (n := 2) b
  rw [ZMod.val_mul]
  interval_cases a.val <;> interval_cases b.val <;> simp

/-- Сдвиг линейной части: w' i = w i + (vR v i)*(u i)*(v₁ i) — поглощает
множитель ω^{4·pc4(a,v₁)} = (−1)^{pc4(a,v₁)}: q_{w'}(a) = q_w(a)·ω^{4·pc4(a,v₁)}. -/
def wShift {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u v₁ w : Fin r → ZMod 2) :
    Fin r → ZMod 2 :=
  fun i => w i + (vR v i) * (u i) * (v₁ i)

/-- natdot(ε∘v₁) совпадает с pc4: Σ(vR v)ᵢuᵢ(v₁)ᵢaᵢ = pc4(a,v₁). -/
lemma natdot_eps_pc4 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u v₁ a : Fin r → ZMod 2) :
    natdot (fun i => (vR v i) * (u i) * (v₁ i)) a = pc4 v u a v₁ := by
  unfold natdot pc4
  refine Finset.sum_congr rfl fun i _ => ?_
  repeat rw [val_mul_zmod2]
  ring

/-- Следствие для модуля 8: 4·natdot(x+y) ≡ 4·natdot x + 4·natdot y (mod 8)
с любым дополнительным слагаемым. -/
lemma natdot_add_left_mod8 {n : ℕ} (x y a : Fin n → ZMod 2) (C : ℕ) :
    (4 * natdot (x + y) a + C) % 8 = (4 * natdot x a + 4 * natdot y a + C) % 8 := by
  have h := natdot_add_left x y a
  omega

/-- Разщепление ω-степени суммы: ω^((X+Y)%8) = ω^(X%8)·ω^(Y%8). -/
lemma split_pow8 (X Y : ℕ) :
    omegaC ^ ((X + Y) % 8) = omegaC ^ X * omegaC ^ Y := by
  rw [← pow_mod8 (X + Y), pow_add]

/-- Ключевое поглощение: q_{w'}(a) = q_w(a)·ω^{4·pc4(a,v₁)}. -/
lemma qchar_wShift {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u v₁ w a : Fin r → ZMod 2) :
    qchar v u (wShift v u v₁ w) a
      = qchar v u w a * omegaC ^ ((4 * pc4 v u a v₁) % 8) := by
  have hw : wShift v u v₁ w = w + (fun i => (vR v i) * (u i) * (v₁ i)) := by
    funext i
    simp only [wShift, Pi.add_apply]
  unfold qchar
  rw [hw, ← pow_add]
  conv_rhs => rw [pow_mod8]
  refine omega_congr ?_
  have h1 := natdot_add_left_mod8 w (fun i => (vR v i) * (u i) * (v₁ i)) a
    (6 * natdot3 (vR v) a u)
  rw [natdot_eps_pc4] at h1
  omega

/-! ### Часть XXIII, блок 1: гиперплоскостное разбиение образа -/

/-- Ядро координатной проекции: {x | x i = 0}. -/
def coordKer {n : ℕ} (i : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (LinearMap.proj i)

/-- Членство в координатном ядре. -/
lemma mem_coordKer {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    x ∈ coordKer i ↔ x i = 0 := by
  unfold coordKer
  simp only [LinearMap.mem_ker, LinearMap.proj_apply]

/-- Пересечение образа с координатной гиперплоскостью: RadImFin(K ⊓ {x_(m+i)=0})
= {a ∈ RadImFin K | a i = 0}. -/
lemma RadImFin_coordInter {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (i₀ : Fin r) :
    RadImFin (K ⊓ coordKer (Fin.natAdd m i₀))
      = (RadImFin K).filter (fun a => a i₀ = 0) := by
  ext a
  simp only [mem_RadImFin, Finset.mem_filter, Submodule.mem_inf, mem_coordKer,
    vecOf_natAdd]
  constructor
  · rintro ⟨b, hK, hP⟩
    exact ⟨⟨b, hK⟩, hP⟩
  · rintro ⟨⟨b, hK⟩, hP⟩
    exact ⟨b, hK, hP⟩

/-- Сдвиг на v₁ как подстановка (инволюция a ↦ a + v₁). -/
def shiftEquiv {n : ℕ} (v₁ : Fin n → ZMod 2) : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun a := a + v₁
  invFun a := a + v₁
  left_inv a := by show (a + v₁) + v₁ = a; rw [add_assoc, pi_add_self, add_zero]
  right_inv a := by show (a + v₁) + v₁ = a; rw [add_assoc, pi_add_self, add_zero]

/-- Разбиение суммы по образу: V = U ⊔ (v₁ + U) для v₁ ∈ V с v₁ i₀ = 1. -/
lemma qcharSum_split_aux {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1)
    (f : (Fin r → ZMod 2) → ℂ) :
    ∑ a ∈ RadImFin K, f a
      = ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), f a
        + ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), f (a + v₁) := by
  classical
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  rw [← Finset.sum_filter_add_sum_filter_not (RadImFin K) (fun a => a i₀ = 0)]
  have key : ∑ a ∈ (RadImFin K).filter (fun a => ¬ a i₀ = 0), f a
      = ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), f (a + v₁) := by
    refine Finset.sum_nbij (fun a => a + v₁) (fun a ha => ?_) ?_ ?_ ?_
    · have haV : a ∈ RadImFin K := (Finset.mem_filter.mp ha).1
      have hai : a i₀ ≠ 0 := (Finset.mem_filter.mp ha).2
      rcases zmod2_cases (a i₀) with h0 | h1v
      · exact absurd h0 hai
      · refine Finset.mem_filter.mpr ⟨hGadd a haV v₁ hv₁, ?_⟩
        simp only [Pi.add_apply, h1v, h1]
        decide
    · intro p _ q _ hpq
      exact add_right_cancel hpq
    · intro y hy
      have hyV : y ∈ RadImFin K := (Finset.mem_filter.mp hy).1
      refine ⟨y + v₁, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hGadd y hyV v₁ hv₁, ?_⟩
        show (y + v₁) i₀ ≠ 0
        simp only [Pi.add_apply, (Finset.mem_filter.mp hy).2, h1]
        decide
      · show y + v₁ + v₁ = y
        rw [add_assoc, pi_add_self, add_zero]
    · intro a _
      rw [add_assoc, pi_add_self, add_zero]
  rw [← key]

/-- Θ28.0 (расщепление): S(v,K,u,w) = S(U,w) + q_w(v₁)·S(U,w'), где
U = {a ∈ RadImFin K | a i₀ = 0}, w' = wShift v u v₁ w. -/
theorem qcharSum_split {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1) :
    (∑ a ∈ RadImFin K, qchar v u w a)
      = (∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), qchar v u w a)
        + qchar v u w v₁
          * ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0),
              qchar v u (wShift v u v₁ w) a := by
  classical
  rw [qcharSum_split_aux K v₁ i₀ hv₁ h1 (qchar v u w)]
  have hconv : ∀ a ∈ (RadImFin K).filter (fun a => a i₀ = 0),
      qchar v u w (a + v₁) = qchar v u w v₁ * qchar v u (wShift v u v₁ w) a := by
    intro a _
    have hD : (2 * (natdot3 (vR v) a u + natdot3 (vR v) v₁ u
        - natdot3 (vR v) (a + v₁) u)) % 8 = (4 * pc4 v u a v₁) % 8 := by
      have h := natdot3_add2 (vR v) a v₁ u
      unfold pc4
      omega
    rw [qchar_add_polar v u w a v₁, hD, qchar_wShift v u v₁ w a]
    ring
  rw [Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => hconv a ha)

/-! ### Часть XXIII, блок 2: нормы, база и слой Z -/

/-- |S|² = |im|·|rad β| при S ≠ 0 (из Θ21.MAIN' и Θ22.2). -/
theorem normSq_qcharSum_eq_card {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    ‖(∑ a ∈ RadImFin K, qchar v u w a)‖ ^ 2
      = ((RadImFin K).card : ℝ) * ((radBetaFin v K u).card : ℝ) := by
  have h2 := qcharSum_sq_exact v K u w b₀ hb₀
  rcases h2 with h0 | h2
  · exact absurd ((sq_eq_zero_iff).mp h0) hS
  · have hnorm : ‖((∑ a ∈ RadImFin K, qchar v u w a) ^ 2 : ℂ)‖
        = ((RadImFin K).card : ℝ) * ((radBetaFin v K u).card : ℝ) := by
      rw [h2, Complex.norm_mul, Complex.norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, norm_qchar]
      ring
    have hpow := Complex.norm_pow (z := (∑ a ∈ RadImFin K, qchar v u w a)) 2
    rw [← hpow]
    exact hnorm

/-- Ноль образа — единственный элемент при |im| = 1. -/
lemma RadImFin_card_one {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (hcard : (RadImFin K).card = 1) :
    ∀ a ∈ RadImFin K, a = 0 := by
  have h0 : (0 : Fin r → ZMod 2) ∈ RadImFin K := by
    rw [mem_RadImFin]
    exact ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩
  rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
  intro a ha
  rw [hx] at ha h0
  have hax : a = x := Finset.mem_singleton.mp ha
  have hx0 : x = 0 := (Finset.mem_singleton.mp h0).symm
  rw [hax, hx0]

/-- Θ28.base: база рекурсии — |im| = 1 ⟹ S = 1 и brownExp ≡ 0 (mod 8). -/
theorem brownExp_base {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0)
    (hcard : (RadImFin K).card = 1) :
    brownExp v K u w hS % 8 = 0 := by
  have h0mem : (0 : Fin r → ZMod 2) ∈ RadImFin K := by
    rw [mem_RadImFin]
    exact ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩
  have hset : RadImFin K = {0} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · exact fun h => RadImFin_card_one K hcard a h
    · intro h
      rw [h]
      exact h0mem
  have hS1 : (∑ a ∈ RadImFin K, qchar v u w a) = 1 := by
    rw [hset]
    simp [qchar_zero]
  have hspec := brownExp_spec v K u w hS
  rw [hS1] at hspec
  have hnorm1 : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  rw [hnorm1] at hspec
  have h1 : ((1 : ℝ) : ℂ) = 1 := by simp
  rw [h1, one_mul] at hspec
  have h2 : omegaC ^ (brownExp v K u w hS) = 1 := hspec.symm
  exact (omega_pow_eq_one_iff _).mp h2

/-- Θ28.1: S ≠ 0 ⟹ q_w ≡ 1 на rad β (контрапозиция Θ19.3). -/
theorem qchar_eq_one_of_rad {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    ∀ x ∈ radBetaFin v K u, qchar v u w x = 1 := by
  intro x hx
  by_contra hne
  exact hS (qcharSum_zero_of_radBeta_ne v K u w ⟨x, hx, hne⟩)

/-! ### Часть XXIII, блок 3: pc4-инфраструктура для радиусов -/

/-- Чётность pc4 по сложению в первом векторном слоте. -/
lemma pc4_add_left_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a b x : Fin r → ZMod 2) :
    pc4 v u (a + b) x % 2 = (pc4 v u a x + pc4 v u b x) % 2 := by
  have h := pc4_add_left v u a b x
  omega

/-- Чётность pc4 по сложению во втором векторном слоте. -/
lemma pc4_add_right_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a x y : Fin r → ZMod 2) :
    pc4 v u a (x + y) % 2 = (pc4 v u a x + pc4 v u a y) % 2 := by
  rw [pc4_symm v u a (x + y), pc4_add_left_mod2, ← pc4_symm v u x a, ← pc4_symm v u y a]

/-- Θ28.2: при S(U,w) ≠ 0 и S(U,w') ≠ 0: pc4(x, v₁) чётен на rad β(U)
(деление двух единичных значений q). -/
theorem pc4_even_of_rad_both {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hS₁ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)), qchar v u w a) ≠ 0)
    (hS₂ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)),
      qchar v u (wShift v u v₁ w) a) ≠ 0) :
    ∀ x ∈ radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u, pc4 v u x v₁ % 2 = 0 := by
  intro x hx
  have h1x : qchar v u w x = 1 :=
    qchar_eq_one_of_rad v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ x hx
  have h2x : qchar v u (wShift v u v₁ w) x = 1 :=
    qchar_eq_one_of_rad v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂ x hx
  rw [qchar_wShift v u v₁ w x, h1x, one_mul] at h2x
  have h3 : omegaC ^ ((4 * pc4 v u x v₁) % 8) = 1 := h2x
  have h4 := (omega_pow_eq_one_iff _).mp h3
  omega

/-- Двойное разложение pc4 по обоим слотам (mod 2). -/
lemma pc4_add_both_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u a b c d : Fin r → ZMod 2) :
    pc4 v u (a + b) (c + d) % 2
      = (pc4 v u a c + pc4 v u a d + pc4 v u b c + pc4 v u b d) % 2 := by
  have h1 := pc4_add_left v u a b (c + d)
  have h2 := pc4_add_right v u a c d
  have h3 := pc4_add_right v u b c d
  omega

/-- Вспомогательное множество T1: кандидаты в R \ U — решение системы
pc4(·,c) ≡ pc4(·,v₁) на U с условием pc4(v₁,c) ≡ pc4(v₁,v₁) (mod 2). -/
def auxT1 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (Kp : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u v₁ : Fin r → ZMod 2) :
    Finset (Fin r → ZMod 2) :=
  (RadImFin Kp).filter (fun c => (∀ a ∈ RadImFin Kp, (pc4 v u a c + pc4 v u a v₁) % 2 = 0)
    ∧ pc4 v u v₁ c % 2 = pc4 v u v₁ v₁ % 2)

/-- Θ28.3 (мощность радикала при сдвиге): если pc4(x,v₁) чётен на rad β(U),
то |R| = |R'| или |R| = 2|R'|, где U = RadImFin(K ⊓ coordKer), R = rad β(V),
R\' = rad β(U). -/
theorem radBeta_card_split {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u v₁ : Fin r → ZMod 2)
    (i₀ : Fin r) (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1)
    (h4 : ∀ x ∈ radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u,
      pc4 v u x v₁ % 2 = 0) :
    (radBetaFin v K u).card = (radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u).card
      ∨ (radBetaFin v K u).card
          = 2 * (radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u).card := by
  classical
  set Kp : Submodule (ZMod 2) (Fin (m + r) → ZMod 2) :=
    K ⊓ coordKer (Fin.natAdd m i₀) with hKp
  set U : Finset (Fin r → ZMod 2) := RadImFin Kp with hU
  set R : Finset (Fin r → ZMod 2) := radBetaFin v K u with hR
  set Rp : Finset (Fin r → ZMod 2) := radBetaFin v Kp u with hRp
  set T1 : Finset (Fin r → ZMod 2) := auxT1 v Kp u v₁ with hT1
  have hUeq : RadImFin Kp = (RadImFin K).filter (fun a => a i₀ = 0) :=
    RadImFin_coordInter K i₀
  have hmemU : ∀ a, a ∈ U ↔ a ∈ RadImFin K ∧ a i₀ = 0 := by
    intro a
    rw [hU, hUeq, Finset.mem_filter]
  have hUsub : ∀ a ∈ U, a ∈ RadImFin K := fun a ha => ((hmemU a).mp ha).1
  have haddU : ∀ a ∈ U, ∀ b ∈ U, a + b ∈ U := fun a ha b hb =>
    radImFin_add_mem Kp ha hb
  have hRmem : ∀ {x}, x ∈ R ↔ x ∈ RadImFin K ∧ ∀ a ∈ RadImFin K, pc4 v u a x % 2 = 0 := by
    intro x; exact mem_radBetaFin v K u x
  have hRpmem : ∀ {x}, x ∈ Rp ↔ x ∈ U ∧ ∀ a ∈ U, pc4 v u a x % 2 = 0 := by
    intro x; exact Finset.mem_filter
  -- (1) Rp ⊆ R
  have hsub : Rp ⊆ R := by
    intro x hx
    obtain ⟨hxU, hxcond⟩ := hRpmem.mp hx
    refine hRmem.mpr ⟨hUsub x hxU, fun a ha => ?_⟩
    rcases zmod2_cases (a i₀) with h0 | h1c
    · exact hxcond a ((hmemU a).mpr ⟨ha, h0⟩)
    · have havU : a + v₁ ∈ U := (hmemU (a + v₁)).mpr ⟨radImFin_add_mem K ha hv₁, by
        rw [Pi.add_apply, h1c, h1]; decide⟩
      have h1' := hxcond (a + v₁) havU
      have h2' := h4 x hx
      have h3' : pc4 v u v₁ x % 2 = pc4 v u x v₁ % 2 := by rw [pc4_symm]
      have hpc := pc4_add_left v u (a + v₁) v₁ x
      have haeq : a + v₁ + v₁ = a := by rw [add_assoc, pi_add_self, add_zero]
      rw [haeq] at hpc
      omega
  -- (2) сдвиг элемента T1 лежит в R
  have hmemT1 : ∀ {c}, c ∈ T1 ↔ c ∈ U ∧ (∀ a ∈ U, (pc4 v u a c + pc4 v u a v₁) % 2 = 0)
      ∧ pc4 v u v₁ c % 2 = pc4 v u v₁ v₁ % 2 := by
    intro c; exact Finset.mem_filter
  have hshift_in_R : ∀ c ∈ T1, c + v₁ ∈ R := by
    intro c hc
    obtain ⟨hcU, hc1, hc2⟩ := hmemT1.mp hc
    refine hRmem.mpr ⟨radImFin_add_mem K (hUsub c hcU) hv₁, fun a ha => ?_⟩
    rcases zmod2_cases (a i₀) with h0 | h1c
    · have haU : a ∈ U := (hmemU a).mpr ⟨ha, h0⟩
      have hq := pc4_add_right_mod2 v u a c v₁
      have h1' := hc1 a haU
      omega
    · have haU : a + v₁ ∈ U := (hmemU (a + v₁)).mpr ⟨radImFin_add_mem K ha hv₁, by
        rw [Pi.add_apply, h1c, h1]; decide⟩
      have hq := pc4_add_both_mod2 v u (a + v₁) v₁ c v₁
      have haeq : a + v₁ + v₁ = a := by rw [add_assoc, pi_add_self, add_zero]
      rw [haeq] at hq
      have h1' := hc1 (a + v₁) haU
      have h2' := hc2
      trace_state
      omega
  -- (3) R ⊆ Rp ∪ image
  have hR_in : ∀ x ∈ R, x ∈ Rp ∨ x ∈ T1.image (fun c => c + v₁) := by
    intro x hx
    obtain ⟨hxV, hxcond⟩ := hRmem.mp hx
    rcases zmod2_cases (x i₀) with h0 | h1c
    · left
      exact hRpmem.mpr ⟨(hmemU x).mpr ⟨hxV, h0⟩, fun a ha => hxcond a (hUsub a ha)⟩
    · right
      have hcU : x + v₁ ∈ U := (hmemU (x + v₁)).mpr ⟨radImFin_add_mem K hxV hv₁, by
        rw [Pi.add_apply, h1c, h1]; decide⟩
      refine Finset.mem_image.mpr ⟨x + v₁, ?_, by rw [add_assoc, pi_add_self, add_zero]⟩
      refine hmemT1.mpr ⟨hcU, fun a ha => ?_, ?_⟩
      · have hq := pc4_add_right_mod2 v u a x v₁
        have h1' := hxcond a (hUsub a ha)
        omega
      · have hq := pc4_add_right_mod2 v u v₁ x v₁
        have h1' := hxcond v₁ hv₁
        omega
  -- (4) дизъюнктность
  have hdisj : Disjoint Rp (T1.image (fun c => c + v₁)) := by
    rw [Finset.disjoint_left]
    intro y hy hcon
    obtain ⟨hyU, _⟩ := hRpmem.mp hy
    have hy0 : y i₀ = 0 := ((hmemU y).mp hyU).2
    obtain ⟨c, hc, hyeq⟩ := Finset.mem_image.mp hcon
    obtain ⟨hcU, _, _⟩ := hmemT1.mp hc
    have hy1 : y i₀ = 1 := by
      rw [← hyeq, Pi.add_apply, ((hmemU c).mp hcU).2, h1]
      decide
    rw [hy0] at hy1
    exact zero_ne_one hy1
  -- (5) мощность образа T1
  have himgcard : (T1.image (fun c => c + v₁)).card = 0
      ∨ (T1.image (fun c => c + v₁)).card = Rp.card := by
    rcases eq_or_ne T1 ∅ with h0 | h0
    · left
      rw [h0]
      simp
    · right
      obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨hc₀U, hc₀1, hc₀2⟩ := hmemT1.mp hc₀
      have hsub1 : T1 ⊆ Rp.image (fun r => c₀ + r) := by
        intro c hc
        obtain ⟨hcU, hc1, hc2⟩ := hmemT1.mp hc
        refine Finset.mem_image.mpr ⟨c + c₀, ?_, by
          rw [← add_assoc, add_comm c₀ c, add_assoc, pi_add_self, add_zero]⟩
        refine hRpmem.mpr ⟨haddU c hcU c₀ hc₀U, fun a ha => ?_⟩
        have hq := pc4_add_right_mod2 v u a c c₀
        have h1' := hc1 a ha
        have h2' := hc₀1 a ha
        omega
      have hsup1 : Rp.image (fun r => c₀ + r) ⊆ T1 := by
        intro y hy
        obtain ⟨r, hr, hyeq⟩ := Finset.mem_image.mp hy
        subst hyeq
        obtain ⟨hrU, hrcond⟩ := hRpmem.mp hr
        refine hmemT1.mpr ⟨haddU c₀ hc₀U r hrU, fun a ha => ?_, ?_⟩
        · have hq := pc4_add_right_mod2 v u a c₀ r
          have h1' := hc₀1 a ha
          have h2' := hrcond a ha
          omega
        · have hq := pc4_add_right_mod2 v u v₁ c₀ r
          have h2' : pc4 v u v₁ r % 2 = pc4 v u r v₁ % 2 := by rw [pc4_symm]
          have h3' := h4 r hr
          omega
      have heq : T1 = Rp.image (fun r => c₀ + r) :=
        Finset.ext fun x => ⟨fun h => hsub1 h, fun h => hsup1 h⟩
      have himg : T1.image (fun c => c + v₁)
          = Rp.image (fun r => c₀ + r + v₁) := by
        rw [heq, Finset.image_image]
        rfl
      rw [himg]
      exact Finset.card_image_of_injective _ (fun p q hpq => by
        rw [add_assoc, add_assoc] at hpq
        exact add_right_cancel (add_left_cancel hpq))
  -- (6) финал
  have hcardEq : R.card = Rp.card + (T1.image (fun c => c + v₁)).card := by
    have hunion : R = Rp ∪ T1.image (fun c => c + v₁) := by
      ext x
      constructor
      · intro h
        rcases hR_in x h with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ h2
      · intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hsub h1
        · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h2
          rw [← heq]
          exact hshift_in_R c hc
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rcases himgcard with h0 | h0
  · rw [hcardEq, h0]
    omega
  · rw [hcardEq, h0]
    omega

/-! ### Часть XXIII, блок 4: комплексные хелперы для фазы -/

/-- Свёртка sqrt2: (√2)·((√2/2)·z) = z. -/
lemma sqrt2_mul_halffactor (z : ℂ) :
    (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2) * z) = z := by
  have h2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 / 2)) = 1 := by
    have hrr : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
      rw [← Complex.ofReal_mul]
      have h5 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 :=
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [h5]
      norm_num
    field_simp
    rw [pow_two, hrr]
  rw [← mul_assoc, h2, one_mul]

/-- Явный вид ω = (√2/2)(1 + i). -/
lemma omegaC_eq_sqrt2 : omegaC = (Real.sqrt 2 / 2) * (1 + Complex.I) := by
  unfold omegaC
  rw [Complex.exp_mul_I]
  have h1 : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by norm_num
  rw [h1]
  have h2 : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have h3 : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [h2, h3]
  push_cast
  ring

/-- ω³ = -(√2/2)(1 - i). -/
lemma omegaC_cubed_eq : omegaC ^ 3 = -(Real.sqrt 2 / 2) * (1 - Complex.I) := by
  have h3 : omegaC ^ 3 = omegaC ^ 2 * omegaC := by rw [pow_succ]
  have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  rw [h3, omega_sq_I, omegaC_eq_sqrt2]
  calc Complex.I * (Real.sqrt 2 / 2 * (1 + Complex.I))
      = Complex.I * (Real.sqrt 2 / 2) + (Complex.I * Complex.I) * (Real.sqrt 2 / 2) := by ring
    _ = -(Real.sqrt 2 / 2) * (1 - Complex.I) := by rw [hI2]; ring

/-- ω⁷ = (√2/2)(1 - i). -/
lemma omegaC_seven_eq : omegaC ^ 7 = (Real.sqrt 2 / 2) * (1 - Complex.I) := by
  have h7 : omegaC ^ 7 = omegaC ^ 4 * omegaC ^ 3 := by
    rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add]
  rw [h7, omega4, omegaC_cubed_eq]
  ring

/-- |1 + i| = √2. -/
lemma norm_one_add_I : ‖((1 : ℂ) + Complex.I)‖ = Real.sqrt 2 := by
  have h : Complex.normSq ((1 : ℂ) + Complex.I) = (2 : ℝ) := by
    have hI : (starRingEnd ℂ) (Complex.I) = -Complex.I := Complex.conj_I
    have h1 : ((1 : ℂ) + Complex.I) * (starRingEnd ℂ) ((1 : ℂ) + Complex.I) = 2 := by
      rw [map_add, hI, map_one]
      have h2 : (1 + Complex.I) * (1 + -Complex.I) = 1 - Complex.I * Complex.I := by ring
      rw [h2, Complex.I_mul_I]
      norm_num
    have h2 := Complex.mul_conj ((1 : ℂ) + Complex.I)
    rw [h1] at h2
    exact (Complex.ofReal_inj.mp h2).symm
  have h3 : ‖((1 : ℂ) + Complex.I)‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact h
  have h4 : 0 ≤ ‖((1 : ℂ) + Complex.I)‖ := norm_nonneg _
  calc ‖((1 : ℂ) + Complex.I)‖
      = Real.sqrt (‖((1 : ℂ) + Complex.I)‖ ^ 2) := (Real.sqrt_sq h4).symm
    _ = Real.sqrt 2 := by rw [h3]

/-- |1 - i| = √2. -/
lemma norm_one_sub_I : ‖((1 : ℂ) - Complex.I)‖ = Real.sqrt 2 := by
  have h : Complex.normSq ((1 : ℂ) - Complex.I) = (2 : ℝ) := by
    have hI : (starRingEnd ℂ) (Complex.I) = -Complex.I := Complex.conj_I
    have h1 : ((1 : ℂ) - Complex.I) * (starRingEnd ℂ) ((1 : ℂ) - Complex.I) = 2 := by
      rw [map_sub, hI, map_one]
      have h2 : (1 - Complex.I) * (1 - -Complex.I) = 1 - Complex.I * Complex.I := by ring
      rw [h2, Complex.I_mul_I]
      norm_num
    have h2 := Complex.mul_conj ((1 : ℂ) - Complex.I)
    rw [h1] at h2
    exact (Complex.ofReal_inj.mp h2).symm
  have h3 : ‖((1 : ℂ) - Complex.I)‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact h
  have h4 : 0 ≤ ‖((1 : ℂ) - Complex.I)‖ := norm_nonneg _
  calc ‖((1 : ℂ) - Complex.I)‖
      = Real.sqrt (‖((1 : ℂ) - Complex.I)‖ ^ 2) := (Real.sqrt_sq h4).symm
    _ = Real.sqrt 2 := by rw [h3]

/-- 1 + ω² = √2·ω. -/
lemma one_add_omega_sq : (1 : ℂ) + omegaC ^ 2 = Real.sqrt 2 * omegaC := by
  rw [omega_sq_I, omegaC_eq_sqrt2]
  exact (sqrt2_mul_halffactor (1 + Complex.I)).symm

/-- 1 - ω⁶·(−1) — форма 1 + (−i) = 1 − i. -/
lemma one_add_neg_I : (1 : ℂ) + -Complex.I = 1 - Complex.I := by ring

/-- 1 + ω⁶ = √2·ω⁷. -/
lemma one_add_omega_six : (1 : ℂ) + omegaC ^ 6 = Real.sqrt 2 * omegaC ^ 7 := by
  rw [omega_pow_six, omegaC_seven_eq, one_add_neg_I]
  exact (sqrt2_mul_halffactor (1 - Complex.I)).symm

/-- |ω^k| = 1. -/
lemma norm_omegaC_pow (k : ℕ) : ‖(omegaC ^ k : ℂ)‖ = 1 := by
  have h1 : omegaC ^ k * (starRingEnd ℂ) (omegaC ^ k) = 1 := omega_gabs k
  have h2 : Complex.normSq (omegaC ^ k) = (1 : ℝ) := Complex.ofReal_inj.mp (by
    rw [← Complex.mul_conj]; exact h1)
  have h3 : ‖(omegaC ^ k : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm]; exact h2
  have h4 : 0 ≤ ‖(omegaC ^ k : ℂ)‖ := norm_nonneg _
  rcases sq_eq_one_iff.mp h3 with h6 | h6
  · exact h6
  · linarith

/-- Z-слой непуст при S ≠ 0. -/
lemma zsetFin_nonempty {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    zsetFin v K u ≠ ∅ := by
  intro hcon
  have h2 := qcharSum_sq_zsetFin v K u w
  rw [hcon, Finset.sum_empty, mul_zero] at h2
  exact hS ((sq_eq_zero_iff).mp h2)

/-! ### Часть XXIII, блок 5: рекурсивная формула для brownExp (замыкание свободного бита) -/

/-- Сопряжение от деления на 2 (в ℂ). -/
lemma conj_div2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ) / 2) = (Real.sqrt 2 / 2) := by
  have h : ((Real.sqrt 2 : ℂ) / 2) = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
    rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]
    push_cast
    field_simp
  rw [h, Complex.conj_ofReal]

/-- Сопряжение ω. -/
lemma conj_omegaC : (starRingEnd ℂ) omegaC = (Real.sqrt 2 / 2) * (1 - Complex.I) := by
  rw [omegaC_eq_sqrt2, map_mul, conj_div2, map_add, map_one, Complex.conj_I]
  ring

/-- Ключевое тождество: (1+z)(1+conj z) = 2 + (z + conj z) при |z| = 1. -/
lemma mulConj_one_add (z c : ℂ) (hz : z * (starRingEnd ℂ) z = 1)
    (hp : z + (starRingEnd ℂ) z = c) :
    (1 + z) * (starRingEnd ℂ) (1 + z) = 2 + c := by
  have h1 : (1 + z) * (starRingEnd ℂ) (1 + z)
      = 1 + z + (starRingEnd ℂ) z + z * (starRingEnd ℂ) z := by
    rw [map_add, map_one]; ring
  linear_combination (norm := ring_nf) (h1 + hz + hp)

/-- Норма из mulConj-тождества. -/
lemma normSq_of_mulConj (z : ℂ) (V : ℝ) (h1 : z * (starRingEnd ℂ) z = (V : ℂ)) :
    Complex.normSq z = V := by
  have h2 := Complex.mul_conj z
  rw [h1] at h2
  exact (Complex.ofReal_inj.mp h2).symm

/-- Пары ω^k + conj(ω^k) для k = 0..7. -/
lemma pair_omega0 : omegaC ^ 0 + (starRingEnd ℂ) (omegaC ^ 0) = (2 : ℂ) := by
  rw [pow_zero, map_one]; norm_num

lemma pair_omega1 : omegaC + (starRingEnd ℂ) omegaC = (Real.sqrt 2 : ℂ) := by
  rw [conj_omegaC, omegaC_eq_sqrt2]; ring

lemma pair_omega2 : omegaC ^ 2 + (starRingEnd ℂ) (omegaC ^ 2) = 0 := by
  rw [omega_sq_I, Complex.conj_I]; ring

lemma pair_omega3 : omegaC ^ 3 + (starRingEnd ℂ) (omegaC ^ 3) = -(Real.sqrt 2 : ℂ) := by
  have hc : (starRingEnd ℂ) (-(Real.sqrt 2 / 2) * (1 - Complex.I))
      = -(Real.sqrt 2 / 2) * (1 + Complex.I) := by
    rw [map_mul, map_neg, conj_div2, map_sub, map_one, Complex.conj_I]
    ring
  rw [omegaC_cubed_eq, hc]; ring

lemma pair_omega4 : omegaC ^ 4 + (starRingEnd ℂ) (omegaC ^ 4) = (-2 : ℂ) := by
  rw [omega4, map_neg, map_one]; norm_num

lemma pair_omega5 : omegaC ^ 5 + (starRingEnd ℂ) (omegaC ^ 5) = -(Real.sqrt 2 : ℂ) := by
  have h5 : omegaC ^ 5 = -omegaC := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, pow_one, omega4]
    ring
  rw [h5, map_neg, conj_omegaC, omegaC_eq_sqrt2]
  ring

lemma pair_omega6 : omegaC ^ 6 + (starRingEnd ℂ) (omegaC ^ 6) = 0 := by
  rw [omega_pow_six, map_neg, Complex.conj_I]; ring

lemma pair_omega7 : omegaC ^ 7 + (starRingEnd ℂ) (omegaC ^ 7) = (Real.sqrt 2 : ℂ) := by
  have hc : (starRingEnd ℂ) ((Real.sqrt 2 / 2) * (1 - Complex.I))
      = (Real.sqrt 2 / 2) * (1 + Complex.I) := by
    rw [map_mul, conj_div2, map_sub, map_one, Complex.conj_I]
    ring
  rw [omegaC_seven_eq, hc]; ring

/-- |1 + ω^k|² для k = 0..7 (в форме normSq). -/
lemma nrm1_omega0 : Complex.normSq ((1 : ℂ) + omegaC ^ 0) = 4 := by
  have h1 : ((1 : ℂ) + omegaC ^ 0) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 0)
      = ((4 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 0) (pair_omega0)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega1 : Complex.normSq ((1 : ℂ) + omegaC ^ 1) = 2 + Real.sqrt 2 := by
  have hp : omegaC ^ 1 + (starRingEnd ℂ) (omegaC ^ 1) = (Real.sqrt 2 : ℂ) := by
    rw [pow_one, pair_omega1]
  have h1 : ((1 : ℂ) + omegaC ^ 1) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 1)
      = ((2 + Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 1) hp]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega2 : Complex.normSq ((1 : ℂ) + omegaC ^ 2) = 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 2) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 2)
      = ((2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 2) (pair_omega2)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega3 : Complex.normSq ((1 : ℂ) + omegaC ^ 3) = 2 - Real.sqrt 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 3) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 3)
      = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 3) (pair_omega3)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega4 : Complex.normSq ((1 : ℂ) + omegaC ^ 4) = 0 := by
  have h1 : ((1 : ℂ) + omegaC ^ 4) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 4)
      = ((0 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 4) (pair_omega4)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega5 : Complex.normSq ((1 : ℂ) + omegaC ^ 5) = 2 - Real.sqrt 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 5) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 5)
      = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 5) (pair_omega5)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega6 : Complex.normSq ((1 : ℂ) + omegaC ^ 6) = 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 6) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 6)
      = ((2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 6) (pair_omega6)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega7 : Complex.normSq ((1 : ℂ) + omegaC ^ 7) = 2 + Real.sqrt 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 7) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 7)
      = ((2 + Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 7) (pair_omega7)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

/-- Из равенства квадратов неотрицательных вещественных чисел — равенство. -/
lemma eq_of_sq_eq_sq_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by
    have h2 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [h2, h, sub_self]
  rcases mul_eq_zero.mp h1 with h' | h'
  · linarith
  · linarith

/-- Определение фазы: если S = |S|·ω^k, то Br ≡ k (mod 8). -/
lemma brownExp_eq_of_phase {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) {k : ℕ}
    (h : (∑ a ∈ RadImFin K, qchar v u w a)
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) * omegaC ^ k) :
    brownExp v K u w hS % 8 = k % 8 := by
  have hspec := brownExp_spec v K u w hS
  have hne : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hS)
  have heq : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ)
      * omegaC ^ (brownExp v K u w hS) = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) * omegaC ^ k :=
    (h.symm.trans hspec).symm
  exact omega_pow_inj (mul_left_cancel₀ hne heq)

/-- Расщепление суммы в форме K⊓coordKer. -/
lemma qcharSum_split_Kp {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1) :
    (∑ a ∈ RadImFin K, qchar v u w a)
      = (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)), qchar v u w a)
        + qchar v u w v₁
          * ∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)),
              qchar v u (wShift v u v₁ w) a := by
  have h := qcharSum_split v K u w v₁ i₀ hv₁ h1
  rw [← RadImFin_coordInter K i₀] at h
  exact h

/-- Мощность: |V| = 2·|U| (сдвиг на v₁ биективен на дополнении). -/
lemma cardRad_split2 {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1) :
    (RadImFin K).card = 2 * (RadImFin (K ⊓ coordKer (Fin.natAdd m i₀))).card := by
  have h := qcharSum_split_aux K v₁ i₀ hv₁ h1 (fun _ => (1 : ℂ))
  rw [← RadImFin_coordInter K i₀] at h
  simp at h
  have h2 : ((RadImFin K).card : ℂ)
      = ((2 * (RadImFin (K ⊓ coordKer (Fin.natAdd m i₀))).card : ℕ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact Nat.cast_injective h2

set_option maxHeartbeats 2000000 in
/-- Θ28.4 (главная теорема замыкания): при S ≠ 0, S₁ ≠ 0, S₂ ≠ 0 — рекурсивная
формула для brownExp: δ' = (e(v₁) + B₂ + 7·B₁) mod 8 ∈ {0, 2, 6}, причём
δ' = 0 ⟹ Br ≡ B₁; δ' = 2 ⟹ Br ≡ B₁ + 1; δ' = 6 ⟹ Br ≡ B₁ + 7 (mod 8). -/
theorem brownExp_split_both {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r) (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0)
    (hS₁ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)), qchar v u w a) ≠ 0)
    (hS₂ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)),
      qchar v u (wShift v u v₁ w) a) ≠ 0) :
    ((4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8
        + brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂
        + 7 * brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁) % 8 = 0
      ∧ brownExp v K u w hS % 8
          = brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ % 8
    ∨ ((4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8
        + brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂
        + 7 * brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁) % 8 = 2
      ∧ brownExp v K u w hS % 8
          = (brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ + 1) % 8
    ∨ ((4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8
        + brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂
        + 7 * brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁) % 8 = 6
      ∧ brownExp v K u w hS % 8
          = (brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ + 7) % 8 := by
  classical
  set Kp := K ⊓ coordKer (Fin.natAdd m i₀) with hKp
  set w' := wShift v u v₁ w with hw'
  set S := ∑ a ∈ RadImFin K, qchar v u w a with hSdef
  set S1 := ∑ a ∈ RadImFin Kp, qchar v u w a with hS1def
  set S2 := ∑ a ∈ RadImFin Kp, qchar v u w' a with hS2def
  set e₁ := (4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8 with he1
  set B₁ := brownExp v Kp u w hS₁ with hB₁
  set B₂ := brownExp v Kp u w' hS₂ with hB₂
  set δ := e₁ + B₂ + 7 * B₁ with hδ
  have hsp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hnormne1 : ‖S1‖ ≠ 0 := norm_ne_zero_iff.mpr hS₁
  have hspec1 := brownExp_spec v Kp u w hS₁
  have hspec2 := brownExp_spec v Kp u w' hS₂
  rw [← hS1def, ← hB₁] at hspec1
  rw [← hS2def, ← hB₂] at hspec2
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr (zsetFin_nonempty v Kp u w hS₁)
  have hsq1 := normSq_qcharSum_eq_card v Kp u w b₀ hb₀ hS₁
  have hsq2 := normSq_qcharSum_eq_card v Kp u w' b₀ hb₀ hS₂
  obtain ⟨b₀', hb₀'⟩ := Finset.nonempty_iff_ne_empty.mpr (zsetFin_nonempty v K u w hS)
  have hsqS := normSq_qcharSum_eq_card v K u w b₀' hb₀' hS
  have h4 := pc4_even_of_rad_both v K u w v₁ i₀ hS₁ hS₂
  have hrad := radBeta_card_split v K u v₁ i₀ hv₁ h1 h4
  have hcard := cardRad_split2 K v₁ i₀ hv₁ h1
  have hnorm12 : ‖S1‖ = ‖S2‖ :=
    eq_of_sq_eq_sq_pos (norm_nonneg _) (norm_nonneg _) (by rw [hsq1, hsq2])
  have hqe : qchar v u w v₁ = omegaC ^ e₁ := by rw [he1]; rfl
  have key : omegaC ^ B₁ * omegaC ^ δ = omegaC ^ (e₁ + B₂) := by
    have h81 : omegaC ^ B₁ * omegaC ^ (7 * B₁) = 1 := by
      rw [← pow_add, show B₁ + 7 * B₁ = 8 * B₁ from by omega, pow_mul,
        show omegaC ^ 8 = 1 from by
          have h8 := pow_mod8 8
          simp at h8
          exact h8, one_pow]
    calc omegaC ^ B₁ * omegaC ^ δ
        = omegaC ^ B₁ * omegaC ^ (e₁ + B₂ + 7 * B₁) := by rw [hδ]
      _ = omegaC ^ B₁ * (omegaC ^ (e₁ + B₂) * omegaC ^ (7 * B₁)) := by rw [pow_add]
      _ = (omegaC ^ B₁ * omegaC ^ (7 * B₁)) * omegaC ^ (e₁ + B₂) := by ring
      _ = 1 * omegaC ^ (e₁ + B₂) := by rw [h81]
      _ = omegaC ^ (e₁ + B₂) := by ring
  have key2 : omegaC ^ e₁ * omegaC ^ B₂ = omegaC ^ (e₁ + B₂) := (pow_add _ _ _).symm
  have hsplit := qcharSum_split_Kp v K u w v₁ i₀ hv₁ h1
  rw [← hSdef, ← hS1def, ← hS2def] at hsplit
  have hspec2' : S2 = (↑‖S1‖ : ℂ) * omegaC ^ B₂ := by rw [hspec2, ← hnorm12]
  have hdecomp : S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := by
    calc S = S1 + qchar v u w v₁ * S2 := hsplit
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ + omegaC ^ e₁ * ((↑‖S1‖ : ℂ) * omegaC ^ B₂) := by
            conv_lhs => rw [hspec1, hqe, hspec2']
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ + (↑‖S1‖ : ℂ) * (omegaC ^ e₁ * omegaC ^ B₂) := by ring
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ + (↑‖S1‖ : ℂ) * omegaC ^ (e₁ + B₂) := by rw [key2]
      _ = (↑‖S1‖ : ℂ) * (omegaC ^ B₁ + omegaC ^ (e₁ + B₂)) := by rw [← mul_add]
      _ = (↑‖S1‖ : ℂ) * (omegaC ^ B₁ + omegaC ^ B₁ * omegaC ^ δ) := by rw [← key]
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := by ring
  have hno : Complex.normSq (omegaC ^ B₁) = 1 := by
    have h2 : ‖(omegaC ^ B₁ : ℂ)‖ ^ 2 = (1 : ℝ) := by rw [norm_omegaC_pow]; norm_num
    rw [← Complex.sq_norm]
    exact h2
  have hnormS : ‖S‖ ^ 2 = ‖S1‖ ^ 2 * Complex.normSq (1 + omegaC ^ δ) := by
    have h1c : ‖S‖ ^ 2 = Complex.normSq S := Complex.sq_norm S
    rw [h1c, hdecomp, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      hno, mul_one]
    ring
  have hprod : Complex.normSq (1 + omegaC ^ δ)
      * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
      = (↑(RadImFin K).card : ℝ) * (↑(radBetaFin v K u).card : ℝ) := by
    calc Complex.normSq (1 + omegaC ^ δ) * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
        = Complex.normSq (1 + omegaC ^ δ) * ‖∑ a ∈ RadImFin Kp, qchar v u w a‖ ^ 2 := by
          rw [← hsq1]
      _ = ‖∑ a ∈ RadImFin Kp, qchar v u w a‖ ^ 2 * Complex.normSq (1 + omegaC ^ δ) := by ring
      _ = ‖∑ a ∈ RadImFin K, qchar v u w a‖ ^ 2 := hnormS.symm
      _ = (↑(RadImFin K).card : ℝ) * (↑(radBetaFin v K u).card : ℝ) := hsqS
  have hAne : ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ)) ≠ 0 := by
    rw [← hsq1]
    exact ne_of_gt (sq_pos_iff.mpr hnormne1)
  have hb := Nat.mod_lt δ (show (0 : ℕ) < 8 by norm_num)
  rcases hrad with hr | hr
  · have hX2 : Complex.normSq (1 + omegaC ^ δ) = 2 := by
      rw [hr] at hprod
      rw [hcard] at hprod
      push_cast at hprod
      have h2 : Complex.normSq (1 + omegaC ^ δ)
          * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
          = 2 * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ)) := by
        rw [hprod]; ring
      exact mul_right_cancel₀ hAne h2
    have hcase : δ % 8 = 0 ∨ δ % 8 = 1 ∨ δ % 8 = 2 ∨ δ % 8 = 3
      ∨ δ % 8 = 4 ∨ δ % 8 = 5 ∨ δ % 8 = 6 ∨ δ % 8 = 7 := by omega
    rcases hcase with hj | hj | hj | hj | hj | hj | hj | hj
    · rw [pow_mod8, hj, nrm1_omega0] at hX2; norm_num at hX2
    · rw [pow_mod8, hj, nrm1_omega1] at hX2; linarith
    · have hOne : (1 : ℂ) + omegaC ^ δ = Real.sqrt 2 * omegaC := by
        rw [pow_mod8, hj, one_add_omega_sq]
      have hSh : S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 1) := by
        calc S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := hdecomp
          _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (Real.sqrt 2 * omegaC) := by rw [hOne]
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * (omegaC ^ B₁ * omegaC) := by ring
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 1) := by
                rw [show omegaC ^ B₁ * omegaC = omegaC ^ (B₁ + 1) from
                  (pow_succ omegaC B₁).symm]
      have hns : ‖S‖ ^ 2 = (Real.sqrt 2 * ‖S1‖) ^ 2 := by
        rw [hnormS, hX2]
        have h2 : (Real.sqrt 2 * ‖S1‖ : ℝ) ^ 2 = 2 * ‖S1‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [h2]; ring
      have hmag : ‖S‖ = Real.sqrt 2 * ‖S1‖ :=
        eq_of_sq_eq_sq_pos (norm_nonneg _)
          (by apply mul_nonneg; exact Real.sqrt_nonneg 2; exact norm_nonneg _) hns
      have hcast : ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) = (↑‖S‖ : ℂ) := by
        rw [hmag]; push_cast; ring
      have hfinal : S = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 1) := by
        calc S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 1) := hSh
          _ = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 1) := by rw [hcast]
      exact Or.inr (Or.inl ⟨hj, brownExp_eq_of_phase v K u w hS hfinal⟩)
    · rw [pow_mod8, hj, nrm1_omega3] at hX2; linarith
    · rw [pow_mod8, hj, nrm1_omega4] at hnormS
      rw [mul_zero] at hnormS
      exact (hS (norm_eq_zero.mp (by rw [← sq_eq_zero_iff]; exact hnormS))).elim
    · rw [pow_mod8, hj, nrm1_omega5] at hX2; linarith
    · have hOne : (1 : ℂ) + omegaC ^ δ = Real.sqrt 2 * omegaC ^ 7 := by
        rw [pow_mod8, hj, one_add_omega_six]
      have hSh : S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 7) := by
        calc S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := hdecomp
          _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (Real.sqrt 2 * omegaC ^ 7) := by rw [hOne]
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * (omegaC ^ B₁ * omegaC ^ 7) := by ring
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 7) := by
                rw [show omegaC ^ B₁ * omegaC ^ 7 = omegaC ^ (B₁ + 7) from
                  (pow_add omegaC B₁ 7).symm]
      have hns : ‖S‖ ^ 2 = (Real.sqrt 2 * ‖S1‖) ^ 2 := by
        rw [hnormS, hX2]
        have h2 : (Real.sqrt 2 * ‖S1‖ : ℝ) ^ 2 = 2 * ‖S1‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [h2]; ring
      have hmag : ‖S‖ = Real.sqrt 2 * ‖S1‖ :=
        eq_of_sq_eq_sq_pos (norm_nonneg _)
          (by apply mul_nonneg; exact Real.sqrt_nonneg 2; exact norm_nonneg _) hns
      have hcast : ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) = (↑‖S‖ : ℂ) := by
        rw [hmag]; push_cast; ring
      have hfinal : S = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 7) := by
        calc S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 7) := hSh
          _ = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 7) := by rw [hcast]
      exact Or.inr (Or.inr ⟨hj, brownExp_eq_of_phase v K u w hS hfinal⟩)
    · rw [pow_mod8, hj, nrm1_omega7] at hX2; linarith
  · have hX4 : Complex.normSq (1 + omegaC ^ δ) = 4 := by
      rw [hr] at hprod
      rw [hcard] at hprod
      push_cast at hprod
      have h2 : Complex.normSq (1 + omegaC ^ δ)
          * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
          = 4 * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ)) := by
        rw [hprod]; ring
      exact mul_right_cancel₀ hAne h2
    have hcase : δ % 8 = 0 ∨ δ % 8 = 1 ∨ δ % 8 = 2 ∨ δ % 8 = 3
      ∨ δ % 8 = 4 ∨ δ % 8 = 5 ∨ δ % 8 = 6 ∨ δ % 8 = 7 := by omega
    rcases hcase with hj | hj | hj | hj | hj | hj | hj | hj
    · have hOne : (1 : ℂ) + omegaC ^ δ = 2 := by
        rw [pow_mod8, hj, pow_zero]; norm_num
      have hSh : S = ((2 : ℂ) * (↑‖S1‖ : ℂ)) * omegaC ^ B₁ := by
        calc S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := hdecomp
          _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * 2 := by rw [hOne]
          _ = ((2 : ℂ) * (↑‖S1‖ : ℂ)) * omegaC ^ B₁ := by ring
      have hns : ‖S‖ ^ 2 = (2 * ‖S1‖) ^ 2 := by
        rw [hnormS, hX4]
        have h2 : (2 * ‖S1‖ : ℝ) ^ 2 = 4 * ‖S1‖ ^ 2 := by rw [mul_pow]; ring
        rw [h2]; ring
      have hmag : ‖S‖ = 2 * ‖S1‖ :=
        eq_of_sq_eq_sq_pos (norm_nonneg _)
          (by apply mul_nonneg; norm_num; exact norm_nonneg _) hns
      have hcast : ((2 : ℂ) * (↑‖S1‖ : ℂ)) = (↑‖S‖ : ℂ) := by
        rw [hmag]; push_cast; ring
      have hfinal : S = (↑‖S‖ : ℂ) * omegaC ^ B₁ := by
        calc S = ((2 : ℂ) * (↑‖S1‖ : ℂ)) * omegaC ^ B₁ := hSh
          _ = (↑‖S‖ : ℂ) * omegaC ^ B₁ := by rw [hcast]
      exact Or.inl ⟨hj, brownExp_eq_of_phase v K u w hS hfinal⟩
    · rw [pow_mod8, hj, nrm1_omega1] at hX4; linarith
    · rw [pow_mod8, hj, nrm1_omega2] at hX4; norm_num at hX4
    · rw [pow_mod8, hj, nrm1_omega3] at hX4; linarith
    · rw [pow_mod8, hj, nrm1_omega4] at hnormS
      rw [mul_zero] at hnormS
      exact (hS (norm_eq_zero.mp (by rw [← sq_eq_zero_iff]; exact hnormS))).elim
    · rw [pow_mod8, hj, nrm1_omega5] at hX4; linarith
    · rw [pow_mod8, hj, nrm1_omega6] at hX4; norm_num at hX4
    · rw [pow_mod8, hj, nrm1_omega7] at hX4; linarith

end PartXXIII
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
/-! ## Часть XXV: эквивалентность быстрой формы критерия (раунд 33, C51) -/

/-!
Быстрая форма (fastBranch) — предикат, который вычисляют numpy-зонды probe31/32:
нечётность natdot v k даёт кубическое нарушение автоматически (x = 0), иначе —
сравнение natdot3 mod 4 с половиной natdot v k. Здесь доказана её эквивалентность
кубической ветке visible_iff (Часть IV, ΘB) — тем самым numpy-реализации вычисляют
Lean-проверенный предикат; шов «Python ↔ Lean» сжимается до арифметики popcount.
-/

section PartXXV

lemma two_mod8 (t : ℕ) : 2 * t % 8 = 2 * (t % 4) := by omega

/-- Кубическая ветка ω-формы ⟺ быстрая форма (чётностный shortcut + mod 4). -/
theorem omegaBranch_iff_fastBranch {n : ℕ} (v k : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ((∃ x ∈ K, 2 * natdot3 v x k % 8 ≠ natdot v k % 8) ↔
      (natdot v k % 2 = 1 ∨ ∃ x ∈ K, natdot3 v x k % 4 ≠ (natdot v k / 2) % 4)) := by
  constructor
  · rintro ⟨x, hx, hne⟩
    by_cases hpar : natdot v k % 2 = 1
    · exact Or.inl hpar
    · right
      refine ⟨x, hx, ?_⟩
      have hd : natdot v k % 8 = 2 * ((natdot v k / 2) % 4) := by omega
      have h8 : 2 * natdot3 v x k % 8 = 2 * (natdot3 v x k % 4) := two_mod8 _
      rw [h8, hd] at hne
      intro heq
      exact hne (by omega)
  · rintro (hodd | ⟨x, hx, hne⟩)
    · refine ⟨0, Submodule.zero_mem K, ?_⟩
      rw [natdot3_zero_left]
      intro heq0
      have h8 : natdot v k % 8 = 0 := by omega
      omega
    · by_cases hpar : natdot v k % 2 = 1
      · refine ⟨0, Submodule.zero_mem K, ?_⟩
        rw [natdot3_zero_left]
        intro heq0
        have h8 : natdot v k % 8 = 0 := by omega
        omega
      · refine ⟨x, hx, ?_⟩
        have hd : natdot v k % 8 = 2 * ((natdot v k / 2) % 4) := by omega
        have h8 : 2 * natdot3 v x k % 8 = 2 * (natdot3 v x k % 4) := two_mod8 _
        rw [h8, hd]
        intro heq2
        exact hne (by omega)

/-- Следствие: видимость ⟺ (линейная ветка ∨ быстрая форма) — предикат probe31/32. -/
theorem visible_iff_fast {n : ℕ} (v : Fin n → ZMod 2)
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) (A : Finset (Fin n)) :
    Visible v K A ↔
      ((∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ natdot v k % 8 ≠ 0) ∨
       (∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧
         (natdot v k % 2 = 1 ∨ ∃ x ∈ K, natdot3 v x k % 4 ≠ (natdot v k / 2) % 4))) := by
  rw [visible_iff]
  constructor
  · rintro (⟨k, hk, hA, hnd⟩ | ⟨k, hk, hA, x, hx, hne⟩)
    · exact Or.inl ⟨k, hk, hA, hnd⟩
    · right
      exact ⟨k, hk, hA, (omegaBranch_iff_fastBranch v k K).mp ⟨x, hx, hne⟩⟩
  · rintro (⟨k, hk, hA, hnd⟩ | ⟨k, hk, hA, horr⟩)
    · exact Or.inl ⟨k, hk, hA, hnd⟩
    · rcases horr with hodd | ⟨x, hx, hne⟩
      · right
        exact ⟨k, hk, hA, (omegaBranch_iff_fastBranch v k K).mpr (Or.inl hodd)⟩
      · right
        exact ⟨k, hk, hA, (omegaBranch_iff_fastBranch v k K).mpr (Or.inr ⟨x, hx, hne⟩)⟩

end PartXXV
