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

