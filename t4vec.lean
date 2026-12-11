import Mathlib

/-!
# Раунд 7 (мост): критерий T4 ⟺ capability — безусловная теорема в векторной модели

Файл самодостаточен. Часть I воспроизводит векторную модель и редукцию
`reduction.lean` (K = orth SZ — определение, без гипотез). Часть II добавляет
вес `wtv` (popcount в векторной модели) и алгебру масок. Часть III
формулирует критерий T4 и capability (cubic_only) в векторной модели и
доказывает **обе стороны безусловно**:

* `T4vec_sufficient`: T4-свидетель (u, k, x) ⟹ capability при v = u·k, A = supp k;
* `T4vec_necessary`: capability (молчание + выстрел) ⟹ T4-свидетель —
  через редкуцию раунда 5 §4, которая здесь уже теорема.

Тем самым гипотеза `hu` из `t4.lean` в векторной модели устранена полностью:
цепочка «cubic_only ⟺ T4» замкнута в Lean. Санити — контрпример раунда 5
(n=9, SZ = span{маска 511 (все единицы)}, K = span{маски 255, 257}).
-/

variable {n : ℕ}

/-- Спаривание mod 2: ⟨x,y⟩ = wt(x&y) mod 2. -/
def dotv (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

/-- Поточечное произведение (модель "&&&" на масках). -/
def mulv (a b : Fin n → ZMod 2) : Fin n → ZMod 2 := fun i => a i * b i

/-- Индикатор множества A (модель маски региона A). -/
def chiv (A : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ A then 1 else 0

/-- **K в CSS-модели — определение**: ортогональное дополнение SZ по спариванию
dotv (k ⊥ SZ ⟺ H_Z·k = 0, т.к. SZ натянут на строки H_Z). -/
def orth (SZ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {k | ∀ s ∈ SZ, dotv s k = 0}
  zero_mem' := by
    intro s _
    simp [dotv]
  add_mem' := by
    intro a b ha hb s hs
    have ha' : ∑ x, s x * a x = 0 := ha s hs
    have hb' : ∑ x, s x * b x = 0 := hb s hs
    simp only [dotv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [ha', hb']
    simp
  smul_mem' := by
    intro c a ha s hs
    have ha' : ∑ x, s x * a x = 0 := ha s hs
    have hterm : ∀ i, s i * (c * a i) = c * (s i * a i) := fun i => by ring
    have h1 : ∑ x, s x * (c * a x) = ∑ x, c * (s x * a x) :=
      Finset.sum_congr rfl fun i _ => hterm i
    simp only [dotv, Pi.smul_apply, smul_eq_mul]
    rw [h1, ← Finset.mul_sum, ha']
    exact mul_zero c

/-- Умножение на фиксированную маску — линейный оператор. -/
def mulvLin (a : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun b := mulv a b
  map_add' := by
    intro x y
    funext i
    simp [mulv, mul_add, Pi.add_apply]
  map_smul' := by
    intro m x
    funext i
    simp [mulv, Pi.smul_apply, smul_eq_mul]
    ring

theorem mulvLin_apply (a b : Fin n → ZMod 2) : mulvLin a b = mulv a b := rfl

/-- Индикатор раскладывается по базису: chiv A · x = ∑_{i∈A} x_i · e_i. -/
theorem mulv_chiv_eq_sum (A : Finset (Fin n)) (x : Fin n → ZMod 2) :
    mulv (chiv A) x = ∑ i ∈ A, x i • Pi.single i (1 : ZMod 2) := by
  funext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ A
  · rw [Finset.sum_eq_single j (fun b _ hb => by
      simp only [Pi.smul_apply, smul_eq_mul]
      simp [Ne.symm hb]) (fun h => (h hj).elim)]
    simp [mulv, chiv, hj]
  · have hz : ∀ i ∈ A, (x i • Pi.single i (1 : ZMod 2)) j = 0 := by
      intro i hi
      have hji : j ≠ i := fun h => hj (by rw [h]; exact hi)
      simp [hji]
    rw [Finset.sum_eq_zero hz]
    simp [mulv, chiv, hj]

/-- Ключевое тождество: функционал ℓ представляется спариванием с k,
усечённым до A: dotv y k = ℓ(chiv A · y). -/
theorem dotv_functional (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (A : Finset (Fin n))
    (y : Fin n → ZMod 2) :
    dotv y (fun i => if i ∈ A then ℓ (Pi.single i 1) else 0) = ℓ (mulv (chiv A) y) := by
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ A →
      y i * (if i ∈ A then ℓ (Pi.single i 1) else 0) = 0 := by
    intro i _ hi; simp [hi]
  unfold dotv
  rw [mulv_chiv_eq_sum, map_sum,
    ← Finset.sum_subset (Finset.subset_univ A) h0]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [hi]

/-- **Сепарирующий функционал** (над ZMod 2, через `LinearMap.exists_extend`):
если x ∉ W, то ∃f: V →ₗ 𝔽₂, f = 0 на W и f x = 1. -/
theorem exists_functional {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V) (x : V) (hx : x ∉ W) :
    ∃ f : V →ₗ[ZMod 2] ZMod 2, (∀ w ∈ W, f w = 0) ∧ f x = 1 := by
  classical
  set q : V ⧸ W := Submodule.mkQ W x with hq_def
  have hq0 : q ≠ 0 := by
    intro h
    have h' : Submodule.mkQ W x = 0 := h
    exact hx ((Submodule.Quotient.mk_eq_zero W).mp h')
  set p₀ : Submodule (ZMod 2) (V ⧸ W) := Submodule.span (ZMod 2) {q} with hp₀_def
  have hmem : ∀ c : ZMod 2, (c • q : V ⧸ W) ∈ p₀ :=
    fun c => Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  set s : (ZMod 2) →ₗ[ZMod 2] ↥p₀ :=
    { toFun := fun c => ⟨c • q, hmem c⟩
      map_add' := by
        intro c1 c2
        apply Subtype.ext
        simp [add_smul]
      map_smul' := by
        intro m c
        apply Subtype.ext
        simp [mul_smul] } with hs
  have hs_val : ∀ c : ZMod 2, (s c : V ⧸ W) = c • q := fun _ => rfl
  have hinj : Function.Injective (fun c : ZMod 2 => s c) := by
    intro c1 c2 he
    by_cases hcc : c1 = c2
    · exact hcc
    · exfalso
      apply hq0
      have hv : c1 • q = c2 • q := by
        have hveq : (s c1 : V ⧸ W) = (s c2 : V ⧸ W) := congrArg Subtype.val he
        rw [hs_val, hs_val] at hveq
        exact hveq
      have hv2 : (c1 - c2) • q = 0 := by
        rw [sub_smul, hv, sub_self]
      have hne : c1 - c2 ≠ 0 := sub_ne_zero.mpr hcc
      have hinv : q = (c1 - c2)⁻¹ • ((c1 - c2) • q) := (inv_smul_smul₀ hne q).symm
      rw [hv2] at hinv
      simpa using hinv
  have hsurj : Function.Surjective (fun c : ZMod 2 => s c) := by
    intro y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
    refine ⟨c, Subtype.ext ?_⟩
    rw [hs_val]
    exact hc
  have hqmem : q ∈ p₀ := Submodule.mem_span_singleton_self q
  have he1 : (LinearEquiv.ofBijective s ⟨hinj, hsurj⟩) (1 : ZMod 2) = ⟨q, hqmem⟩ :=
    Subtype.ext (by
      show (s (1 : ZMod 2) : V ⧸ W) = q
      rw [hs_val]
      simp)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((LinearEquiv.ofBijective s ⟨hinj, hsurj⟩).symm : ↥p₀ →ₗ[ZMod 2] ZMod 2)
  refine ⟨LinearMap.comp g (Submodule.mkQ W), ?_, ?_⟩
  · intro w hw
    rw [LinearMap.comp_apply]
    have hmk : Submodule.mkQ W w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [hmk, map_zero]
  · have h2 := DFunLike.congr_fun hg ⟨q, hqmem⟩
    have h3 : g q = (LinearEquiv.ofBijective s ⟨hinj, hsurj⟩).symm ⟨q, hqmem⟩ := by
      simpa [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
        LinearEquiv.coe_coe] using h2
    show g q = 1
    rw [h3, ← he1]
    exact LinearEquiv.symm_apply_apply _ 1

/-- **Редукция раунда 5 §4** (главная теорема, без пробелов): линейное молчание (чётность
dotv v k' = 0 для всех k' ∈ orth SZ с носителем в A) влечёт существование u ∈ SZ,
совпадающего с v на A. -/
theorem reduction {SZ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (v : Fin n → ZMod 2) (A : Finset (Fin n))
    (hsil : ∀ k ∈ orth SZ, (∀ i ∉ A, k i = 0) → dotv v k = 0) :
    ∃ u ∈ SZ, ∀ i ∈ A, u i = v i := by
  by_contra hcon
  have hx : mulv (chiv A) v ∉ Submodule.map (mulvLin (chiv A)) SZ := by
    intro hm
    obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp hm
    refine hcon ⟨u, hu, ?_⟩
    intro i hi
    have hci := congrFun heq i
    simpa [mulvLin_apply, mulv, chiv, hi] using hci
  obtain ⟨ℓ, hℓW, hℓx⟩ :=
    exists_functional (Submodule.map (mulvLin (chiv A)) SZ) (mulv (chiv A) v) hx
  have hkey : ∀ y : Fin n → ZMod 2,
      dotv y (fun i => if i ∈ A then ℓ (Pi.single i 1) else 0) = ℓ (mulv (chiv A) y) :=
    fun y => dotv_functional ℓ A y
  have hkK : (fun i => if i ∈ A then ℓ (Pi.single i 1) else 0) ∈ orth SZ := by
    intro s hs
    rw [hkey s]
    have hms : mulv (chiv A) s ∈ Submodule.map (mulvLin (chiv A)) SZ :=
      Submodule.mem_map.mpr ⟨s, hs, rfl⟩
    exact hℓW _ hms
  have hksil := hsil _ hkK (fun i hi => by simp [hi])
  rw [hkey v, hℓx] at hksil
  exact one_ne_zero hksil

/-- Следствие — свидетель в форме гипотезы `hu` из t4.lean:
v&&&A = u&&&A (поточечно: mulv (chiv A) u = mulv (chiv A) v). -/
theorem reduction' {SZ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (v : Fin n → ZMod 2) (A : Finset (Fin n))
    (hsil : ∀ k ∈ orth SZ, (∀ i ∉ A, k i = 0) → dotv v k = 0) :
    ∃ u ∈ SZ, mulv (chiv A) u = mulv (chiv A) v := by
  obtain ⟨u, hu, h⟩ := reduction v A hsil
  have hfun : mulv (chiv A) u = mulv (chiv A) v := by
    funext i
    by_cases hi : i ∈ A
    · simp [mulv, chiv, hi]
      exact h i hi
    · simp [mulv, chiv, hi]
  exact ⟨u, hu, hfun⟩
/-! ============================================================
Часть II: вес вектора (popcount) и алгебра масок
============================================================ -/

/-- Бит: элемент ZMod 2 как натуральное 0/1. -/
def zbit (z : ZMod 2) : ℕ := if z = 0 then 0 else 1

/-- Вес вектора = popcount в векторной модели (wt в модели масок). -/
def wtv (x : Fin n → ZMod 2) : ℕ := ∑ i, zbit (x i)

/-- Накрытие носителей: "k' ⊆ k" в векторной модели. -/
def subv (x y : Fin n → ZMod 2) : Prop := ∀ i, x i = 0 ∨ y i = 1

lemma val_one_z2 : ((1 : ZMod 2)).val = 1 := by
  have h : ((1 : ZMod 2)) = ((1 : ℕ) : ZMod 2) := rfl
  rw [h, ZMod.val_natCast]

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
  · left
    rwa [ZMod.val_eq_zero] at h0
  · right
    refine ZMod.val_injective 2 ?_
    rw [h1]
    exact val_one_z2.symm

/-- Конечная сумма в ZMod 2 = каст натуральной суммы битов. -/
theorem natcast_sum_zbits (f : Fin n → ZMod 2) (t : Finset (Fin n)) :
    ((∑ i ∈ t, zbit (f i) : ℕ) : ZMod 2) = ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add, ih]
      congr 1
      rcases z2_cases (f i) with h | h
      · simp [zbit, h]
      · simp [zbit, h]

/-- Мост: dotv = каст веса поточечного произведения (чётность wt(v&k)). -/
theorem dotv_eq_cast_wtv (x y : Fin n → ZMod 2) :
    dotv x y = ((wtv (mulv x y) : ℕ) : ZMod 2) := by
  exact (natcast_sum_zbits (mulv x y) Finset.univ).symm

/-- Перестановочность веса: если на каждом бите либо v = u, либо k = 0,
то wt(v·k) = wt(u·k). -/
theorem wtv_mulv_congr {v u k : Fin n → ZMod 2}
    (h : ∀ i, v i = u i ∨ k i = 0) : wtv (mulv v k) = wtv (mulv u k) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  show zbit (v i * k i) = zbit (u i * k i)
  rcases h i with h1 | h2
  · rw [h1]
  · rw [h2]
    simp [zbit]

theorem wtv_zero {n : ℕ} : wtv (0 : Fin n → ZMod 2) = 0 := by simp [wtv, zbit]

theorem wtv_eq_zero {x : Fin n → ZMod 2} (h : wtv x = 0) : x = 0 := by
  funext i
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp h
  rcases z2_cases (x i) with hz | hz
  · exact hz
  · exfalso
    have hb := hall i (Finset.mem_univ i)
    rw [hz] at hb
    simp [zbit] at hb

theorem mulv_zero_right (a : Fin n → ZMod 2) : mulv a 0 = 0 := by
  funext i; simp [mulv]

theorem mulv_zero_left (a : Fin n → ZMod 2) : mulv 0 a = 0 := by
  funext i; simp [mulv]

theorem mulv_assoc (a b c : Fin n → ZMod 2) :
    mulv (mulv a b) c = mulv a (mulv b c) := by
  funext i; simp [mulv, mul_assoc]

theorem mulv_swap (a b c : Fin n → ZMod 2) :
    mulv (mulv a b) c = mulv (mulv a c) b := by
  funext i
  simp only [mulv]
  exact mul_right_comm (a i) (b i) (c i)

theorem mulv_idem_left (a k : Fin n → ZMod 2) : mulv (mulv a k) k = mulv a k := by
  funext i
  rcases z2_cases (k i) with h | h
  · simp [mulv, h]
  · simp [mulv, h]

theorem mulv_triple (u k x : Fin n → ZMod 2) :
    mulv (mulv (mulv u k) x) k = mulv (mulv u x) k := by
  funext i
  rcases z2_cases (k i) with h | h
  · simp [mulv, h]
  · simp [mulv, h]

theorem mulv_absorb {k' k : Fin n → ZMod 2} (h : subv k' k) : mulv k k' = k' := by
  funext i
  rcases z2_cases (k' i) with h0 | h1
  · simp [mulv, h0]
  · have hk : k i = 1 := by
      rcases h i with hz | hz
      · rw [h1] at hz
        exact absurd hz one_ne_zero
      · exact hz
    simp [mulv, h1, hk]

theorem two_mod_eight (t : ℕ) : t % 4 = 0 ↔ (2 * t) % 8 = 0 := by omega

/-! ============================================================
Часть III: T4 ⟺ capability — безусловная теорема
============================================================ -/

/-- Критерий T4 в векторной модели (перевод `t4.lean`: &&& → mulv,
wt → wtv, k' ⊆ k → subv). -/
def T4vec (SZ K : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ u ∈ SZ, ∃ k ∈ K, k ≠ 0 ∧
    wtv (mulv u k) % 8 = 0 ∧ wtv (mulv u k) ≠ 0 ∧
    (∀ k' ∈ K, subv k' k → wtv (mulv u k') % 8 = 0) ∧
    ∃ x ∈ K, wtv (mulv (mulv u x) k) % 4 ≠ 0

/-- Capability (cubic_only): линейная ветка молчит (все k' ∈ K с носителем
в A дают wt(v·k') ≡ 0 mod 8), но кубическая стреляет (∃ k, x: 2·wt(v·x·k)
≢ wt(v·k) mod 8). Эквивалент `crit_omega` из css_core.py. -/
def Cap (v : Fin n → ZMod 2) (A : Finset (Fin n))
    (K : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  (∀ k' ∈ K, (∀ i ∉ A, k' i = 0) → wtv (mulv v k') % 8 = 0) ∧
  ∃ k ∈ K, (∀ i ∉ A, k i = 0) ∧ ∃ x ∈ K,
    (2 * wtv (mulv (mulv v x) k)) % 8 ≠ wtv (mulv v k) % 8

/-- **Достаточность T4** (без условий): свидетель (u, k, x) даёт capability
при v = u·k и A = supp k. -/
theorem T4vec_sufficient {n : ℕ} {SZ K : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (h : T4vec SZ K) : ∃ (v : Fin n → ZMod 2) (A : Finset (Fin n)), Cap v A K := by
  obtain ⟨u, huSZ, k, hkK, hkne, hi, hne0, hii, x, hx, hiii⟩ := h
  unfold Cap
  refine ⟨mulv u k, Finset.univ.filter fun i => k i ≠ 0, ?_, k, hkK, ?_, x, hx, ?_⟩
  · intro k' hk' hsup
    have hsubk : subv k' k := fun i => by
      by_cases hik : k' i = 0
      · exact Or.inl hik
      · right
        rcases z2_cases (k i) with h0 | h1
        · exact absurd (hsup i (by simp [Finset.mem_filter, h0])) hik
        · exact h1
    rw [mulv_assoc, mulv_absorb hsubk]
    exact hii k' hk' hsubk
  · intro i hi
    by_contra hc
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
  · rw [mulv_triple, mulv_idem_left]
    have hk8 : wtv (mulv u k) % 8 = 0 := hi
    rw [hk8]
    intro hc
    exact hiii ((two_mod_eight _).mpr hc)

/-- **Необходимость T4** (без условий; здесь работает редукция раунда 5 §4):
capability при (v, A) извлекает T4-свидетель. -/
theorem T4vec_necessary {n : ℕ} {SZ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (v : Fin n → ZMod 2) (A : Finset (Fin n))
    (hsil : ∀ k' ∈ orth SZ, (∀ i ∉ A, k' i = 0) → wtv (mulv v k') % 8 = 0)
    {k₀ x : Fin n → ZMod 2} (hk₀ : k₀ ∈ orth SZ) (hk₀A : ∀ i ∉ A, k₀ i = 0)
    (hx : x ∈ orth SZ)
    (hcub : (2 * wtv (mulv (mulv v x) k₀)) % 8 ≠ wtv (mulv v k₀) % 8) :
    T4vec SZ (orth SZ) := by
  have hdotsil : ∀ k ∈ orth SZ, (∀ i ∉ A, k i = 0) → dotv v k = 0 := by
    intro k hk hsup
    rw [dotv_eq_cast_wtv]
    have h8 := hsil k hk hsup
    have h2 : wtv (mulv v k) % 2 = 0 := by omega
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
    obtain ⟨m, hm⟩ : ∃ m, wtv (mulv v k) = 2 * m := ⟨wtv (mulv v k) / 2, by omega⟩
    rw [hm, Nat.cast_mul, h2z, zero_mul]
  obtain ⟨u, huSZ, hvA⟩ := reduction v A hdotsil
  have hconv : wtv (mulv v k₀) = wtv (mulv u k₀) :=
    wtv_mulv_congr (fun i => by
      by_cases hi : i ∈ A
      · exact Or.inl (hvA i hi).symm
      · exact Or.inr (hk₀A i hi))
  refine ⟨u, huSZ, k₀, hk₀, ?_, ?_, ?_, ?_, x, hx, ?_⟩
  · intro h0
    subst h0
    exfalso
    apply hcub
    rw [mulv_zero_right, mulv_zero_right, wtv_zero]
  · rw [<- hconv]
    exact hsil k₀ hk₀ hk₀A
  · intro hw0
    exfalso
    apply hcub
    have he : mulv u k₀ = 0 := wtv_eq_zero hw0
    have hx0 : mulv (mulv u x) k₀ = 0 := by
      rw [mulv_swap, he, mulv_zero_left]
    have hvx : wtv (mulv (mulv v x) k₀) = wtv (mulv (mulv u x) k₀) :=
      wtv_mulv_congr (fun i => by
        by_cases hi : i ∈ A
        · refine Or.inl ?_
          simp only [mulv]
          rw [hvA i hi]
        · exact Or.inr (hk₀A i hi))
    have hv0 : wtv (mulv v k₀) = 0 := by rw [hconv, hw0]
    rw [hvx, hx0, wtv_zero, hv0]
  · intro k' hk' hsub
    have hsupk' : ∀ i ∉ A, k' i = 0 := by
      intro i hi
      rcases hsub i with h0 | h1
      · exact h0
      · exact absurd h1 (by rw [hk₀A i hi]; exact zero_ne_one)
    have hconv' : wtv (mulv v k') = wtv (mulv u k') :=
      wtv_mulv_congr (fun i => by
        by_cases hi : i ∈ A
        · exact Or.inl (hvA i hi).symm
        · exact Or.inr (hsupk' i hi))
    rw [← hconv']
    exact hsil k' hk' hsupk'
  · intro h4
    apply hcub
    have hvx : wtv (mulv (mulv v x) k₀) = wtv (mulv (mulv u x) k₀) :=
      wtv_mulv_congr (fun i => by
        by_cases hi : i ∈ A
        · refine Or.inl ?_
          simp only [mulv]
          rw [hvA i hi]
        · exact Or.inr (hk₀A i hi))
    have hkv : wtv (mulv v k₀) % 8 = 0 := hsil k₀ hk₀ hk₀A
    rw [hvx, (two_mod_eight _).mp h4, hkv]

/-! ============================================================
Санити: контрпример раунда 5 (n=9) в векторной модели
============================================================ -/

def e9 : Fin 9 → ZMod 2 := fun _ => 1
def a9 : Fin 9 → ZMod 2 := fun i => if i.val ≤ 7 then 1 else 0
def b9 : Fin 9 → ZMod 2 := fun i => if i.val = 0 ∨ i.val = 8 then 1 else 0
def K9v : Submodule (ZMod 2) (Fin 9 → ZMod 2) := Submodule.span (ZMod 2) {a9, b9}
def SZ9v : Submodule (ZMod 2) (Fin 9 → ZMod 2) := Submodule.span (ZMod 2) {e9}

lemma wtv_e9_a9 : wtv (mulv e9 a9) = 8 := by
  simp only [wtv, mulv, e9, a9, zbit, one_mul]
  decide

lemma wtv_e9_b9_a9 : wtv (mulv (mulv e9 b9) a9) = 1 := by
  simp only [wtv, mulv, e9, b9, a9, zbit]
  decide

/-- Санити: контрпример раунде 5 удовлетворяет T4 в векторной модели
с свидетелем u = все-единицы (маска 511), k = a9 (маска 255), x = b9 (маска 257). -/
example : T4vec SZ9v K9v := by
  refine ⟨e9, Submodule.mem_span_singleton_self e9, a9,
    Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩, ?_, ?_, ?_, ?_,
    b9, Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩, ?_⟩
  · intro hcon
    have h0 := congrFun hcon (0 : Fin 9)
    simp [a9] at h0
  · rw [wtv_e9_a9]
  · rw [wtv_e9_a9]
    norm_num
  · intro k' hk' hsub
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hk'
    rcases z2_cases c₁ with rfl | rfl <;> rcases z2_cases c₂ with rfl | rfl
    · rw [← hc]
      simp only [zero_smul, add_zero]
      rw [mulv_zero_right, wtv_zero]
    · exfalso
      rw [← hc] at hsub
      rcases hsub (⟨8, by norm_num⟩ : Fin 9) with h0 | h1
      · simp [b9] at h0
      · simp [a9] at h1
    · rw [← hc]
      simp only [one_smul, zero_smul, add_zero]
      rw [wtv_e9_a9]
    · exfalso
      rw [← hc] at hsub
      rcases hsub (⟨8, by norm_num⟩ : Fin 9) with h0 | h1
      · simp [a9, b9] at h0
      · simp [a9] at h1
  · rw [wtv_e9_b9_a9]
    norm_num
