import Mathlib

/-!
# Раунд 7 (пункт а): Lean-формализация редукции раунда 5 §4

**Редукция** (недостающий hand-proof фрагмент t4_necessary): если линейная ветка
молчит (∀k' ∈ K с k' ⊆ A: wt(v&k') ≡ 0 (mod 8), достаточно чётности), то
v&A = u&A для некоторого u ∈ SZ.

Модель: V := Fin n → ZMod 2 (маски-векторы); `dotv` — спаривание
(⟨x,y⟩ = wt(x&y) mod 2); `mulv` — поточечное произведение (модель "&&&");
`chiv A` — индикатор A (модель маски A). K — **определение**, а не гипотеза:
`orth SZ := {k | ∀ s ∈ SZ, dotv s k = 0}` — ортогональное дополнение SZ
(в CSS-модели K = ker H_Z = {k : k ⊥ строки H_Z} — в точности `orth SZ`).

Таким образом, в теореме `reduction` единственная содержательная посылка —
линейное молчание `hsil` (посылка импликации, а не пробел): молчание
⟹ v совпадает на A с некоторым u ∈ SZ.

Идея доказательства (раунд 5 §4): пусть mulv (chiv A) v ∉ W := образ
множителя chiv A на SZ. Сепарирующий функционал ℓ (существует по
`LinearMap.exists_extend`: Q = V ⧸ W, q = ⟦v⟧ ≠ 0, функционал на span{q}
продолжается на Q) даёт k := ℓ∘(координатные базисные векторы на A):
k ⊆ A, k ⊥ SZ (⟹ k ∈ orth SZ) и dotv v k = ℓ(mulv (chiv A) v) = 1 —
противоречие с молчанием.

Замечание о модифицированном молчании: wt(v&k') ≡ 0 (mod 8) ⟹ wt(v&k') чётно
⟹ dotv v k' = 0, поэтому гипотез теоремы достаточно (mod 8 сильнее mod 2).

Следствие `reduction'` даёт свидетель в форме гипотезы `hu` из `t4.lean`
(∃u ∈ SZ, v&&&A = u&&&A). Файл `t4vec.lean` добавляет вес `wtv`, критерий T4
и capability в этой же векторной модели — там T4 ⟺ capability доказана
**безусловно** (обе стороны, без hand-proof гипотез).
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
