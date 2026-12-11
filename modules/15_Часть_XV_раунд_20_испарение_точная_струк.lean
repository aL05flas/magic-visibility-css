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
