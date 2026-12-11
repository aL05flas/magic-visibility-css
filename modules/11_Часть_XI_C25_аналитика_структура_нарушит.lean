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
