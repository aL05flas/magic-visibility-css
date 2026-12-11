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

