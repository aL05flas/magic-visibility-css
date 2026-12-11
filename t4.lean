import Mathlib

/-!
# Раунд 6, E2: Lean-формализация критерия T4

**T4** — внутреннее условие cubic_only-способности CSS-кода (маски ℕ:
бит = кубит, &&& = пересечение носителей, wt = вес |·|, SZ = Z-стабилизаторы,
K = ядро H_Z):

> T4 :== ∃u∈SZ, k∈K, u&k ≠ 0:
>   (i)  wt(u&k) ≡ 0 (mod 8);
>   (ii) ∀k'∈K, k'⊆k: wt(u&k') ≡ 0 (mod 8);
>   (iii) ∃x∈K: wt(u&x&k) ≢ 0 (mod 4).

**Достаточность** (t4_sufficient) — элементарная арифметика битов:
при A = k, v = u&k линейная ветка молчит по (ii) (v&k' = u&k' для k'⊆k),
кубическая стреляет в (k, x) по (i)+(iii).

**Необходимость** (t4_necessary) — при гипотезе редукции (раунд 5 §4:
линейное молчание ⟹ v&A = u&A, u∈SZ): из cubic_only при (v, A) извлекается
T4-свидетель (u, k₀), т.к. k'⊆k₀⊆A ⟹ k'∈K_A.

Верифицировано вычислениями на 1265 кодах и реальных кодах
(conj6_e2b/e2c): 0 расхождений T4 ↔ cubic_only-способность.
-/

/-- Вес маски (число единичных бит). -/
def wt (x : ℕ) : ℕ :=
  (List.range (x + 1)).filter (fun i => (x >>> i) % 2 == 1) |>.length

theorem wt_zero : wt 0 = 0 := rfl

/-- T4: внутреннее условие cubic_only-способности. -/
def T4 (SZ K : Finset ℕ) : Prop :=
  ∃ u ∈ SZ, ∃ k ∈ K, u &&& k ≠ 0 ∧
    wt (u &&& k) % 8 = 0 ∧
    (∀ k' ∈ K, k' &&& k = k' → wt (u &&& k') % 8 = 0) ∧
    (∃ x ∈ K, wt (u &&& x &&& k) % 4 ≠ 0)

theorem land_swap (a x k : ℕ) : (a &&& x) &&& k = (a &&& k) &&& x := by
  rw [Nat.land_assoc, Nat.land_comm x k, ← Nat.land_assoc]

theorem land_absorb (a x k : ℕ) :
    (a &&& x &&& k) &&& (a &&& k) = a &&& x &&& k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land]
  cases a.testBit i <;> cases k.testBit i <;> simp

theorem land_zero_right (x : ℕ) : x &&& 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  cases x.testBit i <;> simp

/-- 4 | t ⟺ 2·t ≡ 0 (mod 8). -/
theorem two_mod_eight (t : ℕ) : t % 4 = 0 ↔ (2 * t) % 8 = 0 := by omega

/-- **Достаточность T4**: свидетель (u, k) даёт cubic_only-конфигурацию
A = k, v = u&k: линейное молчание + кубический выстрел в (k, x). -/
theorem t4_sufficient {SZ K : Finset ℕ} (h : T4 SZ K) :
    ∃ v A : ℕ,
      (∀ k' ∈ K, k' &&& A = k' → wt (v &&& k') % 8 = 0) ∧
      ∃ k₀ ∈ K, ∃ x ∈ K, k₀ &&& A = k₀ ∧
        (2 * wt (v &&& x &&& k₀)) % 8 ≠ wt (v &&& k₀) % 8 := by
  obtain ⟨u, hu, k, hk, hne, hi, hii, x, hx, hiii⟩ := h
  refine ⟨u &&& k, k, ?_, k, hk, x, hx, Nat.and_self k, ?_⟩
  · -- линейное молчание: v&k' = u&k' для k' ⊆ k = A
    intro k' hk' hsub
    have hkk : k &&& k' = k' := by rw [Nat.land_comm]; exact hsub
    have hvk' : (u &&& k) &&& k' = u &&& k' := by
      rw [Nat.land_assoc, hkk]
    rw [hvk']
    exact hii k' hk' hsub
  · -- кубический выстрел в (k, x)
    have hvk : (u &&& k) &&& k = u &&& k := by
      rw [Nat.land_assoc, Nat.and_self]
    have hvx : (u &&& k) &&& x &&& k = u &&& x &&& k := by
      rw [land_swap, hvk, land_swap]
    rw [hvk, hvx, hi]
    intro hcon
    exact hiii ((two_mod_eight (wt (u &&& x &&& k))).mpr hcon)

/-- **Необходимость T4** (при редукции раунда 5): cubic_only при (v, A)
с редукцией v&A = u&A, u∈SZ извлекает T4-свидетель (u, k₀). -/
theorem t4_necessary {SZ K : Finset ℕ} (v A : ℕ)
    (hu : ∃ u ∈ SZ, v &&& A = u &&& A)
    (hsil : ∀ k' ∈ K, k' &&& A = k' → wt (v &&& k') % 8 = 0)
    (k₀ x : ℕ) (hk₀ : k₀ ∈ K) (hk₀A : k₀ &&& A = k₀) (hx : x ∈ K)
    (hcub : (2 * wt (v &&& x &&& k₀)) % 8 ≠ wt (v &&& k₀) % 8) :
    T4 SZ K := by
  obtain ⟨u, huSZ, hvA⟩ := hu
  have hvk0 : v &&& k₀ = u &&& k₀ := by
    conv_lhs => rw [← hk₀A]
    rw [← Nat.land_assoc, land_swap, hvA, Nat.land_assoc,
        Nat.land_comm A k₀, hk₀A]
  refine ⟨u, huSZ, k₀, hk₀, ?_, ?_, ?_, x, hx, ?_⟩
  · -- u & k₀ ≠ 0: иначе выстрел невозможен
    intro h0
    have hx0 : v &&& x &&& k₀ = 0 := by
      have hab := land_absorb v x k₀
      rw [hvk0, h0, land_zero_right] at hab
      exact hab.symm
    exfalso
    apply hcub
    rw [hx0, wt_zero, hvk0, h0, wt_zero]
  · -- (i): wt(u&k₀) ≡ 0 (mod 8) — из линейного молчания (k₀ ⊆ A)
    rw [← hvk0]
    exact hsil k₀ hk₀ hk₀A
  · -- (ii): ∀k' ⊆ k₀: wt(u&k') ≡ 0 (mod 8) — k' ⊆ k₀ ⊆ A ⟹ k' ∈ K_A
    intro k' hk' hsub
    have hk'A : k' &&& A = k' := by
      conv_lhs => rw [← hsub]
      rw [Nat.land_assoc, hk₀A, hsub]
    have hvk' : v &&& k' = u &&& k' := by
      conv_lhs => rw [← hk'A]
      rw [← Nat.land_assoc, land_swap, hvA, Nat.land_assoc,
          Nat.land_comm A k', hk'A]
    rw [← hvk']
    exact hsil k' hk' hk'A
  · -- (iii): выстрел x даёт wt(u&x&k₀) ≢ 0 (mod 4)
    have hvx : v &&& x &&& k₀ = u &&& x &&& k₀ := by
      rw [Nat.land_assoc, Nat.land_comm x k₀, ← Nat.land_assoc, hvk0,
          Nat.land_assoc, Nat.land_comm k₀ x, ← Nat.land_assoc]
    intro h4
    apply hcub
    have t0 : wt (v &&& k₀) % 8 = 0 := hsil k₀ hk₀ hk₀A
    rw [hvx, (two_mod_eight _).mp h4, t0]

/-- Санити: контрпример раунда 5 (n=9, K = span{255,257}, SZ = {511})
удовлетворяет T4 с свидетелем u = 511, k = 255, x = 257. -/
example : T4 {511} {0, 255, 257, 510} := by
  refine ⟨511, by simp, 255, by simp, by decide, by decide, ?_, 257, by simp,
    by decide⟩
  intro k' hk'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rcases hk' with rfl | rfl | rfl | rfl <;> decide
