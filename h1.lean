import Mathlib

/-!
# Раунд 6, E2: Lean-формализация цепочки C8 ⟹ H1

**C8** (теорема, REPORT_ROUND5.md §4): INV ⟹ видимость всегда линейна.
**H1** = контрапозиция C8: cubic_only ⟹ ¬INV.

Модель: маски ℕ (бит = кубит, &&& = пересечение носителей, wt = вес |·|).

Ядро доказательства: редукция v&A = u&A при u∈SZ (hand-proof, гипотеза
теоремы — REPORT_ROUND5 §4) и k ⊆ A дают v&k = u&k; тогда INV
(wt(u&k) ≡ 0 mod 8 ⟹ u&k = 0) даёт v&k = 0, откуда v&x&k = 0 и кубическое
условие 2·wt(v&x&k) ≡ wt(v&k) (mod 8) выполнено в k. Значит, если
кубическая ветка стреляет в k (2·wt(v&x&k) ≢ wt(v&k) mod 8), то
wt(v&k) ≢ 0 mod 8 — линейная ветка стреляет в тот же k. cubic_only при
INV невозможен.
-/

/-- Вес маски (число единичных бит). -/
def wt (x : ℕ) : ℕ :=
  (List.range (x + 1)).filter (fun i => (x >>> i) % 2 == 1) |>.length

theorem wt_zero : wt 0 = 0 := rfl

/-- Инвариант INV (маски): ∀u∈SZ, k∈K: wt(u&k) ≡ 0 (mod 8) ⟹ u&k = 0. -/
def INV (SZ K : Finset ℕ) : Prop :=
  ∀ u ∈ SZ, ∀ k ∈ K, wt (u &&& k) % 8 = 0 → u &&& k = 0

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

/-- **Ядро C8→H1.** При INV и редукции v&A = u&A (u∈SZ), k⊆A:
если wt(v&k) ≡ 0 (mod 8), то кубическое условие в k выполнено
(2·wt(v&x&k) ≡ wt(v&k) mod 8). -/
theorem h1_core (SZ K : Finset ℕ) (hINV : INV SZ K)
    (v u x k A : ℕ) (hu : u ∈ SZ) (hk : k ∈ K)
    (hkA : k &&& A = k) (hvA : v &&& A = u &&& A)
    (hlin : wt (v &&& k) % 8 = 0) :
    (2 * wt (v &&& x &&& k)) % 8 = wt (v &&& k) % 8 := by
  have hvk : v &&& k = u &&& k := by
    conv_lhs => rw [← hkA]
    rw [← Nat.land_assoc, land_swap, hvA, Nat.land_assoc, Nat.land_comm A k, hkA]
  have h0 : v &&& k = 0 := by
    rw [hvk]
    exact hINV u hu k hk (by rw [← hvk]; exact hlin)
  have hx0 : v &&& x &&& k = 0 := by
    have hab := land_absorb v x k
    rw [h0, land_zero_right] at hab
    exact hab.symm
  rw [hx0, wt_zero, h0, wt_zero]

/-- **H1 (контрапозиция C8).** При INV кубическая ветка может стрелять
в k только вместе с линейной ⟹ cubic_only невозможно. -/
theorem h1 (SZ K : Finset ℕ) (hINV : INV SZ K)
    (v u x k A : ℕ) (hu : u ∈ SZ) (hk : k ∈ K)
    (hkA : k &&& A = k) (hvA : v &&& A = u &&& A) :
    (2 * wt (v &&& x &&& k)) % 8 ≠ wt (v &&& k) % 8 → wt (v &&& k) % 8 ≠ 0 := by
  intro hc hl
  exact hc (h1_core SZ K hINV v u x k A hu hk hkA hvA hl)

/-- Санити: контрпример раунда 5 (n=9, K = span{255,257}) нарушает INV
на (u = 511, k = 255): wt(511&255) = 8 ≡ 0 (mod 8), но 511&255 = 255 ≠ 0. -/
example : ¬ INV {511} {0, 255, 257, 510} := by
  intro h
  have h1' : wt (511 &&& 255) % 8 = 0 := by decide
  exact absurd (h 511 (by simp) 255 (by simp) h1') (by decide)
