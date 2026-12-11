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
