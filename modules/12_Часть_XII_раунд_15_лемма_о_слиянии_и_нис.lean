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
