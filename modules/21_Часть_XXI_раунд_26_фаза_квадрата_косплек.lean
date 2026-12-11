/-! ## Часть XXI: раунд 26 — фаза квадрата косплекта: Z-слой и точное значение S² (C44)

Раунд 24 дал закон величины S·conj S = |im|·Σ_{x∈rad β} conj q_w(x), но фаза самого
квадрата S² оставалась неизвестной («знак Σ = ±2^{(dim im + dim rad β)/2}»). Ключ
раунда: подстановка b = a + x в двойную сумму S² = Σ_{a,x∈im} q_w(a)·q_w(a+x) с
нетривиальным (без сопряжения) полярным тождеством Θ21.1 даёт

  S² = |im|·Σ_{b∈Z} q_w(b),  Z = {b ∈ im : ∀ a ∈ im, (pc₃(a) + pc4(a,b)) % 2 = 0},

где Z — вычислимый Finset-слой (сдвиг b₀ + rad β: |Z| = |rad β|). На rad β характер
q_w мультипликативен и q_w(r)² = 1 (Θ21.3), поэтому Σ_{b∈Z} q_w(b)
= q_w(b₀)·Σ_{r∈rad β} q_w(r), и по дихотомии Θ19.6

  S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀)  (Θ21.MAIN', C44) —

точное комплексное значение квадрата: фаза S² ∈ μ₄ задаётся значением q_w(b₀) на
Z-слое (Arf-данные квадратичной формы), а не только модуль. Для физического
косплекта cospecSum² = ω^{2·pc(u&v_low)}·S² (Θ21.7). Валидация probe26 (numpy,
seed 19, 8 семейств): IDZ/ZNE/ZCARD/EXACT/PHASE — 0 нарушений; фазы ζ = S/|S|
пробегают все 8 корней μ₈ и ζ² = q_w(b₀). -/

/-! ### Часть XXI, блок 0: симметрия pc4, квадрат и полярное тождество qchar -/

/-- pc4 симметричен по последним двум слотам. -/
lemma pc4_symm {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a x : Fin r → ZMod 2) :
    pc4 v u a x = pc4 v u x a := by
  unfold pc4
  exact Finset.sum_congr rfl fun i _ => by ring

/-- q_w(0) = 1. -/
lemma qchar_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w : Fin r → ZMod 2) :
    qchar v u w 0 = 1 := by
  unfold qchar
  have h1 : natdot w 0 = 0 := natdot_zero w
  have h2 : natdot3 (vR v) 0 u = 0 := by
    unfold natdot3
    exact Finset.sum_eq_zero fun i => by simp
  rw [h1, h2]
  rw [show (4 * 0 + 6 * 0) % 8 = 0 from by omega, pow_zero]

/-- q_w(a) ≠ 0 (значения — корни из единицы). -/
lemma qchar_ne_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) :
    qchar v u w a ≠ 0 := by
  unfold qchar
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

/-- Θ21.0: q_w(a)² = (−1)^{pc₃(a)} — квадрат фазы не зависит от w
(ω^{2·(4w·a + 6pc₃)} = ω^{4pc₃}). -/
theorem qchar_sq {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u w a : Fin r → ZMod 2) :
    qchar v u w a ^ 2 = (-1 : ℂ) ^ (natdot3 (vR v) a u % 2) := by
  unfold qchar
  have h1 : (omegaC ^ ((4 * natdot w a + 6 * natdot3 (vR v) a u) % 8)) ^ 2
      = omegaC ^ ((2 * (4 * natdot w a + 6 * natdot3 (vR v) a u)) % 8) := by
    rw [pow_two, ← pow_add]
    exact omega_congr (by omega)
  rw [h1, show (2 * (4 * natdot w a + 6 * natdot3 (vR v) a u)) % 8
      = (4 * natdot3 (vR v) a u) % 8 from by omega, omegaC_pow4]

/-- Θ21.1 (полярное тождество без сопряжения): q_w(a)·q_w(a+a')
= q_w(a)²·q_w(a')·(−1)^{pc4(a,a')} — из Θ18.2 (2D = 4pc4) и Θ21.0. -/
theorem qchar_polar_noconj {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u w a a' : Fin r → ZMod 2) :
    qchar v u w a * qchar v u w (a + a')
      = qchar v u w a ^ 2 * qchar v u w a' * (-1 : ℂ) ^ (pc4 v u a a' % 2) := by
  have hD : natdot3 (vR v) a u + natdot3 (vR v) a' u - natdot3 (vR v) (a + a') u
      = 2 * pc4 v u a a' := by
    have h2 := natdot3_add2 (vR v) a a' u
    unfold pc4
    omega
  rw [qchar_add_polar v u w a a', hD,
    show (2 * (2 * pc4 v u a a')) % 8 = (4 * pc4 v u a a') % 8 from by omega, omegaC_pow4]
  ring

/-- (−1)^{(m+n) % 2} = (−1)^{m % 2}·(−1)^{n % 2}. -/
lemma neg_one_pow_add_mod2 (m n : ℕ) :
    (-1 : ℂ) ^ ((m + n) % 2) = (-1 : ℂ) ^ (m % 2) * (-1 : ℂ) ^ (n % 2) := by
  have h1 : (-1 : ℂ) ^ ((m + n) % 2) = (-1 : ℂ) ^ (m + n) := (neg_one_pow_mod2 (m + n)).symm
  rw [h1, pow_add, neg_one_pow_mod2 m, neg_one_pow_mod2 n]

/-- Θ21.2: χ_x(a) = (−1)^{pc₃(a) mod 2}·(−1)^{pc4(a,x) mod 2} — характер im:
χ_x(a+a') = χ_x(a)·χ_x(a') (линейность pc₃ и pc4 по a с чётной поправкой). -/
theorem charsq_add_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u x a a' : Fin r → ZMod 2) :
    (-1 : ℂ) ^ (natdot3 (vR v) (a + a') u % 2) * (-1 : ℂ) ^ (pc4 v u (a + a') x % 2)
      = ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2))
        * ((-1 : ℂ) ^ (natdot3 (vR v) a' u % 2) * (-1 : ℂ) ^ (pc4 v u a' x % 2)) := by
  have h1 := natdot3_add2 (vR v) a a' u
  have h2 := pc4_add_left v u a a' x
  have e1 : natdot3 (vR v) (a + a') u % 2 = (natdot3 (vR v) a u + natdot3 (vR v) a' u) % 2 := by
    omega
  have e2 : pc4 v u (a + a') x % 2 = (pc4 v u a x + pc4 v u a' x) % 2 := by
    omega
  rw [e1, e2, neg_one_pow_add_mod2, neg_one_pow_add_mod2]
  ring

/-! ### Часть XXI, блок 1: Z-слой и его сдвиговая структура -/

/-- Z-слой: b ∈ im с (pc₃(a) + pc4(a,b)) % 2 = 0 для всех a ∈ im — вычислимый
Finset (слой сдвига b₀ + rad β; зонд probe26: Z ≠ ∅, |Z| = |rad β|). -/
def zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2) :
    Finset (Fin r → ZMod 2) :=
  (RadImFin K).filter (fun b => ∀ a ∈ RadImFin K,
    (natdot3 (vR v) a u + pc4 v u a b) % 2 = 0)

/-- Членство в Z-слое. -/
lemma mem_zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u b : Fin r → ZMod 2) :
    b ∈ zsetFin v K u ↔ b ∈ RadImFin K ∧ ∀ a ∈ RadImFin K,
      (natdot3 (vR v) a u + pc4 v u a b) % 2 = 0 := by
  unfold zsetFin
  exact Finset.mem_filter

/-- Сдвиг Z-слоя: b₀ ∈ Z, x ∈ rad β ⟹ b₀ + x ∈ Z. -/
lemma zsetFin_shift_mem {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u)
    {x : Fin r → ZMod 2} (hx : x ∈ radBetaFin v K u) :
    b₀ + x ∈ zsetFin v K u := by
  obtain ⟨hb₀im, hb₀pred⟩ := (mem_zsetFin v K u b₀).mp hb₀
  have hxim : x ∈ RadImFin K := (Finset.mem_filter.mp hx).1
  refine (mem_zsetFin v K u (b₀ + x)).mpr ⟨radImFin_add_mem K hb₀im hxim, fun a ha => ?_⟩
  have h1 := hb₀pred a ha
  have h2 := (Finset.mem_filter.mp hx).2 a ha
  have h3 := pc4_add_right v u a b₀ x
  omega

/-- Обратный сдвиг: b₀ ∈ Z, b ∈ Z ⟹ b + b₀ ∈ rad β. -/
lemma zsetFin_shift_inv {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u)
    {b : Fin r → ZMod 2} (hb : b ∈ zsetFin v K u) :
    b + b₀ ∈ radBetaFin v K u := by
  obtain ⟨hbim, hb₀pred⟩ := (mem_zsetFin v K u b₀).mp hb₀
  obtain ⟨hbir, hbpred⟩ := (mem_zsetFin v K u b).mp hb
  refine Finset.mem_filter.mpr ⟨radImFin_add_mem K hbir hbim, fun a ha => ?_⟩
  have h1 := hb₀pred a ha
  have h2 := hbpred a ha
  have h3 := pc4_add_right v u a b b₀
  omega

/-- Θ21.3: r ∈ rad β ⟹ q_w(r)² = 1 (мультипликативность Θ19.2: q(r+r) = q(r)²,
r + r = 0, q_w(0) = 1). -/
lemma qchar_sq_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    {x : Fin r → ZMod 2} (hx : x ∈ radBetaFin v K u) :
    qchar v u w x * qchar v u w x = 1 := by
  have hxim : x ∈ RadImFin K := (Finset.mem_filter.mp hx).1
  have hmul := qchar_mul_of_radBeta v K u w hx hxim
  have hzero : x + x = 0 := pi_add_self x
  rw [hzero] at hmul
  rw [qchar_zero v u w] at hmul
  exact hmul.symm

/-! ### Часть XXI, блок 2: дихотомия χ-суммы и суммы по rad β -/

/-- Θ21.4a: x ∈ Z ⟹ Σ_{a∈im} χ_x(a) = |im| (все слагаемые равны 1). -/
lemma charsq_sum_eq_card {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u x : Fin r → ZMod 2)
    (hx : x ∈ zsetFin v K u) :
    ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = ((RadImFin K).card : ℂ) := by
  have hall : ∀ a ∈ RadImFin K,
      (-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2) = 1 := by
    intro a ha
    have hz := ((mem_zsetFin v K u x).mp hx).2 a ha
    rw [← pow_add, neg_one_pow_mod2,
      show (natdot3 (vR v) a u % 2 + pc4 v u a x % 2) % 2 = 0 from by omega, pow_zero]
  rw [Finset.sum_congr rfl (fun a ha => hall a ha), Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Θ21.4b: x ∈ im, x ∉ Z ⟹ Σ_{a∈im} χ_x(a) = 0 (сдвиг a₀: S = −S). -/
lemma charsq_sum_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u x : Fin r → ZMod 2)
    (hxG : x ∈ RadImFin K) (hx : x ∉ zsetFin v K u) :
    ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = 0 := by
  classical
  have hnpred : ¬ ∀ a ∈ RadImFin K, (natdot3 (vR v) a u + pc4 v u a x) % 2 = 0 :=
    fun hp => hx ((mem_zsetFin v K u x).mpr ⟨hxG, hp⟩)
  push Not at hnpred
  obtain ⟨a₀, ha₀G, hodd⟩ := hnpred
  have hm1 : (-1 : ℂ) ^ (natdot3 (vR v) a₀ u % 2) * (-1 : ℂ) ^ (pc4 v u a₀ x % 2) = -1 := by
    rw [← pow_add, neg_one_pow_mod2,
      show (natdot3 (vR v) a₀ u % 2 + pc4 v u a₀ x % 2) % 2 = 1 from by omega, pow_one]
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hre : ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) (a₀ + a) u % 2)
        * (-1 : ℂ) ^ (pc4 v u (a₀ + a) x % 2))
      = ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
          * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    refine Finset.sum_nbij (fun a => a₀ + a) (fun a ha => hGadd a₀ ha₀G a ha) ?_ ?_
      (fun a _ => rfl)
    · intro p _ q _ hpq
      exact add_left_cancel hpq
    · intro y hy
      refine ⟨a₀ + y, hGadd a₀ ha₀G y hy, ?_⟩
      show a₀ + (a₀ + y) = y
      rw [← add_assoc, pi_add_self, zero_add]
  have hneg : ∀ a ∈ RadImFin K,
      (-1 : ℂ) ^ (natdot3 (vR v) (a₀ + a) u % 2) * (-1 : ℂ) ^ (pc4 v u (a₀ + a) x % 2)
        = -((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    intro a ha
    rw [charsq_add_mod2 v u x a₀ a, hm1, neg_one_mul]
  have hchi : ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = -∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
          * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    calc ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
        = ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) (a₀ + a) u % 2)
            * (-1 : ℂ) ^ (pc4 v u (a₀ + a) x % 2)) := hre.symm
      _ = ∑ a ∈ RadImFin K, -((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) :=
            Finset.sum_congr rfl fun a ha => hneg a ha
      _ = -∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) := Finset.sum_neg_distrib _
  have h2 : (∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2)))
      + (-∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
          * (-1 : ℂ) ^ (pc4 v u a x % 2))) = 0 := add_neg_cancel _
  rw [← hchi] at h2
  have h3 : (∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
        * (-1 : ℂ) ^ (pc4 v u a x % 2))) * 2 = 0 := by
    rw [mul_two]; exact h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h (by norm_num)

/-- Θ21.5a: ∃ r₀ ∈ rad β с q_w(r₀) ≠ 1 ⟹ Σ_{r∈rad β} q_w(r) = 0
(механизм Θ19.3 внутри rad β). -/
lemma radBeta_sum_zero {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hexists : ∃ x ∈ radBetaFin v K u, qchar v u w x ≠ 1) :
    ∑ x ∈ radBetaFin v K u, qchar v u w x = 0 := by
  obtain ⟨x, hxr, hqx⟩ := hexists
  have hxrG : x ∈ RadImFin K := (Finset.mem_filter.mp hxr).1
  classical
  have hadd : ∀ a ∈ radBetaFin v K u, ∀ b ∈ radBetaFin v K u, a + b ∈ radBetaFin v K u :=
    fun a ha b hb => radBetaFin_add_mem v K u ha hb
  have hre : ∑ a ∈ radBetaFin v K u, qchar v u w (a + x)
      = ∑ a ∈ radBetaFin v K u, qchar v u w a := by
    refine Finset.sum_nbij (fun a => a + x) (fun a ha => hadd a ha x hxr) ?_ ?_
      (fun a _ => rfl)
    · intro p _ q _ hpq
      exact add_right_cancel hpq
    · intro y hy
      refine ⟨y + x, hadd y hy x hxr, ?_⟩
      show y + x + x = y
      rw [add_assoc, pi_add_self, add_zero]
  have hS : ∑ a ∈ radBetaFin v K u, qchar v u w a
      = (∑ a ∈ radBetaFin v K u, qchar v u w a) * qchar v u w x := by
    calc ∑ a ∈ radBetaFin v K u, qchar v u w a
        = ∑ a ∈ radBetaFin v K u, qchar v u w (a + x) := hre.symm
      _ = ∑ a ∈ radBetaFin v K u, (qchar v u w a * qchar v u w x) :=
            Finset.sum_congr rfl fun a ha => qchar_mul_of_radBeta v K u w hxr
              (Finset.mem_of_subset (Finset.filter_subset _ _) ha)
      _ = (∑ a ∈ radBetaFin v K u, qchar v u w a) * qchar v u w x := by
            rw [Finset.sum_mul]
  have hQS : qchar v u w x * ∑ a ∈ radBetaFin v K u, qchar v u w a
      = ∑ a ∈ radBetaFin v K u, qchar v u w a := by
    rw [mul_comm]; exact hS.symm
  have h1 : (1 - qchar v u w x) * (∑ a ∈ radBetaFin v K u, qchar v u w a) = 0 := by
    rw [sub_mul, one_mul, hQS, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (sub_ne_zero.mpr (Ne.symm hqx))
  · exact h

/-- Θ21.5b: q_w ≡ 1 на rad β ⟹ Σ_{r∈rad β} q_w(r) = |rad β|. -/
lemma radBeta_sum_eq_card {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (h1 : ∀ x ∈ radBetaFin v K u, qchar v u w x = 1) :
    ∑ x ∈ radBetaFin v K u, qchar v u w x = ((radBetaFin v K u).card : ℂ) := by
  rw [Finset.sum_congr rfl (fun x hx => by rw [h1 x hx]), Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-! ### Часть XXI, блок 3: сумма по Z-слою и мощность -/

/-- Θ21.4: b₀ ∈ Z ⟹ Σ_{b∈Z} q_w(b) = q_w(b₀)·Σ_{r∈rad β} q_w(r)
(биекция r ↦ b₀ + r; на rad β поправка (−1)^{pc4(b₀,r)} = (−1)^{pc₃(r)} = 1). -/
theorem zsetFin_sum_eq_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u) :
    ∑ b ∈ zsetFin v K u, qchar v u w b
      = qchar v u w b₀ * ∑ x ∈ radBetaFin v K u, qchar v u w x := by
  classical
  obtain ⟨hb₀im, hb₀pred⟩ := (mem_zsetFin v K u b₀).mp hb₀
  have hmap : ∀ x ∈ radBetaFin v K u, b₀ + x ∈ zsetFin v K u :=
    fun x hx => zsetFin_shift_mem v K u hb₀ hx
  have hre : ∑ x ∈ radBetaFin v K u, qchar v u w (b₀ + x)
      = ∑ b ∈ zsetFin v K u, qchar v u w b := by
    refine Finset.sum_nbij (fun x => b₀ + x) (fun x hx => hmap x hx) ?_ ?_
      (fun x _ => rfl)
    · intro p _ q _ hpq
      exact add_left_cancel hpq
    · intro y hy
      refine ⟨y + b₀, zsetFin_shift_inv v K u hb₀ hy, ?_⟩
      show b₀ + (y + b₀) = y
      rw [add_comm y b₀, ← add_assoc, pi_add_self, zero_add]
  have hqmul : ∀ x ∈ radBetaFin v K u,
      qchar v u w b₀ * qchar v u w x = qchar v u w (b₀ + x) := by
    intro x hx
    have hxim : x ∈ RadImFin K := (Finset.mem_filter.mp hx).1
    have hsq1 : qchar v u w x * qchar v u w x = 1 := qchar_sq_radBeta v K u w hx
    have hp : (-1 : ℂ) ^ (natdot3 (vR v) x u % 2) = 1 := by
      have hq := qchar_sq v u w x
      rw [pow_two, hsq1] at hq
      exact hq.symm
    have hp0 : natdot3 (vR v) x u % 2 = 0 := by
      rcases Nat.eq_zero_or_pos (natdot3 (vR v) x u % 2) with h | h
      · exact h
      · have h11 : natdot3 (vR v) x u % 2 = 1 := by omega
        rw [h11, pow_one] at hp
        exact absurd hp (by norm_num)
    have hzx := hb₀pred x hxim
    have hsymm : pc4 v u x b₀ = pc4 v u b₀ x := pc4_symm v u x b₀
    have hs : (-1 : ℂ) ^ (pc4 v u b₀ x % 2) = 1 := by
      rw [neg_one_pow_mod2, show pc4 v u b₀ x % 2 = 0 from by omega, pow_zero]
    have hpol := qchar_polar_noconj v u w b₀ x
    rw [hs, mul_one] at hpol
    have hq0 : qchar v u w b₀ ≠ 0 := qchar_ne_zero v u w b₀
    exact mul_left_cancel₀ hq0 (by rw [hpol]; ring)
  calc ∑ b ∈ zsetFin v K u, qchar v u w b
      = ∑ x ∈ radBetaFin v K u, qchar v u w (b₀ + x) := hre.symm
    _ = ∑ x ∈ radBetaFin v K u, qchar v u w b₀ * qchar v u w x :=
        Finset.sum_congr rfl fun x hx => (hqmul x hx).symm
    _ = qchar v u w b₀ * ∑ x ∈ radBetaFin v K u, qchar v u w x :=
        (Finset.mul_sum (radBetaFin v K u) (fun x => qchar v u w x)
          (qchar v u w b₀)).symm

/-- Θ21.6: b₀ ∈ Z ⟹ |Z| = |rad β| (Z — слой сдвига b₀ + rad β). -/
lemma zsetFin_card_eq_radBeta {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u : Fin r → ZMod 2)
    {b₀ : Fin r → ZMod 2} (hb₀ : b₀ ∈ zsetFin v K u) :
    (zsetFin v K u).card = (radBetaFin v K u).card := by
  refine Finset.card_nbij (fun b => b + b₀)
    (fun b hb => zsetFin_shift_inv v K u hb₀ hb) ?_ ?_
  · intro b _ c _ hbc
    have hbc' : b + b₀ = c + b₀ := hbc
    exact add_right_cancel hbc'
  · intro y hy
    refine ⟨y + b₀, ?_, ?_⟩
    · show y + b₀ ∈ zsetFin v K u
      have h1 := zsetFin_shift_mem v K u hb₀ hy
      rwa [add_comm b₀ y] at h1
    · show y + b₀ + b₀ = y
      rw [add_assoc, pi_add_self, add_zero]

/-! ### Часть XXI, блок 4: главная теорема — точная фаза квадрата (C44) -/

/-- Θ21.MAIN: S² = |im|·Σ_{b∈Z} q_w(b), S = Σ_{a∈im} q_w(a) — точная фаза квадрата
гaussовой суммы через Z-слой (без сопряжения; уточняет Θ19.MAIN). -/
theorem qcharSum_sq_zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
      = ((RadImFin K).card : ℂ) * ∑ b ∈ zsetFin v K u, qchar v u w b := by
  classical
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  have hreindex : ∀ a ∈ RadImFin K, ∑ x ∈ RadImFin K, qchar v u w (a + x)
      = ∑ x ∈ RadImFin K, qchar v u w x := by
    intro a ha
    refine Finset.sum_nbij (fun x => a + x) (fun x hx => hGadd a ha x hx) ?_ ?_
      (fun x _ => rfl)
    · intro p _ q _ hpq
      exact add_left_cancel hpq
    · intro y hy
      refine ⟨a + y, hGadd a ha y hy, ?_⟩
      show a + (a + y) = y
      rw [← add_assoc, pi_add_self, zero_add]
  have hkey : ∀ a ∈ RadImFin K, qchar v u w a * ∑ x ∈ RadImFin K, qchar v u w x
      = ∑ x ∈ RadImFin K, qchar v u w a * qchar v u w (a + x) := by
    intro a ha
    rw [← hreindex a ha, Finset.mul_sum]
  have hterm : ∀ a ∈ RadImFin K, ∀ x ∈ RadImFin K,
      qchar v u w a * qchar v u w (a + x)
        = qchar v u w x * ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    intro a ha x hx
    rw [qchar_polar_noconj v u w a x, qchar_sq v u w a]
    ring
  have hinner : ∀ x ∈ RadImFin K,
      ∑ a ∈ RadImFin K, qchar v u w a * qchar v u w (a + x)
        = qchar v u w x * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
              * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    intro x hx
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => hterm a ha x hx
  have hswapped : (∑ a ∈ RadImFin K, qchar v u w a)
      * ∑ a ∈ RadImFin K, qchar v u w a
      = ∑ x ∈ RadImFin K, qchar v u w x * ∑ a ∈ RadImFin K,
          ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun a ha => hkey a ha)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => hinner x hx
  have honZ : ∀ x ∈ RadImFin K, x ∈ zsetFin v K u →
      qchar v u w x * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
        = ((RadImFin K).card : ℂ) * qchar v u w x := by
    intro x hxG hxZ
    rw [charsq_sum_eq_card v K u x hxZ]
    ring
  have hoffZ : ∀ x ∈ RadImFin K, x ∉ zsetFin v K u →
      qchar v u w x * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
        = 0 := by
    intro x hxG hxZ
    rw [charsq_sum_zero v K u x hxG hxZ, mul_zero]
  have hsplit : ∑ x ∈ RadImFin K, qchar v u w x
        * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2))
      = ∑ x ∈ zsetFin v K u, qchar v u w x
        * ∑ a ∈ RadImFin K, ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2)
            * (-1 : ℂ) ^ (pc4 v u a x % 2)) :=
    (Finset.sum_subset (Finset.filter_subset _ _)
      (fun x hxG hxZ => by rw [hoffZ x hxG hxZ])).symm
  calc (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
      = ∑ x ∈ RadImFin K, qchar v u w x * ∑ a ∈ RadImFin K,
          ((-1 : ℂ) ^ (natdot3 (vR v) a u % 2) * (-1 : ℂ) ^ (pc4 v u a x % 2)) := by
        rw [pow_two, hswapped]
    _ = ((RadImFin K).card : ℂ) * ∑ b ∈ zsetFin v K u, qchar v u w b := by
        rw [hsplit]
        rw [Finset.sum_congr rfl (fun x hx =>
          honZ x ((mem_zsetFin v K u x).mp hx).1 hx)]
        rw [← Finset.mul_sum]

/-- Θ21.MAIN' (C44): точная фаза квадрата — S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀)
для любого b₀ ∈ Z. Фаза квадрата ∈ μ₄ задаётся значением q_w на Z-слое. -/
theorem qcharSum_sq_exact {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u) :
    (∑ a ∈ RadImFin K, qchar v u w a) ^ 2 = 0
      ∨ (∑ a ∈ RadImFin K, qchar v u w a) ^ 2
          = ((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ) * qchar v u w b₀ := by
  rw [qcharSum_sq_zsetFin v K u w, zsetFin_sum_eq_radBeta v K u w hb₀]
  by_cases hall : ∀ x ∈ radBetaFin v K u, qchar v u w x = 1
  · right
    rw [radBeta_sum_eq_card v K u w hall]
    ring
  · push Not at hall
    obtain ⟨x, hxr, hqx⟩ := hall
    left
    rw [radBeta_sum_zero v K u w ⟨x, hxr, hqx⟩]
    ring

/-- Θ21.7: cospecSum² = ω^{2·pc(u&v_low)}·|im|·Σ_{b∈Z} q_w(b)
(нормировка Θ18.1 переносится в квадрат). -/
theorem cospecSum_sq_zsetFin {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2) :
    cospecSum v K u w ^ 2
      = omegaC ^ (2 * (natdot (vR v) u % 8))
          * (((RadImFin K).card : ℂ) * ∑ b ∈ zsetFin v K u, qchar v u w b) := by
  rw [cospecSum_qchar, mul_pow, qcharSum_sq_zsetFin v K u w]
  have hsq : (omegaC ^ (natdot (vR v) u % 8)) ^ 2
      = omegaC ^ (2 * (natdot (vR v) u % 8)) := by
    rw [pow_two, ← pow_add]
    exact omega_congr (by omega)
  rw [hsq]

/-- Θ21.8: cospecSum² = 0 ∨ cospecSum² = ω^{2·pc(u&v_low)}·|im|·|rad β|·q_w(b₀)
— физическая форма точной фазы квадрата косплекта (C44). -/
theorem cospecSum_sq_exact {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u) :
    cospecSum v K u w ^ 2 = 0
      ∨ cospecSum v K u w ^ 2
          = omegaC ^ (2 * (natdot (vR v) u % 8))
              * (((RadImFin K).card : ℂ) * ((radBetaFin v K u).card : ℂ)
                * qchar v u w b₀) := by
  have hsq2 : (omegaC ^ (natdot (vR v) u % 8)) ^ 2
      = omegaC ^ (2 * (natdot (vR v) u % 8)) := by
    rw [pow_two, ← pow_add]
    exact omega_congr (by omega)
  rcases qcharSum_sq_exact v K u w b₀ hb₀ with h | h
  · left
    rw [cospecSum_qchar, mul_pow, h, mul_zero]
  · right
    rw [cospecSum_qchar, mul_pow, h, hsq2]
