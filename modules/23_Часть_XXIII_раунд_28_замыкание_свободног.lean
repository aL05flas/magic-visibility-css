/-! ## Часть XXIII: раунд 28 — замыкание свободного бита Br (C46)

Рекурсивное определение фазы гауссовой суммы по гиперплоскостному разбиению.
Для v₁ ≠ 0 в образе V = RadImFin K и координаты i₀ с v₁ i₀ = 1:
U = V ∩ {a | a (m+i₀) = 0}, V = U ⊔ (v₁ + U), и

  S(v,K,u,w) = S(U,w) + q_w(v₁) · S(U, w'),

где w' = w + ε∘v₁ (поглощение знака (−1)^{pc4(a,v₁)} в линейную часть).
Три случая (S(U,w) = 0 / S(U,w') = 0 / оба ≠ 0) дают явную рекурсию для
brownExp mod 8 — тем самым свободный бит Br ↦ Br+4 замкнут формулой от
(v,K,u,w). Валидация: probe28.py (точная арифметика ℤ[ζ₈], 3000 инстансов). -/

section PartXXIII

/-! ### Часть XXIII, блок 0: сдвиг w и поглощение знака -/

/-- Значение произведения в ZMod 2 равно произведению значений (нет переносов). -/
lemma val_mul_zmod2 (a b : ZMod 2) : (a * b).val = a.val * b.val := by
  have ha := ZMod.val_lt (n := 2) a
  have hb := ZMod.val_lt (n := 2) b
  rw [ZMod.val_mul]
  interval_cases a.val <;> interval_cases b.val <;> simp

/-- Сдвиг линейной части: w' i = w i + (vR v i)*(u i)*(v₁ i) — поглощает
множитель ω^{4·pc4(a,v₁)} = (−1)^{pc4(a,v₁)}: q_{w'}(a) = q_w(a)·ω^{4·pc4(a,v₁)}. -/
def wShift {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u v₁ w : Fin r → ZMod 2) :
    Fin r → ZMod 2 :=
  fun i => w i + (vR v i) * (u i) * (v₁ i)

/-- natdot(ε∘v₁) совпадает с pc4: Σ(vR v)ᵢuᵢ(v₁)ᵢaᵢ = pc4(a,v₁). -/
lemma natdot_eps_pc4 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u v₁ a : Fin r → ZMod 2) :
    natdot (fun i => (vR v i) * (u i) * (v₁ i)) a = pc4 v u a v₁ := by
  unfold natdot pc4
  refine Finset.sum_congr rfl fun i _ => ?_
  repeat rw [val_mul_zmod2]
  ring

/-- Следствие для модуля 8: 4·natdot(x+y) ≡ 4·natdot x + 4·natdot y (mod 8)
с любым дополнительным слагаемым. -/
lemma natdot_add_left_mod8 {n : ℕ} (x y a : Fin n → ZMod 2) (C : ℕ) :
    (4 * natdot (x + y) a + C) % 8 = (4 * natdot x a + 4 * natdot y a + C) % 8 := by
  have h := natdot_add_left x y a
  omega

/-- Разщепление ω-степени суммы: ω^((X+Y)%8) = ω^(X%8)·ω^(Y%8). -/
lemma split_pow8 (X Y : ℕ) :
    omegaC ^ ((X + Y) % 8) = omegaC ^ X * omegaC ^ Y := by
  rw [← pow_mod8 (X + Y), pow_add]

/-- Ключевое поглощение: q_{w'}(a) = q_w(a)·ω^{4·pc4(a,v₁)}. -/
lemma qchar_wShift {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u v₁ w a : Fin r → ZMod 2) :
    qchar v u (wShift v u v₁ w) a
      = qchar v u w a * omegaC ^ ((4 * pc4 v u a v₁) % 8) := by
  have hw : wShift v u v₁ w = w + (fun i => (vR v i) * (u i) * (v₁ i)) := by
    funext i
    simp only [wShift, Pi.add_apply]
  unfold qchar
  rw [hw, ← pow_add]
  conv_rhs => rw [pow_mod8]
  refine omega_congr ?_
  have h1 := natdot_add_left_mod8 w (fun i => (vR v i) * (u i) * (v₁ i)) a
    (6 * natdot3 (vR v) a u)
  rw [natdot_eps_pc4] at h1
  omega

/-! ### Часть XXIII, блок 1: гиперплоскостное разбиение образа -/

/-- Ядро координатной проекции: {x | x i = 0}. -/
def coordKer {n : ℕ} (i : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (LinearMap.proj i)

/-- Членство в координатном ядре. -/
lemma mem_coordKer {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    x ∈ coordKer i ↔ x i = 0 := by
  unfold coordKer
  simp only [LinearMap.mem_ker, LinearMap.proj_apply]

/-- Пересечение образа с координатной гиперплоскостью: RadImFin(K ⊓ {x_(m+i)=0})
= {a ∈ RadImFin K | a i = 0}. -/
lemma RadImFin_coordInter {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (i₀ : Fin r) :
    RadImFin (K ⊓ coordKer (Fin.natAdd m i₀))
      = (RadImFin K).filter (fun a => a i₀ = 0) := by
  ext a
  simp only [mem_RadImFin, Finset.mem_filter, Submodule.mem_inf, mem_coordKer,
    vecOf_natAdd]
  constructor
  · rintro ⟨b, hK, hP⟩
    exact ⟨⟨b, hK⟩, hP⟩
  · rintro ⟨⟨b, hK⟩, hP⟩
    exact ⟨b, hK, hP⟩

/-- Сдвиг на v₁ как подстановка (инволюция a ↦ a + v₁). -/
def shiftEquiv {n : ℕ} (v₁ : Fin n → ZMod 2) : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun a := a + v₁
  invFun a := a + v₁
  left_inv a := by show (a + v₁) + v₁ = a; rw [add_assoc, pi_add_self, add_zero]
  right_inv a := by show (a + v₁) + v₁ = a; rw [add_assoc, pi_add_self, add_zero]

/-- Разбиение суммы по образу: V = U ⊔ (v₁ + U) для v₁ ∈ V с v₁ i₀ = 1. -/
lemma qcharSum_split_aux {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1)
    (f : (Fin r → ZMod 2) → ℂ) :
    ∑ a ∈ RadImFin K, f a
      = ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), f a
        + ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), f (a + v₁) := by
  classical
  have hGadd : ∀ a ∈ RadImFin K, ∀ b ∈ RadImFin K, a + b ∈ RadImFin K :=
    fun a ha b hb => radImFin_add_mem K ha hb
  rw [← Finset.sum_filter_add_sum_filter_not (RadImFin K) (fun a => a i₀ = 0)]
  have key : ∑ a ∈ (RadImFin K).filter (fun a => ¬ a i₀ = 0), f a
      = ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), f (a + v₁) := by
    refine Finset.sum_nbij (fun a => a + v₁) (fun a ha => ?_) ?_ ?_ ?_
    · have haV : a ∈ RadImFin K := (Finset.mem_filter.mp ha).1
      have hai : a i₀ ≠ 0 := (Finset.mem_filter.mp ha).2
      rcases zmod2_cases (a i₀) with h0 | h1v
      · exact absurd h0 hai
      · refine Finset.mem_filter.mpr ⟨hGadd a haV v₁ hv₁, ?_⟩
        simp only [Pi.add_apply, h1v, h1]
        decide
    · intro p _ q _ hpq
      exact add_right_cancel hpq
    · intro y hy
      have hyV : y ∈ RadImFin K := (Finset.mem_filter.mp hy).1
      refine ⟨y + v₁, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hGadd y hyV v₁ hv₁, ?_⟩
        show (y + v₁) i₀ ≠ 0
        simp only [Pi.add_apply, (Finset.mem_filter.mp hy).2, h1]
        decide
      · show y + v₁ + v₁ = y
        rw [add_assoc, pi_add_self, add_zero]
    · intro a _
      rw [add_assoc, pi_add_self, add_zero]
  rw [← key]

/-- Θ28.0 (расщепление): S(v,K,u,w) = S(U,w) + q_w(v₁)·S(U,w'), где
U = {a ∈ RadImFin K | a i₀ = 0}, w' = wShift v u v₁ w. -/
theorem qcharSum_split {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1) :
    (∑ a ∈ RadImFin K, qchar v u w a)
      = (∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0), qchar v u w a)
        + qchar v u w v₁
          * ∑ a ∈ (RadImFin K).filter (fun a => a i₀ = 0),
              qchar v u (wShift v u v₁ w) a := by
  classical
  rw [qcharSum_split_aux K v₁ i₀ hv₁ h1 (qchar v u w)]
  have hconv : ∀ a ∈ (RadImFin K).filter (fun a => a i₀ = 0),
      qchar v u w (a + v₁) = qchar v u w v₁ * qchar v u (wShift v u v₁ w) a := by
    intro a _
    have hD : (2 * (natdot3 (vR v) a u + natdot3 (vR v) v₁ u
        - natdot3 (vR v) (a + v₁) u)) % 8 = (4 * pc4 v u a v₁) % 8 := by
      have h := natdot3_add2 (vR v) a v₁ u
      unfold pc4
      omega
    rw [qchar_add_polar v u w a v₁, hD, qchar_wShift v u v₁ w a]
    ring
  rw [Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => hconv a ha)

/-! ### Часть XXIII, блок 2: нормы, база и слой Z -/

/-- |S|² = |im|·|rad β| при S ≠ 0 (из Θ21.MAIN' и Θ22.2). -/
theorem normSq_qcharSum_eq_card {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (b₀ : Fin r → ZMod 2) (hb₀ : b₀ ∈ zsetFin v K u)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    ‖(∑ a ∈ RadImFin K, qchar v u w a)‖ ^ 2
      = ((RadImFin K).card : ℝ) * ((radBetaFin v K u).card : ℝ) := by
  have h2 := qcharSum_sq_exact v K u w b₀ hb₀
  rcases h2 with h0 | h2
  · exact absurd ((sq_eq_zero_iff).mp h0) hS
  · have hnorm : ‖((∑ a ∈ RadImFin K, qchar v u w a) ^ 2 : ℂ)‖
        = ((RadImFin K).card : ℝ) * ((radBetaFin v K u).card : ℝ) := by
      rw [h2, Complex.norm_mul, Complex.norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, norm_qchar]
      ring
    have hpow := Complex.norm_pow (z := (∑ a ∈ RadImFin K, qchar v u w a)) 2
    rw [← hpow]
    exact hnorm

/-- Ноль образа — единственный элемент при |im| = 1. -/
lemma RadImFin_card_one {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (hcard : (RadImFin K).card = 1) :
    ∀ a ∈ RadImFin K, a = 0 := by
  have h0 : (0 : Fin r → ZMod 2) ∈ RadImFin K := by
    rw [mem_RadImFin]
    exact ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩
  rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
  intro a ha
  rw [hx] at ha h0
  have hax : a = x := Finset.mem_singleton.mp ha
  have hx0 : x = 0 := (Finset.mem_singleton.mp h0).symm
  rw [hax, hx0]

/-- Θ28.base: база рекурсии — |im| = 1 ⟹ S = 1 и brownExp ≡ 0 (mod 8). -/
theorem brownExp_base {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0)
    (hcard : (RadImFin K).card = 1) :
    brownExp v K u w hS % 8 = 0 := by
  have h0mem : (0 : Fin r → ZMod 2) ∈ RadImFin K := by
    rw [mem_RadImFin]
    exact ⟨0, by rw [vecOf_00]; exact K.zero_mem⟩
  have hset : RadImFin K = {0} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · exact fun h => RadImFin_card_one K hcard a h
    · intro h
      rw [h]
      exact h0mem
  have hS1 : (∑ a ∈ RadImFin K, qchar v u w a) = 1 := by
    rw [hset]
    simp [qchar_zero]
  have hspec := brownExp_spec v K u w hS
  rw [hS1] at hspec
  have hnorm1 : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  rw [hnorm1] at hspec
  have h1 : ((1 : ℝ) : ℂ) = 1 := by simp
  rw [h1, one_mul] at hspec
  have h2 : omegaC ^ (brownExp v K u w hS) = 1 := hspec.symm
  exact (omega_pow_eq_one_iff _).mp h2

/-- Θ28.1: S ≠ 0 ⟹ q_w ≡ 1 на rad β (контрапозиция Θ19.3). -/
theorem qchar_eq_one_of_rad {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    ∀ x ∈ radBetaFin v K u, qchar v u w x = 1 := by
  intro x hx
  by_contra hne
  exact hS (qcharSum_zero_of_radBeta_ne v K u w ⟨x, hx, hne⟩)

/-! ### Часть XXIII, блок 3: pc4-инфраструктура для радиусов -/

/-- Чётность pc4 по сложению в первом векторном слоте. -/
lemma pc4_add_left_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a b x : Fin r → ZMod 2) :
    pc4 v u (a + b) x % 2 = (pc4 v u a x + pc4 v u b x) % 2 := by
  have h := pc4_add_left v u a b x
  omega

/-- Чётность pc4 по сложению во втором векторном слоте. -/
lemma pc4_add_right_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2) (u a x y : Fin r → ZMod 2) :
    pc4 v u a (x + y) % 2 = (pc4 v u a x + pc4 v u a y) % 2 := by
  rw [pc4_symm v u a (x + y), pc4_add_left_mod2, ← pc4_symm v u x a, ← pc4_symm v u y a]

/-- Θ28.2: при S(U,w) ≠ 0 и S(U,w') ≠ 0: pc4(x, v₁) чётен на rad β(U)
(деление двух единичных значений q). -/
theorem pc4_even_of_rad_both {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hS₁ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)), qchar v u w a) ≠ 0)
    (hS₂ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)),
      qchar v u (wShift v u v₁ w) a) ≠ 0) :
    ∀ x ∈ radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u, pc4 v u x v₁ % 2 = 0 := by
  intro x hx
  have h1x : qchar v u w x = 1 :=
    qchar_eq_one_of_rad v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ x hx
  have h2x : qchar v u (wShift v u v₁ w) x = 1 :=
    qchar_eq_one_of_rad v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂ x hx
  rw [qchar_wShift v u v₁ w x, h1x, one_mul] at h2x
  have h3 : omegaC ^ ((4 * pc4 v u x v₁) % 8) = 1 := h2x
  have h4 := (omega_pow_eq_one_iff _).mp h3
  omega

/-- Двойное разложение pc4 по обоим слотам (mod 2). -/
lemma pc4_add_both_mod2 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (u a b c d : Fin r → ZMod 2) :
    pc4 v u (a + b) (c + d) % 2
      = (pc4 v u a c + pc4 v u a d + pc4 v u b c + pc4 v u b d) % 2 := by
  have h1 := pc4_add_left v u a b (c + d)
  have h2 := pc4_add_right v u a c d
  have h3 := pc4_add_right v u b c d
  omega

/-- Вспомогательное множество T1: кандидаты в R \ U — решение системы
pc4(·,c) ≡ pc4(·,v₁) на U с условием pc4(v₁,c) ≡ pc4(v₁,v₁) (mod 2). -/
def auxT1 {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (Kp : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u v₁ : Fin r → ZMod 2) :
    Finset (Fin r → ZMod 2) :=
  (RadImFin Kp).filter (fun c => (∀ a ∈ RadImFin Kp, (pc4 v u a c + pc4 v u a v₁) % 2 = 0)
    ∧ pc4 v u v₁ c % 2 = pc4 v u v₁ v₁ % 2)

/-- Θ28.3 (мощность радикала при сдвиге): если pc4(x,v₁) чётен на rad β(U),
то |R| = |R'| или |R| = 2|R'|, где U = RadImFin(K ⊓ coordKer), R = rad β(V),
R\' = rad β(U). -/
theorem radBeta_card_split {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u v₁ : Fin r → ZMod 2)
    (i₀ : Fin r) (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1)
    (h4 : ∀ x ∈ radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u,
      pc4 v u x v₁ % 2 = 0) :
    (radBetaFin v K u).card = (radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u).card
      ∨ (radBetaFin v K u).card
          = 2 * (radBetaFin v (K ⊓ coordKer (Fin.natAdd m i₀)) u).card := by
  classical
  set Kp : Submodule (ZMod 2) (Fin (m + r) → ZMod 2) :=
    K ⊓ coordKer (Fin.natAdd m i₀) with hKp
  set U : Finset (Fin r → ZMod 2) := RadImFin Kp with hU
  set R : Finset (Fin r → ZMod 2) := radBetaFin v K u with hR
  set Rp : Finset (Fin r → ZMod 2) := radBetaFin v Kp u with hRp
  set T1 : Finset (Fin r → ZMod 2) := auxT1 v Kp u v₁ with hT1
  have hUeq : RadImFin Kp = (RadImFin K).filter (fun a => a i₀ = 0) :=
    RadImFin_coordInter K i₀
  have hmemU : ∀ a, a ∈ U ↔ a ∈ RadImFin K ∧ a i₀ = 0 := by
    intro a
    rw [hU, hUeq, Finset.mem_filter]
  have hUsub : ∀ a ∈ U, a ∈ RadImFin K := fun a ha => ((hmemU a).mp ha).1
  have haddU : ∀ a ∈ U, ∀ b ∈ U, a + b ∈ U := fun a ha b hb =>
    radImFin_add_mem Kp ha hb
  have hRmem : ∀ {x}, x ∈ R ↔ x ∈ RadImFin K ∧ ∀ a ∈ RadImFin K, pc4 v u a x % 2 = 0 := by
    intro x; exact mem_radBetaFin v K u x
  have hRpmem : ∀ {x}, x ∈ Rp ↔ x ∈ U ∧ ∀ a ∈ U, pc4 v u a x % 2 = 0 := by
    intro x; exact Finset.mem_filter
  -- (1) Rp ⊆ R
  have hsub : Rp ⊆ R := by
    intro x hx
    obtain ⟨hxU, hxcond⟩ := hRpmem.mp hx
    refine hRmem.mpr ⟨hUsub x hxU, fun a ha => ?_⟩
    rcases zmod2_cases (a i₀) with h0 | h1c
    · exact hxcond a ((hmemU a).mpr ⟨ha, h0⟩)
    · have havU : a + v₁ ∈ U := (hmemU (a + v₁)).mpr ⟨radImFin_add_mem K ha hv₁, by
        rw [Pi.add_apply, h1c, h1]; decide⟩
      have h1' := hxcond (a + v₁) havU
      have h2' := h4 x hx
      have h3' : pc4 v u v₁ x % 2 = pc4 v u x v₁ % 2 := by rw [pc4_symm]
      have hpc := pc4_add_left v u (a + v₁) v₁ x
      have haeq : a + v₁ + v₁ = a := by rw [add_assoc, pi_add_self, add_zero]
      rw [haeq] at hpc
      omega
  -- (2) сдвиг элемента T1 лежит в R
  have hmemT1 : ∀ {c}, c ∈ T1 ↔ c ∈ U ∧ (∀ a ∈ U, (pc4 v u a c + pc4 v u a v₁) % 2 = 0)
      ∧ pc4 v u v₁ c % 2 = pc4 v u v₁ v₁ % 2 := by
    intro c; exact Finset.mem_filter
  have hshift_in_R : ∀ c ∈ T1, c + v₁ ∈ R := by
    intro c hc
    obtain ⟨hcU, hc1, hc2⟩ := hmemT1.mp hc
    refine hRmem.mpr ⟨radImFin_add_mem K (hUsub c hcU) hv₁, fun a ha => ?_⟩
    rcases zmod2_cases (a i₀) with h0 | h1c
    · have haU : a ∈ U := (hmemU a).mpr ⟨ha, h0⟩
      have hq := pc4_add_right_mod2 v u a c v₁
      have h1' := hc1 a haU
      omega
    · have haU : a + v₁ ∈ U := (hmemU (a + v₁)).mpr ⟨radImFin_add_mem K ha hv₁, by
        rw [Pi.add_apply, h1c, h1]; decide⟩
      have hq := pc4_add_both_mod2 v u (a + v₁) v₁ c v₁
      have haeq : a + v₁ + v₁ = a := by rw [add_assoc, pi_add_self, add_zero]
      rw [haeq] at hq
      have h1' := hc1 (a + v₁) haU
      have h2' := hc2
      trace_state
      omega
  -- (3) R ⊆ Rp ∪ image
  have hR_in : ∀ x ∈ R, x ∈ Rp ∨ x ∈ T1.image (fun c => c + v₁) := by
    intro x hx
    obtain ⟨hxV, hxcond⟩ := hRmem.mp hx
    rcases zmod2_cases (x i₀) with h0 | h1c
    · left
      exact hRpmem.mpr ⟨(hmemU x).mpr ⟨hxV, h0⟩, fun a ha => hxcond a (hUsub a ha)⟩
    · right
      have hcU : x + v₁ ∈ U := (hmemU (x + v₁)).mpr ⟨radImFin_add_mem K hxV hv₁, by
        rw [Pi.add_apply, h1c, h1]; decide⟩
      refine Finset.mem_image.mpr ⟨x + v₁, ?_, by rw [add_assoc, pi_add_self, add_zero]⟩
      refine hmemT1.mpr ⟨hcU, fun a ha => ?_, ?_⟩
      · have hq := pc4_add_right_mod2 v u a x v₁
        have h1' := hxcond a (hUsub a ha)
        omega
      · have hq := pc4_add_right_mod2 v u v₁ x v₁
        have h1' := hxcond v₁ hv₁
        omega
  -- (4) дизъюнктность
  have hdisj : Disjoint Rp (T1.image (fun c => c + v₁)) := by
    rw [Finset.disjoint_left]
    intro y hy hcon
    obtain ⟨hyU, _⟩ := hRpmem.mp hy
    have hy0 : y i₀ = 0 := ((hmemU y).mp hyU).2
    obtain ⟨c, hc, hyeq⟩ := Finset.mem_image.mp hcon
    obtain ⟨hcU, _, _⟩ := hmemT1.mp hc
    have hy1 : y i₀ = 1 := by
      rw [← hyeq, Pi.add_apply, ((hmemU c).mp hcU).2, h1]
      decide
    rw [hy0] at hy1
    exact zero_ne_one hy1
  -- (5) мощность образа T1
  have himgcard : (T1.image (fun c => c + v₁)).card = 0
      ∨ (T1.image (fun c => c + v₁)).card = Rp.card := by
    rcases eq_or_ne T1 ∅ with h0 | h0
    · left
      rw [h0]
      simp
    · right
      obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨hc₀U, hc₀1, hc₀2⟩ := hmemT1.mp hc₀
      have hsub1 : T1 ⊆ Rp.image (fun r => c₀ + r) := by
        intro c hc
        obtain ⟨hcU, hc1, hc2⟩ := hmemT1.mp hc
        refine Finset.mem_image.mpr ⟨c + c₀, ?_, by
          rw [← add_assoc, add_comm c₀ c, add_assoc, pi_add_self, add_zero]⟩
        refine hRpmem.mpr ⟨haddU c hcU c₀ hc₀U, fun a ha => ?_⟩
        have hq := pc4_add_right_mod2 v u a c c₀
        have h1' := hc1 a ha
        have h2' := hc₀1 a ha
        omega
      have hsup1 : Rp.image (fun r => c₀ + r) ⊆ T1 := by
        intro y hy
        obtain ⟨r, hr, hyeq⟩ := Finset.mem_image.mp hy
        subst hyeq
        obtain ⟨hrU, hrcond⟩ := hRpmem.mp hr
        refine hmemT1.mpr ⟨haddU c₀ hc₀U r hrU, fun a ha => ?_, ?_⟩
        · have hq := pc4_add_right_mod2 v u a c₀ r
          have h1' := hc₀1 a ha
          have h2' := hrcond a ha
          omega
        · have hq := pc4_add_right_mod2 v u v₁ c₀ r
          have h2' : pc4 v u v₁ r % 2 = pc4 v u r v₁ % 2 := by rw [pc4_symm]
          have h3' := h4 r hr
          omega
      have heq : T1 = Rp.image (fun r => c₀ + r) :=
        Finset.ext fun x => ⟨fun h => hsub1 h, fun h => hsup1 h⟩
      have himg : T1.image (fun c => c + v₁)
          = Rp.image (fun r => c₀ + r + v₁) := by
        rw [heq, Finset.image_image]
        rfl
      rw [himg]
      exact Finset.card_image_of_injective _ (fun p q hpq => by
        rw [add_assoc, add_assoc] at hpq
        exact add_right_cancel (add_left_cancel hpq))
  -- (6) финал
  have hcardEq : R.card = Rp.card + (T1.image (fun c => c + v₁)).card := by
    have hunion : R = Rp ∪ T1.image (fun c => c + v₁) := by
      ext x
      constructor
      · intro h
        rcases hR_in x h with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ h2
      · intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hsub h1
        · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h2
          rw [← heq]
          exact hshift_in_R c hc
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rcases himgcard with h0 | h0
  · rw [hcardEq, h0]
    omega
  · rw [hcardEq, h0]
    omega

/-! ### Часть XXIII, блок 4: комплексные хелперы для фазы -/

/-- Свёртка sqrt2: (√2)·((√2/2)·z) = z. -/
lemma sqrt2_mul_halffactor (z : ℂ) :
    (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2) * z) = z := by
  have h2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 / 2)) = 1 := by
    have hrr : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
      rw [← Complex.ofReal_mul]
      have h5 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 :=
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [h5]
      norm_num
    field_simp
    rw [pow_two, hrr]
  rw [← mul_assoc, h2, one_mul]

/-- Явный вид ω = (√2/2)(1 + i). -/
lemma omegaC_eq_sqrt2 : omegaC = (Real.sqrt 2 / 2) * (1 + Complex.I) := by
  unfold omegaC
  rw [Complex.exp_mul_I]
  have h1 : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by norm_num
  rw [h1]
  have h2 : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have h3 : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [h2, h3]
  push_cast
  ring

/-- ω³ = -(√2/2)(1 - i). -/
lemma omegaC_cubed_eq : omegaC ^ 3 = -(Real.sqrt 2 / 2) * (1 - Complex.I) := by
  have h3 : omegaC ^ 3 = omegaC ^ 2 * omegaC := by rw [pow_succ]
  have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  rw [h3, omega_sq_I, omegaC_eq_sqrt2]
  calc Complex.I * (Real.sqrt 2 / 2 * (1 + Complex.I))
      = Complex.I * (Real.sqrt 2 / 2) + (Complex.I * Complex.I) * (Real.sqrt 2 / 2) := by ring
    _ = -(Real.sqrt 2 / 2) * (1 - Complex.I) := by rw [hI2]; ring

/-- ω⁷ = (√2/2)(1 - i). -/
lemma omegaC_seven_eq : omegaC ^ 7 = (Real.sqrt 2 / 2) * (1 - Complex.I) := by
  have h7 : omegaC ^ 7 = omegaC ^ 4 * omegaC ^ 3 := by
    rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add]
  rw [h7, omega4, omegaC_cubed_eq]
  ring

/-- |1 + i| = √2. -/
lemma norm_one_add_I : ‖((1 : ℂ) + Complex.I)‖ = Real.sqrt 2 := by
  have h : Complex.normSq ((1 : ℂ) + Complex.I) = (2 : ℝ) := by
    have hI : (starRingEnd ℂ) (Complex.I) = -Complex.I := Complex.conj_I
    have h1 : ((1 : ℂ) + Complex.I) * (starRingEnd ℂ) ((1 : ℂ) + Complex.I) = 2 := by
      rw [map_add, hI, map_one]
      have h2 : (1 + Complex.I) * (1 + -Complex.I) = 1 - Complex.I * Complex.I := by ring
      rw [h2, Complex.I_mul_I]
      norm_num
    have h2 := Complex.mul_conj ((1 : ℂ) + Complex.I)
    rw [h1] at h2
    exact (Complex.ofReal_inj.mp h2).symm
  have h3 : ‖((1 : ℂ) + Complex.I)‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact h
  have h4 : 0 ≤ ‖((1 : ℂ) + Complex.I)‖ := norm_nonneg _
  calc ‖((1 : ℂ) + Complex.I)‖
      = Real.sqrt (‖((1 : ℂ) + Complex.I)‖ ^ 2) := (Real.sqrt_sq h4).symm
    _ = Real.sqrt 2 := by rw [h3]

/-- |1 - i| = √2. -/
lemma norm_one_sub_I : ‖((1 : ℂ) - Complex.I)‖ = Real.sqrt 2 := by
  have h : Complex.normSq ((1 : ℂ) - Complex.I) = (2 : ℝ) := by
    have hI : (starRingEnd ℂ) (Complex.I) = -Complex.I := Complex.conj_I
    have h1 : ((1 : ℂ) - Complex.I) * (starRingEnd ℂ) ((1 : ℂ) - Complex.I) = 2 := by
      rw [map_sub, hI, map_one]
      have h2 : (1 - Complex.I) * (1 - -Complex.I) = 1 - Complex.I * Complex.I := by ring
      rw [h2, Complex.I_mul_I]
      norm_num
    have h2 := Complex.mul_conj ((1 : ℂ) - Complex.I)
    rw [h1] at h2
    exact (Complex.ofReal_inj.mp h2).symm
  have h3 : ‖((1 : ℂ) - Complex.I)‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact h
  have h4 : 0 ≤ ‖((1 : ℂ) - Complex.I)‖ := norm_nonneg _
  calc ‖((1 : ℂ) - Complex.I)‖
      = Real.sqrt (‖((1 : ℂ) - Complex.I)‖ ^ 2) := (Real.sqrt_sq h4).symm
    _ = Real.sqrt 2 := by rw [h3]

/-- 1 + ω² = √2·ω. -/
lemma one_add_omega_sq : (1 : ℂ) + omegaC ^ 2 = Real.sqrt 2 * omegaC := by
  rw [omega_sq_I, omegaC_eq_sqrt2]
  exact (sqrt2_mul_halffactor (1 + Complex.I)).symm

/-- 1 - ω⁶·(−1) — форма 1 + (−i) = 1 − i. -/
lemma one_add_neg_I : (1 : ℂ) + -Complex.I = 1 - Complex.I := by ring

/-- 1 + ω⁶ = √2·ω⁷. -/
lemma one_add_omega_six : (1 : ℂ) + omegaC ^ 6 = Real.sqrt 2 * omegaC ^ 7 := by
  rw [omega_pow_six, omegaC_seven_eq, one_add_neg_I]
  exact (sqrt2_mul_halffactor (1 - Complex.I)).symm

/-- |ω^k| = 1. -/
lemma norm_omegaC_pow (k : ℕ) : ‖(omegaC ^ k : ℂ)‖ = 1 := by
  have h1 : omegaC ^ k * (starRingEnd ℂ) (omegaC ^ k) = 1 := omega_gabs k
  have h2 : Complex.normSq (omegaC ^ k) = (1 : ℝ) := Complex.ofReal_inj.mp (by
    rw [← Complex.mul_conj]; exact h1)
  have h3 : ‖(omegaC ^ k : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm]; exact h2
  have h4 : 0 ≤ ‖(omegaC ^ k : ℂ)‖ := norm_nonneg _
  rcases sq_eq_one_iff.mp h3 with h6 | h6
  · exact h6
  · linarith

/-- Z-слой непуст при S ≠ 0. -/
lemma zsetFin_nonempty {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) :
    zsetFin v K u ≠ ∅ := by
  intro hcon
  have h2 := qcharSum_sq_zsetFin v K u w
  rw [hcon, Finset.sum_empty, mul_zero] at h2
  exact hS ((sq_eq_zero_iff).mp h2)

/-! ### Часть XXIII, блок 5: рекурсивная формула для brownExp (замыкание свободного бита) -/

/-- Сопряжение от деления на 2 (в ℂ). -/
lemma conj_div2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ) / 2) = (Real.sqrt 2 / 2) := by
  have h : ((Real.sqrt 2 : ℂ) / 2) = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
    rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]
    push_cast
    field_simp
  rw [h, Complex.conj_ofReal]

/-- Сопряжение ω. -/
lemma conj_omegaC : (starRingEnd ℂ) omegaC = (Real.sqrt 2 / 2) * (1 - Complex.I) := by
  rw [omegaC_eq_sqrt2, map_mul, conj_div2, map_add, map_one, Complex.conj_I]
  ring

/-- Ключевое тождество: (1+z)(1+conj z) = 2 + (z + conj z) при |z| = 1. -/
lemma mulConj_one_add (z c : ℂ) (hz : z * (starRingEnd ℂ) z = 1)
    (hp : z + (starRingEnd ℂ) z = c) :
    (1 + z) * (starRingEnd ℂ) (1 + z) = 2 + c := by
  have h1 : (1 + z) * (starRingEnd ℂ) (1 + z)
      = 1 + z + (starRingEnd ℂ) z + z * (starRingEnd ℂ) z := by
    rw [map_add, map_one]; ring
  linear_combination (norm := ring_nf) (h1 + hz + hp)

/-- Норма из mulConj-тождества. -/
lemma normSq_of_mulConj (z : ℂ) (V : ℝ) (h1 : z * (starRingEnd ℂ) z = (V : ℂ)) :
    Complex.normSq z = V := by
  have h2 := Complex.mul_conj z
  rw [h1] at h2
  exact (Complex.ofReal_inj.mp h2).symm

/-- Пары ω^k + conj(ω^k) для k = 0..7. -/
lemma pair_omega0 : omegaC ^ 0 + (starRingEnd ℂ) (omegaC ^ 0) = (2 : ℂ) := by
  rw [pow_zero, map_one]; norm_num

lemma pair_omega1 : omegaC + (starRingEnd ℂ) omegaC = (Real.sqrt 2 : ℂ) := by
  rw [conj_omegaC, omegaC_eq_sqrt2]; ring

lemma pair_omega2 : omegaC ^ 2 + (starRingEnd ℂ) (omegaC ^ 2) = 0 := by
  rw [omega_sq_I, Complex.conj_I]; ring

lemma pair_omega3 : omegaC ^ 3 + (starRingEnd ℂ) (omegaC ^ 3) = -(Real.sqrt 2 : ℂ) := by
  have hc : (starRingEnd ℂ) (-(Real.sqrt 2 / 2) * (1 - Complex.I))
      = -(Real.sqrt 2 / 2) * (1 + Complex.I) := by
    rw [map_mul, map_neg, conj_div2, map_sub, map_one, Complex.conj_I]
    ring
  rw [omegaC_cubed_eq, hc]; ring

lemma pair_omega4 : omegaC ^ 4 + (starRingEnd ℂ) (omegaC ^ 4) = (-2 : ℂ) := by
  rw [omega4, map_neg, map_one]; norm_num

lemma pair_omega5 : omegaC ^ 5 + (starRingEnd ℂ) (omegaC ^ 5) = -(Real.sqrt 2 : ℂ) := by
  have h5 : omegaC ^ 5 = -omegaC := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, pow_one, omega4]
    ring
  rw [h5, map_neg, conj_omegaC, omegaC_eq_sqrt2]
  ring

lemma pair_omega6 : omegaC ^ 6 + (starRingEnd ℂ) (omegaC ^ 6) = 0 := by
  rw [omega_pow_six, map_neg, Complex.conj_I]; ring

lemma pair_omega7 : omegaC ^ 7 + (starRingEnd ℂ) (omegaC ^ 7) = (Real.sqrt 2 : ℂ) := by
  have hc : (starRingEnd ℂ) ((Real.sqrt 2 / 2) * (1 - Complex.I))
      = (Real.sqrt 2 / 2) * (1 + Complex.I) := by
    rw [map_mul, conj_div2, map_sub, map_one, Complex.conj_I]
    ring
  rw [omegaC_seven_eq, hc]; ring

/-- |1 + ω^k|² для k = 0..7 (в форме normSq). -/
lemma nrm1_omega0 : Complex.normSq ((1 : ℂ) + omegaC ^ 0) = 4 := by
  have h1 : ((1 : ℂ) + omegaC ^ 0) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 0)
      = ((4 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 0) (pair_omega0)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega1 : Complex.normSq ((1 : ℂ) + omegaC ^ 1) = 2 + Real.sqrt 2 := by
  have hp : omegaC ^ 1 + (starRingEnd ℂ) (omegaC ^ 1) = (Real.sqrt 2 : ℂ) := by
    rw [pow_one, pair_omega1]
  have h1 : ((1 : ℂ) + omegaC ^ 1) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 1)
      = ((2 + Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 1) hp]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega2 : Complex.normSq ((1 : ℂ) + omegaC ^ 2) = 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 2) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 2)
      = ((2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 2) (pair_omega2)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega3 : Complex.normSq ((1 : ℂ) + omegaC ^ 3) = 2 - Real.sqrt 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 3) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 3)
      = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 3) (pair_omega3)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega4 : Complex.normSq ((1 : ℂ) + omegaC ^ 4) = 0 := by
  have h1 : ((1 : ℂ) + omegaC ^ 4) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 4)
      = ((0 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 4) (pair_omega4)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega5 : Complex.normSq ((1 : ℂ) + omegaC ^ 5) = 2 - Real.sqrt 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 5) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 5)
      = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 5) (pair_omega5)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega6 : Complex.normSq ((1 : ℂ) + omegaC ^ 6) = 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 6) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 6)
      = ((2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 6) (pair_omega6)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

lemma nrm1_omega7 : Complex.normSq ((1 : ℂ) + omegaC ^ 7) = 2 + Real.sqrt 2 := by
  have h1 : ((1 : ℂ) + omegaC ^ 7) * (starRingEnd ℂ) ((1 : ℂ) + omegaC ^ 7)
      = ((2 + Real.sqrt 2 : ℝ) : ℂ) := by
    rw [mulConj_one_add _ _ (omega_gabs 7) (pair_omega7)]
    push_cast; ring
  exact normSq_of_mulConj _ _ h1

/-- Из равенства квадратов неотрицательных вещественных чисел — равенство. -/
lemma eq_of_sq_eq_sq_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by
    have h2 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [h2, h, sub_self]
  rcases mul_eq_zero.mp h1 with h' | h'
  · linarith
  · linarith

/-- Определение фазы: если S = |S|·ω^k, то Br ≡ k (mod 8). -/
lemma brownExp_eq_of_phase {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0) {k : ℕ}
    (h : (∑ a ∈ RadImFin K, qchar v u w a)
      = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) * omegaC ^ k) :
    brownExp v K u w hS % 8 = k % 8 := by
  have hspec := brownExp_spec v K u w hS
  have hne : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hS)
  have heq : (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ)
      * omegaC ^ (brownExp v K u w hS) = (↑‖(∑ a ∈ RadImFin K, qchar v u w a)‖ : ℂ) * omegaC ^ k :=
    (h.symm.trans hspec).symm
  exact omega_pow_inj (mul_left_cancel₀ hne heq)

/-- Расщепление суммы в форме K⊓coordKer. -/
lemma qcharSum_split_Kp {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1) :
    (∑ a ∈ RadImFin K, qchar v u w a)
      = (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)), qchar v u w a)
        + qchar v u w v₁
          * ∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)),
              qchar v u (wShift v u v₁ w) a := by
  have h := qcharSum_split v K u w v₁ i₀ hv₁ h1
  rw [← RadImFin_coordInter K i₀] at h
  exact h

/-- Мощность: |V| = 2·|U| (сдвиг на v₁ биективен на дополнении). -/
lemma cardRad_split2 {m r : ℕ} (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2))
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r)
    (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1) :
    (RadImFin K).card = 2 * (RadImFin (K ⊓ coordKer (Fin.natAdd m i₀))).card := by
  have h := qcharSum_split_aux K v₁ i₀ hv₁ h1 (fun _ => (1 : ℂ))
  rw [← RadImFin_coordInter K i₀] at h
  simp at h
  have h2 : ((RadImFin K).card : ℂ)
      = ((2 * (RadImFin (K ⊓ coordKer (Fin.natAdd m i₀))).card : ℕ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact Nat.cast_injective h2

set_option maxHeartbeats 2000000 in
/-- Θ28.4 (главная теорема замыкания): при S ≠ 0, S₁ ≠ 0, S₂ ≠ 0 — рекурсивная
формула для brownExp: δ' = (e(v₁) + B₂ + 7·B₁) mod 8 ∈ {0, 2, 6}, причём
δ' = 0 ⟹ Br ≡ B₁; δ' = 2 ⟹ Br ≡ B₁ + 1; δ' = 6 ⟹ Br ≡ B₁ + 7 (mod 8). -/
theorem brownExp_split_both {m r : ℕ} (v : Fin (m + r) → ZMod 2)
    (K : Submodule (ZMod 2) (Fin (m + r) → ZMod 2)) (u w : Fin r → ZMod 2)
    (v₁ : Fin r → ZMod 2) (i₀ : Fin r) (hv₁ : v₁ ∈ RadImFin K) (h1 : v₁ i₀ = 1)
    (hS : (∑ a ∈ RadImFin K, qchar v u w a) ≠ 0)
    (hS₁ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)), qchar v u w a) ≠ 0)
    (hS₂ : (∑ a ∈ RadImFin (K ⊓ coordKer (Fin.natAdd m i₀)),
      qchar v u (wShift v u v₁ w) a) ≠ 0) :
    ((4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8
        + brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂
        + 7 * brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁) % 8 = 0
      ∧ brownExp v K u w hS % 8
          = brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ % 8
    ∨ ((4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8
        + brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂
        + 7 * brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁) % 8 = 2
      ∧ brownExp v K u w hS % 8
          = (brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ + 1) % 8
    ∨ ((4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8
        + brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u (wShift v u v₁ w) hS₂
        + 7 * brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁) % 8 = 6
      ∧ brownExp v K u w hS % 8
          = (brownExp v (K ⊓ coordKer (Fin.natAdd m i₀)) u w hS₁ + 7) % 8 := by
  classical
  set Kp := K ⊓ coordKer (Fin.natAdd m i₀) with hKp
  set w' := wShift v u v₁ w with hw'
  set S := ∑ a ∈ RadImFin K, qchar v u w a with hSdef
  set S1 := ∑ a ∈ RadImFin Kp, qchar v u w a with hS1def
  set S2 := ∑ a ∈ RadImFin Kp, qchar v u w' a with hS2def
  set e₁ := (4 * natdot w v₁ + 6 * natdot3 (vR v) v₁ u) % 8 with he1
  set B₁ := brownExp v Kp u w hS₁ with hB₁
  set B₂ := brownExp v Kp u w' hS₂ with hB₂
  set δ := e₁ + B₂ + 7 * B₁ with hδ
  have hsp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hnormne1 : ‖S1‖ ≠ 0 := norm_ne_zero_iff.mpr hS₁
  have hspec1 := brownExp_spec v Kp u w hS₁
  have hspec2 := brownExp_spec v Kp u w' hS₂
  rw [← hS1def, ← hB₁] at hspec1
  rw [← hS2def, ← hB₂] at hspec2
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr (zsetFin_nonempty v Kp u w hS₁)
  have hsq1 := normSq_qcharSum_eq_card v Kp u w b₀ hb₀ hS₁
  have hsq2 := normSq_qcharSum_eq_card v Kp u w' b₀ hb₀ hS₂
  obtain ⟨b₀', hb₀'⟩ := Finset.nonempty_iff_ne_empty.mpr (zsetFin_nonempty v K u w hS)
  have hsqS := normSq_qcharSum_eq_card v K u w b₀' hb₀' hS
  have h4 := pc4_even_of_rad_both v K u w v₁ i₀ hS₁ hS₂
  have hrad := radBeta_card_split v K u v₁ i₀ hv₁ h1 h4
  have hcard := cardRad_split2 K v₁ i₀ hv₁ h1
  have hnorm12 : ‖S1‖ = ‖S2‖ :=
    eq_of_sq_eq_sq_pos (norm_nonneg _) (norm_nonneg _) (by rw [hsq1, hsq2])
  have hqe : qchar v u w v₁ = omegaC ^ e₁ := by rw [he1]; rfl
  have key : omegaC ^ B₁ * omegaC ^ δ = omegaC ^ (e₁ + B₂) := by
    have h81 : omegaC ^ B₁ * omegaC ^ (7 * B₁) = 1 := by
      rw [← pow_add, show B₁ + 7 * B₁ = 8 * B₁ from by omega, pow_mul,
        show omegaC ^ 8 = 1 from by
          have h8 := pow_mod8 8
          simp at h8
          exact h8, one_pow]
    calc omegaC ^ B₁ * omegaC ^ δ
        = omegaC ^ B₁ * omegaC ^ (e₁ + B₂ + 7 * B₁) := by rw [hδ]
      _ = omegaC ^ B₁ * (omegaC ^ (e₁ + B₂) * omegaC ^ (7 * B₁)) := by rw [pow_add]
      _ = (omegaC ^ B₁ * omegaC ^ (7 * B₁)) * omegaC ^ (e₁ + B₂) := by ring
      _ = 1 * omegaC ^ (e₁ + B₂) := by rw [h81]
      _ = omegaC ^ (e₁ + B₂) := by ring
  have key2 : omegaC ^ e₁ * omegaC ^ B₂ = omegaC ^ (e₁ + B₂) := (pow_add _ _ _).symm
  have hsplit := qcharSum_split_Kp v K u w v₁ i₀ hv₁ h1
  rw [← hSdef, ← hS1def, ← hS2def] at hsplit
  have hspec2' : S2 = (↑‖S1‖ : ℂ) * omegaC ^ B₂ := by rw [hspec2, ← hnorm12]
  have hdecomp : S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := by
    calc S = S1 + qchar v u w v₁ * S2 := hsplit
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ + omegaC ^ e₁ * ((↑‖S1‖ : ℂ) * omegaC ^ B₂) := by
            conv_lhs => rw [hspec1, hqe, hspec2']
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ + (↑‖S1‖ : ℂ) * (omegaC ^ e₁ * omegaC ^ B₂) := by ring
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ + (↑‖S1‖ : ℂ) * omegaC ^ (e₁ + B₂) := by rw [key2]
      _ = (↑‖S1‖ : ℂ) * (omegaC ^ B₁ + omegaC ^ (e₁ + B₂)) := by rw [← mul_add]
      _ = (↑‖S1‖ : ℂ) * (omegaC ^ B₁ + omegaC ^ B₁ * omegaC ^ δ) := by rw [← key]
      _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := by ring
  have hno : Complex.normSq (omegaC ^ B₁) = 1 := by
    have h2 : ‖(omegaC ^ B₁ : ℂ)‖ ^ 2 = (1 : ℝ) := by rw [norm_omegaC_pow]; norm_num
    rw [← Complex.sq_norm]
    exact h2
  have hnormS : ‖S‖ ^ 2 = ‖S1‖ ^ 2 * Complex.normSq (1 + omegaC ^ δ) := by
    have h1c : ‖S‖ ^ 2 = Complex.normSq S := Complex.sq_norm S
    rw [h1c, hdecomp, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      hno, mul_one]
    ring
  have hprod : Complex.normSq (1 + omegaC ^ δ)
      * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
      = (↑(RadImFin K).card : ℝ) * (↑(radBetaFin v K u).card : ℝ) := by
    calc Complex.normSq (1 + omegaC ^ δ) * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
        = Complex.normSq (1 + omegaC ^ δ) * ‖∑ a ∈ RadImFin Kp, qchar v u w a‖ ^ 2 := by
          rw [← hsq1]
      _ = ‖∑ a ∈ RadImFin Kp, qchar v u w a‖ ^ 2 * Complex.normSq (1 + omegaC ^ δ) := by ring
      _ = ‖∑ a ∈ RadImFin K, qchar v u w a‖ ^ 2 := hnormS.symm
      _ = (↑(RadImFin K).card : ℝ) * (↑(radBetaFin v K u).card : ℝ) := hsqS
  have hAne : ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ)) ≠ 0 := by
    rw [← hsq1]
    exact ne_of_gt (sq_pos_iff.mpr hnormne1)
  have hb := Nat.mod_lt δ (show (0 : ℕ) < 8 by norm_num)
  rcases hrad with hr | hr
  · have hX2 : Complex.normSq (1 + omegaC ^ δ) = 2 := by
      rw [hr] at hprod
      rw [hcard] at hprod
      push_cast at hprod
      have h2 : Complex.normSq (1 + omegaC ^ δ)
          * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
          = 2 * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ)) := by
        rw [hprod]; ring
      exact mul_right_cancel₀ hAne h2
    have hcase : δ % 8 = 0 ∨ δ % 8 = 1 ∨ δ % 8 = 2 ∨ δ % 8 = 3
      ∨ δ % 8 = 4 ∨ δ % 8 = 5 ∨ δ % 8 = 6 ∨ δ % 8 = 7 := by omega
    rcases hcase with hj | hj | hj | hj | hj | hj | hj | hj
    · rw [pow_mod8, hj, nrm1_omega0] at hX2; norm_num at hX2
    · rw [pow_mod8, hj, nrm1_omega1] at hX2; linarith
    · have hOne : (1 : ℂ) + omegaC ^ δ = Real.sqrt 2 * omegaC := by
        rw [pow_mod8, hj, one_add_omega_sq]
      have hSh : S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 1) := by
        calc S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := hdecomp
          _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (Real.sqrt 2 * omegaC) := by rw [hOne]
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * (omegaC ^ B₁ * omegaC) := by ring
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 1) := by
                rw [show omegaC ^ B₁ * omegaC = omegaC ^ (B₁ + 1) from
                  (pow_succ omegaC B₁).symm]
      have hns : ‖S‖ ^ 2 = (Real.sqrt 2 * ‖S1‖) ^ 2 := by
        rw [hnormS, hX2]
        have h2 : (Real.sqrt 2 * ‖S1‖ : ℝ) ^ 2 = 2 * ‖S1‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [h2]; ring
      have hmag : ‖S‖ = Real.sqrt 2 * ‖S1‖ :=
        eq_of_sq_eq_sq_pos (norm_nonneg _)
          (by apply mul_nonneg; exact Real.sqrt_nonneg 2; exact norm_nonneg _) hns
      have hcast : ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) = (↑‖S‖ : ℂ) := by
        rw [hmag]; push_cast; ring
      have hfinal : S = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 1) := by
        calc S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 1) := hSh
          _ = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 1) := by rw [hcast]
      exact Or.inr (Or.inl ⟨hj, brownExp_eq_of_phase v K u w hS hfinal⟩)
    · rw [pow_mod8, hj, nrm1_omega3] at hX2; linarith
    · rw [pow_mod8, hj, nrm1_omega4] at hnormS
      rw [mul_zero] at hnormS
      exact (hS (norm_eq_zero.mp (by rw [← sq_eq_zero_iff]; exact hnormS))).elim
    · rw [pow_mod8, hj, nrm1_omega5] at hX2; linarith
    · have hOne : (1 : ℂ) + omegaC ^ δ = Real.sqrt 2 * omegaC ^ 7 := by
        rw [pow_mod8, hj, one_add_omega_six]
      have hSh : S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 7) := by
        calc S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := hdecomp
          _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (Real.sqrt 2 * omegaC ^ 7) := by rw [hOne]
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * (omegaC ^ B₁ * omegaC ^ 7) := by ring
          _ = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 7) := by
                rw [show omegaC ^ B₁ * omegaC ^ 7 = omegaC ^ (B₁ + 7) from
                  (pow_add omegaC B₁ 7).symm]
      have hns : ‖S‖ ^ 2 = (Real.sqrt 2 * ‖S1‖) ^ 2 := by
        rw [hnormS, hX2]
        have h2 : (Real.sqrt 2 * ‖S1‖ : ℝ) ^ 2 = 2 * ‖S1‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [h2]; ring
      have hmag : ‖S‖ = Real.sqrt 2 * ‖S1‖ :=
        eq_of_sq_eq_sq_pos (norm_nonneg _)
          (by apply mul_nonneg; exact Real.sqrt_nonneg 2; exact norm_nonneg _) hns
      have hcast : ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) = (↑‖S‖ : ℂ) := by
        rw [hmag]; push_cast; ring
      have hfinal : S = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 7) := by
        calc S = ((↑‖S1‖ : ℂ) * (Real.sqrt 2 : ℂ)) * omegaC ^ (B₁ + 7) := hSh
          _ = (↑‖S‖ : ℂ) * omegaC ^ (B₁ + 7) := by rw [hcast]
      exact Or.inr (Or.inr ⟨hj, brownExp_eq_of_phase v K u w hS hfinal⟩)
    · rw [pow_mod8, hj, nrm1_omega7] at hX2; linarith
  · have hX4 : Complex.normSq (1 + omegaC ^ δ) = 4 := by
      rw [hr] at hprod
      rw [hcard] at hprod
      push_cast at hprod
      have h2 : Complex.normSq (1 + omegaC ^ δ)
          * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ))
          = 4 * ((↑(RadImFin Kp).card : ℝ) * (↑(radBetaFin v Kp u).card : ℝ)) := by
        rw [hprod]; ring
      exact mul_right_cancel₀ hAne h2
    have hcase : δ % 8 = 0 ∨ δ % 8 = 1 ∨ δ % 8 = 2 ∨ δ % 8 = 3
      ∨ δ % 8 = 4 ∨ δ % 8 = 5 ∨ δ % 8 = 6 ∨ δ % 8 = 7 := by omega
    rcases hcase with hj | hj | hj | hj | hj | hj | hj | hj
    · have hOne : (1 : ℂ) + omegaC ^ δ = 2 := by
        rw [pow_mod8, hj, pow_zero]; norm_num
      have hSh : S = ((2 : ℂ) * (↑‖S1‖ : ℂ)) * omegaC ^ B₁ := by
        calc S = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * (1 + omegaC ^ δ) := hdecomp
          _ = (↑‖S1‖ : ℂ) * omegaC ^ B₁ * 2 := by rw [hOne]
          _ = ((2 : ℂ) * (↑‖S1‖ : ℂ)) * omegaC ^ B₁ := by ring
      have hns : ‖S‖ ^ 2 = (2 * ‖S1‖) ^ 2 := by
        rw [hnormS, hX4]
        have h2 : (2 * ‖S1‖ : ℝ) ^ 2 = 4 * ‖S1‖ ^ 2 := by rw [mul_pow]; ring
        rw [h2]; ring
      have hmag : ‖S‖ = 2 * ‖S1‖ :=
        eq_of_sq_eq_sq_pos (norm_nonneg _)
          (by apply mul_nonneg; norm_num; exact norm_nonneg _) hns
      have hcast : ((2 : ℂ) * (↑‖S1‖ : ℂ)) = (↑‖S‖ : ℂ) := by
        rw [hmag]; push_cast; ring
      have hfinal : S = (↑‖S‖ : ℂ) * omegaC ^ B₁ := by
        calc S = ((2 : ℂ) * (↑‖S1‖ : ℂ)) * omegaC ^ B₁ := hSh
          _ = (↑‖S‖ : ℂ) * omegaC ^ B₁ := by rw [hcast]
      exact Or.inl ⟨hj, brownExp_eq_of_phase v K u w hS hfinal⟩
    · rw [pow_mod8, hj, nrm1_omega1] at hX4; linarith
    · rw [pow_mod8, hj, nrm1_omega2] at hX4; norm_num at hX4
    · rw [pow_mod8, hj, nrm1_omega3] at hX4; linarith
    · rw [pow_mod8, hj, nrm1_omega4] at hnormS
      rw [mul_zero] at hnormS
      exact (hS (norm_eq_zero.mp (by rw [← sq_eq_zero_iff]; exact hnormS))).elim
    · rw [pow_mod8, hj, nrm1_omega5] at hX4; linarith
    · rw [pow_mod8, hj, nrm1_omega6] at hX4; norm_num at hX4
    · rw [pow_mod8, hj, nrm1_omega7] at hX4; linarith

end PartXXIII
