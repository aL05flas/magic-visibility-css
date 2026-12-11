# LEAN_GUIDE.md — постоянный справочник по Lean/Mathlib для проекта magic-css

Назначение: не переоткрывать каждый раунд имена лемм Mathlib, ловушки окружения,
паттерны доказательств и конвенции репозитория. Дополнять по ходу раундов.

---

## 1. Окружение и процесс проверки

* Lean 4 + Mathlib 4.36.0. Единственный инструмент проверки — AXLE (удалённый чекер).
* Цикл проверки (требование: `okay: True`, 0 errors, 0 warnings):

```bash
cd /workspace/github__aL05flas__magic-css && timeout 570 python3 -c "
import axle
d = axle.check(open('xv_probe.lean').read())
print('okay:', d['okay'])
for m in d['lean_messages']['errors']: print('ERR:', str(m)[:500])
for m in d['lean_messages']['warnings']: print('WARN:', str(m)[:300])
"
```

* Рабочий процесс новых частей: зонд `xN_probe.lean` (копия deps + новый блок) → AXLE-итерации
  до 0/0/0 → интеграция в `physical.lean` (заголовки `/-! ### Часть N, блок k: ... -/`,
  локальные копии существующих лемм physical.lean при интеграции удалить) → полный AXLE на
  physical.lean → доки (REPORT_ROUNDN, CLAIMS, README, HANDOFF) → коммит на main, push.
* Зонд-файлы (`probe*.lean`, `x*_deps.lean`, `x*_probe.lean`, `test18.lean`) остаются untracked.
* Локальных исходников Mathlib в песочнице нет — имена проверяются только через AXLE
  (метод проб). Проверенные имена собраны в §3.
* **Быстрая проверка имён — batch-`#check`-зонд:** не доверять памяти — нужные имена/сигнатуры
  прогонять пачкой одним AXLE-вызовом: файл-зонд = копия deps (или срез physical.lean) + блок
  `#check @Foo.bar` по одному на имя (десятки имён за раз; сигнатуры приходят в infos, ошибки —
  только по несуществующим именам). Пример: `head -N physical.lean > name_probe.lean && printf
  '#check @neg_one_pow_mod2\n#check @Finset.sum_image\n' >> name_probe.lean`. Кэш §3 легитимен,
  но только как список, проверенный такими зондами и **привязанный к lean-4.36.0**: имена и
  сигнатуры Mathlib меняются между версиями — при смене окружения перегнать зонд заново.

## 2. Ловушки Lean 4 / Mathlib 4.36.0

* Нет `Complex.conj` — сопряжение только `(starRingEnd ℂ) z`.
* `if_pos`/`if_neg` (и `if_true`/`if_false`) deprecated в lean-4.36.0 — пользоваться `split`/`by_cases`/`simp`
  либо `ite_true`/`ite_false`/`ite_eq_right` (конвенция physical.lean, Части XVI–XVII).
* `absurd` — порядок аргументов: `absurd <положительное> <отрицание>` (перепутать легко).
* printf-диагностику в lean-зонды не добавлять: юникод-escape в одинарных кавычках shell не
  разворачиваются и ломают парсер (мусорные строки в выводе AXLE).
* `ring` не работает с `⁻¹` — сначала `field_simp`, потом `rw`+`ring`.
* `omega` понимает `/` и `%` на числовые литералы (2), линейные факты и чётность —
  основной инструмент для `natdot`-арифметики; нелинейные цели (`x*y < 2`) — через
  `interval_cases` / `rcases zmod2_cases`.
* `interval_cases` по `ZMod.val` — стандартный приём для разбора 0/1.
* `push_neg` перед `obtain ⟨a, b, hb⟩` для извлечения контрпримера из `¬∀`.
* Дубликаты имён: probe-файл компилируется автономно; при интеграции локальные копии
  (например `z2_self`, `pi_add_self`, `card_pi_zmod2`, `natdot_symm`, `natdot_zero*`,
  `dot2`, `exists_functional_dot2`, `twchar_*`) удалять.

## 3. Проверенные имена Mathlib (использованы в physical.lean, AXLE 0/0/0)

### 3.1 ℕ, степени, простые
* `neg_one_pow_mod2 (n) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2)` — базовый приём чётности.
* `pow_add`, `pow_mul` (`a^(m*n) = (a^m)^n`), `pow_two`, `mul_self_eq_one_iff`.
* `Nat.mul_pos`, `Nat.mul_ne_zero`, `Nat.pow_lt_pow_right`, `Nat.pow_dvd_pow`,
  `Nat.pow_le_pow_iff_right`, `Nat.eq_of_mul_eq_mul_left`, `Nat.cast_injective`,
  `Nat.cast_pow`, `Nat.cast_mul`, `Nat.cast_add`.

### 3.2 ℂ, сопряжение, нормы
* `Complex.mul_conj (z) : z * conj z = (normSq z : ℂ)`.
* `Complex.normSq_mul`, `Complex.normSq_conj`, `Complex.normSq_div`, `Complex.normSq_ofReal`.
* `Complex.I_mul_I : Complex.I * Complex.I = -1`.
* `Complex.ofReal_inj`, `Complex.normSq_zero`.
* `star_pow` (star степени — нужно сверить по AXLE), `star_mul`, `star_inv`,
  `map_add`/`map_zero`/`map_one`/`map_sum`/`map_smul` для `starRingEnd ℂ`.
* Надёжная замена сомнительным normSq-леммам в проекте: всё через `omegaC` —
  `normSq_omega (k) : normSq (omegaC ^ k) = 1` (Часть XV, physical.lean), плюс
  `-I = omegaC ^ 6`, `-1 = omegaC ^ 4`, `conj(omegaC^m) = omegaC^(7*m)` (`conj_omega_pow`).

### 3.3 Finset-суммы
* `Finset.sum_mul : (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b`; произведение двух сумм —
  `rw [map_sum, Finset.sum_mul, Finset.sum_mul]`.
* `Finset.sum_congr rfl (fun x _ => ...)`, `Finset.sum_comm`, `Finset.sum_neg_distrib`,
  `Finset.mul_sum`, `Finset.card_image_of_injective`, `Finset.mem_image`,
  `Finset.mem_filter`, `Finset.mem_univ`.
* Перестановка индекса (сдвиг на η₀) — рабочий паттерн из Θ13.1:
  `Finset.sum_nbij (fun η => η₀ + η) (fun η hη => <членство i η ∈ t>) ?_ ?_ (fun η _ => rfl)`
  — порядок аргументов: `i`, затем членство (`hin`), затем инъективность, затем
  сюръективность, затем `h : ∀ a ∈ s, f a = g (i a)` (часто `rfl`).
* `Finset.sum_image`, `Finset.sum_filter` — имена под вопросом, проверить при первом
  использовании (ошибку выдаст AXLE).

### 3.4 Подмодули, линейная алгебра над ZMod 2
* `Submodule.coe_add`, `Submodule.mem_iInf` (под вопросом — сверить), `Submodule.mem_top`,
  `le_top`, `Subtype.ext`.
* `Module.finBasis (ZMod 2) V` + `Finsupp.linearEquivFunOnFinite` + `Nat.card_congr` +
  `Nat.card_eq_fintype_card` + `card_pi_zmod2` — паттерн «|V| = 2^finrank» (ΘXV sub_card_pow2).
* `Fintype.ofFinite ↥S` — явно, если instance не выводится; `Fintype.card_pos` требует
  `[Nonempty α]` — давать `have : Nonempty ↥S := ⟨0, Submodule.zero_mem S⟩`.
* `LinearMap.mem_ker`, `LinearMap.comp_apply`; расширение функционала —
  `LinearMap.exists_extend` (форма заключения `g.comp p.subtype = f` или `∀ x, g x = f x`
  — сверить по AXLE).
* `finrank_le_finrank_of_le`, `Submodule.eq_top_of_finrank_eq`, `finrank_top` — под вопросом.

### 3.5 ZMod 2
* `ZMod.val_mul`, `ZMod.val_lt`, `ZMod.natCast_val`, `ZMod.cast_id`, `ZMod.val_zero`,
  `ZMod.val_one`, `ZMod.val_add`.
* Проектные хелперы: `val_cast_z2`, `zmod2_cases`, `dot2_eq_sum`, `natcast_z2_of_even`,
  `natcast_z2_eq_zero_iff` (physical.lean, Части XIV).

### 3.6 Условные суммы и фазы (Части XVI–XVII, проверено зондом xvii_probe 0/0/0)
* `ite_true`/`ite_false`/`ite_eq_right` — рабочие имена для веток ite (deprecated if_*);
  neg-ветки часто проще закрывать `simp`.
* `omegaC_mul_pow7 (k) : omegaC ^ k * omegaC ^ (7 * k) = 1` (Часть XVII): форма `ω^k·ω^{7k}`
  вместо `← pow_zero` — тот в rw-цепочках создаёт метапеременную `?m ^ 0`; доказательство:
  `rw [← pow_add]; rw [omega_congr (show (k + 7 * k) % 8 = (0 : ℕ) % 8 by omega)]; rw [pow_zero]` —
  форма `= (0 : ℕ) % 8` обязательна (голый `= 0` в omega_congr не матчится).
* `mul_eq_zero`, `mul_ne_zero`, `mul_left_cancel₀`, `pow_two`, `mul_mul_mul_comm`,
  `div_mul_cancel₀`, `map_div₀`/`map_natCast` (для `(starRingEnd ℂ)`) — норм-дихотомия
  \|S\|² ∈ {0, 1}: `mul_eq_zero.mp`; ветка равенства — `mul_left_cancel₀` + `pow_two`.
* `Finset.sum_subset (Finset.subset_univ _) hsub` — сведение ∑univ к ∑ по подмножеству
  (hsub: вне подмножества слагаемое = 0).

### 3.7 Паттерны Части XVII (ite-суммы и одиночный член)
* **hconv-паттерн** (перестановка ∑univ → ∑im с ite-суммами): helper-лемму с ite-суммой с
  топ-уровня НЕЛЬЗЯ применять rw'ом к цели из classical-контекста теоремы — Decidable-инстансы
  ite различаются (не матчится). Делать внутренней have'ей (`hconv`) внутри того же
  classical-контекста; шаги: `Finset.sum_congr rfl (fun a _ => by simp only [ha, ite_true])`
  + `Finset.sum_subset` + `rw [← h2, h1, Finset.mul_sum, Finset.mul_sum]`.
* **hmain-паттерн** (`Finset.sum_eq_single`): не `refine ... ?_ ?_` — defeq-разворачивание
  defs в цели застревает (stuck AddCommMonoid); вместо этого `have hmain :=
  Finset.sum_eq_single (y + u) (fun x _ hx => by simp only [hx, ite_false, zero_mul])
  (fun hc => absurd (Finset.mem_univ _) hc)` с синтаксическим совпадением `f a`.
* **Дихотомия через `twchar_sum_dichotomy` с lam ≡ 1** (Θ17.0): у hlmul-лямбды 4 биндера
  (`fun _ _ _ _ => by simp`), не 2 — гипотеза ∀ a ∈ G, ∀ b ∈ G разворачивается в 4-аргументную.

### 3.8 Паттерны Части XVIII (фазовые суммы и полярная форма, проверено зондом xviii_probe 0/0/0)
* `add_right_cancel`, НЕ `add_left_cancel` — при инъективности сдвига a ↦ a + r в `sum_nbij`:
  из a + r = b + r элемент сокращается СПРАВА.
* `eq_neg_self_iff` в Mathlib 4.36.0 НЕТ: S = −S ⟹ S = 0 через
  `have h2 : S + (-S) = 0 := add_neg_cancel _; rw [← hS0] at h2` + `mul_two`/`mul_eq_zero` + `absurd`.
* `mul_two`, не `two_mul` (направление rw: 2·x → x + x не нужно, нужно x + x → x·2).
* `Pi.add_apply` — с большой буквы (регистр_pi: `pi.add_apply` не находится).
* `natdot 0 η` — ноль в ПЕРВОМ аргументе: `natdot_zero` не матчится; inline
  `have hd : natdot 0 η = 0 := by unfold natdot; simp`.
* В hlam0 `simp` после rw лишний; `← pow_mul` неверное направление — нужно `rw [pow_mul, omega4]`.
* `rw [Finset.sum_neg_distrib]` термином, не `Finset.sum_neg_distrib _ _` (не терм).
* `rw [mul_two, hS0]` переписывает ОБА вхождения S — если нужно одно, выносить в `have`.

## 4. Повторяющиеся паттерны доказательств

1. **Дихотомия скрученного характера** (Θ13.1 `twchar_sum_dichotomy`): сумма
   `Σ lam η·(-1)^{natdot ξ η}` по конечной подгруппе G ⊆ F_n2 равна |G| или 0.
   Применение: собрать G как `Finset.univ.image (coe : ↥H → F_n2)`, проверить замкнутость,
   `lam 0 = 1`, мультипликативность на G, перенести сумму через `sum_nbij`.
2. **Чётность ⟺ ZMod 2-каст**: `natcast_z2_eq_zero_iff`, `neg_one_pow_mod2`;
   чётность natdot3 из условия `dot2 (had x m) y = 0` — через `natdot_had` + перестановки
   `natdot3_*` + `natcast_z2_eq_zero_iff`.
3. **Сдвиг суммы на элемент** (инволюция a ↦ a + a₀ в характеристике 2):
   `sum_nbij`, в сюръекции использовать `a₀ + a₀ = 0` (`pi_add_self` + `Subtype.ext`).
4. **|S|² через mul_conj**: `S * conj S = (normSq S : ℂ)`; расщепление
   `(A*S)*conj(A*S) = (A*conj A)*(S*conj S)` через `mul_mul_mul_comm`.
5. **Равенство кастов ⟹ равенство остатков**: свой хелпер `z2_cast_eq_iff_mod2`
   (разбор 4 случаев + `natcast_z2_of_even/of_odd`).
6. **Fintype-обёртка**: в начале теоремы `have hfin : Fintype ↥S := Fintype.ofFinite ↥S`,
   `classical`, при необходимости `Nonempty`-хелперы.

## 5. Конвенции репозитория

* Докстринги на русском; заголовки блоков `/-! ### Часть N, блок k: ... -/`;
  тяжёлые теоремы — `set_option maxHeartbeats 1000000 in`.
* Коммиты — одним русскоязычным абзацем, стилем раунда, сразу в `main`
  (`git commit -F /tmp/commitmsgN.txt`), push на origin.
* Доки раунда: `REPORT_ROUNDN.md` (§1 модель, §2 теоремы, §3 техника, §4 что дальше),
  строка C-claim в `CLAIMS.md` (вставлять Python-скриптом по номеру строки, НЕ
  search_replace по префиксу — риск затереть соседнюю строку), README (строка файла,
  диапазон C, «Ключевой результат раунда N»), HANDOFF §2 (абзац раунда) и §6 (первый шаг).
* Новизна/первенство: в каждом отчёте сначала оценка новизны, честное разделение
  «теорема Lean» vs «эмпирика (probe)».

### 3.9 Паттерны Части XIX (закон величины и радикал, проверено зондом xix_probe 0/0/0)
* `rw [Finset.sum_const, nsmul_eq_mul, mul_one]` — repo-паттерн Σ 1 = card для ℕ-smul
  (слагаемые ℂ); `smul_eq_mul` для ℕ•ℂ НЕ срабатывает.
* `push Not at` вместо deprecated `push_neg`.
* Инъективность в `sum_nbij` зависит от стороны сдвига: сдвиг a ↦ a + x (справа) —
  `add_right_cancel`; сдвиг x ↦ a + x (слева) — `add_left_cancel`. Для обхода
  бета-редекса в цели `have h2 : p + x = q + x := hpq`.
* Сюръективность в `sum_nbij`: сдвиг a ↦ a + x — свидетель `y + x`, цель
  `show y + x + x = y; rw [add_assoc, pi_add_self, add_zero]`; сдвиг x ↦ a + x —
  свидетель `a + y`, `show a + (a + y) = y; rw [← add_assoc, pi_add_self, zero_add]`.
* `Finset.sum_neg_distrib` применять через `by rw [...]`, не термом.
* Ассоциативные ловушки в calc/rw: после `rw [h1]` цель право-гнездая;
  `mul_assoc` переписывает (a*b)*c → a*(b*c). Надёжный путь — `linear_combination`
  (не чувствителен к ассоциативности); сопряжение вещественного фактора снимать
  `simp only [conj_omegaC_pow4]` (если simp not — `rw [conj_omegaC_pow4]`).
* `Finset.sum_congr rfl (...)` внутри `rw [...]` (не refine) обходит unification-ловушку.
* `unfold radBetaFin` в финальном шаге MAIN, чтобы filter-член совпал синтаксически
  с `Finset.filter_subset`; `unfold pc4 at h ⊢` — omega требует развёрнутый pc4
  и в гипотезах, и в цели.
* DecidablePred для filter-предиката `∀ a ∈ G, p a` синтезируется автоматически:
  вычислимый Finset через filter без noncomputable (`Finset.decidableBAll` НЕ существует).

### 3.10 Паттерны Части XX (Walsh и полный iff, проверено зондом xx_probe 0/0/0)
* `zmod2_sum_univ` — Σ_{b : ZMod 2} f b = f 0 + f 1: базис Walsh-тождества, proof через
  `Finset.sum_insert`/`sum_singleton` (univ = {0} ∪ {1} в ZMod 2).
* `walsh_pointwise` — (−1)^{w·a} = ∏_i (−1)^{(w i)·(a i)} через `Finset.prod_pow_eq_pow_sum`
  (степень произведения = произведение степеней).
* `walsh_sum_of_ne_zero` — Σ_w (−1)^{w·a} = 0 при a ≠ 0: `Finset.prod_univ_sum` раскрывает
  Σ_w = ∏_i Σ_{b : ZMod 2} (−1)^{(w i)(b)}; множитель при координате i₀ с a i₀ ≠ 0 равен 0,
  весь продукт гасится через `Finset.prod_eq_zero`.
* Выделение члена a = 0 в двойной сумме: `sum_comm` (поменять порядок Σ) + `Finset.sum_eq_single`
  + `Finset.sum_subset`/`sum_eq_zero` (Σ по a ≠ 0 гасится Walsh-тождеством);
  `Finset.sum_const` + `nsmul_eq_mul` для Σ 1 = card.
* `push Not at h` вместо deprecated `push_neg` (работает в 4.36.0).
* Кардинность |rad β| < |im|: `Finset.card_le_card` (подмножество носителя) +
  `Finset.eq_of_subset_of_card_le` + omega для строгого неравенства.
* Снятие Nat.cast из равенства мощностей: `mul_left_cancel₀` + `Nat.cast_injective`
  (cast : ℕ → ℂ инъективен).

### 3.11 Паттерны Части XXI (Z-слой и фаза квадрата, проверено зондом xxi_probe 0/0/0)
* Ориентация `Finset.sum_subset` в Mathlib 4.36: заключение `∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x` при
  `h : s₁ ⊆ s₂` и `h₀ : ∀ x ∈ s₂, x ∉ s₁ → f x = 0`. Чтобы получить `∑ Big = ∑ Small`, брать s₁ := Small
  и добавлять `.symm` (эмпирически подтверждено ошибкой «expected type RadImFin K ⊆ zsetFin v K u»).
* kabstract (rw-сопоставление) НЕ разворачивает обычные defs (zsetFin) на instances-прозрачности:
  have-ы с sum_subset-хвостом аннотировать полными явными типами (ловушка filter-член против
  константы); `Finset.filter_subset _ _` унифицируется с `zsetFin v K u ⊆ RadImFin K` на
  default-прозрачности (delta разворачивает zsetFin).
* `add_left_cancel` сокращает ЛЕВЫЙ слагаемый (`?m + b = ?m + c → b = c`), `add_right_cancel` — правый
  (в инъективности card_nbij при сдвиге b₀ справа нужен именно right).
* После `rw` цель может закрыться молча (rfl) — хвостовая тактика даёт «No goals to be solved»
  (например `rw [hsq]` закрывает `ω^{2c}·A = ω^{2c}·A` без `ring`).
* `exact mul_zero` после rw может упереться в stuck `MulZeroClass ?m` — использовать связку
  `rw [lemma, mul_zero]` (идиома Θ19.MAIN).
* `omegaC ^ (c + c)` против `omegaC ^ (2 * c)`: авто-rfl у rw НЕ закрывает (нужно
  `rw [pow_two, ← pow_add]; exact omega_congr (by omega)`), но внутри большего произведения
  финальный rfl закрывает `ω^{2c}·A = ω^{2c}·A`.

### 3.12 Паттерны Части XXII (Brown-инвариант, проверено зондом xxii_probe 0/0/0 через MCP)
* Извлечение корня из ω-степени без сопряжения фазы: z² = ω^{2·Br} ⟹ (z·conj(ω^{Br}))² =
  z²·conj(ω^{Br})² = (ω^{Br}·conj(ω^{Br}))² = 1 (omega_gabs), затем `sq_eq_one_iff` даёт ±,
  знак поглощается ω^{Br+4} = ω^{Br}·ω⁴ — `sq_eq_one_iff` в ℂ (Ring + NoZeroDivisors).
* Инъективность ω-степеней: `omega_pow_inj` уже был в physical.lean (Часть IX, 2140) —
  ПЕРЕД добавлением леммы искать имя в файле (duplicate declaration = ошибка).
* Разложение z через обратный элемент для извлечения фазы: z = z·c·c⁻¹ (`mul_assoc`,
  `mul_inv_cancel₀ hne`, `mul_one`) — обходит хрупкие mul_right/mul_left_cancel с порядком
  сомножителей.
* `div_eq_iff (hb : b ≠ 0) : a / b = c ↔ a = c * b` — порядок c·b (не b·c); `div_eq_one_iff_eq`
  — частный случай c = 1; `div_mul_cancel₀ (a) (hb : b ≠ 0) : a / b * b = a` — порядок аргументов
  (a первым, доказательство вторым), для сборки S = (S/↑n)·↑n нужен `.symm`.
* Касты ℝ→ℂ: `Complex.ofReal_pow : ↑(r ^ n) = ↑r ^ n`, `Complex.ofReal_mul`, `Complex.ofReal_natCast`;
  нормы: `Complex.norm_pow : ‖z ^ n‖ = ‖z‖ ^ n`, `Complex.norm_natCast`, `Complex.sq_norm :
  ‖z‖ ^ 2 = Complex.normSq z`; rw-цепочку кастов вести явно (push_cast на гигантских ∑-термах
  может сгореть в whnf).
* whnf-таймауты на ∑-термах (Decidable-инстансы фильтров RadImFin/zsetFin разворачиваются
  в whnf): `set_option maxHeartbeats 10000000 in` на тяжёлой теореме; cancell-леммы применять
  с ЯВНЫМИ аргументами (обход тяжёлого унификатора), а не через `_`.
* rw с iff-леммой (ofReal_eq_zero) НЕ проходит внутрь `Ne`-цели (Ne — непрозрачная структура):
  для `a ≠ 0 → ...` использовать term-режим `fun h => ...` с `.mp h` или intro-форму.
* Ре-нормировка вектора: z = S/‖S‖ при S ≠ 0; фаза z на единичной окружности извлекается
  ТОЛЬКО из квадратного тождества (μ₈-структура), не из |z| = 1 — модуль не фиксирует
  аргумент.

### 3.13 Паттерны Части XXIII (замыкание свободного бита, проверено зондом xxiii_probe 0/0/0)
* Тождество (1+z)(1+conj z) = 2 + (z + conj z) при |z| = 1 — через `linear_combination`
  (norm := ring_nf) (h1 + hz + hp), где h1 — разложение произведения (map_add, map_one + ring),
  hz : z * conj z = 1, hp : z + conj z = c — БЕЗ квадратов: не нужно (↑√2)² = 2.
* Норма из mulConj-тождества: `Complex.mul_conj z : z * conj z = ↑(normSq z)` — при
  h1 : z * conj z = ((V : ℝ) : ℂ) получить normSq z = V через `Complex.ofReal_inj.mp`
  (требует точного вида ↑V — использовать `((V : ℝ) : ℂ)` в формулировках, bridging
  через push_cast + ring).
* Сопряжение от ↑√2 / 2 (деление в ℂ!): `Complex.conj_ofReal` НЕ матчится — сначала
  сводить к ofReal-форме: div_eq_iff + push_cast + field_simp дают (↑√2/2 : ℂ) = ↑(√2/2 : ℝ),
  затем conj_ofReal. Порядок rew в conj-цепочках: map_mul → map_neg → (сведение к ofReal) →
  map_sub/map_add → map_one → Complex.conj_I, затем ring.
* ℂ-значения пар ω^k + conj(ω^k) для k = 0..7 — отдельные леммы pair_omega0..7
  (ω = (√2/2)(1+i) через Complex.exp_mul_I + ← ofReal_cos/← ofReal_sin + cos/sin_pi_div_four
  + push_cast).
* Представление S = |S|·ω^k ⟹ Br ≡ k (mod 8): НЕ rw [h] at hspec (заменяет S и внутри
  ‖S‖ — каскад), а trans-композиция: (h.symm.trans hspec).symm : A·ω^{Br} = A·ω^k, затем
  `mul_left_cancel₀` (сокращение ЛЕВОГО множителя: a*b = a*c → b = c) + omega_pow_inj.
* Разность фаз без вычитания: δ := e + B₂ + 7·B₁ (вместо e + B₂ − B₁) — ω^{B₁}·ω^{7·B₁} =
  ω^{8·B₁} = (ω⁸)^{B₁} = 1 (pow_add + pow_mul + one_pow; ω⁸ = 1 через pow_mod8 8 + simp).
* `interval_cases (n % 8) with h` в Mathlib 4.36 НЕ поддерживает `with` — использовать
  `have hcase : n % 8 = 0 ∨ ... ∨ n % 8 = 7 := by omega` + rcases.
* Разбор случаев по мощности: |1+ω^δ|² = 2|R|/|R'| ∈ {2, 4} — сокращение через
  `mul_right_cancel₀` (общий множитель СПРАВА: a*b = a*c → b = c; для левого —
  mul_left_cancel₀); положительность |U|·|R'| — из ‖S₁‖² = |U|·|R'| ≠ 0 (sq_pos_iff).
* Равенство из квадратов: `sq_eq_sq'`/`pow_left_injective` в 4.36 отсутствуют/другая
  сигнатура — своя лемма eq_of_sq_eq_sq_pos (a,b ≥ 0, a² = b² → a = b) через
  (a−b)(a+b) = 0 (ring + sub_self + mul_eq_zero + linarith).
* Каст-формы в формулировках: писать ((2 : ℂ) * (↑‖S1‖ : ℂ)), а НЕ ((2 * ‖S1‖ : ℝ) : ℂ) —
  иначе rw-сопоставление ломается (атом vs произведение); чинить push_cast + ring.
* rw по set-переменной внутри calc-шага задевает ВСЕ вхождения (включая ‖S‖ в правой
  части) — использовать conv_lhs => rw [...] или выносить have с фиксированной формой.

### 3.14 Паттерны Части XXIV (SN-критерий, вещественная Wigner-функция, проверено зондом xxiv_slim 0/0/0 через MCP)
* НЕ класть `by`-блоки внутрь терма, передаваемого в `exact`/`rw` (например,
  `exact Finset.sum_congr rfl fun x _ => by rw [...]`): терм элаборируется ДО унификации
  с целью, by-блок выполняется с неназначенными метапеременными (`?m x = ?m' x`) и
  `rw` падает «pattern not found». Выносить в отдельный `have hterm : ∀ x, LHS x = RHS x := by
  ...` (тип конкретен — блок работает) и передавать `fun x _ => hterm x`. Исключение:
  когда вывод `sum_congr` (Σ f = Σ g) унифицируется с целью НАПРЯМУЮ (нет внешних
  скобок вроде деления) — тогда отложенный блок получает конкретную цель.
* `Finset.sum_eq_single_of_mem (a) (ha : a ∈ s) (h₀) : ∑ x ∈ s, f x = f a` — порядок
  «СУММА слева» (в 4.36); использовать как терм в calc-шаге «∑ = f a» БЕЗ `.symm`.
  Аргумент h₀ — готовый `have` с конкретным типом (не by-блок — см. выше).
* Перенос ℂ-леммы в ℝ (`char_orthR` из `char_orth`): `Complex.ofReal_injective` + мосты
  `Complex.ofReal_sum _ _` (↑(Σ f) = Σ (↑f)) и `Complex.ofReal_pow`; пограничные числовые
  касты ((−1:ℝ):ℂ = (−1:ℂ)) закрывает `norm_num`. Прямой `rw [map_sum]` по голому
  `Complex.ofReal` НЕ работает (функция не обёрнута в FunLike-морфизм).
* Каст ℕ→ℂ через ℝ: `cast_nat_complex` ((m:ℕ):ℂ = ((m:ℕ):ℝ):ℂ) — выравнивает формы
  ↑↑m и ↑(↑m:ℝ) в одной цели.
* `if_pos`/`if_neg`/`push_neg` в 4.36 deprecated (warning): заменители `ite_eq_left (h : c) :
  (if c then t else e) = t`, `ite_eq_right (h : ¬c) : ... = e`, `push Not at h`.
* `ring` НЕ сокращает деление (нет полевых аксиом): цель вида (V*Σ)/V² = Σ/V после
  `ring` остаётся (в виде (* V⁻¹²)) — финалить `field_simp` при `hV0 : V ≠ 0` в контексте.
* Разбор по знаку W: `Finset.sum_filter_add_sum_filter_not s p f` даёт
  (Σ по filter p) + (Σ по filter ¬p) = Σ (слагаемые-фильтры СНАРУЖИ); после `set A/B`
  переписывания согласуются напрямую (h.symm при необходимости). Точечные леммы:
  `abs_of_nonneg`, `abs_of_neg (lt_of_not_ge h)`, `max_eq_left (neg_nonpos.mpr h)`,
  `max_eq_right (neg_nonneg.mpr h)`.
* Свёртка суммы к одному члену: `calc ∑ f = f a := Finset.sum_eq_single_of_mem a ha h₀`
  с h₀ : ∀ b ∈ s, b ≠ a → f b = 0 (ветку if разбить заранее отдельными have с
  конкретным типом: `have hne0 : ¬(a + b = 0) := fun h => hne ((pi_add_eq_zero_iff a b).mp h).symm`,
  затем `rw [ite_eq_right hne0]; ring`).

## 6. Состояние раунда 29 (закрыт) и что дальше

* **Раунд 29 закрыт (C47):** Часть XXIV — SN-критерий как теорема (обратная теорема
  Гросса), закрытие G3. Реализация: блок 0 — вещественные характеры (negOneR_*,
  powR_eq_of_mod2_eq, natdot_add_mod2, neg_one_pow_natdot_add, pi_add_eq_zero_iff,
  char_orthR); блок 1 — wfunR/wfunR_eq_wfun, Θ29.1 `wfunR_sum`, Θ29.A `neg_eq_two_sn`;
  блок 2 — Θ29.B `parseval_wfun`; блок 3 — Θ29.MAIN `wfun_nonneg_character`
  (Парсеваль + инверсия Фурье + вырождение носителя); блок 4 — Θ29.C
  `sn_zero_iff_character` (детали в REPORT_ROUND29.md); интеграция в physical.lean
  (24 части, 6772 строки, AXLE 0/0/0, без sorry). Технология: МОДУЛЬНАЯ СХЕМА —
  physical.lean = 25 модулей modules/ (split_modules.py, сборка байт-в-байт), deps.py
  строит тонкий зонд (741 строка/32 КБ — замыкание 21 объявления из Частей I/X),
  проверка через MCP-коннектор axiommath_1d89 (check, lean-4.36.0, ~2 сек) + axle.py
  для полного файла. Валидация probe29.py (Fraction, 670 случаев): Σ W = 1 / Парсеваль /
  N = 2·SN / W ≥ 0 ⟺ характер — 0 нарушений. Новые паттерны — раздел 3.14 (by-блоки
  внутри термов, sum_eq_single_of_mem «сумма слева», перенос ℂ→ℝ через ofReal_sum/
  ofReal_pow + norm_num, ite_eq_left/right вместо if_pos/if_neg, field_simp вместо
  ring для делений).

* **Раунд 28 закрыт (C46):** Часть XXIII — замыкание свободного бита Br: рекурсия по
  гиперплоскости. Реализация Θ28.0 `qcharSum_split` (+ `qcharSum_split_aux`,
  `qcharSum_split_Kp`, `cardRad_split2`) + Θ28.base `brownExp_base` + Θ28.2
  `normSq_qcharSum_eq_card` + Θ28.3 `radBeta_card_split` (+ `pc4_even_of_rad_both`,
  `auxT1`) + блок 4 (omegaC_eq_sqrt2, norm_omegaC_pow, zsetFin_nonempty) + блок 5
  (mulConj_one_add, pair_omega0..7, nrm1_omega0..7, brownExp_eq_of_phase) +
  Θ28.4 `brownExp_split_both` (детали в REPORT_ROUND28.md); зонд xxiii_probe.lean 0/0/0,
  интеграция в physical.lean (23 части, 6283 строки, AXLE 0/0/0, без sorry); проверка
  через axle.py/MCP-коннектор axiommath_1d89 (lean-4.36.0). Валидация probe28.py (точная
  арифметика ℤ[ζ₈], 3000 инстансов, 1970 с S ≠ 0): расщепление/рекурсия Br/δ' ∈ {0,2,6}/
  Θ22.sq/|S|² = |V||rad β| — 0 нарушений; случаи: base 3172, S₁ = 0: 9, S₂ = 0: 10,
  оба ≠ 0: 2123; сигма {0: 1540, 1: 430}. Новые паттерны — раздел 3.13 (mulConj-тождества
  через linear_combination, trans-композиция вместо rw-at при переопределении S,
  mul_left/right_cancel₀ с порядком, eq_of_sq_eq_sq_pos, каст-формы, conv_lhs).
* **Раунд 27 закрыт (C45):** Часть XXII — фаза самой гауссовой суммы: Brown-инвариант.
  Реализация Θ22.0a `exists_omegaC_of_pow4` + Θ22.0b `exists_omegaC_of_pow8` +
  Θ22.1 `eq_or_neg_of_sq_eq_omegaC` + Θ22.2 `norm_qchar` + Θ22.3 `cardM`/`cardM_ne_zero` +
  Θ22.core `qcharSum_sq_norm` (S² = ‖S‖²·ω^{2·Br₀}) + Θ22.exists `exists_brownExp`
  (S = ‖S‖·ω^k при S ≠ 0) + `brownExp` (Classical.choose) + `brownExp_spec` +
  Θ22.sq `brownExp_sq` (2·Br ≡ j₀ mod 8) + Θ22.arf `brownExp_arf` (Br ≡ pc₃(b₀) mod 2)
  (детали в REPORT_ROUND27.md); зонд xxii_probe.lean 0/0/0, интеграция в physical.lean
  (22 части, 5322 строки, AXLE 0/0/0, без sorry); проверка через MCP-коннектор axiommath_1d89
  (lean-4.36.0), чтение больших файлов постранично (>64KB обрезается). Валидация probe27.py
  (numpy, seed 19, 8 семейств): BEXP/SQ/ARF/ZCONST/UNIF/BW — 0 нарушений, Br ∈ {0,…,7} все 8.
  Новые паттерны — раздел 3.12 (корень из ω-степени через conj, поиск имён перед объявлением,
  div-леммы 4.36 с порядком аргументов, явные цепочки кастов, maxHeartbeats против whnf-таймаутов).
* **Раунд 26 закрыт (C44):** Часть XXI — точная фаза квадрата косплекта через Z-слой. Реализация
  Θ21.0 `qchar_sq` + Θ21.1 `qchar_polar_noconj` + Θ21.2 `charsq_add_mod2` + Z-слой `zsetFin`
  (сдвиги `zsetFin_shift_mem`/`zsetFin_shift_inv`, Θ21.3 `qchar_sq_radBeta`) + Θ21.4a/b + Θ21.4
  `zsetFin_sum_eq_radBeta` + Θ21.6 `zsetFin_card_eq_radBeta` + Θ21.MAIN `qcharSum_sq_zsetFin`
  (S² = |im|·Σ_{b∈Z} q_w(b)) + Θ21.MAIN' `qcharSum_sq_exact` (S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀)) +
  Θ21.7/Θ21.8 физическая форма (детали в REPORT_ROUND26.md); зонд xxi_probe.lean 0/0/0 после
  3 итераций правок; интеграция в physical.lean (21 часть, 5058 строк, AXLE 0/0/0). Валидация
  probe26.py (numpy, seed 19, 8 семейств): IDZ/ZNE/ZCARD/EXACT/PHASE — 0 нарушений; фазы ζ = S/|S|
  покрывают весь μ₈ (уточнение «±» из HANDOFF), ζ² = q_w(b₀). Новые паттерны — раздел 3.11
  (ориентация sum_subset + .symm, аннотированные have против filter-vs-def kabstract-ловушки,
  add_right_cancel против add_left_cancel, rw-молчаливое rfl → «No goals», связка rw [lemma, mul_zero]).
* **Раунд 25 закрыт (C43):** Часть XX — полный iff: (S_Q) ⇔ pc₃-линейность, классификация (S_Q)
  замкнута. Реализация Walsh-инфраструктуры `zmod2_sum_univ`/`walsh_pointwise`/
  `walsh_sum_of_ne_zero` + Θ20.0 `qcharSum_walsh_total` + Θ20.1 `exists_qcharSum_ne_zero` +
  Θ20.2 `quadCrit_of_pc3Linear_full` + Θ20.3 `pc3Linear_of_quadCrit` (⇒-направление через
  нечётность pc4 и дихотомию Θ19.6) + Θ20.MAIN `quadCrit_iff_pc3Linear` (детали в
  REPORT_ROUND25.md); зонд xx_probe.lean 0/0/0; интеграция в physical.lean (20 частей,
  4578 строк, AXLE 0/0/0). Валидация probe25.py (numpy, seed 19, 8 семейств): Walsh 0,
  существование w₀ 0, iff 0 расхождений, механизм 0; промежуточных 0 < |S|² < |im|² — 5564792
  (контраст (S_Q)). Новые паттерны — раздел 3.10 (prod_univ_sum + prod_eq_zero,
  sum_eq_single + sum_comm, eq_of_subset_of_card_le + omega, mul_left_cancel₀ +
  Nat.cast_injective).
* **Раунд 24 закрыт (C42):** Часть XIX — закон величины |Σ|² = |im|·|rad β|: ⟹-направление
  классификации (S_Q). Реализация `pc4`/`bichar`/`radBetaFin` + Θ19.1 `qchar_conj_add`
  + Θ19.MAIN `cospecSum_qchar_sq_radical` (закон величины S·conj S = |im|·Σ_{x∈rad β} conj q_w(x),
  без гипотез) + Θ19.2–Θ19.7 (детали в REPORT_ROUND24.md); зонд xix_probe.lean 0/0/0 после
  1 итерации правок (фикс: `simp only [conj_omegaC_pow4]` в Θ19.1); интеграция в physical.lean
  (19 частей, 4366 строк, AXLE 0/0/0). Валидация probe24.py (numpy-векторизация): rad β
  подгруппа 0 нарушений, дихотомия (S_w = 0 ⇔ ∃x∈rad: q_w(x) ≠ 1) 0 расхождений, закон
  величины |S_w|² = |im|·|rad β| 0 нарушений; промежуточные значения — ожидаемый контраст
  (S_Q). Новые паттерны — раздел 3.9 (nsmul_eq_mul + mul_one, push Not, add_right_cancel
  vs add_left_cancel в sum_nbij, linear_combination против ассоциативных ловушек, unfold def
  в ⊢ для omega/rw).
* **Раунд 23 закрыт (C41):** Часть XVIII — элементарная классификация (S_Q): pc₃-линейность mod 4
  на образе ⟹ (S_Q) ⟹ StabR. Реализация `qchar`/`polar4`/`pc3Linear` + блок 0 `natdot3_add2`
  (linear_combination через ptmul) + Θ18.0–Θ18.7 (детали в REPORT_ROUND23.md); зонд xviii_probe.lean
  0/0/0 после 3 итераций правок; интеграция в physical.lean (18 частей, 4008 строк, AXLE 0/0/0).
  Валидация probe23.py (numpy-векторизация: per-w циклы не прошли по времени на Shor r=9): 0
  расхождений классификации, глобально 0, (S_R)⟹pc3lin 0, контраст ровно 113 = C37 (73/22/17/1),
  закон величины 0 нарушений, механизм нуля 100%; пороги r* совпали с раундом 19. Новые паттерны —
  раздел 3.8 (add_right_cancel при сдвиге справа, отсутствие eq_neg_self_iff, mul_two, Pi.add_apply,
  natdot 0 η).
* **Раунд 22 закрыт (C40):** Часть XVII — полный точный L3-критерий: стабилизерность ρ_R ⟺ (S_Q).
  Реализация `radPauliElt`/`radExp`/`cospecSum`/`SRCrit`/`StabR`/`QuadCrit` + Θ17.0–Θ17.5
  (детали в REPORT_ROUND22.md); зонд xvii_probe.lean 0/0/0 после 2 итераций правок; интеграция в
  physical.lean (17 частей, 3776 строк, AXLE 0/0/0). Валидация probe22.py: 0 расхождений iff на 8
  семействах, lean-Паули 0, (S_R)⟹(S_Q) 0 нарушений, контраст (S_R) ровно 113 = C37; пороги r*
  совпали с раундом 19 (Steane 3, Shor 2, rand8: 3/4/4/4, rand10: 6/5). Новый материал —
  разделы 3.6/3.7 (ite_*, hconv/hmain-паттерны, omegaC_mul_pow7, 4 биндера hlmul).
* **Следующий шаг (раунд 26):** Arf-инвариант знака / явная формула cospecSum через Arf
  (классификация знака Σ = ±2^{(dim im + dim rad β)/2} — на стабилизерность не влияет);
  альтернативы: прогон BCH [[15,7,3]] в probe19; INV на [[12,4]] (C9); SN-теорема (C33);
  63/64 в Θ14.5.
* Эмпирика классификации готова: probe23.py (импортирует probe19/probe19b/probe19c/probe22,
  real_codes; numpy-векторизация, seed 19, TOL = 1e-7) — 0 расхождений на всех семействах;
  эмпирика iff (C40) — probe22.py (TOL = 1e-7); lean-конвенция Паули (Tr(Pρ) через wht_last) —
  0 расхождений на всех семействах.
* Ключевые соотношения (Часть XVII): ⟨x|P(u,w)|y⟩ = i^{uw}·(−1)^{w·y}·[x = y+u], i^{uw} = ω^{2·uw};
  cospecSum u w = Σ_{a∈im}(−1)^{w·a}·W_u(a), W_u(a) = ω^{(pc(u&v_low) + 6·pc(a&u&v_low)) mod 8} (Θ16.2);
  Θ17.2: ⟨P(u,w)⟩ = ω^{2·uw}·(1/|im|)·cospecSum.
* Ключевые соотношения (Часть XVIII): q_w(a) = ω^{(4·w·a + 6·pc₃(a)) mod 8}; полярное тождество
  Θ18.2: q_w(a+a') = q_w(a)·q_w(a')·ω^{2D}, D = pc₃(a)+pc₃(a')−pc₃(a+a'), β(a,a') = 2·pc(a&a'&u&v_low)
  mod 4 (Θ18.0); Θ18.4: pc3lin ⟹ |cospecSum| = |im|; Θ18.5: радикал r с фазой (4·w·r + 6·pc₃ r) % 8 = 4
  ⟹ cospecSum = 0.
* Честная рамка: iff Θ17.3 — теорема Lean без гипотез (C40); элементарная классификация (S_Q) — ядро
  (⟸ + механизм нуля + StabR по pc3lin) — теорема Lean (C41); ⟹ (закон величины
  |Σ|² = |im|·|rad β| и дихотомия Θ19.5) — теорема Lean (C42, эмпирика probe24 — 0 нарушений);
  знак Σ (Arf-инвариант) — не закрыт (раунд 25); связь (S_Q) с mana/Wigner — эмпирика (C24/C27);
  перевод/arXiv — отложены («пока не надо»).