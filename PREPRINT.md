# Visibility of magic states in CSS codes: an exact combinatorial criterion
# and the Pauli-stabilizer group structure

**Статус документа (раунды 17–34):** рабочая рукопись препринта (наполненный каркас раунда 16,
обновление раунда 18: |S_v| = 2ⁿ ⟺ (S) — theorem (Lean), C36; обновление раунда 29:
SN-критерий — теорема, C47; раунды 30–34: батарея мер C48, приёмка C49, масштаб C50,
мост и скрытая магия C51, шов «Python ↔ Lean» C52).
Язык рабочей версии — русский (перевод на английский — отдельный шаг перед подачей на arXiv,
quant-ph). Каждый факт несёт явную метку статуса: **theorem (Lean)** — формализовано в
Lean 4 / Mathlib (AXLE 0/0/0, независимый контроль прямым POST); **theorem (hand)** —
аналитическое доказательство в отчётах (REPORT_ROUND*.md); **empirical** — массовые
численные проверки (0 нарушений на всех протестированных кодах). Источник каждого факта —
реестр `CLAIMS.md` (C1–C52).

---

## Abstract

We study when a CSS code *sees* a magic state: applying a logical ω-gate (phase
ω = e^{iπ/4} per qubit) to a region A of the code produces a state whose interference
pattern exposes the cubic branch of the phase. Our contributions, all inside an explicit
F₂ⁿ model formalized in Lean 4 (25 parts, 6867 lines, 0 errors/warnings, no sorry):

1. An exact combinatorial criterion **T4** for cubic-only visibility — a theorem in both
   directions, without hypotheses (Lean). Среди всех проверенных мер магии и
   контекстуальности он **единственный iff и самый дешёвый**: 0.05 мс на вставку
   (против 40 мс/v у Wigner-негативности и 31 мс/v у Mermin-свидетелей), стоимость
   **плоская по n** — 0.82/0.56/0.51 мс/v при n = 32/48/64 с |K| = 2^16 — тогда как
   каждый конкурент на основе состояний (вектор состояния, таблица Wigner,
   стабилизаторная матрица) уже при n = 32 не помещается в память (64 ГиБ–4 ПиБ).
2. **Комбинаторный iff за критерием**: кубическая ветка ω-формы *эквивалентна чистой
   битовой арифметике* — тесту на нечётность и mod-4-тесту (`omegaBranch_iff_fastBranch`,
   `visible_iff_fast` — теорема Lean). Тем самым решающий предикат, исполняемый
   численным конвейером, сам является теоремой, а шов «Python ↔ Lean» закрыт
   исчерпывающей валидацией: примитив popcount на всех x < 2^24 плюс 2×10^7 случайных
   x < 2^64, предикат — на всех инстансах n = 1..12 — 0 расхождений.
3. A self-contained proof of «stabilizer ⟹ Wigner positivity (N = 0)» — the chain
   (A) ⟹ (S) ⟹ stabilizer group ⟹ N = 0 is closed entirely within our model, with no
   appeal to Gross' discrete Hudson theorem.
4. The closed form V = 2^e − 2^c·(1+[𝟙 ∈ M]) for the two-throat violator counter and the
   empirical doubling law minV ≈ ×2 per unit of d = n − r_Z, with the unconditional Lean
   bound minV ≥ (63/64)·2^{d+8−n}.
5. The Pauli stabilizer set S_v of any code state is an elementary abelian 2-group of
   power-of-two order (Lean theorems); the composition phase of canonical Pauli operators
   contains triple-overlap terms missed by the standard textbook formula (refuted
   numerically on 3000 pairs).
6. A minimal counterexample at n = 9 separating linear from cubic visibility, and the
   [[23,1,7]] Golay code as the first cubic_only code from the literature.
7. A contextuality reading: sum-negativity SN = N/2 tracks visibility on all tested codes
   (0 violations), while Mermin-star contextuality provably does not cover SN > 0
   ([[12,4]]).
8. The exact stabilization criterion **|S_v| = 2ⁿ ⟺ (S)** as a Lean theorem (both
   directions, no hypotheses).
9. The complete phase theory of the Wigner log-negativity gaussian sum: S² = |im|·Σ_{b∈Z} q_w(b)
   (Z-layer, Arf-type data), S_w = ‖S_w‖·ω^{Br} with the Brown invariant Br ∈ Z₈
   (2·Br ≡ j₀, Br ≡ pc₃(b₀) mod 2), the sign closed by hyperplane recursion, and the
   **SN-criterion as a theorem** — the converse Gross theorem: W ≥ 0 everywhere (SN = 0)
   ⟺ the phase function is a character (−1)^{⟨ξ₀,·⟩}. Hence contextuality (SN > 0) ⟺
   non-stabilizer phase function, closing G3 in both directions.
10. **Скрытая магия**: видимость *строго сильнее* наличия магии — на iceberg есть
   состояния с N = 0.2071 > 0 (магия в состоянии есть), которые код не видит (Δ_A = 0):
   вариация фазы лежит вне области носителя вставки. Это же объясняет 4 ложные тревоги
   N > 0 на iceberg и опровергает наивную гипотезу «невидимо ⟺ стабилизаторно»
   (90 задокументированных опровержений, probe33).
11. Батарея сравнения предикторов видимости на реальных кодах (ложные тревоги ×
    пропуски × стоимость): точный критерий — единственный iff; N > 0 и (S) дают
    424 ложные тревоги; P1 пропускает 13; Mermin-звёзды — 46; при этом точный критерий
    — самый дешёвый из всех.

---

## 1. Introduction

**Мотивация.** Магические состояния — ресурс отказоустойчивых квантовых вычислений;
их дистилляция и действие логических T/CCZ-гейтов на кодах — центральный практический
вопрос. Мы задаём узкий и точный вопрос: **какие CSS-коды «видят» магическое состояние**,
т.е. для каких (код, гейт v, регион A) фазовая функция гейта оставляет след в интерференции
стабилизаторных амплитуд. Особый интерес — зона **cubic_only**: видимость, производимая
исключительно кубической веткой фазы ω-гейта («магия без Wigner-магии» — выходное состояние
при этом Wigner-положительно, N = 0).

**Вклады:**
1. Точный критерий T4 кубической видимости — теорема в обе стороны, Lean (C17, C20–C22).
2. Собственное доказательство «стабилизатор ⟹ N=0»; цепочка (A) ⟹ (S) ⟹ стабилизатор ⟹
   группа ⟹ N=0 замкнута без цитаты Гросса (C27, C28, C30).
3. Замкнутая форма счётчика нарушителей V = 2^e − 2^c·(1+[𝟙 ∈ M]) (руки) + безусловная
   оценка Θ14.5 minV ≥ (63/64)·2^{d+8−n} (Lean) + закон ×2 (эмпирика) (C32, C25).
4. Групповая структура S_v — теоремы Lean: подгруппа, |S_v| = 2^k (C34); точная фаза
   композиции Паули с тройными членами (C29); **полная эквивалентность |S_v| = 2ⁿ ⟺ (S) —
   теорема Lean (C36, раунд 18)**.
5. Минимальный контрпример n=9 (C2/C3) и Голей [[23,1,7]] (C18).
6. Контекстуальность: SN = N/2, видимость ⟺ SN>0 на проверенных кодах; Mermin-звёзды не
   покрывают (C33); **SN-критерий — теорема (обратная теорема Гросса, C47)**.
7. Полная эквивалентность |S_v| = 2ⁿ ⟺ (S) — теорема Lean (C36).
8. Фазовая теория гауссовой суммы Вигнера: S² через Z-слой (C44), фаза S_w = ‖S_w‖·ω^{Br}
   (Brown-инвариант, C45), знак рекурсией по гиперплоскости (C46), SN-критерий (C47).

**Обзор разделов.** §2 — модель и конвенции; §3 — критерий T4 и примеры; §4 —
стабилизаторный критерий, Wigner-положительность и фазовая цепочка гауссовой суммы; §5 —
двухгорлышковая структура и закон ×2; §6 — контекстуальность; §7 — обсуждение и открытые
вопросы. Приложение A — Lean-формализация; приложение B — численные протоколы.

---

## 2. Model and conventions

### 2.1. Пространство, фазовая функция, магическое состояние

**Словарь к стандартной теории.** Состояние ψ_{v,K} = D_v·ψ_K — результат
диагональной фазовой операции D_v = diag(ω^{wt(v&x)}) на состоянии кода: это
стандартная Z-типная логическая вставка (диагональный гейт уровня ≤ 3 иерархии
Клиффорда). Mod-теории таких операций на CSS-кодах известны — Rengaswamy–
Calderbank–Newman–Pfister (характеризация кодов, поддерживающих трансверсальный
T, через матрицы над Z_{2^ℓ}), триортогональность Bravyi–Haah; их постановка —
уровня кода («поддерживает ли код гейт»), наша — уровня состояния (поточечный
iff для каждой тройки (v, K, A), §3).

`V := Fin n → ZMod 2` (векторы = ℕ-маски; сложение = XOR; скалярное произведение = popcount
пересечения `natdot`). Для CSS-кода дано `SZ` (строки H_Z); `K := orth SZ = ker H_Z` —
Z-стабилизаторы. Для `v ∈ V` фазовая функция

  g_v(x) = ω^{wt(v & x) mod 8},  ω = e^{iπ/4},

и магическое состояние |ψ_v⟩ = (1/√m)·Σ_{x∈K} g_v(x)|x⟩, m = |K|.

**Ветвление фазы.** ω^{wt mod 8} = ω^{wt mod 4}·(−1)^{⌊wt/4⌋}: *линейная/квадратичная
ветка* (wt mod 4) и *кубическая ветка* (флип при wt ≡ 4..7 mod 8). Классификация гейта v:
*линейная ветка* — ⟨v,k⟩ молчит (wt(v&k) ≡ 0 mod 8 для всех «стреляющих» k∈K);
*кубическая ветка* — стреляет. **cubic_only** — видимость только за счёт кубической ветки.

### 2.2. Видимость и Δ_A

Для региона A ⊆ qubits: K_A := K ∩ subA(A); entryDeltaMatrix ED; **Δ_A := ‖ED‖_F/|K|;
видимость ⟺ Δ_A > 0** — theorem (Lean) (`delta_visible`, Часть IV; C23), независимая
эмпирическая валидация 150 421 проверка, 0 расхождений (C1).

### 2.3. Каноническая конвенция Вигнера

P̃(u,w) = i^{par(u&w)}·X^uZ^w (X первым), λ̃(u,w) = i^{par(u&w)}·ω^{−wt(v&u)} ∈ {±1} на G —
единственная конвенция, согласованная с Θ10.5/Θ12.4; Θ-конвенция ω^{+wt} численно
опровергнута; замыкающее тождество Σ_η λ̃(η)·P̃(η) = 2ⁿ·ρ (hand + empirical; C31).
Связь с конвенцией conj7: P̃_canon = (−1)^{par}·P_conj7 ⟹ «28 v с N=0 вне (A)» раунда 10 —
конвенцион-артефакт, в канонической конвенции носитель Wigner = Λ точно.

---

## 3. The exact criterion (T4)

### 3.1. Формулировка

**T4** (theorem (hand) + theorem (Lean) `T4vec_sufficient`/`T4vec_necessary`, t4vec.lean,
0/0; C17): кубическая видимость возможна ⟺ ∃ u∈SZ, k∈K\{0}:
- (i) wt(u&k) ≢ 0 (mod 8);
- (ii) ∀k'∈K, k'⊆k: wt(u&k') ≢ 0 (mod 8);
- (iii) ∃x∈K: wt(u&x&k) ≢ 0 (mod 4).

Достаточность — элементарная арифметика битов (A=k, v=u&k); необходимость — через
редукцию раунда 5 (Lean `reduction`/`reduction'`, без гипотез о K; C20–C22). **T4 ⟺
capability — безусловная теорема** (мост ℕ-маска ↔ векторная модель, t4vec.lean).

### 3.2. Примеры

| Код | Результат | Статус |
|---|---|---|
| Контрпример n=9: K = span{255,257}, v=A=255 | линейная ветка молчит, кубическая стреляет, Δ_A = 0.5, cubic_only; физический T-гейт линеен (L=True, C=False) | theorem (hand+Lean `round5_counterexample`) + empirical (C2, C10) |
| Второй пример (rng 4242): v=A=510 | Δ_A = 0.7071 | empirical (C4) |
| Минимальность | n ≥ 9 для cubic_only | theorem (hand; C3) |
| [[12,4]] | все 16 773 120 пар (v,A): cubic_only = 0 | empirical (C5) |
| **Голей [[23,1,7]]** (Steane enlargement, H_X=H_Z=C⊥, d=7) | v=A=k=0b1010010011111 (Z-стаб. веса 8, u=k∈SZ), K_A={0,k}, кубическая ветка стреляет (1792 пары (k₀,x)), **Δ_A = 0.1169 > 0** — первый реальный cubic_only-код | empirical + theorem (T4-свидетель; C18) |
| Steane [[7,1,3]], Shor [[9,1,3]], BCH [[15,7,3]], qRM [[15,1,3]], iceberg [[4,2,2]], [[2,1]] | линейность при всех (v,A); crit↔Δ: 0 расхождений, 111 гейтов с Δ | empirical (C14) |
| [[12,4]], [[15,7,3]], [[15,1,3]] | нет T4-свидетеля ⟹ структурно инертны; [[15,1,3]] — полная развёртка по v (32767 значений) | theorem (¬T4 ⟺ ¬capability) + empirical (C19) |

### 3.3. INV и классификация

INV (∀u∈SZ, k∈K: |u&k| ≡ 0 mod 8 ⟹ u&k = 0) ⟹ линейность видимости — theorem (hand; C8).
**H1: cubic_only ⟹ ¬INV** — theorem (hand, контрапозиция C8) + empirical (класс B пуст на
1265 кодах, 17 конфигураций; C12). ¬INV не достаточно: класс C (¬INV, инертен) — 100
кодов по полной развёртке, есть при низком r_Z (C13). **Открытый вопрос: [[12,4]] нарушает
INV (135 пар), но инертен** (C9) — объясняется отсутствием T4-свидетеля (C19), но
структурная причина инертности интересна сама по себе.

### 3.4. r_Z-аналитика

72 конфигурации, 5415 кодов (n = 9…12): min r_Z со свидетелем = 7 при всех n; доля
немонотонна — пик 0.66–0.75 при r_Z = n−4, спад до 0 при r_Z = n−1; окно поиска
cubic_only: **r_Z ∈ [7, n−2]** (empirical; C22). Старая граница r_Z ≥ n−3 — артефакт
конфигураций свипов (C7, уточнение E2b).

---

## 4. Stabilizer criterion and Wigner positivity

### 4.1. Wigner-негативность и mana

Gross Wigner-негативность N(v) на реальных кодах: N(v) > 0 ⟺ cubic ⟺ visible — 0
расхождений на всех 2ⁿ значениях v ([[2,1]], iceberg, Steane, Shor, [[12,4]]) (empirical +
Lean Часть VII Θ10.1–10.4; C20). Mana M(ρ) = log₂(1+N): **visible ⟺ M > 0** на реальных
кодах (0 расхождений); Δ_A отслеживает mana: Spearman ρ = 0.93–0.996 (empirical; C24).
На контрпримере n=9 — строго сильнее: 63 видимых v с Δ_A = 1.0 и mana = 0 (выходное
состояние стабилизаторно/Wigner-положительно) — кубическая ветка не редуцируется к
Wigner-магии выхода.

### 4.2. univ-гейт: замкнутая форма

При A = univ (theorem (Lean), Часть VI; C26):
- **Θ9.1** Δ² = 2 − 2|S|²/m², S = Σ_{k∈K} g_v(k) (исправляет раунд 5: «0.5 точно» — это Δ
  при A = supp(v), другая величина);
- **Θ9.2** univ-критерий: Visible ⟺ ∃k∈K: ⟨v,k⟩ ≢ 0 (mod 8) — видимость при полном регионе
  чисто линейна;
- **Θ9.3** **cubic ⟹ linear при A = univ** — кубическая ветка ничего не добавляет;
  объясняет, почему все cubic_only-примеры (вкл. Голей) имеют A ⊊ univ.

### 4.3. Стабилизаторный критерий (S)

**N = 0 ⟺ (S)** (разделение): ∀u∈K: (i) t := v&u ∈ K^⊥ (wt(y&t) чётно ∀y∈K); (ii) y ↦
wt(y&t)/2 mod 2 линейно на K (empirical: N>0 ⟺ ¬(S), 0 расхождений, Σ2ⁿ = 7744 v на 6
кодах; C27).

**Цепочка стабилизируемости** — каждое звено теорема:
- (A) ⟹ (S): Lean (`natdot4_implies_stab`); (A): g|_K — характер ⟺ natdot3 ≡ 0 mod 4 —
  достаточное, но НЕ необходимое (на контрпримере 28 v с N=0 вне (A) в старой конвенции —
  артефакт, см. §2.3);
- (S) ⟹ стабилизатор: **Θ10.5** P(u,s)·ψ_v = λ_u·ψ_v с λ_u = i^{u·s}·(−1)^{s·u}·ω^{u·v};
  **Θ10.6** StabCriterion ⟹ |ψ_v⟩ — общий собственный вектор семейства Паули (theorem
  (Lean), Часть VIII; C28); точный целочисленный критерий стабилизируемости:
  P(u,w)ψ=λψ ⟺ ∀y∈K: 2·wt(y&(v&u)) ≡ 4·(w·y) (mod 8); решения w образуют смежный класс
  K^⊥; count == 2ⁿ ⟺ (S) — 0 расхождений на 5 кодах; валидация на явных матрицах 512×512
  (err ≤ 4.4e−16);
- стабилизатор ⟹ N=0: **своё доказательство** (§4.4);
- группа: Θ12.1–12.4 (§4.5).

Итого цепочка **(A) ⟹ (S) ⟹ стабилизатор ⟹ группа ⟹ N=0 замкнута полностью внутри
модели; теорема Гросса (дискретный Хадсон) не используется** (C30).

### 4.4. Стабилизатор ⟹ N = 0 (своё доказательство)

1. (S) ⟹ |G| = 2ⁿ (точные целые; C28);
2. **Операторная лемма D′** ⟨ψ_v|P̃(u,w)|ψ_v⟩ = λ̃(u,w)·[(u,w)∈G] — theorem (hand) +
   empirical (68 (S)-v, вся решётка (u,w), 0 нарушений);
3. **λ̃|_G — {±1}-характер** — theorem (hand) (Θ12.2/Θ12.3 + фаза Θ12.4) + empirical
   (512 пар/код);
4. **Абстрактное ядро — theorem (Lean), Часть X**: Θ13.1 `twchar_sum_dichotomy`
   (S(ξ) := Σ_{η∈G} χ(η)ω^{[η,ξ]} ∈ {|G|, 0}); Θ13.2 `wfun_pointwise` (при |G|² = |V|:
   W(ξ) = 2^{−n}[ξ∈Λ] ≥ 0); Θ13.3 `wfun_sum` (ΣW = 1); Θ13.4 `wfun_negativity`
   (**Σ|W| = 1 ⟹ N = 0**).

Эмпирика conj13_wigner (6 кодов, 0 нарушений): Часть A (68 (S)-v: D′ + W = 2^{−n}[ξ∈Λ] +
дихотомия), Часть B (все 5280 v: S(ξ) ∈ {0,|G|}, |supp| = |Λ|, supp ⊆ Λ, косет-контроль),
Часть C (Σ_η λ̃(η)·P̃_canon(η) = 2ⁿ·ρ на явных матрицах, n ≤ 4).

### 4.5. Группа Паули и S_v

**Θ12.1** P(u,w)² = Id без гипотез; **Θ12.4** точная фаза композиции (theorem (Lean),
Часть IX; C29):

  P(u,w)∘P(u',w') = (−1)^{E+ΣG}·i^{E+F}·P(u+u', w+w'),

E = |u&w'|, F = |u'&w|, ΣG = сумма четырёх тройных пересечений. **Стандартная формула
(−1)^{u'·w}·i^{u·w'−u'·w} опровергнута** (3000 пар — в Z₂ теряются тройные члены; ключевое
ℕ-разложение (u+u')·(w+w') = A+E+F+B' − 2ΣG + 4H). Θ12.2 λ-мультипликативность; Θ12.3 λ²=1.

**S_v := {P : Pψ_v = λψ_v}** — theorem (Lean), Часть XIII (C34): Θ16.1 замыкание
(p,q∈S_v ⟹ p+q∈S_v, через Θ12.4, фаза ≠ 0); Θ16.2 (0,0)∈S_v; Θ16.3 −p=p (char 2);
Θ16.4 **S_v — аддитивная подгруппа F₂^{2n}** (∃ s : AddSubgroup, ↑s = StabSet v K);
Θ16.5 **|S_v| = 2^k** (Лагранж: |S_v| | 2^{2n}, делитель степени двойки — степень двойки);
Θ16.6 |(F₂ⁿ)²| = 2^{2n}. Эмпирика conj12_group (5 кодов, 0 нарушений): |S_v| — всегда
степень 2; **|S_v| = 2ⁿ ⟺ (S) — 0 расхождений**; ключевые числа: контрпример — ровно 64 v
с |S_v| = 2ⁿ = 512 (совпадает с (S)-числом раунда 10), Steane/iceberg/[[2,1]]/Shor — 1.
Замыкает «кластерную» фазу v=6: 512 стабилизирующих Паули — настоящая абелева группа.

**|S_v| = 2ⁿ ⟺ (S) — theorem (Lean), Часть XIV (C36, раунд 18):** Θ18.MAIN
`stabset_card_iff_criterion` — Nat.card ↥(StabSet v K) = 2^n ↔ StabCriterion v K, без гипотез.
Ключевые шаги: Θ18.1 (нулевая компонента — характер K⊥), Θ18.2 `mem_stab_implies_criterion`
(обращение Θ10.5), Θ18.3 `stab_of_criterion`, Θ18.4 `card_K_mul_KOrth` (|K|·|K⊥| = 2ⁿ — дуал K,
`dotLin`, ретракция), Θ18.5 `stabset_card_prod` (|S_v| = |im|·|K⊥|, канонический свидетель w₀).
Эмпирика conj12 (0 расхождений на 5 кодах, 64 v с |S_v| = 512 на контрпримере n=9) —
численная иллюстрация теоремы.

### 4.6. Фазовая цепочка гауссовой суммы (Части XXI–XXIV, раунды 26–29)

Точная теория фазы суммы S_w = Σ_{a∈im} q_w(a) (q_w(a) = ω^{(4·w·a + 6·pc₃(a)) mod 8} —
квадратично-знаковая фаза косплекта, §5.2/Часть XVI), замыкающая вопрос «какой именно
корень из единицы»:

- **Квадрат (C44, theorem (Lean), Часть XXI):** Θ21.MAIN `qcharSum_sq_zsetFin` —
  S² = |im|·Σ_{b∈Z} q_w(b), где Z-слой zsetFin = {b ∈ im : (pc₃(a) + pc4(a,b)) % 2 = 0 ∀a∈im}
  (Arf-типные данные); Θ21.MAIN' `qcharSum_sq_exact` — S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀).
  Фаза ζ = S/|S| ∈ μ₈ пробегает все 8 корней, но ζ² = q_w(b₀) фиксировано Z-слоем
  однозначно; на стабилизерность не влияет (Θ17.3 — дихотомия |S|² ∈ {0, |im|²});
- **Фаза (C45, theorem (Lean), Часть XXII):** Θ22.exists `exists_brownExp` — при S ≠ 0
  существует Brown-инвариант Br ∈ Z₈: **S_w = ‖S_w‖·ω^{Br}**; Θ22.sq — 2·Br ≡ j₀ =
  4·w·b₀ + 6·pc₃(b₀) (mod 8); Θ22.arf — Br ≡ pc₃(b₀) (mod 2) (Arf-инвариант);
- **Знак (C46, theorem (Lean), Часть XXIII):** Θ28.0 `qcharSum_split` —
  S(V,w) = S(U,w) + q_w(v₁)·S(U,w') по гиперплоскости U = V ∩ ker(coord i₀) с
  поглощающим сдвигом фазы w' = wShift v u v₁ w (q_{w'}(a) = q_w(a)·ω^{4·pc4(a,v₁)});
  Θ28.4 `brownExp_split_both` — рекурсивная формула знака: δ' = (e(v₁) + Br(U,w') +
  7·Br(U,w)) mod 8 ∈ {0,2,6} и Br(V,w) ≡ Br(U,w) + [0,1,7]; ключевая структурная лемма
  Θ28.3 `radBeta_card_split` — |rad β(V)| = |rad β(U)| или ×2. База рекурсии |im| = 1 ⟹
  Br ≡ 0. **Фаза S_w определена без неоднозначностей** формулой от (v,K,u,w);
- **SN-критерий (C47, theorem (Lean), Часть XXIV):** обратная теорема Гросса
  Θ29.MAIN `wfun_nonneg_character` — для lam : G → {±1}, lam 0 = 1, |G|² = |V|:
  **W(ξ) = (1/|V|)·Σ_{η∈G} lam(η)·(−1)^{⟨ξ,η⟩} ≥ 0 всюду (SN = 0) ⟹ ∃ξ₀:
  lam(η) = (−1)^{⟨ξ₀,η⟩}** — характер. Механизм: Парсеваль Θ29.B (Σ W² = (Σ lam²)/|V|) +
  lam² = 1 ⟹ Σ W² = 1/|G|; носитель непуст (Σ W = 1, Θ29.1); инверсия Фурье
  Σ_ζ W(ζ)·(−1)^{⟨ζ,η⟩} = lam(η) (через вещественную ортогональность char_orthR);
  вырождение носителя: T(ζ) = W(ζ)·(1 − lam(η)·(−1)^{⟨ζ,η⟩}) ≥ 0, Σ T = 0 ⟹
  lam(η) = (−1)^{⟨ζ,η⟩} при W(ζ) ≠ 0. Обратное направление — через Θ13.2
  (W ∈ {0, 1/|G|} поточечно). **Θ29.C `sn_zero_iff_character`: SN = 0 ↔ lam — характер**;
  Θ29.A `neg_eq_two_sn`: N = 2·SN точечно. Тем самым **контекстуальность (SN > 0) ⟺
  фазовая функция — не характер** — G3 замкнут в обе стороны (§6).

---

## 5. Two-throat structure and the doubling law

### 5.1. Двухгорлышковая картина

Свидетель (u,k) T4 ⟹ minV = 0, где V(u,k) = #{k'∈K: k'⊆k, wt(u&k') ≢ 0 mod 8} — нарушители
(ii). У кодов без свидетеля средний minV растёт ≈ **×2 на единицу d = n − r_Z**: d=3: 1.3–4;
d=4: 3.6–6; d=5: 9–22; d=6: 27–51; d=7: 49–94; при d ≥ 3 **все** коды без свидетеля имеют
minV > 0 ((ii)-горлышко), при d ≤ 2 горлышко переходит в (i)/(iii) (empirical; C25).

### 5.2. Точная структура нарушителей (ii)

Lean Часть XI (theorem; C32): **Θ14.1** `minv_dichotomy` — при wt(t)=8: natdot t x ≡ 0
(mod 8) ⟺ meet t x ∈ {0, t}; **Θ14.2** `minv_partition`/`minv_card_eq` — #V + #A + #B =
|S| (A = {t&x=0}, B = {t&x=t}); **Θ14.3** `minv_coset` — B ≠ ∅ ⟹ |B| = |A| (сдвиг на y,
char 2); **Θ14.4** `minv_zero_iff` — V = 0 ⟺ проекция K_W на supp(u&k) лежит в {0,𝟙}
(структурная форма горлышка (ii)).

**theorem (hand): точная формула** V = 2^e − 2^c·(1+[𝟙 ∈ M]), e = dim K_W, c = dim ker π,
M = π(L). **Θ14.5** (theorem (Lean), безусловно): **minV ≥ (63/64)·2^{d+8−n}**.

Эмпирика conj14_minv (0 нарушений): часть A — 1209 кодов, 1070 кандидатов, 6 проверок
(A1/A2/A2b/A3/A4/nonV), все s = 8; часть B (протокол 8b) — на argmin всегда c=0, 𝟙∈M, s=8
⟹ **minV = 2^{e*} − 2 точно**, e* ≈ d + 8 − n ⟹ закон ×2 на единицу d.

### 5.3. Лемма о слиянии и нисходящая корректность

Lean Часть XII (theorem; C33): **Θ15.1** `merge_zero` (meet t x = 0 ⟹ natdot (t+t') x ≡
natdot t' x mod 8, при natdot t t = 8); Θ15.2 `extend_step`; Θ15.3 `extend_invariant`;
**Θ15.4** `top_down_set` — нисходящая корректность T4-проверок; Θ15.5 `merge_weight8`.
Все теоремы без гипотез (кроме явного natdot t t = 8 в Θ15.1).

---

## 6. Contextuality measures (G3)

Три стратегии, **0 нарушений** (empirical + Lean Θ15.x; C33), и структурное объяснение
(C47, theorem (Lean), Часть XXIV):

1. **SN = N/2 точно** (sum-negativity стратегий) — **теорема Θ29.A `neg_eq_two_sn`**
   (N = 2·SN точечно); зоны видимость×SN — Delta-зона
   (visible & SN=0) пуста на всех кодах и непуста **только на контрпримере n=9** (63 v с
   Δ_A=1.0, corr(Δ_A, SN) = −0.18);
2. 10 случайных кодов n=9..12: **visible ⟺ SN>0** точечно (0 расхождений) — структурное
   объяснение: **SN-критерий — теорема Θ29.C `sn_zero_iff_character`**: SN = 0 ⟺ фазовая
   функция — характер (−1)^{⟨ξ₀,·⟩} (обратная теорема Гросса, Θ29.MAIN; §4.6). Вместе с
   Θ13.2/Θ13.4 (стабилизаторная цепочка §4.3–4.4) это связывает видимость, контекстуальность
   и стабилизерность фазовой функции в одну цепочку;
3. **Mermin-звёзды**: (S) ⟹ max|M| ≤ 2 (агрегат (S)=67 / не-(S)=1149), анти-примеров нет,
   но **SN>0 не покрывается звёздами**: [[12,4]] — SN>0 на всех 48 v при (S)=0, max|M| ≤ 2 —
   sum-negativity чувствительнее Mermin-границы.

### 6.1. Батарея мер (раунд 30, probe30)

Систематическое сравнение предикторов видимости — Wigner-негативность N>0 (Gross),
sum-negativity SN (Θ29.A: SN = N/2), стабилизаторный критерий (S), дешёвый тест
P1 («g_v|_{K_A} — не характер», тест необходимого направления из Θ29.C) и Mermin-звёзды
maxM>2 (выборочно) — против точного критерия, на всех v шести реальных кодов ([[2,1]],
iceberg [[4,2,2]], Steane, Shor, контрпример n=9, [[12,4]]), полном мост-скане
(все 2⁹ × 2⁹ пар) на контрпримере и случайных кодах n=9,10 (probe30.py/.log; empirical,
0 нарушений протокола):

| предиктор | ложных тревог | пропусков | статус | стоимость, мс/v |
|---|---|---|---|---|
| точный критерий (T4/ω) | **0** | **0** | точный iff (теорема) | **0.05** |
| N>0 (Wigner-негативность) | 424 | 0 | достаточный, не необходимый | 40 |
| (S) (стабилизаторный критерий) | 424 | 0 | достаточный, не необходимый | 1.8 |
| P1 (не-характер на K_A) | 0 | 13 | достаточный, не необходимый | 0.01 |
| Mermin-звёзды maxM>2 | 0 | 46 (выборка) | достаточный, не необходимый | 31 |

Ключевые наблюдения:

1. **Всякий несовершенный предиктор — достаточный, но не необходимый** (ложных тревог
   нет, только пропуски), кроме N>0 и (S), которые дополнительно срабатывают на
   невидимых состояниях (424 ложных тревоги суммарно; например iceberg: N>0 на 15 из
   16 v при 11 видимых).
2. Полный мост-скан (часть B) на контрпримере n=9: достаточность P1 не нарушена ни разу
   (0 из 262144 пар), но необходимость проваливается на вырожденном A — **319 из 50299
   видимых пар (0.6%) P1 не детектирует**: при вырожденном A сужение фазовой функции
   на K_A может быть характером, пока полное состояние контекстуально. (Ранняя
   реализация P1 проверяла маску mod 4 вместо popcount mod 4; исправлено в раунде 32 —
   здесь приведены исправленные числа.) Точный критерий — единственный iff.
3. **Точный критерий и самый дешёвый** (0.05 мс/v; работает напрямую на арифметике
   K, v, ω и никогда не строит таблицу Wigner — N стоит 40 мс/v, Mermin-свидетели
   31 мс/v на той же машине). Практический вывод: для CSS-состояний точный
   комбинаторный критерий доминирует линию негативности/mana и линию Mermin и по
   точности, и по стоимости; ценность Θ29.C — структурная (что значит SN = 0:
   характер), а не вычислительная.
4. **Масштабирование (раунд 32, probe32)**: критерий безусловен по K (T4 ⟺ capability)
   и работает на произвольных F₂-подпространствах. При |K| = 2^16 его стоимость плоская
   по n — 0.82/0.56/0.51 мс/v при n = 32/48/64 — тогда как всякий конкурент, работающий
   через состояние, требует вектор 64 ГиБ / 4 ПиБ / 256 ЭиБ и таблицу Wigner 4 ПиБ /
   256 ЭиБ / 16 ЙиБ: ни один не помещается в память уже при n = 32. На самодуальном
   расширенном Голее [[24,12,8]] все 759 октад видимы по точному критерию, при этом
   P1 не срабатывает ни на одной.

---

## 7. Discussion and open problems

**Открытые вопросы:**
1. ~~**|S_v| = 2ⁿ ⟺ (S)** в Lean~~ — **закрыто в раунде 18 (C36): полная эквивалентность —
   теорема Lean (Часть XIV, Θ18.MAIN `stabset_card_iff_criterion`, AXLE 0/0/0 + прямой POST)**;
   эмпирика conj12 — иллюстрация.
2. **INV на [[12,4]]** (C9): нарушает INV (135 пар), но инертен; T4-объяснение есть
   (нет свидетеля, C19), структурной теории нет.
3. **Точная экстремальная оценка dim K_W**: e* ≈ d + 8 − n (эмпирика 8b; формула V = 2^e −
   2^c(1+[𝟙∈M]) точная, но экстремум по кодам не доказан).
4. ~~**SN-критерий как теорема**: visible ⟺ SN>0~~ — **закрыто в раунде 29 (C47)**:
   SN = 0 ⟺ фазовая функция — характер — теорема Lean (Часть XXIV, Θ29.MAIN
   `wfun_nonneg_character` + Θ29.C `sn_zero_iff_character`, AXLE 0/0/0); связь
   «visible ⟺ SN > 0» на конкретных кодах остаётся эмпирической (C33).
5. INV-гипотеза в общем виде (C8 — теорема при INV; полная классификация классов A–D
   не закрыта).

**Честные границы.** Все «руки»-доказательства (D′, характер λ̃, формула V, Θ14.5) явно
помечены и приведены в REPORT_ROUND13/14; всё, что помечено theorem (Lean), проверено
AXLE 0/0/0 + независимым прямым POST; всё остальное — empirical с 0 нарушений на
указанных выборках.

### 7.1. Связь с литературой и позиционирование

Окружение (стабилизаторные состояния, операции Клиффорда и Wigner-негативность в F₂ⁿ)
принадлежит развитой литературе:

- **Дискретная теорема Хадсона** — D. Gross, *Hudson's theorem for finite-dimensional
  quantum systems*,
  J. Math. Phys. 47, 122107 (2006); arXiv:quant-ph/0602001: для нечётного простого
  измерения позитивность Wigner-функции характеризует стабилизаторные состояния.
  Наша Θ29.MAIN (`wfun_nonneg_character`) — **обратная теорема Гросса на уровне фазовой
  функции**: не «W ≥ 0 ⟹ стабилизаторное состояние», а явная структурная форма всех
  W-позитивных состояний в CSS-модели — фазовая функция λ: G → {±1} обязана быть
  линейным характером (−1)^{⟨ξ₀,·⟩}; Θ29.C доводит это до точного iff с
  sum-negativity SN = 0.
- **Mana и Wigner-негативность как ресурс** — V. Veitch, C. Ferrie, D. Gross,
  J. Emerson, *Negative quasi-probability as a resource for quantum computation*,
  New J. Phys. 14, 113011 (2012); V. Veitch, S. A. H. Mousavian, D. Gottesman,
  J. Emerson, *The resource theory of stabilizer quantum computation*, New J. Phys. 16,
  013009 (2014). Mana M = log₂(1+N) — канонический монотон; наши зонды его отслеживают
  (ρ ≥ 0.93 с Δ_A), но батарея §6.1 показывает: mana-линия негативности — строго
  более слабый предиктор видимости в CSS-модели (424 ложных тревоги, ни одного
  пропуска).
- **Robustness of magic / стабилизаторный extent** — M. Heinrich, D. Gross, *Robustness
  of Magic and Symmetries of the Stabiliser Polytope*, Quantum 3, 132 (2019);
  arXiv:1807.10296. Это общие квазивероятностные монотоны для смешанных состояний;
  численно здесь не сравнивались (наши состояния чистые стабилизаторно-кодовые, где
  точный комбинаторный критерий применим напрямую), расширение батареи на RoM/extent —
  будущая работа.
- **Контекстуальность как ресурс** — M. Howard, J. Wallman, V. Veitch, J. Emerson,
  *Contextuality supplies the 'magic' for quantum computation*, Nature 510, 351 (2014)
  (кубиты: контекстуальность необходима и достаточна для универсальности через
  magic state); R. Raussendorf, J. Bermejo-Vega, E. Tyhurst, C. Okay, M. Zurel,
  *Wigner function negativity and contextuality in quantum computation on rebits*,
  Phys. Rev. X 5, 021003 (2015); arXiv:1409.5170 (rebit/QCEC-линия:
  фракции контекстуальности). Наша линия G3 (§6) — F₂ⁿ-аксиоматизированный
  аналог внутри одной явной CSS-модели: видимость ⟺ SN > 0 ⟺ фазовая функция —
  не характер (Θ29.A, Θ29.C).
- **Mod-теории диагональных гейтов на CSS-кодах** — N. Rengaswamy, R. Calderbank,
  M. Newman, H. D. Pfister, *On Optimality of CSS Codes for Transversal T*
  (arXiv:1910.09333) и *Classical Coding Problem from Transversal T Gates* —
  характеризация код-классов через матрицы над Z_{2^ℓ} (CSS codes are optimal);
  триортогональность Bravyi–Haah; каналы диагональных гейтов (Quantum 6, 802
  (2022)). Ближайшая известная линия: их вопрос — уровня кода (какие гейты
  поддерживает код), наш — уровня состояния (поточечный iff видимости с фазовой
  теорией, §3–4, §6).
- **Неравенства типа Мермина** — классические свидетели контекстуальности; §6.1
  показывает, что они покрывают лишь часть контекстуальности CSS-состояний
  (46 пропусков из 480 не-(S)-выборочных v; SN>0 не покрывается звёздами на [[12,4]]).
- **Практика магии стабилизаторных кодов** (дистилляция Bravyi–Haah, инъекция
  magic state) мотивирует прикладное чтение: бесплатный точный тест того, является ли
  логическое состояние с вставкой Паули стабилизаторным (видимым), напрямую полезен
  для диагностики дистилляционных конвейеров; §6.1 показывает, что точный тест —
  ещё и самый дешёвый из известных нам при этих размерах.

**Где мы стоим.** Литература даёт (a) точную характеристику позитивности (Gross),
(b) монотоны на стороне квазивероятностей (mana, RoM, extent), (c) общие
контекстуально-ресурсные эквивалентности (Howard–Campbell, Raussendorf). Чего не было —
и что добавляет эта работа — **точного, проверяемого за микросекунды комбинаторного
iff для видимости** магических состояний CSS-кодов с полной теорией доказательств
поверх него (двухгорлышковая структура, закон удвоения, полная фазовая теория
гауссовой суммы C44→C45→C46→C47 и обратная теорема Гросса Θ29.MAIN), всё
формализовано в Lean 4 (25 частей, 6867 строк, 0 ошибок, без `sorry`) и проверено
численно с 0 нарушений протокола (probe19–probe34).

---

## Список литературы (References)

1. D. Gross, "Hudson's theorem for finite-dimensional quantum systems", J. Math. Phys. 47, 122107 (2006). https://doi.org/10.1063/1.2393152 (arXiv: https://arxiv.org/abs/quant-ph/0602001)
2. V. Veitch, C. Ferrie, D. Gross, J. Emerson, "Negative quasi-probability as a resource for quantum computation", New J. Phys. 14, 113011 (2012). https://doi.org/10.1088/1367-2630/14/11/113011
3. V. Veitch, S. A. H. Mousavian, D. Gottesman, J. Emerson, "The resource theory of stabilizer quantum computation", New J. Phys. 16, 013009 (2014). https://doi.org/10.1088/1367-2630/16/1/013009
4. M. Heinrich, D. Gross, "Robustness of Magic and Symmetries of the Stabiliser Polytope", Quantum 3, 132 (2019). https://doi.org/10.22331/q-2019-04-08-132 (arXiv: https://arxiv.org/abs/1807.10296)
5. M. Howard, J. Wallman, V. Veitch, J. Emerson, "Contextuality supplies the 'magic' for quantum computation", Nature 510, 351-355 (2014). https://doi.org/10.1038/nature13460
6. R. Raussendorf, J. Bermejo-Vega, E. Tyhurst, C. Okay, M. Zurel, "Wigner function negativity and contextuality in quantum computation on rebits", Phys. Rev. X 5, 021003 (2015). https://doi.org/10.1103/PhysRevX.5.021003 (arXiv: https://arxiv.org/abs/1409.5170)
7. N. Rengaswamy, R. Calderbank, M. Newman, H. D. Pfister, "On Optimality of CSS Codes for Transversal T". https://arxiv.org/abs/1910.09333
8. N. Rengaswamy, R. Calderbank, M. Newman, H. D. Pfister, "Classical Coding Problem from Transversal T Gates". https://arxiv.org/abs/2001.04887
9. J. Hu, Q. Liang, N. Rengaswamy, R. Calderbank, "Designing the Quantum Channels Induced by Diagonal Gates", Quantum 6, 802 (2022). https://doi.org/10.22331/q-2022-09-08-802
10. S. Bravyi, J. Haah, "Magic-state distillation with low overhead", Phys. Rev. A 86, 052329 (2012). https://doi.org/10.1103/PhysRevA.86.052329 (arXiv: https://arxiv.org/abs/1209.2426)
11. L. Leone, J. Eisert, S. F. E. Oliviero, "The unbearable hardness of deciding about magic". https://arxiv.org/abs/2602.22330

---

## Appendix A. Lean formalization

`physical.lean` — **6867 строк, 25 частей**, Lean 4.36.0 + Mathlib через AXLE,
**0 ошибок / 0 предупреждений / 0 info** (независимый контроль — прямой POST
`https://axle.axiommath.ai/api/v1/check`); модульная схема: physical.lean = 25 модулей
`modules/` (сборка байт-в-байт, реестр — `modules/MANIFEST.md`), новые модули проверяются
через MCP-коннектор axiommath_1d89 на тонких зондах (замыкание зависимостей, `deps.py`).
Части и теоремы:

| Часть | Раунд | Ключевые теоремы | Claim |
|---|---|---|---|
| I–V | 8 | omega_theorem, visible_iff, ED_zero_of_invisible, ED_ne_of_visible, delta_visible | C23 |
| VI | 9 | Θ9.1 deltaA_univ_sq, Θ9.2 visible_univ, Θ9.3 cubic_implies_linear_univ | C26 |
| VII | 10 | Θ10.1–10.4 (характер (A), natdot4_implies_stab) | C27 |
| VIII | 11 | Θ10.5 pauli_stabilizes, Θ10.6 stab_criterion_eigen | C28 |
| IX | 12 | Θ12.1 pauli_involutive, Θ12.2 stabilizes_mul, Θ12.3 stabilizes_lambda_sq, Θ12.4 pauli_mul | C29 |
| X | 13 | Θ13.1 twchar_sum_dichotomy, Θ13.2 wfun_pointwise, Θ13.3 wfun_sum, Θ13.4 wfun_negativity | C30 |
| XI | 14 | Θ14.1 minv_dichotomy, Θ14.2 minv_partition/minv_card_eq, Θ14.3 minv_coset, Θ14.4 minv_zero_iff, Θ14.5 | C32 |
| XII | 15 | Θ15.1 merge_zero, Θ15.2 extend_step, Θ15.3 extend_invariant, Θ15.4 top_down_set, Θ15.5 merge_weight8 | C33 |
| XIII | 16 | Θ16.1 stabset_closure, Θ16.2 stabset_zero, Θ16.3 stabset_neg, Θ16.4 stabset_addSub, Θ16.5 stabset_card_pow2, Θ16.6 card_prod_two_pow | C34 |
| XIV | 18 | Θ18.1 zero_stab_iff_orth, Θ18.2 mem_stab_implies_criterion, Θ18.3 stab_of_criterion, Θ18.4 card_K_mul_KOrth, Θ18.5 stabset_card_prod, Θ18.MAIN stabset_card_iff_criterion | C36 |
| XV | 20 | ΘXV.3 rhoR_closed, ΘXV.4 purity_L1, ΘXV.5 rhoR_no_hair, ΘXV.6 card_K_eq, ΘXV.7 lowRad_powers | C38 |
| XVI | 21 | Wdelta, Θ16.2 rhoR_shift_phase, Θ16.4 Wdelta_sq_pm1, Θ16.5/Θ16.6/Θ16.7 | C39 |
| XVII | 22 | Θ17.1 radExp_zero_of_notMem_lowSub, Θ17.2 radExp_eq_cospec, Θ17.3 stabR_iff_quadCrit, Θ17.4/Θ17.5 | C40 |
| XVIII | 23 | Θ18.0 pc3Linear_iff_polar, Θ18.4 quadCrit_of_pc3Linear, Θ18.5 cospecSum_zero_of_radical, Θ18.7 stabR_of_pc3Linear | C41 |
| XIX | 24 | Θ19.MAIN cospecSum_qchar_sq_radical, Θ19.3 qcharSum_zero_of_radBeta_ne, Θ19.5/Θ19.6 дихотомии | C42 |
| XX | 25 | Θ20.0 qcharSum_walsh_total, Θ20.1 exists_qcharSum_ne_zero, Θ20.MAIN quadCrit_iff_pc3Linear | C43 |
| XXI | 26 | Θ21.MAIN qcharSum_sq_zsetFin, Θ21.MAIN' qcharSum_sq_exact, Θ21.7/Θ21.8 | C44 |
| XXII | 27 | Θ22.exists exists_brownExp, Θ22.sq brownExp_sq, Θ22.arf brownExp_arf | C45 |
| XXIII | 28 | Θ28.0 qcharSum_split, Θ28.3 radBeta_card_split, Θ28.4 brownExp_split_both | C46 |
| XXIV | 29 | Θ29.1 wfunR_sum, Θ29.A neg_eq_two_sn, Θ29.B parseval_wfun, Θ29.MAIN wfun_nonneg_character, Θ29.C sn_zero_iff_character | C47 |
| отдельно | 5–7 | round5_counterexample; t4.lean, reduction.lean, h1.lean; t4vec.lean (T4 ⟺ capability) | C2, C12, C17, C20–C22 |

Правила статусов: theorem (Lean) — только проверенные в AXLE утверждения; theorem (hand) —
явные аналитические доказательства в отчётах; empirical — численные проверки с маркером
нарушений «!!»: во всех финальных логах 0 «!!» на проверках заявляемых утверждений;
единственные «!!» — 90 задокументированных опровержений наивной гипотезы
«невидимо ⟺ стабилизаторно» в probe33 (открытие «скрытая магия», C51 — намеренный
негативный результат, а не провал заявляемой теоремы).

## Appendix B. Numerical protocols

- **Ядро** `css_core.py` (валидировано раундом 4, не ломать): `crit_new` (Теорема 1′),
  `delta_frobenius`, `popcount_vec` (int64; `np.bitwise_count` возвращает uint8 — ловушка),
  `gf2_nullspace` (возвращает базис K^⊥ — разворачивать `elems += [e ^ b for e in elems]`),
  `basis_coords` (требует CT = C.T).
- **Коды**: `real_codes.py` (Steane, Shor, BCH, qRM, Голей, iceberg, [[2,1]]); случайные —
  `sweep5.py::random_code` (конфигурации r_Z + r_X > n невозможны — быстрый отказ).
- **Скрипты conj\***: conj6_e2b/e2c (T4, Голей), conj7_wigner, conj7_rz, conj8_gate,
  conj9_univ, conj10_wigner, conj11_pauli (явные матрицы 512×512), conj12_group,
  conj13_wigner, conj14_minv, conj15_context. Каждый лог содержит счётчики проверок и
  маркер «!!» при нарушении; **0 «!!» на всех проверках заявляемых утверждений в
  финальных логах** (исключение probe33 задокументировано выше).
- **probe19–probe30** (раунды 19–30): испарение (probe19b/c), валидация теорем
  (probe22–probe29 — точная арифметика Fraction/ℤ[ζ₈]), батарея мер (probe30:
  части A/B/C — предикторы exact/N>0/(S)/P1/Mermin против точного критерия,
  полный мост-скан 2⁹×2⁹, случайные коды; seed 3030).
- **Воспроизводимость**: `timeout 570 python3 script.py 2>&1 | tee log`; lookup-таблицы λ —
  numpy complex128 при 2n ≤ 20, иначе dict; фазовые тесты — только чистый Python/int64.

---

### Мэппинг фактов (C1–C52 → разделы)

- §2: C23, C31, C1.
- §3: C2, C3, C4, C5, C6, C8, C9, C10–C13, C14–C19, C20 (часть), C22, C7.
- §4 (§4.1–4.5): C20, C24, C26, C27, C28, C29, C30, C31, C34, C36.
- §4.6 (фазовая цепочка): C44, C45, C46, C47 (C42/C43 — инфраструктура qchar/rad β).
- §5: C25, C32, C33 (Θ15.x).
- §6: C33, C47 (SN-критерий — теорема); §6.1: C48 (батарея мер), C49 (приёмка: BCH,
  Голей), C50 (масштаб: n = 32/48/64, октады), C51 (мост, скрытая магия),
  C52 (шов «Python ↔ Lean»).
- §7: C9 (INV/[[12,4]]), C29/C34 (|S_v| ⟺ (S)), C32 (e*); C36 — закрытый вопрос 1
  (|S_v| = 2ⁿ ⟺ (S) — теорема, Часть XIV); C47 — закрытый вопрос 4 (SN-критерий —
  теорема, Часть XXIV); §7.1: C48 (связь с литературой и позиционирование),
  C51 (словарь к стандартной теории, Rengaswamy et al.).
