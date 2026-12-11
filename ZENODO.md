# Zenodo: подготовка и подача (инструкция)

Целевой депозит: препринт + формальный контур + протоколы проверки, с присвоением DOI.
Zenodo бесплатен, без модерации, принимает ~10 минут, даёт DOI сразу после публикации.

## 1. Что загружать (чеклист файлов)

Обязательно (публикационный слой):

| Файл | Роль |
|---|---|
| `PREPRINT_EN.pdf` | статья (PDF, 11 стр., английский) — главный файл депозита |
| `publication/main.tex` | LaTeX-исходник статьи (для компиляции и arXiv) |
| `PREPRINT_EN.md` / `PREPRINT.md` | Markdown-исходники (английский + русский) |

Формальный контур (воспроизводимость заявлений «theorem (Lean)»):

| Файл | Роль |
|---|---|
| `physical.lean` | полная формализация: 25 частей, 6867 строк, 0/0/0, без `sorry` |
| `modules/` (каталог целиком) | модульная схема (25 модулей) + `MANIFEST.md` + `deps.py` + `split_modules.py` |
| `axle.py` | клиент проверки (Lean 4.36.0 + Mathlib) |

Численные протоколы (воспроизводимость заявлений «empirical»):

| Файл | Роль |
|---|---|
| `css_core.py`, `real_codes.py` | ядро (критерий, Δ_A, GF(2)) и коды (Steane, Shor, BCH, Голей, iceberg, [[2,1]]) |
| `probe30.py/.log` … `probe34.py/.log` | раунды 30–34: батарея мер, приёмка, масштаб, мост, шов |
| `conj6_*.py` … `conj15_*.py` + логи | ранние проверки (по желанию — можно ограничиться probe30–34) |

Документация:

| Файл | Роль |
|---|---|
| `README.md`, `CLAIMS.md` (C1–C52), `HANDOFF.md` | реестр фактов и состояние проекта |
| `REPORT_ROUND30.md` … `REPORT_ROUND34.md` | отчёты раундов |
| `LICENSE` | лицензия (создать — см. §3) |

Не загружать: промежуточные файлы (`xx*_part.lean`, `xx*_slim.lean`, `micro_probe*`),
черновики, песочные скрипты вне протоколов.

## 2. Метаданные депозита

- **Upload type:** Publication → Preprint.
- **Title:** Visibility of magic states in CSS codes: an exact combinatorial criterion
  and the Pauli-stabilizer group structure
- **Creators:** Serebryakov, Alexander A. — аффилиация: Independent researcher,
  Cheboksary, Russia. (Рекомендация: заранее завести ORCID на orcid.org и привязать
  к Zenodo — имя в депозите будет связано с постоянным идентификатором автора.)
- **Description:** вставить аннотацию из `PREPRINT_EN.md` (раздел Abstract).
- **Keywords:** quantum error correction; CSS codes; magic states; fault tolerance;
  contextuality; Wigner functions; stabilizer states; formal verification; Lean 4;
  mathlib
- **Publication date:** дата подачи. **Language:** en (основной файл), ru (рабочая версия).
- **License:** CC-BY-4.0 (текст + данные; для кода допустима та же CC-BY-4.0 либо MIT —
  Zenodo разрешает одну лицензию на депозит, поэтому проще CC-BY-4.0 на всё).
- **Related identifiers:** → is supplemented by this upload / is derived from:
  `https://github.com/aL05flas/magic-visibility-css` (публикационный репозиторий;
  рабочая история — `https://github.com/aL05flas/magic-css`).
- **Funding:** пусто (нет гранта).
- **Notes:** строка о сотрудничестве с ИИ — та же, что в сноске статьи: «Formalization,
  proofs and numerical experiments were carried out in collaboration with the GLM 5.3
  Flash large language model (Mistral AI); the author formulated the problem, directed
  the research and verified the results. Following arXiv policy, AI systems are not
  listed as authors.»

## 3. LICENSE

Файл `LICENSE` (CC BY 4.0) уже в репозитории — дополнительно выбрать CC-BY-4.0
в метаданных депозита.

## 4. Пошаговая подача

1. Зайти на https://zenodo.org → Sign up / Log in (через ORCID или GitHub).
2. «+ New upload» → перетащить файлы из чеклиста §1 (или залить zip `magic-css-zenodo.zip`
   — но лучше отдельными файлами: каждый получит собственный URL внутри DOI).
3. Заполнить метаданные §2.
4. (Опционально) «GitHub release»-интеграция: Settings → GitHub → включить репозиторий —
   тогда каждый релиз на GitHub автоматически получает свой DOI. Для разовой подачи
   достаточно ручного депозита.
5. Preview → Publish. DOI вида `10.5281/zenodo.XXXXXXX` присваивается сразу;
   до нажатия Publish депозит можно сохранить черновиком (Draft) и вернуться.
6. После публикации: добавить DOI в README репозитория (строкой «DOI: …» и бейджем).

## 5. После Zenodo — arXiv (quant-ph)

1. Аккаунт на arxiv.org (автор: Serebryakov A.).
2. Endorsement: нужен один подтверждающий — автор, публиковавшийся в quant-ph
   (категория quant-ph включает QC/cs-пересечения). Запрос endorsement через форму
   arXiv (укажите свой новый DOI как доказательство содержания).
3. Подача: single file `main.tex` (или zip с LaTeX-исходником), metadata из Zenodo;
   сноска о ИИ — в thanks/нота. Предмодерация обычно 1–5 дней.

## 6. Статус проверки перед депозитом (аудит 2026-12-11)

- Логи probe30–probe34: 0 «!!» на всех проверках заявляемых утверждений
  (424/46/13/945 — расхождения предикторов, а не нарушения теорем; единственные «!!» —
  90 задокументированных опровержений наивной гипотезы «невидимо ⟺ стабилизаторно»,
  probe33 = открытие C51);
- заявленные цифры сверены с логами: 0.05 мс/v (батарея), 0.82/0.56/0.51 мс/v
  (n = 32/48/64), 0 расхождений fpc/fast (probe34), орбиты 60/36720 (probe33);
- physical.lean: 6867 строк, 25 частей, 0 `sorry`; модуль 25 перепроверен через
  MCP-коннектор axiommath_1d89 (lean-4.36.0): okay true, 0 ошибок;
- документы согласованы: PREPRINT.md / PREPRINT_EN.md / main.tex / CLAIMS.md (C1–C52) /
  README.md / HANDOFF.md / modules/MANIFEST.md.
