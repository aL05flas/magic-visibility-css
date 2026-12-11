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
| `INSTALL.md` | как запускать зонды: команды, тайминги, smoke-тесты, ожидаемые числа |
| `REPRODUCIBILITY.md` | карта: какой claim (C1–C52) чем проверяется в этом репозитории |
| `REPORT_ROUND5.md` … `REPORT_ROUND34.md` | отчёты всех раундов (5–34), на них ссылается CLAIMS.md |
| `probe30.rerun.log` … `probe34.rerun.log` | независимые перепрогоны из этого чекаута — все заявленные числа воспроизведены |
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
- **Related identifiers:**
  - `https://github.com/aL05flas/magic-visibility-css` — relation **isSupplementTo / is derived from** (публикационный
    репозиторий; рабочая история — `https://github.com/aL05flas/magic-css`);
  - работы, на которые ссылается §7.1 препринта, — relation **references** (все проверены):
    `arXiv:quant-ph/0602001` (Gross, J. Math. Phys. 47, 122107);
    `10.1088/1367-2630/14/11/113011`; `10.1088/1367-2630/16/1/013009` (Veitch et al., NJP);
    `10.22331/q-2019-04-08-132` (Heinrich–Gross, Quantum 3, 132);
    `10.1038/nature13460` (Howard et al., Nature 510, 351);
    `10.1103/PhysRevX.5.021003` (Raussendorf et al., rebits);
    `arXiv:1910.09333` и `arXiv:2001.04887` (Rengaswamy et al.);
    `10.22331/q-2022-09-08-802` (Hu et al., diagonal-gate channels);
    `10.1103/PhysRevA.86.052329` (Bravyi–Haah);
    `arXiv:2602.22330` (weak membership hardness).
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

## 7. Обновление уже опубликованного депозита

Опубликованный Zenodo-депозит нельзя править на месте (DOI неизменен) — новая
состояние оформляется новой версией:

1. Открыть депозит на zenodo.org → **«New version»**.
2. Заменить/дозагрузить изменившиеся файлы (см. чеклист §1; изменённые:
   `PREPRINT_EN.pdf`, `PREPRINT_EN.md`, `PREPRINT.md`, `publication/main.tex`,
   `README.md`, `CLAIMS.md`, `HANDOFF.md`; новые: `INSTALL.md`,
   `REPRODUCIBILITY.md`, отчёты раундов 5–29, `*.rerun.log`).
3. Обновить метаданные (Related identifiers — §2, Description — Abstract из
   `PREPRINT_EN.md`), в поле **Version** указать `v1.0` (или `1.0.1` при
   точечных правках), Publication date — дату новой версии.
4. Сохранить → **Publish**: концепт-DOI остаётся тем же, версия получает свой
   DOI вида `10.5281/zenodo.YYYYYYY`; обе версии доступны по концепт-DOI.
5. Если депозит ещё не опубликован (черновик) — просто править поля и файлы
   черновика, затем Publish.

Альтернатива (рекомендуется на будущее): включить GitHub-интеграцию
(zenodo.org → GitHub → включить `aL05flas/magic-visibility-css`) и создать
GitHub release — тег `v1.0` уже есть; каждая release автоматически получает
свой DOI со снапшотом репозитория и обновляется без ручной перезаливки.
