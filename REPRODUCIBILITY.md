# REPRODUCIBILITY — карта воспроизводимости CLAIMS

Какой блок реестра `CLAIMS.md` чем проверяется **из этого репозитория**.
`CLAIMS.md` — первичный источник; здесь — навигация без правки оригинала.

Обозначения: **probe** — числовой зонд из корня (запуск: `python3
probeNN.py [часть]`, см. `INSTALL.md`); **лог** — закоммиченный
эталонный прогон; **отчёт** — `REPORT_ROUND*.md`; **lean** — проверено
 formal-контуром (axle/MCP, см. `LEAN_GUIDE.md`, `axle.py`); **руки** —
 ручное доказательство (текст в `CLAIMS.md`/отчёте).

| Claim | Утверждение (кратко) | Проверка из этого репо |
|---|---|---|
| C1 | видимость ⟺ Δ_A > 0, 0 расхождений | probe32 (часть A), probe33 (часть E: 0 нарушений), probe34 (звено 2); lean: `physical.lean` (`delta_visible`); руки |
| C2 | контрпример n=9, Δ_A = 0.5 | отчёт: REPORT_ROUND5.md §1; lean: Round5.lean |
| C3 | минимальность n ≥ 9 | руки (REPORT_ROUND5.md §1.2) |
| C4 | второй пример rng 4242, Δ_A = 0.7071 | отчёт: REPORT_ROUND5.md §1.3 |
| C5 | [[12,4]]: cubic_only = 0 на 16 773 120 пар | отчёт: REPORT_ROUND5.md §2 |
| C6 | линейность на Steane/iceberg/[[2,1]] | probe30 (часть A), probe33 (часть E); CLAIMS §2, §4 |
| C7 | r_Z-граница — артефакт конфигураций | лог: conj6_e2b.log; отчёт: REPORT_ROUND5.md §3 |
| C8 | INV ⟹ линейность | руки (CLAIMS §4) |
| C9 | [[12,4]] нарушает INV, но инертен | open (CLAIMS §4); косвенно probe30/probe31 |
| C10 | физический T контрпримера линеен | руки + CLAIMS §1.4 |
| C11 | свипы: 12 274 cubic_only в 95/940 кодах | лог: sweep5b.log; скрипт: sweep5b.py |
| C12 | H1: cubic_only ⟹ ¬INV | руки + лог: conj6_h1.log, conj6_e2.log; lean: h1.lean |
| C13 | ¬INV не sufficient (класс C) | лог: conj6_h1.log, conj6_e2b.log |
| C14 | E4: 7 реальных кодов, 0 расхождений crit↔Δ | лог: real_codes.log; скрипт: real_codes.py |
| C15 | E4: qRM/[[15,7,3]]/Голей — класс C, Голей cubic | лог: real_codes.log |
| C16 | фикс gf2_nullspace | скрипт: real_codes.py; лог: real_codes.log |
| C17 | T4 — точный критерий capability | probe31 (часть A, полный перебор 32768); лог: conj6_e2b.log; lean: t4.lean, t4vec.lean |
| C18 | Голей [[23,1,7]] — cubic_only, Δ_A = 0.1169 | probe31 (часть B: свидетель exact=True, P1=False, Delta_A=0.1169); лог: conj6_e2c.log |
| C19 | [[12,4]]/[[15,7,3]]/[[15,1,3]] без T4-свидетеля | лог: conj6_e2b.log, conj6_e2c.log; теорема C17 |
| C20 | Wigner-негативность ↔ кубическая ветка | probe30 (часть A: столбец N); лог: conj7_wigner.log, conj10_wigner.log; lean: physical.lean Часть VII |
| C21 | random_code: быстрый отказ при r_Z+r_X > n | скрипт: sweep5.py |
| C22 | r_Z-аналитика T4 (окно [7, n−2]) | лог: conj7_rz.log; скрипт: conj7_rz.py |
| C23 | физический слой в Lean (ω, visible_iff, Δ) | lean: physical.lean Часть IV (Часть III — теорема A); отчёт: REPORT_ROUND8.md |
| C24 | mana ↔ видимость, замкнутая форма Δ² (A=univ) | лог: conj8_gate.log; скрипт: conj8_gate.py (§7.1) |
| C25 | анатомия порога r_Z ≥ 7 (minV ~ ×2) | лог: conj8_gate.log (§7.2) |
| C26 | univ-теория (Т9.1–Т9.3) | лог: conj9_univ.log; lean: physical.lean Часть VI; отчёт: REPORT_ROUND9.md |
| C27 | полный критерий (S) (Т10.x) | probe30 (часть A: столбец (S)); лог: conj10_wigner.log; lean: physical.lean Часть VII; отчёт: REPORT_ROUND10.md |
| C28 | (S) ⟹ стабилизаторность (Т10.5/Т10.6) | лог: conj11_pauli.log; lean: physical.lean Часть VIII; отчёт: REPORT_ROUND11.md |
| C29 | групповой слой Поливов (Т12.1–Т12.4) | лог: conj12_group.log; lean: physical.lean Часть IX; отчёт: REPORT_ROUND12.md |
| C30 | обратная сторона Гросса (Θ13.x) | лог: conj13_wigner.log; lean: physical.lean Часть X; отчёт: REPORT_ROUND13.md |
| C31 | каноническая конвенция Wigner | скрипт/лог: conj13_wigner.py/.log (Часть A/C); отчёт: REPORT_ROUND13.md §1 |
| C32 | C25-аналитика: структура нарушителей (ii) | лог: conj14_minv.log; lean: physical.lean Часть XI; отчёт: REPORT_ROUND14.md |
| C33 | G3: видимость ⟺ SN (три стратегии) | лог: conj15_context.log; lean: physical.lean Часть XII; отчёт: REPORT_ROUND15.md |
| C34 | раунд 16 (нисходящая корректность T4) | отчёт: REPORT_ROUND16.md; lean: physical.lean Часть XII |
| C35 | раунд 17 (S_v подгруппа для случайных кодов) | отчёт: REPORT_ROUND17.md; lean: physical.lean Часть XIII |
| C36 | раунд 18 (S_v = 2ⁿ ⟺ (S), полная эквивалентность) | отчёт: REPORT_ROUND18.md; lean: physical.lean Часть XIV |
| C37 | раунд 19 (испарение: точная структура) | probe19/probe19b/probe19c (в корне; лог probe19c.log); отчёт: REPORT_ROUND19.md; lean: physical.lean Часть XV |
| C38 | раунд 20 (квадратично знаковое) | отчёт: REPORT_ROUND20.md; lean: physical.lean Часть XVI |
| C39 | раунд 21 (полный точный L3) | отчёт: REPORT_ROUND21.md; lean: physical.lean Часть XVII |
| C40 | раунд 22 (элементарная классификация) | probe22 (лог probe22.log); отчёт: REPORT_ROUND22.md; lean: physical.lean Часть XVIII |
| C41 | раунд 23 (закон величины im_rad) | probe23 (лог probe23.log); отчёт: REPORT_ROUND23.md; lean: physical.lean Часть XIX |
| C42 | раунд 24 (iff S_Q pc-линейность) | probe24 (лог probe24.log); отчёт: REPORT_ROUND24.md; lean: physical.lean Часть XIX |
| C43 | раунд 25 (полный iff классификации (S_Q)) | probe25 (лог probe25.log); отчёт: REPORT_ROUND25.md; lean: physical.lean Часть XX |
| C44 | раунд 26 (фаза квадрата косплекта, Z-слой) | probe26 (лог probe26.log); отчёт: REPORT_ROUND26.md; lean: physical.lean Часть XXI |
| C45 | раунд 27 (Brown-инвариант Br) | probe27 (лог probe27.log); отчёт: REPORT_ROUND27.md; lean: physical.lean Часть XXII |
| C46 | раунд 28 (рекурсия Br по гиперплоскости) | probe28 (лог probe28.log); отчёт: REPORT_ROUND28.md; lean: physical.lean Часть XXIII |
| C47 | раунд 29 (SN-критерий — теорема, Θ29.MAIN) | probe29 (лог probe29.log); отчёт: REPORT_ROUND29.md; lean: physical.lean Часть XXIV |
| C48 | раунд 30: батарея мер vs точный критерий | probe30 (лог probe30.log — послеправочный прогон); отчёт: REPORT_ROUND30.md |
| C49 | раунд 31: BCH + Голей приёмка | probe31 (лог probe31.log); отчёт: REPORT_ROUND31.md |
| C50 | раунд 32: масштаб n=32–64 + [[24,12,8]] | probe32 (лог probe32.log); отчёт: REPORT_ROUND32.md |
| C51 | раунд 33: скрытая магия + Θ30.main | probe33 (лог probe33.log; реран probe33.rerun.log); отчёт: REPORT_ROUND33.md; lean: physical.lean Часть XXV |
| C52 | раунд 34: шов Python↔Lean | probe34 (лог probe34.log); отчёт: REPORT_ROUND34.md |

## Сводка покрытия

- **Воспроизводится зондами отсюда (числа, seed фиксирован):** C1 (empiric-часть),
  C6, C17 (частично, полный перебор BCH), C18 (свидетель), C20, C22, C24, C25,
  C26, C27, C28, C29, C30, C31, C32, C33, C37, C40–C52.
- **Воспроизводится логами-свидетельствами (прогон в magic-css, лог здесь):**
  C7, C11–C15, C19 (conj*/sweep*/real_codes логи; скрипты для повторного
  прогона присутствуют).
- **Lean-контур:** C1, C2, C12, C17, C20, C23, C26–C30, C32–C47, C51 —
  `physical.lean` (25 модулей в `modules/`, сборка `split_modules.py`,
  проверка `axle.py` + `deps.py`, см. `LEAN_GUIDE.md`).
- **Руки (текст):** C3, C8, C10 и рук-части C12, C30, C32, C33, C45–C47.

## Известные ограничения

- Скрипты C4, C5, C11 (отдельные свип-прогоны раунда 5) — числа в
  REPORT_ROUND5.md и sweep5b.log; точные генераторы прогонов остались в
  magic-css (sweep5.py переносит генератор random_code, сам свип раунда 5
  воспроизводится из лога).
- Ссылки CLAIMS.md/HANDOFF.md на probe-артефакты `xx*_probe.lean` /
  `xx*_slim.lean` (раунды XV–XXV) и `probe26a.py` указывали на рабочие файлы,
  никогда не попадавшие в git-историю (проверено по всем 50 коммитам
  magic-css); в колонках свидетельств они заменены на физически существующие
  эквиваленты (модули `modules/`, итоговые прогоны `physical.lean`), сами
  упоминания сохранены с пометкой «probe-артефакт, не коммитился».
  Содержание этих проверок поглощено `physical.lean` (Части XV–XXV) и
  `probe26.py`; в `REPORT_ROUND20–29.md` исторические упоминания зондов
  оставлены без изменений — там они описывают процесс, а не свидетельство.
- probe19 — семейство из трёх скриптов (probe19.py, probe19b.py,
  probe19c.py); эталонный лог в репо — probe19c.log.
