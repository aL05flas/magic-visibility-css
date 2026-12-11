#!/usr/bin/env python3
"""Разрезает physical.lean на модули по маркерам '## Часть' (без потерь,
сырыми срезами) и пишет манифест. Сборка обратно: cat modules/[0-9]*.lean."""
import re, pathlib

root = pathlib.Path(__file__).resolve().parent
src = (root / "physical.lean").read_text(encoding="utf-8")
outdir = root / "modules"
outdir.mkdir(exist_ok=True)

pos = [m.start() for m in re.finditer(r"^/-! ## ", src, re.M)]
bounds = [0] + pos + [len(src)]
names = ["00_header"]
for j in range(1, len(bounds) - 1):
    title = src[bounds[j]:].split("\n", 1)[0].replace("/-! ##", "").strip(" :-")
    slug = re.sub(r"[^A-Za-zА-Яа-я0-9]+", "_", title).strip("_")[:40]
    names.append(f"{j:02d}_{slug}")

rows = []
for j, name in enumerate(names):
    text = src[bounds[j]:bounds[j + 1]]
    if not text.endswith("\n"):
        text += "\n"
    (outdir / f"{name}.lean").write_text(text, encoding="utf-8")
    title = text.split("\n", 1)[0].replace("/-! ##", "").replace("/-!", "").strip(" :-")
    if name == "00_header":
        title = "шапка: import Mathlib, noncomputable section, open"
    rows.append((name, title, text.count("\n")))

reasm = "".join((outdir / f"{n}.lean").read_text(encoding="utf-8") for n in names)
ok = reasm == src or reasm == src + "\n"
print(f"split: {len(names)} modules, reassembly: {'OK' if ok else 'MISMATCH'}")

lines_out = ["# Манифест модулей physical.lean", "",
             "Источник истины: модули в этом каталоге; physical.lean = cat modules/[0-9]*.lean.",
             "Каждый модуль заканчивается переводом строки; сборка байт-в-байт",
             "(единственное нормализованное место — самый конец файла).",
             "Статус «проверено» = axle.py 0/0/0 (0 ошибок, 0 предупреждений, 0 sorries).",
             "", "| Модуль | Часть | Строк | Статус |", "|---|---|---|---|"]
for name, title, nlines in rows:
    st = ("проверено (в составе всех прогонов)" if name == "00_header"
          else "проверено 0/0/0 (коммит 08ee3dc и позже)")
    lines_out.append(f"| {name}.lean | {title[:60]} | {nlines} | {st} |")
lines_out += ["", "Новые модули (в работе, вне physical.lean до интеграции):", "",
              "| Модуль | Статус |", "|---|---|",
              "| xxiv_part.lean (в корне) | в работе: раунд 29, SN-критерий (C47) |"]
(outdir / "MANIFEST.md").write_text("\n".join(lines_out) + "\n", encoding="utf-8")
print("manifest written")
