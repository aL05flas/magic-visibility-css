#!/usr/bin/env python3
"""Собирает тонкий зонд для MCP-проверки нового модуля.

usage: python3 deps.py <target.lean> [outfile]

Зонд = шапка (модуль 00) + замыкание зависимостей по именам из modules/*.lean
+ целевой файл. Комментарии вырезаются (убирает юникод-проблемы MCP и лишний
объём). Строки section/end/variable на верхнем уровне в кусках вырезаются,
вместо них после шапки добавляется `variable {n : ℕ}`.
"""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent
target = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "xxiv_part.lean")
outfile = pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else "slim_probe.lean")

decl_re = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|local\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|notation|alias|example)\s+"
    r"([A-Za-z_\u00c0-\u024f][A-Za-z0-9_'\u00c0-\u024f!?]*)")

def strip_comments(text):
    out, i, n = [], 0, len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("/--", i):
            j = text.find("-/", i)
            i = j + 2 if j != -1 else n
            continue
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if text.startswith("-/", i) and depth > 0:
            depth -= 1; i += 2; continue
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = j + 1 if j != -1 else n
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)

# разбор модулей на куски-декларации
chunks = []  # (module_name, name, text)
for mod in sorted((root / "modules").glob("[0-9]*.lean")):
    lines = mod.read_text(encoding="utf-8").split("\n")
    starts = []
    for i, ln in enumerate(lines):
        m = decl_re.match(ln)
        if m:
            starts.append((i, m.group(2)))
    for j, (i, name) in enumerate(starts):
        end = starts[j + 1][0] if j + 1 < len(starts) else len(lines)
        s = i
        while s > 0 and (lines[s-1].startswith("/--") or lines[s-1].startswith("/-!")
                         or lines[s-1].startswith("--") or lines[s-1].startswith("- ")
                         or lines[s-1].rstrip().endswith("-/")
                         or lines[s-1].startswith("set_option")
                         or lines[s-1].startswith("@[")
                         or lines[s-1].startswith("attribute")
                         or lines[s-1].startswith("variable")
                         or lines[s-1].strip() == ""
                         or (lines[s-1].startswith(" ") and s-1 > 0
                             and lines[s-2-s+1+s-1:s] and False)):
            if lines[s-1].strip() == "" and s - 2 >= 0 and not (
                    lines[s-2].startswith(("/--", "/-!", "--", "-", "set_option", "@["))):
                pass
            s -= 1
            if lines[s].startswith("/--") or lines[s].startswith("/-!"):
                break
        text = "\n".join(lines[s:end])
        chunks.append((mod.name, name, text))

decl_names = {name: text for _, name, text in chunks}
print(f"chunks: {len(chunks)} declarations")

target_text = target.read_text(encoding="utf-8")

def mentioned(text, names):
    res = set()
    for name in names:
        if re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'])", text):
            res.add(name)
    return res

need = set()
frontier = mentioned(target_text, decl_names.keys())
while frontier:
    need |= frontier
    new = set()
    for name in frontier:
        new |= mentioned(decl_names[name], decl_names.keys()) - need
    frontier = new
print(f"dependency closure: {len(need)} declarations")

header = (root / "modules" / "00_header.lean").read_text(encoding="utf-8")
header_lines = [ln for ln in header.split("\n")]

body = []
for modname, name, text in chunks:
    if name not in need:
        continue
    lines = []
    for ln in text.split("\n"):
        if re.match(r"^(section|end|variable)\b", ln):
            continue
        lines.append(ln)
    body.append("\n".join(lines).strip("\n"))

slim = header.rstrip("\n") + "\n\nvariable {n : ℕ}\n\n" + "\n\n".join(body)
slim += "\n\n" + target_text
slim = strip_comments(slim)
slim = re.sub(r"\n{3,}", "\n\n", slim)
if not slim.endswith("\n"):
    slim += "\n"
slim += "\nend\n"
outfile.write_text(slim, encoding="utf-8")
nlines = slim.count("\n")
print(f"written {outfile} ({len(slim)} bytes, {nlines} lines)")
