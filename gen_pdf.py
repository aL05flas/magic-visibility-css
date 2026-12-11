#!/usr/bin/env python3
"""PREPRINT_EN.md -> PREPRINT_EN.pdf (reportlab Platypus, DejaVu fonts)."""
import re
from reportlab.lib.pagesizes import A4
from reportlab.lib.units import cm
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_JUSTIFY, TA_CENTER, TA_LEFT
from reportlab.platypus import (BaseDocTemplate, Frame, PageTemplate, Paragraph,
                                Spacer, Table, TableStyle, HRFlowable, KeepTogether)
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

FT = '/home/appuser/.local/lib/python3.12/site-packages/matplotlib/mpl-data/fonts/ttf/'
pdfmetrics.registerFont(TTFont('DVS', FT + 'DejaVuSerif.ttf'))
pdfmetrics.registerFont(TTFont('DVS-B', FT + 'DejaVuSerif-Bold.ttf'))
pdfmetrics.registerFont(TTFont('DVS-I', FT + 'DejaVuSerif-Italic.ttf'))
pdfmetrics.registerFont(TTFont('DVS-BI', FT + 'DejaVuSerif-BoldItalic.ttf'))
pdfmetrics.registerFont(TTFont('DV', FT + 'DejaVuSans.ttf'))
pdfmetrics.registerFont(TTFont('DVM', FT + 'DejaVuSansMono.ttf'))
pdfmetrics.registerFontFamily('DVS', normal='DVS', bold='DVS-B', italic='DVS-I', boldItalic='DVS-BI')

MISSING = set('ℓℕℤ∅≢⊊𝟙')
ESC = {'&': '&amp;', '<': '&lt;', '>': '&gt;'}

def esc(s):
    return ''.join(ESC.get(c, c) for c in s)

def inline(raw):
    def build(s):
        parts = re.split(r'(`[^`]+`)', s)
        out = []
        for p in parts:
            if p.startswith('`') and p.endswith('`') and len(p) > 1:
                out.append('<font face="DVM" size="8.5">' + p[1:-1] + '</font>')
            else:
                p = re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', p)
                p = re.sub(r'(?<!\*)\*([^*]+?)\*(?!\*)', r'<i>\1</i>', p)
                out.append(p)
        return ''.join(out)
    s = esc(raw)
    s = build(s)
    for c in MISSING:
        s = s.replace(c, '<font face="DV">' + c + '</font>')
    if not balanced(s):
        s = esc(raw.replace('*', ''))
        s = build(s)
        for c in MISSING:
            s = s.replace(c, '<font face="DV">' + c + '</font>')
    return s

def balanced(s):
    stack = []
    for m in re.finditer(r'<(/?)(b|i|u|font)(?:\s[^>]*)?>', s):
        tag, closing = m.group(2), m.group(1)
        if tag == 'font':
            continue
        if closing:
            if not stack or stack[-1] != tag:
                return False
            stack.pop()
        else:
            stack.append(tag)
    return not stack

BODY = ParagraphStyle('body', fontName='DVS', fontSize=9.5, leading=13,
                      alignment=TA_JUSTIFY, spaceAfter=5)
LIST = ParagraphStyle('list', parent=BODY, leftIndent=18, bulletIndent=6)
H2 = ParagraphStyle('h2', fontName='DVS-B', fontSize=12.5, leading=15,
                    spaceBefore=14, spaceAfter=6, keepWithNext=1)
H3 = ParagraphStyle('h3', fontName='DVS-BI', fontSize=10.5, leading=13,
                    spaceBefore=10, spaceAfter=4, keepWithNext=1)
TITLE = ParagraphStyle('title', fontName='DVS-B', fontSize=15.5, leading=20,
                       alignment=TA_CENTER, spaceAfter=10)
AUTH = ParagraphStyle('auth', parent=BODY, alignment=TA_CENTER, spaceAfter=2)
NOTE = ParagraphStyle('note', parent=BODY, fontName='DVS-I', fontSize=8.5,
                      leading=11, alignment=TA_CENTER, spaceAfter=6)
CODE = ParagraphStyle('code', fontName='DVM', fontSize=8, leading=10.5,
                      backColor=colors.Color(0.96, 0.96, 0.96), leftIndent=8,
                      spaceBefore=4, spaceAfter=6)
CELL = ParagraphStyle('cell', fontName='DVS', fontSize=7.5, leading=9.5)
CELLH = ParagraphStyle('cellh', parent=CELL, fontName='DVS-B')

def make_table(rows):
    data = []
    for i, r in enumerate(rows):
        cells = [Paragraph(inline(c.strip()), CELLH if i == 0 else CELL) for c in r]
        data.append(cells)
    ncol = max(len(r) for r in rows)
    avail = A4[0] - 4.6 * cm
    if ncol == 1:
        widths = [avail]
    else:
        lens = [max(len(rows[i][j]) for i in range(len(rows))) for j in range(ncol)]
        total = sum(lens) or 1
        widths = [max(avail * l / total, 1.4 * cm) for l in lens]
        k = avail / sum(widths)
        widths = [w * k for w in widths]
    t = Table(data, colWidths=widths, repeatRows=1)
    t.setStyle(TableStyle([
        ('GRID', (0, 0), (-1, -1), 0.4, colors.Color(0.55, 0.55, 0.55)),
        ('BACKGROUND', (0, 0), (-1, 0), colors.Color(0.9, 0.9, 0.9)),
        ('VALIGN', (0, 0), (-1, -1), 'TOP'),
        ('LEFTPADDING', (0, 0), (-1, -1), 4), ('RIGHTPADDING', (0, 0), (-1, -1), 4),
        ('TOPPADDING', (0, 0), (-1, -1), 2.5), ('BOTTOMPADDING', (0, 0), (-1, -1), 2.5),
    ]))
    return t

def parse(md):
    md = md.splitlines()
    flow, i, n = [], 0, len(md)
    title_lines = []
    while i < n:
        line = md[i]
        s = line.rstrip('\n')
        if not s.strip():
            i += 1; continue
        if s.startswith('```'):
            block = []
            i += 1
            while i < n and not md[i].startswith('```'):
                block.append(esc(md[i].rstrip('\n'))); i += 1
            i += 1
            flow.append(Paragraph('<br/>'.join(block) or ' ', CODE))
            continue
        if s.startswith('---') and set(s.strip()) == {'-'}:
            flow.append(Spacer(1, 4))
            flow.append(HRFlowable(width='100%', thickness=0.5,
                                   color=colors.Color(0.5, 0.5, 0.5)))
            flow.append(Spacer(1, 4)); i += 1; continue
        if s.startswith('### '):
            flow.append(Paragraph(inline(s[4:]), H3)); i += 1; continue
        if s.startswith('## '):
            flow.append(Paragraph(inline(s[3:]), H2)); i += 1; continue
        if s.startswith('# '):
            title_lines.append(s[2:]); i += 1; continue
        if s.lstrip().startswith('|'):
            rows = []
            while i < n and md[i].lstrip().startswith('|'):
                r = [c for c in md[i].strip().strip('|').split('|')]
                if not all(re.fullmatch(r'\s*:?-+:?\s*', c) for c in r):
                    rows.append(r)
                i += 1
            flow.append(make_table(rows)); flow.append(Spacer(1, 6)); continue
        m = re.match(r'^(\s*)([-*])\s+(.*)$', s)
        mnum = re.match(r'^(\s*)(\d+\.)\s+(.*)$', s)
        if m or mnum:
            bullet, first = (('\u2022', m.group(3)) if m else (mnum.group(2), mnum.group(3)))
            txt = [first]; i += 1
            while i < n and md[i].strip() and not re.match(r'^\s*([-*]|\d+\.)\s', md[i]) \
                    and not md[i].lstrip().startswith(('|', '#', '```')):
                txt.append(md[i].strip()); i += 1
            flow.append(Paragraph(inline(' '.join(txt)), LIST, bulletText=bullet))
            continue
        para = [s.strip()]; i += 1
        while i < n and md[i].strip() and not md[i].lstrip().startswith(('|', '#', '```')) \
                and not re.match(r'^\s*([-*]|\d+\.)\s', md[i]) \
                and not (md[i].startswith('---') and set(md[i].strip()) == {'-'}):
            para.append(md[i].strip()); i += 1
        joined = ' '.join(para)
        if joined.startswith('**Alexander A. Serebryakov**') or joined.startswith('*Working draft'):
            continue
        flow.append(Paragraph(inline(joined), BODY))
    return title_lines, flow

def footer(canvas, doc):
    canvas.saveState()
    canvas.setFont('DVS', 7.5)
    canvas.setFillColor(colors.Color(0.4, 0.4, 0.4))
    w = A4[0]
    canvas.drawString(2.3 * cm, 1.35 * cm,
                      'A. A. Serebryakov \u2014 Visibility of magic states in CSS codes')
    canvas.drawRightString(w - 2.3 * cm, 1.35 * cm, 'page %d' % doc.page)
    canvas.restoreState()

def main():
    md = open('PREPRINT_EN.md', encoding='utf-8').read()
    title_lines, flow = parse(md)
    head = [Paragraph(inline(' '.join(title_lines)), TITLE)]
    head.append(Paragraph('<b>Alexander A. Serebryakov</b>', AUTH))
    head.append(Paragraph('Cheboksary, Russia', AUTH))
    head.append(Paragraph(inline('*Working draft, rounds 17\u201334, December 11, 2026. Formalization, '
        'proofs and numerical experiments were carried out in collaboration with the GLM 5.3 Flash '
        'large language model (Mistral AI); the author formulated the problem, directed the '
        'research and verified the results. Following arXiv policy, AI systems are not listed '
        'as authors.*'), NOTE))
    head.append(Spacer(1, 6))
    head.append(HRFlowable(width='100%', thickness=0.7, color=colors.black))
    head.append(Spacer(1, 8))
    doc = BaseDocTemplate('PREPRINT_EN.pdf', pagesize=A4,
                          leftMargin=2.3 * cm, rightMargin=2.3 * cm,
                          topMargin=2.2 * cm, bottomMargin=2.1 * cm,
                          title='Visibility of magic states in CSS codes',
                          author='Alexander A. Serebryakov')
    fr = Frame(doc.leftMargin, doc.bottomMargin, doc.width, doc.height, id='f')
    doc.addPageTemplates([PageTemplate(id='pt', frames=[fr], onPage=footer)])
    doc.build(head + flow)
    print('OK PREPRINT_EN.pdf')

if __name__ == '__main__':
    main()
