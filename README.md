# Visibility of magic states in CSS codes: an exact combinatorial criterion and the Pauli-stabilizer group structure

**Alexander A. Serebryakov** (Cheboksary, Russia)

*Formalization, proofs and numerical experiments were carried out in collaboration with
the GLM 5.3 Flash large language model (Mistral AI); the author formulated the problem,
directed the research and verified the results. Following arXiv policy, AI systems are
not listed as authors.*

**DOI:** [10.5281/zenodo.25079547](https://doi.org/10.5281/zenodo.25079547) (concept — always latest version; v1.0: [10.5281/zenodo.25079548](https://doi.org/10.5281/zenodo.25079548))
**Working repository:** [aL05flas/magic-css](https://github.com/aL05flas/magic-css)

## Abstract

We study when a CSS code *sees* a magic state: applying a logical ω-gate (phase
ω = e^{iπ/4} per qubit) to a region A of the code produces a state whose interference
pattern exposes the cubic branch of the phase. Among the contributions, all inside an
explicit F₂ⁿ model formalized in Lean 4 (25 parts, 6867 lines, 0 errors/warnings,
no `sorry`):

1. An exact combinatorial criterion **T4** for cubic visibility — a theorem in both
   directions; among all tested measures it is the **only iff and the cheapest**
   (0.05 ms per insertion vs 40 ms for Wigner negativity), with cost **flat in n**
   (0.5–0.8 ms at n = 32–64) where state-based competitors already exceed memory.
2. **The combinatorial iff**: the cubic branch of the ω-form is equivalent to pure bit
   arithmetic (a Lean theorem) — the decision predicate of the numerical pipeline is
   itself a theorem, and the Python↔Lean seam is closed by exhaustive validation
   (0 mismatches).
3. "Stabilizer ⟹ Wigner positivity (N = 0)" — closed without Gross' discrete Hudson
   theorem; the **converse Gross theorem**: SN = 0 ⟺ the phase function is a character.
4. **Hidden magic**: visibility is strictly stronger than possessing magic.

## Repository map

| Path | What it is |
|---|---|
| `PREPRINT_EN.pdf` | the article (English, 12 pp.) |
| `publication/main.tex` | LaTeX source (compile with pdfLaTeX; for arXiv/Zenodo) |
| `PREPRINT_EN.md`, `PREPRINT.md` | Markdown sources (English / Russian), fact registry refs C1–C52 |
| `physical.lean` | full Lean 4 formalization: 25 parts, 6867 lines, 0 errors, no `sorry` |
| `modules/` | modular scheme (25 modules) + `MANIFEST.md` + `deps.py` + `split_modules.py` |
| `axle.py` | check client (Lean 4.36.0 + Mathlib, AXLE) |
| `css_core.py`, `real_codes.py` | core (criterion, Δ_A, GF(2)) and codes (Steane, Shor, BCH, Golay, iceberg, [[2,1]]) |
| `probe30…probe34` (`.py`/`.log`) | numerical protocols: battery of measures, real-code acceptance, scaling (n = 32/48/64), quantum bridge / hidden magic, Python↔Lean seam — all with logs, 0 violations of claimed statements |
| `REPORT_ROUND30.md` … `REPORT_ROUND34.md` | round reports |
| `REPORT_ROUND5.md` … `REPORT_ROUND29.md` | round reports 5–29 (cited by the fact registry) |
| `CLAIMS.md`, `HANDOFF.md` | fact registry (C1–C52) and project state |
| `INSTALL.md` | how to run the numerical probes: commands, per-part runtimes, smoke tests, expected numbers |
| `REPRODUCIBILITY.md` | map: which claim (C1–C52) is verified by what in this repository (probe / log / report / hands / Lean part) |
| `*.rerun.log` | independent re-runs of probe30/31/33/34 performed from this checkout; all claimed numbers reproduced (see `INSTALL.md`) |
| `ZENODO.md` | Zenodo deposit checklist, metadata and step-by-step submission guide |
| `LICENSE` | CC BY 4.0 |

## Verification

- **Lean**: `python3 axle.py physical.lean` (or per module: thin probes via
  `deps.py` + AXLE/MCP, environment `lean-4.36.0`) — expected `okay: True`,
  0 errors/warnings/info, no `sorry`.
- **Numerics**: `python3 probe30.py` … `python3 probe34.py` (numpy; see
  `INSTALL.md` for commands, per-part runtimes, smoke tests and expected
  numbers) — expected 0 violations of claimed statements;
  reference logs are committed (`.log`).
- **PDF**: `python3 gen_pdf.py` rebuilds `PREPRINT_EN.pdf` from `PREPRINT_EN.md`.

## License

CC BY 4.0 — see `LICENSE`.
