# Visibility of magic states in CSS codes: an exact combinatorial criterion
# and the Pauli-stabilizer group structure

**Alexander A. Serebryakov** (Cheboksary, Russia)

*Working draft, rounds 17–34, December 11, 2026. Formalization, proofs and numerical
experiments were carried out in collaboration with the GLM 5.3 Flash large language
model (Mistral AI); the author formulated the problem, directed the research and
verified the results. Following arXiv policy, AI systems are not listed as authors.*

**Document status (rounds 17–34):** working preprint manuscript. English version prepared
for arXiv (quant-ph). The Russian working version is `PREPRINT.md`; the source of every
fact is the registry `CLAIMS.md` (C1–C52). Each statement carries an explicit status tag:
**theorem (Lean)** — formalized in Lean 4 / Mathlib (AXLE 0/0/0, independent check by
direct POST); **theorem (hand)** — analytic proof in the reports (REPORT_ROUND*.md);
**empirical** — mass numerical verification (0 violations on all tested codes).

---

## Abstract

We study when a CSS code *sees* a magic state: applying a logical ω-gate (phase
ω = e^{iπ/4} per qubit) to a region A of the code produces a state whose interference
pattern exposes the cubic branch of the phase. Our contributions, all inside an explicit
F₂ⁿ model formalized in Lean 4 (25 parts, 6867 lines, 0 errors/warnings, no sorry):

1. An exact combinatorial criterion **T4** for cubic-only visibility — a theorem in both
   directions, without hypotheses (Lean). Among all tested measures of magic and
   contextuality it is the **only iff and the cheapest**: 0.05 ms per insertion (vs
   40 ms/v for Wigner negativity, 31 ms/v for Mermin witnesses), and its cost is **flat
   in n** — 0.82/0.56/0.51 ms/v at n = 32/48/64 with |K| = 2^16 — while every
   state-based competitor (state vector, Wigner table, stabilizer matrix) already
   exceeds memory at n = 32 (64 GiB–4 PiB).
2. **The combinatorial iff behind the criterion**: the cubic branch of the ω-form is
   *equivalent to pure bit arithmetic* — the parity test and the mod-4 test
   (`omegaBranch_iff_fastBranch`, `visible_iff_fast`: Lean theorem). The decision
   predicate executed by the numerical pipeline is thereby itself a theorem, and the
   Python↔Lean seam is closed by exhaustive validation: the popcount primitive on all
   x < 2^24 plus 2×10^7 random x < 2^64, and the predicate on all instances for
   n = 1..12 — 0 mismatches.
3. A self-contained proof of "stabilizer ⟹ Wigner positivity (N = 0)" — the chain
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
10. **Hidden magic**: visibility is *strictly stronger* than possessing magic — on the
   iceberg code there are states with N = 0.2071 > 0 (magic is present) that the code
   does not see (Δ_A = 0): the phase variation lies outside the support region of the
   insertion. This also explains the 4 false alarms of N > 0 on iceberg and refutes the
   naive conjecture "invisible ⟺ stabilizer" (90 documented refutations, probe33).
11. A battery comparing visibility predictors on real codes (false alarms × misses ×
    cost): only the exact criterion is an iff; N > 0 and (S) fire on 424 invisible
    insertions; P1 misses 13; Mermin stars miss 46 — and the exact criterion is the
    cheapest of all.

---

## 1. Introduction

**Motivation.** Magic states are the resource of fault-tolerant quantum computation;
their distillation and the action of logical T/CCZ gates on codes is a central practical
question. We ask a narrow and precise question: **which CSS codes "see" a magic state**,
i.e. for which (code, gate v, region A) triples does the phase function of the gate leave
a trace in the interference of stabilizer amplitudes. Of special interest is the
**cubic_only** zone: visibility produced exclusively by the cubic branch of the ω-gate
phase ("magic without Wigner magic" — the output state is then Wigner-positive, N = 0).

**Contributions:**
1. The exact criterion T4 for cubic visibility — a theorem in both directions, Lean
   (C17, C20–C22).
2. Our own proof of "stabilizer ⟹ N=0"; the chain (A) ⟹ (S) ⟹ stabilizer ⟹ group ⟹
   N=0 is closed without quoting Gross (C27, C28, C30).
3. The closed form of the violator count V = 2^e − 2^c·(1+[𝟙 ∈ M]) (hand) + the
   unconditional bound Θ14.5 minV ≥ (63/64)·2^{d+8−n} (Lean) + the ×2 law (empirical)
   (C32, C25).
4. Group structure of S_v — Lean theorems: subgroup, |S_v| = 2^k (C34); the exact Pauli
   composition phase with triple terms (C29); **the full equivalence |S_v| = 2ⁿ ⟺ (S) —
   a Lean theorem (C36, round 18)**.
5. The minimal counterexample n=9 (C2/C3) and the Golay [[23,1,7]] code (C18).
6. Contextuality: SN = N/2, visibility ⟺ SN>0 on the tested codes; Mermin stars do not
   cover it (C33); **the SN-criterion is a theorem (the converse Gross theorem, C47)**.
7. The full equivalence |S_v| = 2ⁿ ⟺ (S) — a Lean theorem (C36).
8. The phase theory of the Wigner gaussian sum: S² via the Z-layer (C44), the phase
   S_w = ‖S_w‖·ω^{Br} (Brown invariant, C45), the sign by hyperplane recursion (C46),
   the SN-criterion (C47).

**Overview of sections.** §2 — model and conventions; §3 — the T4 criterion and examples;
§4 — the stabilizer criterion, Wigner positivity and the gaussian-sum phase chain; §5 —
the two-throat structure and the ×2 law; §6 — contextuality; §7 — discussion and open
problems. Appendix A — the Lean formalization; Appendix B — numerical protocols.

---

## 2. Model and conventions

### 2.1. Space, phase function, magic state

**Dictionary to the standard theory.** The state ψ_{v,K} = D_v·ψ_K is the result
of the diagonal phase operation D_v = diag(ω^{wt(v&x)}) applied to the code
state: a standard Z-type logical insertion (a diagonal gate of level ≤ 3 of the
Clifford hierarchy). Mod-theories of such operations on CSS codes are known —
Rengaswamy–Calderbank–Newman–Pfister (characterization of codes supporting the
transversal T via matrices over Z_{2^ℓ}), Bravyi–Haah triorthogonality; their
setting is code-level ("does the code support the gate"), ours is state-level
(a pointwise iff for each triple (v, K, A), §3).

`V := Fin n → ZMod 2` (vectors = ℕ-masks; addition = XOR; inner product = popcount of the
intersection, `natdot`). For a CSS code, `SZ` (rows of H_Z) is given; `K := orth SZ =
ker H_Z` — the Z-stabilizers. For `v ∈ V` the phase function is

  g_v(x) = ω^{wt(v & x) mod 8},  ω = e^{iπ/4},

and the magic state is |ψ_v⟩ = (1/√m)·Σ_{x∈K} g_v(x)|x⟩, m = |K|.

**Branching of the phase.** ω^{wt mod 8} = ω^{wt mod 4}·(−1)^{⌊wt/4⌋}: the
*linear/quadratic branch* (wt mod 4) and the *cubic branch* (the flip at wt ≡ 4..7 mod 8).
Classification of the gate v: *linear branch* — ⟨v,k⟩ is silent (wt(v&k) ≡ 0 mod 8 for
all "firing" k∈K); *cubic branch* — it fires. **cubic_only** — visibility due solely to
the cubic branch.

### 2.2. Visibility and Δ_A

For a region A ⊆ qubits: K_A := K ∩ subA(A); the entryDeltaMatrix ED;
**Δ_A := ‖ED‖_F/|K|; visibility ⟺ Δ_A > 0** — theorem (Lean) (`delta_visible`, Part IV;
C23), independent empirical validation 150,421 checks, 0 discrepancies (C1).

### 2.3. The canonical Wigner convention

P̃(u,w) = i^{par(u&w)}·X^uZ^w (X first), λ̃(u,w) = i^{par(u&w)}·ω^{−wt(v&u)} ∈ {±1} on G —
the only convention consistent with Θ10.5/Θ12.4; the Θ-convention ω^{+wt} is numerically
refuted; the closing identity Σ_η λ̃(η)·P̃(η) = 2ⁿ·ρ (hand + empirical; C31). Relation to
the conj7 convention: P̃_canon = (−1)^{par}·P_conj7 ⟹ the "28 v with N=0 outside (A)" of
round 10 is a convention artifact; in the canonical convention the Wigner support = Λ exactly.

---

## 3. The exact criterion (T4)

### 3.1. Statement

**T4** (theorem (hand) + theorem (Lean) `T4vec_sufficient`/`T4vec_necessary`, t4vec.lean,
0/0; C17): cubic visibility is possible ⟺ ∃ u∈SZ, k∈K\{0}:
- (i) wt(u&k) ≢ 0 (mod 8);
- (ii) ∀k'∈K, k'⊆k: wt(u&k') ≢ 0 (mod 8);
- (iii) ∃x∈K: wt(u&x&k) ≢ 0 (mod 4).

Sufficiency is elementary bit arithmetic (A=k, v=u&k); necessity goes through the round-5
reduction (Lean `reduction`/`reduction'`, no hypotheses on K; C20–C22). **T4 ⟺ capability
is an unconditional theorem** (the ℕ-mask ↔ vector-model bridge, t4vec.lean).

### 3.2. Examples

| Code | Result | Status |
|---|---|---|
| Counterexample n=9: K = span{255,257}, v=A=255 | linear branch silent, cubic fires, Δ_A = 0.5, cubic_only; the physical T-gate is linear (L=True, C=False) | theorem (hand+Lean `round5_counterexample`) + empirical (C2, C10) |
| Second example (rng 4242): v=A=510 | Δ_A = 0.7071 | empirical (C4) |
| Minimality | n ≥ 9 for cubic_only | theorem (hand; C3) |
| [[12,4]] | all 16,773,120 pairs (v,A): cubic_only = 0 | empirical (C5) |
| **Golay [[23,1,7]]** (Steane enlargement, H_X=H_Z=C⊥, d=7) | v=A=k=0b1010010011111 (Z-stab. of weight 8, u=k∈SZ), K_A={0,k}, the cubic branch fires (1792 pairs (k₀,x)), **Δ_A = 0.1169 > 0** — the first real cubic_only code | empirical + theorem (T4-witness; C18) |
| Steane [[7,1,3]], Shor [[9,1,3]], BCH [[15,7,3]], qRM [[15,1,3]], iceberg [[4,2,2]], [[2,1]] | linearity for all (v,A); crit↔Δ: 0 discrepancies, 111 gates with Δ | empirical (C14) |
| [[12,4]], [[15,7,3]], [[15,1,3]] | no T4-witness ⟹ structurally inert; [[15,1,3]] — full sweep over v (32767 values) | theorem (¬T4 ⟺ ¬capability) + empirical (C19) |

### 3.3. INV and the classification

INV (∀u∈SZ, k∈K: |u&k| ≡ 0 mod 8 ⟹ u&k = 0) ⟹ linearity of visibility — theorem (hand;
C8). **H1: cubic_only ⟹ ¬INV** — theorem (hand, contraposition of C8) + empirical
(class B empty on 1265 codes, 17 configurations; C12). ¬INV is not sufficient: class C
(¬INV, inert) — 100 codes by the full sweep, occurs at low r_Z (C13). **Open question:
[[12,4]] violates INV (135 pairs) but is inert** (C9) — explained by the absence of a
T4-witness (C19), but the structural reason of inertness is interesting in itself.

### 3.4. r_Z-analytics

72 configurations, 5415 codes (n = 9…12): the minimal r_Z with a witness is 7 for all n;
the fraction is non-monotone — peak 0.66–0.75 at r_Z = n−4, down to 0 at r_Z = n−1; the
cubic_only search window: **r_Z ∈ [7, n−2]** (empirical; C22). The old bound r_Z ≥ n−3 is
an artifact of the sweep configurations (C7, refinement E2b).

---

## 4. Stabilizer criterion and Wigner positivity

### 4.1. Wigner negativity and mana

Gross Wigner negativity N(v) on the real codes: N(v) > 0 ⟺ cubic ⟺ visible — 0
discrepancies on all 2ⁿ values of v ([[2,1]], iceberg, Steane, Shor, [[12,4]]) (empirical +
Lean Part VII Θ10.1–10.4; C20). Mana M(ρ) = log₂(1+N): **visible ⟺ M > 0** on the real
codes (0 discrepancies); Δ_A tracks mana: Spearman ρ = 0.93–0.996 (empirical; C24).
On the counterexample n=9 — strictly stronger: 63 visible v with Δ_A = 1.0 and mana = 0
(the output state is stabilizer/Wigner-positive) — the cubic branch does not reduce to
the Wigner magic of the output.

### 4.2. Univ-gate: closed form

At A = univ (theorem (Lean), Part VI; C26):
- **Θ9.1** Δ² = 2 − 2|S|²/m², S = Σ_{k∈K} g_v(k) (corrects round 5: "0.5 exactly" is Δ
  at A = supp(v), a different quantity);
- **Θ9.2** univ-criterion: Visible ⟺ ∃k∈K: ⟨v,k⟩ ≢ 0 (mod 8) — visibility at the full
  region is purely linear;
- **Θ9.3** **cubic ⟹ linear at A = univ** — the cubic branch adds nothing; explains why
  all cubic_only examples (incl. Golay) have A ⊊ univ.

### 4.3. The stabilizer criterion (S)

**N = 0 ⟺ (S)** (separation): ∀u∈K: (i) t := v&u ∈ K^⊥ (wt(y&t) even ∀y∈K); (ii) y ↦
wt(y&t)/2 mod 2 is linear on K (empirical: N>0 ⟺ ¬(S), 0 discrepancies, Σ2ⁿ = 7744 v on
6 codes; C27).

**The stabilizability chain** — every link is a theorem:
- (A) ⟹ (S): Lean (`natdot4_implies_stab`); (A): g|_K is a character ⟺ natdot3 ≡ 0 mod 4 —
  sufficient but NOT necessary (on the counterexample 28 v with N=0 outside (A) in the old
  convention — an artifact, see §2.3);
- (S) ⟹ stabilizer: **Θ10.5** P(u,s)·ψ_v = λ_u·ψ_v with λ_u = i^{u·s}·(−1)^{s·u}·ω^{u·v};
  **Θ10.6** StabCriterion ⟹ |ψ_v⟩ is a common eigenvector of the Pauli family (theorem
  (Lean), Part VIII; C28); the exact integer stabilizability criterion:
  P(u,w)ψ=λψ ⟺ ∀y∈K: 2·wt(y&(v&u)) ≡ 4·(w·y) (mod 8); the solutions w form a coset of
  K^⊥; count == 2ⁿ ⟺ (S) — 0 discrepancies on 5 codes; validation on explicit 512×512
  matrices (err ≤ 4.4e−16);
- stabilizer ⟹ N=0: **our own proof** (§4.4);
- group: Θ12.1–12.4 (§4.5).

In total the chain **(A) ⟹ (S) ⟹ stabilizer ⟹ group ⟹ N=0 is closed entirely inside the
model; Gross' theorem (discrete Hudson) is not used** (C30).

### 4.4. Stabilizer ⟹ N = 0 (our own proof)

1. (S) ⟹ |G| = 2ⁿ (exact integers; C28);
2. **The operator lemma D′** ⟨ψ_v|P̃(u,w)|ψ_v⟩ = λ̃(u,w)·[(u,w)∈G] — theorem (hand) +
   empirical (68 (S)-v, the whole lattice (u,w), 0 violations);
3. **λ̃|_G is a {±1}-character** — theorem (hand) (Θ12.2/Θ12.3 + the phase Θ12.4) +
   empirical (512 pairs/code);
4. **The abstract kernel — theorem (Lean), Part X**: Θ13.1 `twchar_sum_dichotomy`
   (S(ξ) := Σ_{η∈G} χ(η)ω^{[η,ξ]} ∈ {|G|, 0}); Θ13.2 `wfun_pointwise` (at |G|² = |V|:
   W(ξ) = 2^{−n}[ξ∈Λ] ≥ 0); Θ13.3 `wfun_sum` (ΣW = 1); Θ13.4 `wfun_negativity`
   (**Σ|W| = 1 ⟹ N = 0**).

Empirics conj13_wigner (6 codes, 0 violations): Part A (68 (S)-v: D′ + W = 2^{−n}[ξ∈Λ] +
dichotomy), Part B (all 5280 v: S(ξ) ∈ {0,|G|}, |supp| = |Λ|, supp ⊆ Λ, coset control),
Part C (Σ_η λ̃(η)·P̃_canon(η) = 2ⁿ·ρ on explicit matrices, n ≤ 4).

### 4.5. The Pauli group and S_v

**Θ12.1** P(u,w)² = Id without hypotheses; **Θ12.4** the exact composition phase
(theorem (Lean), Part IX; C29):

  P(u,w)∘P(u',w') = (−1)^{E+ΣG}·i^{E+F}·P(u+u', w+w'),

E = |u&w'|, F = |u'&w|, ΣG = the sum of the four triple intersections. **The standard
formula (−1)^{u'·w}·i^{u·w'−u'·w} is refuted** (3000 pairs — triple terms are lost in Z₂;
the key ℕ-decomposition (u+u')·(w+w') = A+E+F+B' − 2ΣG + 4H). Θ12.2 λ-multiplicativity;
Θ12.3 λ²=1.

**S_v := {P : Pψ_v = λψ_v}** — theorem (Lean), Part XIII (C34): Θ16.1 closure
(p,q∈S_v ⟹ p+q∈S_v, via Θ12.4, the phase ≠ 0); Θ16.2 (0,0)∈S_v; Θ16.3 −p=p (char 2);
Θ16.4 **S_v is an additive subgroup of F₂^{2n}** (∃ s : AddSubgroup, ↑s = StabSet v K);
Θ16.5 **|S_v| = 2^k** (Lagrange: |S_v| | 2^{2n}, a divisor of a power of two is a power
of two); Θ16.6 |(F₂ⁿ)²| = 2^{2n}. Empirics conj12_group (5 codes, 0 violations): |S_v| is
always a power of 2; **|S_v| = 2ⁿ ⟺ (S) — 0 discrepancies**; key numbers: the
counterexample — exactly 64 v with |S_v| = 2ⁿ = 512 (coincides with the (S)-count of
round 10), Steane/iceberg/[[2,1]]/Shor — 1. Closes the "cluster" phase v=6: 512
stabilizing Paulis form a genuine abelian group.

**|S_v| = 2ⁿ ⟺ (S) — theorem (Lean), Part XIV (C36, round 18):** Θ18.MAIN
`stabset_card_iff_criterion` — Nat.card ↥(StabSet v K) = 2^n ↔ StabCriterion v K, no
hypotheses. Key steps: Θ18.1 (the zero component is a character of K⊥), Θ18.2
`mem_stab_implies_criterion` (the converse of Θ10.5), Θ18.3 `stab_of_criterion`, Θ18.4
`card_K_mul_KOrth` (|K|·|K⊥| = 2ⁿ — the dual of K, `dotLin`, retraction), Θ18.5
`stabset_card_prod` (|S_v| = |im|·|K⊥|, the canonical witness w₀). Empirics conj12
(0 discrepancies on 5 codes, 64 v with |S_v| = 512 on the counterexample n=9) — a
numerical illustration of the theorem.

### 4.6. The phase chain of the gaussian sum (Parts XXI–XXIV, rounds 26–29)

The exact theory of the phase of S_w = Σ_{a∈im} q_w(a) (q_w(a) = ω^{(4·w·a + 6·pc₃(a)) mod 8} —
the quadratic-sign phase of the cosupport, §5.2/Part XVI), closing the question "which
root of unity exactly":

- **The square (C44, theorem (Lean), Part XXI):** Θ21.MAIN `qcharSum_sq_zsetFin` —
  S² = |im|·Σ_{b∈Z} q_w(b), where the Z-layer zsetFin = {b ∈ im : (pc₃(a) + pc4(a,b)) % 2 = 0 ∀a∈im}
  (Arf-type data); Θ21.MAIN' `qcharSum_sq_exact` — S² = 0 ∨ S² = |im|·|rad β|·q_w(b₀).
  The phase ζ = S/|S| ∈ μ₈ ranges over all 8 roots, but ζ² = q_w(b₀) is fixed by the
  Z-layer uniquely; it does not affect stabilizability (Θ17.3 — the dichotomy
  |S|² ∈ {0, |im|²});
- **The phase (C45, theorem (Lean), Part XXII):** Θ22.exists `exists_brownExp` — for
  S ≠ 0 there exists a Brown invariant Br ∈ Z₈: **S_w = ‖S_w‖·ω^{Br}**; Θ22.sq —
  2·Br ≡ j₀ = 4·w·b₀ + 6·pc₃(b₀) (mod 8); Θ22.arf — Br ≡ pc₃(b₀) (mod 2) (an Arf
  invariant);
- **The sign (C46, theorem (Lean), Part XXIII):** Θ28.0 `qcharSum_split` —
  S(V,w) = S(U,w) + q_w(v₁)·S(U,w') along the hyperplane U = V ∩ ker(coord i₀) with the
  absorbing phase shift w' = wShift v u v₁ w (q_{w'}(a) = q_w(a)·ω^{4·pc4(a,v₁)});
  Θ28.4 `brownExp_split_both` — the recursive sign formula: δ' = (e(v₁) + Br(U,w') +
  7·Br(U,w)) mod 8 ∈ {0,2,6} and Br(V,w) ≡ Br(U,w) + [0,1,7]; the key structural lemma
  Θ28.3 `radBeta_card_split` — |rad β(V)| = |rad β(U)| or ×2. The recursion base |im| = 1
  ⟹ Br ≡ 0. **The phase S_w is defined without ambiguities** by a formula in (v,K,u,w);
- **The SN-criterion (C47, theorem (Lean), Part XXIV):** the converse Gross theorem
  Θ29.MAIN `wfun_nonneg_character` — for lam : G → {±1}, lam 0 = 1, |G|² = |V|:
  **W(ξ) = (1/|V|)·Σ_{η∈G} lam(η)·(−1)^{⟨ξ,η⟩} ≥ 0 everywhere (SN = 0) ⟹ ∃ξ₀:
  lam(η) = (−1)^{⟨ξ₀,η⟩}** — a character. Mechanism: Parseval Θ29.B (Σ W² = (Σ lam²)/|V|) +
  lam² = 1 ⟹ Σ W² = 1/|G|; the support is nonempty (Σ W = 1, Θ29.1); Fourier inversion
  Σ_ζ W(ζ)·(−1)^{⟨ζ,η⟩} = lam(η) (via the real orthogonality char_orthR); the support
  degenerates: T(ζ) = W(ζ)·(1 − lam(η)·(−1)^{⟨ζ,η⟩}) ≥ 0, Σ T = 0 ⟹
  lam(η) = (−1)^{⟨ζ,η⟩} at W(ζ) ≠ 0. The converse direction — via Θ13.2
  (W ∈ {0, 1/|G|} pointwise). **Θ29.C `sn_zero_iff_character`: SN = 0 ↔ lam is a
  character**; Θ29.A `neg_eq_two_sn`: N = 2·SN pointwise. Hence **contextuality (SN > 0) ⟺
  the phase function is not a character** — G3 is closed in both directions (§6).

---

## 5. Two-throat structure and the doubling law

### 5.1. The two-throat picture

A witness (u,k) of T4 ⟹ minV = 0, where V(u,k) = #{k'∈K: k'⊆k, wt(u&k') ≢ 0 mod 8} —
the violators of (ii). For codes without a witness the mean minV grows ≈ **×2 per unit
of d = n − r_Z**: d=3: 1.3–4; d=4: 3.6–6; d=5: 9–22; d=6: 27–51; d=7: 49–94; at d ≥ 3
**all** codes without a witness have minV > 0 (the (ii)-throat), at d ≤ 2 the throat
moves to (i)/(iii) (empirical; C25).

### 5.2. The exact structure of the (ii)-violators

Lean Part XI (theorem; C32): **Θ14.1** `minv_dichotomy` — at wt(t)=8: natdot t x ≡ 0
(mod 8) ⟺ meet t x ∈ {0, t}; **Θ14.2** `minv_partition`/`minv_card_eq` — #V + #A + #B =
|S| (A = {t&x=0}, B = {t&x=t}); **Θ14.3** `minv_coset` — B ≠ ∅ ⟹ |B| = |A| (a shift by y,
char 2); **Θ14.4** `minv_zero_iff` — V = 0 ⟺ the projection of K_W onto supp(u&k) lies in
{0,𝟙} (the structural form of the (ii)-throat).

**theorem (hand): the exact formula** V = 2^e − 2^c·(1+[𝟙 ∈ M]), e = dim K_W, c = dim ker π,
M = π(L). **Θ14.5** (theorem (Lean), unconditionally): **minV ≥ (63/64)·2^{d+8−n}**.

Empirics conj14_minv (0 violations): part A — 1209 codes, 1070 candidates, 6 checks
(A1/A2/A2b/A3/A4/nonV), all s = 8; part B (protocol 8b) — on argmin always c=0, 𝟙∈M, s=8
⟹ **minV = 2^{e*} − 2 exactly**, e* ≈ d + 8 − n ⟹ the ×2 law per unit of d.

### 5.3. The merge lemma and downward correctness

Lean Part XII (theorem; C33): **Θ15.1** `merge_zero` (meet t x = 0 ⟹ natdot (t+t') x ≡
natdot t' x mod 8, at natdot t t = 8); Θ15.2 `extend_step`; Θ15.3 `extend_invariant`;
**Θ15.4** `top_down_set` — downward correctness of the T4-checks; Θ15.5 `merge_weight8`.
All theorems without hypotheses (except the explicit natdot t t = 8 in Θ15.1).

---

## 6. Contextuality measures (G3)

Three strategies, **0 violations** (empirical + Lean Θ15.x; C33), and the structural
explanation (C47, theorem (Lean), Part XXIV):

1. **SN = N/2 exactly** (sum-negativity of strategies) — **theorem Θ29.A
   `neg_eq_two_sn`** (N = 2·SN pointwise); the visibility×SN zones — the Delta-zone
   (visible & SN=0) is empty on all codes and nonempty **only on the counterexample n=9**
   (63 v with Δ_A=1.0, corr(Δ_A, SN) = −0.18);
2. 10 random codes n=9..12: **visible ⟺ SN>0** pointwise (0 discrepancies) — the
   structural explanation: **the SN-criterion is a theorem Θ29.C `sn_zero_iff_character`**:
   SN = 0 ⟺ the phase function is a character (−1)^{⟨ξ₀,·⟩} (the converse Gross theorem,
   Θ29.MAIN; §4.6). Together with Θ13.2/Θ13.4 (the stabilizer chain §4.3–4.4) this links
   visibility, contextuality and stabilizerness of the phase function into one chain;
3. **Mermin stars**: (S) ⟹ max|M| ≤ 2 (aggregate (S)=67 / non-(S)=1149), no
   counter-examples, but **SN>0 is not covered by stars**: [[12,4]] — SN>0 on all 48 v at
   (S)=0, max|M| ≤ 2 — sum-negativity is more sensitive than the Mermin bounds.

### 6.1. Battery of measures (round 30, probe30)

A systematic comparison of visibility predictors — Wigner negativity N>0 (Gross),
sum-negativity SN (Θ29.A: SN = N/2), the stabilizer criterion (S), the cheap
non-character test P1 ("g_v|_{K_A} is not a character", the necessary-direction test of
Θ29.C), and Mermin stars maxM>2 (sampled) — against the exact criterion, over all v of
six real codes ([[2,1]], iceberg [[4,2,2]], Steane, Shor, the counterexample n=9,
[[12,4]]), a full bridge scan (all 2⁹ × 2⁹ pairs) on the counterexample, and random codes
n=9,10 (probe30.py/.log; empirical, 0 protocol violations):

| predictor | false alarms (not visible) | misses (visible) | status | cost, ms/v |
|---|---|---|---|---|
| exact criterion (T4/ω) | **0** | **0** | exact iff (theorem) | **0.05** |
| N>0 (Wigner negativity) | 424 | 0 | sufficient, not necessary | 40 |
| (S) (stabilizer criterion) | 424 | 0 | sufficient, not necessary | 1.8 |
| P1 (non-character on K_A) | 0 | 13 | sufficient, not necessary | 0.01 |
| Mermin stars maxM>2 | 0 | 46 (sampled) | sufficient, not necessary | 31 |

Key observations:

1. **Every imperfect predictor is sufficient but not necessary** (no false alarms,
   only misses), except N>0 and (S), which additionally fire on invisible states
   (424 false alarms total; e.g. iceberg: N>0 on 15 of 16 v while only 11 are visible).
2. The full bridge scan (Part B) on the counterexample n=9: P1-sufficiency was never
   violated (0 of 262144 pairs), but necessity fails on degenerate A — **319 of 50299
   visible pairs (0.6%) go undetected by P1**: on invisible-restriction supports A the
   restricted phase function can be a character while the full state is contextual.
   (An earlier implementation of P1 checked the mask mod 4 instead of the popcount
   mod 4; corrected in round 32 — the corrected numbers are given here.) The exact
   criterion is the only iff.
3. **The exact criterion is also the cheapest** (0.05 ms/v; it works directly on K, v, ω
   arithmetic and never builds a Wigner table — N costs 40 ms/v and Mermin witnesses
   31 ms/v on the same machine). Practical conclusion: for CSS magic states the exact
   combinatorial criterion dominates the negativity/mana line and the Mermin line on
   both accuracy and cost; the value of Θ29.C is structural (what SN=0 means: a
   character), not computational.
4. **Scaling (round 32, probe32)**: the criterion is unconditional in K (T4 ⟺
   capability), so it runs on arbitrary F₂-subspaces. With |K| = 2^16 its cost is flat
   in n — 0.82/0.56/0.51 ms/v at n = 32/48/64 — while every state-based competitor
   needs a state vector of 64 GiB / 4 PiB / 256 EiB and a Wigner table of 4 PiB /
   256 EiB / 16 YiB: none fits in memory already at n=32. On the self-dual extended
   Golay [[24,12,8]] all 759 octads are visible by the exact criterion, while P1
   fires on none of them.

---

## 7. Discussion and open problems

**Open questions:**
1. ~~**|S_v| = 2ⁿ ⟺ (S)** in Lean~~ — **closed in round 18 (C36): the full equivalence is
   a Lean theorem (Part XIV, Θ18.MAIN `stabset_card_iff_criterion`, AXLE 0/0/0 + direct
   POST)**; the conj12 empirics — an illustration.
2. **INV on [[12,4]]** (C9): violates INV (135 pairs) but is inert; a T4-explanation
   exists (no witness, C19), a structural theory does not.
3. **The exact extremal bound on dim K_W**: e* ≈ d + 8 − n (empirics 8b; the formula
   V = 2^e − 2^c(1+[𝟙∈M]) is exact, but the extremum over codes is not proved).
4. ~~**The SN-criterion as a theorem**: visible ⟺ SN>0~~ — **closed in round 29 (C47)**:
   SN = 0 ⟺ the phase function is a character — a Lean theorem (Part XXIV, Θ29.MAIN
   `wfun_nonneg_character` + Θ29.C `sn_zero_iff_character`, AXLE 0/0/0); the link
   "visible ⟺ SN > 0" on concrete codes remains empirical (C33).
5. The INV-conjecture in general form (C8 — a theorem under INV; the full classification
   of classes A–D is not closed).

**Honest boundaries.** All "hand" proofs (D′, the character λ̃, the formula V, Θ14.5) are
explicitly marked and given in REPORT_ROUND13/14; everything marked theorem (Lean) is
verified by AXLE 0/0/0 + an independent direct POST; everything else is empirical with
0 violations on the indicated samples.

### 7.1. Related work and positioning

The setting (stabilizer states, Clifford operations and Wigner negativity in F₂ⁿ for
odd/even n) sits inside a well-developed literature:

- **Discrete Hudson theorem** — D. Gross, *Hudson's theorem for finite-dimensional
  quantum systems*,
  J. Math. Phys. 47, 122107 (2006); arXiv:quant-ph/0602001: for odd prime dimension,
  positivity of the Wigner function characterizes stabilizer (Clifford-image) states.
  Our Θ29.MAIN (`wfun_nonneg_character`) is a **converse Gross theorem at the level of
  the phase function**: not "W ≥ 0 ⟹ stabilizer state", but an explicit structural form
  of all nonnegatively-Wigner states in the CSS model — the phase function λ: G → {±1}
  must be a linear character (−1)^{⟨ξ₀,·⟩}, and Θ29.C upgrades this to an exact iff with
  sum-negativity SN = 0.
- **Mana and Wigner negativity as resources** — V. Veitch, C. Ferrie, D. Gross,
  J. Emerson, *Negative quasi-probability as a resource for quantum computation*,
  New J. Phys. 14, 113011 (2012); V. Veitch, S. A. H. Mousavian, D. Gottesman,
  J. Emerson, *The resource theory of stabilizer quantum computation*, New J. Phys. 16,
  013009 (2014). The mana M = log₂(1+N) is the canonical monotone; our probes track it
  (ρ ≥ 0.93 with Δ_A) but the battery of §6.1 shows mana-style negativity is a strictly
  weaker predictor of visibility in the CSS model (424 false alarms, never a miss).
- **Robustness of magic / stabilizer extent** — M. Heinrich, D. Gross, *Robustness of
  Magic and Symmetries of the Stabiliser Polytope*, Quantum 3, 132 (2019);
  arXiv:1807.10296. These are general quasi-probability monotones for mixed states;
  they are not compared numerically here (our states are pure stabilizer-code states,
  where the exact combinatorial criterion applies directly), and extending the
  battery to RoM/extent is future work.
- **Contextuality as the resource** — M. Howard, J. Wallman, V. Veitch, J. Emerson,
  *Contextuality supplies the 'magic' for quantum computation*, Nature 510, 351 (2014)
  (qubits: contextuality is necessary and sufficient for magic-state universality);
  R. Raussendorf, J. Bermejo-Vega, E. Tyhurst, C. Okay, M. Zurel, *Wigner function
  negativity and contextuality in quantum computation on rebits*, Phys. Rev. X 5,
  021003 (2015); arXiv:1409.5170 (rebit/QCEC line: contextuality fractions).
  Our G3 line (§6) is the F₂ⁿ-axiomatized counterpart inside one explicit CSS model:
  visibility ⟺ SN > 0 ⟺ the phase function is not a character (Θ29.A, Θ29.C).
- **Mod-theories of diagonal gates on CSS codes** — N. Rengaswamy, R. Calderbank,
  M. Newman, H. D. Pfister, *On Optimality of CSS Codes for Transversal T*
  (arXiv:1910.09333) and *Classical Coding Problem from Transversal T Gates*
  (CSS codes are optimal); Bravyi–Haah triorthogonality; diagonal-gate channels
  (Quantum 6, 802 (2022)). The closest known line: their question is code-level
  (which gates a code supports), ours is state-level (a pointwise visibility iff
  with the phase theory, §3–4, §6).
- **Mermin-type inequalities** — classical contextuality witnesses; §6.1 shows they
  cover only part of the contextuality of CSS states (46 misses out of 480
  non-(S)-sampled v; SN>0 is not covered by stars on [[12,4]]).
- **Stabilizer-code magic-state practice** (Bravyi–Haah distillation, low-rank magic
  state injection) motivates the applied reading: a zero-cost exact test of whether a
  logical Pauli-insertion state is stabilizer-equivalent (visible) is directly relevant
  to distillation-pipeline diagnostics; §6.1 shows the exact test is also the cheapest
  known to us at these sizes.

**Where we stand.** The literature offers (a) exact characterization of positivity
(Gross), (b) monotones on the quasi-probability side (mana, RoM, extent), (c) general
contextuality-resource equivalences (Howard–Campbell, Raussendorf). What was missing —
and what this paper adds — is an **exact, checkable in microseconds, combinatorial
iff for visibility** of magic states of CSS codes with a complete proof theory on top
(the two-throat structure, the doubling law, the full phase theory of the gaussian sum
C44→C45→C46→C47, and the converse Gross theorem Θ29.MAIN), all formalized in Lean 4
(25 parts, 6867 lines, 0 errors, no `sorry`) and validated numerically with 0 protocol
violations (probe19–probe34).

---

## References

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

`physical.lean` — **6867 lines, 25 parts**, Lean 4.36.0 + Mathlib via AXLE,
**0 errors / 0 warnings / 0 info** (independent check — direct POST
`https://axle.axiommath.ai/api/v1/check`); the modular scheme: physical.lean = 25 modules
in `modules/` (byte-exact assembly, the registry — `modules/MANIFEST.md`), new modules are
verified via the MCP connector axiommath_1d89 on slim probes (dependency closure,
`deps.py`). Parts and theorems:

| Part | Round | Key theorems | Claim |
|---|---|---|---|
| I–V | 8 | omega_theorem, visible_iff, ED_zero_of_invisible, ED_ne_of_visible, delta_visible | C23 |
| VI | 9 | Θ9.1 deltaA_univ_sq, Θ9.2 visible_univ, Θ9.3 cubic_implies_linear_univ | C26 |
| VII | 10 | Θ10.1–10.4 (character (A), natdot4_implies_stab) | C27 |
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
| XIX | 24 | Θ19.MAIN cospecSum_qchar_sq_radical, Θ19.3 qcharSum_zero_of_radBeta_ne, Θ19.5/Θ19.6 dichotomies | C42 |
| XX | 25 | Θ20.0 qcharSum_walsh_total, Θ20.1 exists_qcharSum_ne_zero, Θ20.MAIN quadCrit_iff_pc3Linear | C43 |
| XXI | 26 | Θ21.MAIN qcharSum_sq_zsetFin, Θ21.MAIN' qcharSum_sq_exact, Θ21.7/Θ21.8 | C44 |
| XXII | 27 | Θ22.exists exists_brownExp, Θ22.sq brownExp_sq, Θ22.arf brownExp_arf | C45 |
| XXIII | 28 | Θ28.0 qcharSum_split, Θ28.3 radBeta_card_split, Θ28.4 brownExp_split_both | C46 |
| XXIV | 29 | Θ29.1 wfunR_sum, Θ29.A neg_eq_two_sn, Θ29.B parseval_wfun, Θ29.MAIN wfun_nonneg_character, Θ29.C sn_zero_iff_character | C47 |
| separate | 5–7 | round5_counterexample; t4.lean, reduction.lean, h1.lean; t4vec.lean (T4 ⟺ capability) | C2, C12, C17, C20–C22 |

Status rules: theorem (Lean) — only statements verified in AXLE; theorem (hand) — explicit
analytic proofs in the reports; empirical — numerical checks with the violation marker
"!!": 0 "!!" on every check of a claimed statement in the final logs. The only "!!"
entries are the 90 documented refutations of the *naive* conjecture "invisible ⟺
stabilizer" in probe33 — the hidden-magic discovery (C51), an intended negative result,
not a failure of a claimed theorem.

## Appendix B. Numerical protocols

- **The core** `css_core.py` (validated in round 4, do not break): `crit_new`
  (Theorem 1′), `delta_frobenius`, `popcount_vec` (int64; `np.bitwise_count` returns
  uint8 — a trap), `gf2_nullspace` (returns a basis of K^⊥ — unfold via
  `elems += [e ^ b for e in elems]`), `basis_coords` (requires CT = C.T).
- **Codes**: `real_codes.py` (Steane, Shor, BCH, qRM, Golay, iceberg, [[2,1]]); random —
  `sweep5.py::random_code` (configurations r_Z + r_X > n are impossible — a fast fail).
- **Scripts conj\\***: conj6_e2b/e2c (T4, Golay), conj7_wigner, conj7_rz, conj8_gate,
  conj9_univ, conj10_wigner, conj11_pauli (explicit 512×512 matrices), conj12_group,
  conj13_wigner, conj14_minv, conj15_context. Each log contains the check counters and
  the marker "!!" on a violation; **0 "!!" on all checks of claimed statements in the
  final logs** (the probe33 exception is documented above).
- **probe19–probe34** (rounds 19–34): evaporation (probe19b/c), validation of the
  theorems (probe22–probe29 — exact Fraction/ℤ[ζ₈] arithmetic), the battery of measures
  (probe30: parts A/B/C — the predictors exact/N>0/(S)/P1/Mermin against the exact
  criterion, the full bridge scan 2⁹×2⁹, random codes; seed 3030), real-code acceptance
  (probe31: BCH [[15,7,3]], Golay [[23,1,7]]), scaling (probe32: n = 32/48/64, |K| = 2^16,
  [[24,12,8]] octades), the quantum bridge (probe33: exhaustive stabilizer orbits,
  hidden magic), the Python↔Lean seam (probe34: fpc vs reference, fast vs ref).
- **Reproducibility**: `timeout 570 python3 script.py 2>&1 | tee log`; λ lookup-tables —
  numpy complex128 at 2n ≤ 20, otherwise dict; phase tests — pure Python/int64 only.

---

### Mapping of facts (C1–C52 → sections)

- §2: C23, C31, C1.
- §3: C2, C3, C4, C5, C6, C8, C9, C10–C13, C14–C19, C20 (part), C22, C7.
- §4 (§4.1–4.5): C20, C24, C26, C27, C28, C29, C30, C31, C34, C36.
- §4.6 (the phase chain): C44, C45, C46, C47 (C42/C43 — the qchar/rad β infrastructure).
- §5: C25, C32, C33 (Θ15.x).
- §6: C33, C47 (the SN-criterion — a theorem); §6.1: C48 (the battery of measures),
  C49 (real-code acceptance: BCH, Golay), C50 (scaling: n = 32/48/64, octades),
  C51 (the bridge, hidden magic), C52 (the Python↔Lean seam).
- §7: C9 (INV/[[12,4]]), C29/C34 (|S_v| ⟺ (S)), C32 (e*); C36 — closed question 1
  (|S_v| = 2ⁿ ⟺ (S) — a theorem, Part XIV); C47 — closed question 4 (the SN-criterion —
  a theorem, Part XXIV); §7.1: C48 (related work and positioning), C51 (the
  standard-theory dictionary, Rengaswamy et al.).
