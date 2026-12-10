# Progress Log

Author: Mutungisa Edgar

Dated entries, newest first: what we did and what we learned.

## 2026-12-10 (morning): Tomar's work read; version 1.0 released

**What we did**
- Read the abstract, introduction and Lean description of Tomar, arXiv 2611.38488, and its
  Zenodo record doi:10.5281/zenodo.23480809. KNOWN: an area law for 3D U(1) with the Wilson action
  at every coupling, and for closed G ⊆ U(n) containing all scalars, formalised in Lean 4 with
  standard axioms only (about 221,000 lines, 887 files). This is much larger and deeper than our
  work. It does not cover pure SU(N), whose centre is finite, or dimension four. The paper's
  related-work paragraph and novelty table now say this accurately.
- Confirmed the GitHub Actions workflow runs and passes on GitHub (runs 48534616155 and
  48534626965 succeeded).
- Added LICENSE (Apache 2.0, the Mathlib licence) and CITATION.cff, and tested an arXiv source
  package that compiles on its own (13 pages). A GitHub release v1.0.0 was prepared but NOT
  created: pushing the tag was refused by the session's git proxy (HTTP 403) and creating the
  release through the API was refused by the session's permission rules. Release notes are in
  `yang_mills/paper/RELEASE_NOTES_v1.0.0.md`.
- Later the same day, with Edgar's permission and his Zenodo token, published version 1.0.0 on
  Zenodo: doi:10.5281/zenodo.25051281 (record https://zenodo.org/records/25051281), with the PDF,
  the LaTeX source and the Lean archive at commit 856cd0a. Paper CC BY 4.0, code Apache 2.0.

**What we learned**
- Our honest novelty claim is narrow: the first machine-checked area laws for pure SU(N), and
  the first in dimension four, as far as a non-exhaustive search shows. The mathematics is from
  1978.

**Next step (needs Edgar):** submit to arXiv from his own account (math-ph; first submissions
need an endorser), link the repository to Zenodo for a DOI, and choose a journal.

## 2026-12-10 (after midnight): Response to the detailed review; the loop is now proved closed

**What we did**
- Proved in Lean that the rectangle word used in the area-law theorems is a closed lattice path
  (`rect_isClosedPath`, new file `RectPath.lean`). With the orientation `rectOrient`, each link
  ends where the next starts and the last link ends where the first starts, for all 1 ≤ a, b < L.
  OURS AND VERIFIED. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Full build
  18,415 jobs; `tools/check_proofs.sh` reports 82 audited theorems, all with standard axioms.
- Revised the paper along the lines of the pasted review: new title ("strong-coupling area laws
  in four dimensions"); Step 3 of the 2D proof now gives the explicit change of variables, its
  inverse and the reason it preserves Haar measure; Step 4 gives the row identity, the telescoping
  and a worked 2×2 example; an intuition paragraph before the counting proposition; a page on why
  the cut proposition is the centre of the argument, with a fuller proof; a "Logical structure"
  list of which result uses which; the fidelity bullet now cites the closed-path theorem. Metrics
  updated (29 files, 4,758 lines, 212 theorems, 82 definitions, 82 audited). PDF is 13 pages.

**What we learned**
- The orientation of the right-hand side of the rectangle needs a ≠ 0 mod L, which is why the
  closed-path theorem asks for 1 ≤ a. The area-law theorems themselves never needed this.
- Proofs about list junctions go faster with four small lemmas (first and last element of
  `map f (range (n+1))` and of its reverse) than with one large `simp`.

**Plan for the paper split (CONJECTURE / IDEA, for discussion).** The reviews suggest three
papers. A foundations paper on its own (SU(N), Haar measure, the measure) is thin for a journal.
Two papers look stronger: (1) the 2D exact solution with its formal proof; (2) the strong-coupling
area law in any dimension, with the abstract cut proposition and the counting lemma. The
foundations would be described in both and documented in the repository.

**Next step:** read the Tomar (arXiv 2611.38488) paper properly; then decide on the split and on
the next mathematical stage (general loops or a larger β range).

## 2026-12-10 (late night): Stronger 4D area law; paper updated

**What we did**
- The 4D area law now holds for rectangles at any position, and the constant improved from 192 to
  49: |E tr W| ≤ N (9/4)^(a+b) (49q)^(a·min(b, L−b)) when 49q ≤ 1. OURS AND VERIFIED; full build
  18,413 jobs; audit clean.
- Updated the paper draft (statements, counting proof, cut geometry, limitations) and rebuilt the
  PDF.

**What we learned**
- In the counting induction, the plaquettes removed together with a link all contain that link.
  That observation alone took a factor of four off the coupling constant.

**Next step:** Edgar's feedback on the draft. Then rectangles in every coordinate plane, and a
character expansion for a realistic β-range.

## 2026-12-10 (night): First full paper draft

**What we did**
- Wrote `yang_mills/paper/wilson_loops.tex` (8 pages, PDF builds cleanly). It gives human proofs
  of the 2D exact formula and area law and of the 4D perimeter bound and area law, maps each step
  to its Lean theorem, discusses how each formal statement could differ from the intended one,
  and reviews related formal work.
- Checked every reference on Crossref or arXiv before citing it. Added: Wilson (1974), Lean 4
  (CADE 2021), Mathlib (CPP 2020), and Douglas, Hoback, Mei and Nissim, "Formalization of QFT",
  arXiv:2603.15770.
- Corrected an unverified attribution in our notes: the `lgt` repository is now cited by its
  GitHub address only.
- The paper includes a short declaration that an AI assistant helped develop the proofs. Journal
  policies (Elsevier, Springer, the AMS) require this disclosure.

**Next step:** Edgar reads the draft; then a specialist reader. Possible target venues are
formalisation venues (ITP, CPP, Journal of Automated Reasoning) or Annales Henri Poincaré. Before
submission: strengthen the 4D constants and add translation covariance.

## 2026-12-10 (evening): Area law in four dimensions (Stage B complete)

**What we did**
- `Animals.lean`: a volume-independent bound on the number of plaquette sets that grow from a
  set of links. It uses an induction that removes one link at a time, with no spanning trees. This
  is the counting tool that cluster expansions need, and Mathlib does not have it.
- `AreaLawAbstract.lean`: on any lattice, if every small polymer can be cut by a centre twist, the
  Wilson loop is bounded by (q/w)^n times a perimeter factor.
- `AreaLaw4D.lean`: the cut for rectangles, the column counting, and the final theorem.
- OURS AND VERIFIED: for SU(N), N ≥ 2, on (ℤ/L)⁴, an a × b rectangle (a < L, 1 ≤ b < L), and
  q = 1 − e^(−2|β|) with 192q ≤ 1:
  |E[tr W]| ≤ N · 4^(a+b) · (192 q)^(a·min(b, L−b)) (`wilson_rect_area_law_4D`). This reproduces
  the KNOWN strong-coupling area law (Osterwalder and Seiler 1978) for rectangles, with worse
  constants.
- Checked a new reference on Crossref: Kotecký and Preiss, Commun. Math. Phys. 103 (1986)
  491–498, doi:10.1007/bf01211762.
- Audit: 13 new theorems, all with only the three standard axioms. Full build: 18,413 jobs.

**What we learned**
- A boundary-row error was caught by Lean. The cut lemma first lacked the condition y′ < L, and
  then the window wraps around the torus and the claim is false. The proof assistant refused it.
- The torus has two surfaces bounded by the loop, so the true exponent is a·min(b, L − b), not
  a·b. That is correct physics, not a defect.

**Literature check (same day).** The Lean project `lgt` (github.com/mrdouglasny/lgt) already
proves a strong-coupling mass gap for U(n) in every dimension d ≥ 2, by Dobrushin uniqueness. It
has no area law. arXiv 2611.38488 claims a Lean-checked 3D U(1) area law (not yet read). We found
no earlier machine-checked non-abelian 4D area law, but the search was not exhaustive.

**Next step:** decide the next stage with Edgar. Stage C as planned would duplicate `lgt`.

## 2026-12-10 (later): First four-dimensional theorem (strong coupling)

**What we did**
- Built a dimension-free strong-coupling expansion engine in Lean (`StrongCoupling.lean`).
- OURS AND VERIFIED: on the 4D periodic lattice, for SU(N), N ≥ 2, every β and every loop using
  each link once, |E[tr W]| ≤ N · 6^|W| · (1 − e^(−2|β|))^⌊|W|/4⌋
  (`wilson_loop_strong_coupling_4D`; general d in `wilson_loop_strong_coupling`).
- Checked the reference: Osterwalder and Seiler, Ann. Phys. 110 (1978) 440–471,
  doi:10.1016/0003-4916(78)90039-8 (Crossref).
- Roadmap for the 4D programme in `yang_mills/notes/strong_coupling_4d.md`.

**What we learned**
- The expansion over active plaquettes needs no cluster expansion for single-loop bounds. The
  inequality g/(1+g) ≤ q controls the partition function directly.
- This is a perimeter law at very small β. It is weaker than the known area law and is not a mass
  gap. The continuum problem is untouched.

**Later:** started Stage B. Verified the centre-twist vanishing lemma and the independence of
disjoint link sets (`Twist.lean`). Remaining pieces are listed in `strong_coupling_4d.md` §8.

**Next step:** loop cluster and factorisation, then cut geometry on the 4D torus, then lattice
animal counting.

## 2026-12-10: Non-abelian Wilson loop in 2D (SU(N))

**What we did**
- OURS AND VERIFIED (Lean, `#print axioms` clean, no `sorry`): on the open L × T rectangle with
  the Wilson action, E[tr W] = N · w^(T·L) for SU(N), where w = E[tr U]/N under the one-plaquette
  law (`integral_trace_wilsonNA`). KNOWN result: Gross and Witten (1980); Drouffe and Zuber (1983).
- Supporting lemmas, all verified: the commutant of SU(N) is the scalars; a conjugation-invariant
  law has mean matrix w·1; independent variables used once in a word can be integrated out one at a
  time; the joint law of horizontal links, first vertical links and plaquettes; the group identity
  writing the Wilson loop as a word with every plaquette exactly once; flat and nested product
  measures agree.
- Statement review and limits: `yang_mills/notes/nonabelian_2d.md`.

**What we learned**
- Schur orthogonality is not needed for the fundamental representation: conjugation invariance and
  the commutant give E[U] = w·1 directly.
- The hard part was the bookkeeping (ordered products, each plaquette once), not the analysis.

**Later the same day**
- OURS AND VERIFIED: |w| < 1 for SU(N), N ≥ 2, every β (`norm_plaqMean_SU_lt_one`), so the SU(N)
  area law |E[tr W]| = N·q^(area), q < 1 (`area_law_SU`).
- OURS AND VERIFIED: the same exact formula and area law for every rectangle inside the lattice
  (`integral_trace_wilsonSub`, `area_law_SU_sub`), by moving each row's base link and using
  two-sided Haar invariance.
- zenodo.org added to the environment's allowed hosts, with the user's approval.

**Not done yet**
- The torus; non-rectangular loops; other representations.

**Next step:** write the verified 2D results up as a LaTeX paper draft.

## 2026-12-09 (overnight): Prompt 2.6, first known theorems formalised

**What we did**
- Read Shen, Zhu and Zhu (arXiv:2204.12737). Their mass gap (Corollary 1.6) relies on Riemannian
  geometry, SDEs on Lie groups and the Bakry–Émery criterion, none of which Mathlib has. Chose
  instead: warm-ups, then the exact solution of 2D lattice gauge theory (KNOWN: Gross and Witten
  1980; Drouffe and Zuber 1983). Plan, informal proof, lemma table and timeline are in
  `yang_mills/notes/plan_2_6.md`.
- OURS AND VERIFIED (Lean, `#print axioms` clean, no `sorry`):
  - Haar measure on any compact group is right-invariant and inversion-invariant (`Haar.lean`);
  - gauge transformations preserve the lattice Yang-Mills measure, and **Elitzur's theorem** for a
    single link: E[U_e] = 0 for SU(N), N ≥ 2, L ≥ 2, every β (`Gauge.lean`);
  - **Theorem D**: on the open 2D rectangle, the plaquette variables are independent with law
    z⁻¹ exp(β f(g)) dg, for any compact second countable group, any continuous f, any β
    (`TwoD.lean`, `ym2_map_plaq2`; SU(N) instance `ym2SU_map_plaq2`);
  - discrete Stokes theorem for abelian groups and the exact Wilson loop E[χ(W)] = w^(L·T);
  - **area law**: for a non-trivial unitary character, |w| < 1 at every β, so
    |E[χ(W)]| = q^(L·T) with q < 1 (`area_law_abelian`).
- Recorded one unchecked idea (Dobrushin route to a strong-coupling mass gap in d ≥ 3).

**What we learned**
- Choosing the right change of variables matters more than Lean skill: triangularising along each
  row of vertical links (a one-dimensional chain) instead of across rows cut the hardest lemma to a
  single induction.
- These are 2D results. They say nothing new about four dimensions or about the Clay problem.

- Also proved the concrete case: `u1_area_law` for U(1) (Mathlib's `Circle`). 29 theorems audited,
  all clean.

**Next step:** user's choice. Options: (a) identify q with the Bessel ratio I₁(β)/I₀(β); (b) non-abelian 2D Wilson loops (needs characters of compact groups); (c) read Seiler (1982)
and write a full paper proof of the strong-coupling cluster expansion; (d) check the Dobrushin idea
against the literature.

## 2026-12-09: Stage 2, first Lean formalisation (Prompt 2.5)

**What we did**
- Checked Mathlib: it has SU(N) as a group, the trace identity, unitary entry bounds, Haar measure
  and product measures; it lacks compactness and the topological-group structure of SU(N), and has
  no lattice gauge theory.
- Formalised (OURS AND VERIFIED, 14 main theorems, `#print axioms` clean, no `sorry`): periodic lattice,
  gauge fields, plaquettes, gauge transformations, the Wilson action and its gauge invariance; SU(N)
  facts; **SU(N) is a compact topological group**; Haar probability measure on SU(N); the lattice
  Yang-Mills measure and **proof that it is a probability measure for every real β**.
- Plain-English review of every statement: `yang_mills/notes/formalisation_2_5.md`.

**What we learned**
- Real formalisation spends time on infrastructure (topology, measurability instances, API names)
  that a paper would skip in one line ("SU(N) is compact").
- Not yet proved: gauge invariance of the measure (needs right invariance of Haar measure).

**Next step:** Prompt 2.6, choosing and planning the first known theorem to formalise.

## 2026-12-09: Stage 2, lattice simulations (Prompt 2.4) and Lesson 1 marked

**What we did**
- Wrote a lattice gauge theory simulator (`yang_mills/experiments/lattice.py`): U(1) and SU(2),
  any dimension, Wilson action, exact heat bath. Checked: gauge invariance to 10⁻¹⁶; Haar measure at β = 0.
- 2D runs against exact results: plaquette scans, Wilson loops (exact area law), string tension
  from Creutz ratios (U(1): 0.1470 ± 0.0014 against exact 0.1467; SU(2): 0.1988 ± 0.0009 against
  0.1994), and the energy gap from Polyakov loop correlators (U(1): 0.587 ± 0.007 against 0.5869).
- 4D SU(2) plaquette scan on 8⁴: it follows strong coupling for β ≲ 1 and leaves it sharply between
  β ≈ 1.5 and 2.5.
- Figures 1 and 2 with captions; write-up in `yang_mills/experiments/README.md`.
- Marked the Lesson 1 exercises: all correct (feedback in `yang_mills/notes/lessons/01_feedback.md`).

**What we learned**
- A mass gap appears in data as exponential decay of correlators; the decay rate is the gap.
- In 2D the "gap" is the energy of a wound flux loop (σL); plaquettes are uncorrelated, so 2D has
  no glueballs. It is a code check, not a model of the 4D problem.
- **Pitfall found and fixed:** U(1) at β = 12 from a random start froze in topological sector Q = −3
  and gave a result 9.8σ off; a cold start fixed it. Precise-looking numbers can be wrong.
- Error bars at large β may be about 1.5 times too small (SU(2) χ² = 21.9 over 10 points).

**Next step:** Prompt 2.5, formalising lattice gauge theory in Lean (gauge invariance of the Wilson action).

## 2026-12-09: Stage 2, learning path and Lesson 1 (Prompt 2.3)

**What we did**
- Wrote `yang_mills/notes/learning_path.md`: 11 topics in order, from linear algebra to functional
  inequalities, each with one standard source (all 15 books checked in Crossref, including
  edition and publisher) and a time estimate. Two tracks: foundations (about 2.5–3 years at
  10 h/week) and a fast track to formal work that runs alongside.
- Wrote Lesson 1 (`yang_mills/notes/lessons/01_linear_algebra.md`): complex inner products,
  unitary matrices, SU(N), the trace and gauge invariance, eigenvalues of unitary matrices; three
  exercises.

**What we learned**
- The single fact Tr(AB) = Tr(BA) is the reason the Wilson action is gauge invariant. It will be
  the first real theorem we formalise (Prompt 2.5).
- One Crossref query matched the wrong book (a different "Understanding ... Analysis"). Automatic
  matches must always be read by a human, not just accepted.

**Next step:** Mutungisa Edgar sends answers to the Lesson 1 exercises; then Prompt 2.4
(lattice simulations).

## 2026-12-09: Stage 2, Yang-Mills literature map (Prompt 2.2)

**What we did**
- Built the literature map in `notes/reading_list.md`: six threads (constructive QFT, lattice
  gauge theory, Balaban's programme, strong-coupling mass gaps, 2D Yang-Mills, recent probabilistic
  work), 45 references, each with authors, year, main result and what it leaves open.
- Checked every reference against arXiv (20 papers) or Crossref (25 queries) with a new script,
  `tools/check_refs.py`. All matched. One detail is UNVERIFIED: the original 1975 journal of
  Migdal's paper (Crossref has only a 1996 reprint).
- Added arxiv.org, export.arxiv.org and api.crossref.org to the cloud environment for this.
- Added 14 glossary terms.

**What we learned**
- The frontier: lattice Yang-Mills in any dimension has a proved mass gap only at strong coupling
  (Osterwalder–Seiler 1978; Shen–Zhu–Zhu 2022 for SU(N) with |β| < 1/(16(d−1))). Even the lattice
  mass gap at large β in 3D/4D is open (Shen, arXiv Nov 2026).
- Clay needs weak coupling, infinite volume, and a volume-uniform gap: the opposite corner.
- General databases are full of unrefereed "solutions" (mostly Zenodo, 2025–26). We will not
  cite them.
- An unrefereed Zenodo document (Novickis 2026) claims a Lean proof of a strong-coupling mass gap
  for U(1). We must read it before Prompt 2.6 to avoid duplication.
- Shen–Zhu–Zhu (2022) is a strong candidate to formalise in Prompt 2.6: a short (47-page) paper,
  modern methods, a clean statement.

**Next step:** Prompt 2.3, the learning path.

## 2026-12-09: Stage 2, official Yang-Mills problem statement (Prompt 2.1)

**What we did**
- Read the official Clay description by Jaffe and Witten in full, from claymath.org (the host was
  added to the cloud environment for this).
- Wrote `yang_mills/notes/problem_statement.md`: the official statement word for word, a plain
  English version, a precise breakdown of "existence" into five parts (E1 to E5) and of "mass gap",
  an eight-point checklist of what a full solution must deliver, and seven reasons the problem is hard.
- Added 45 terms to the glossary and the official sources to the reading list.

**What we learned**
- The prize asks for two things at once: *build* four-dimensional quantum Yang-Mills as a rigorous
  theory satisfying the Wightman or Osterwalder–Schrader axioms, with the right short-distance
  behaviour (asymptotic freedom), and *prove* a mass gap. It must hold for every compact simple
  gauge group, on all of R⁴.
- Weak existence by compactness is explicitly excluded (footnote 2).
- Jaffe and Witten themselves write that no current ideas point to a mass gap that is uniform in
  the volume. No interacting relativistic quantum field theory has ever been built in four dimensions.
- The only rigorous gap results are for lattice gauge theory at strong coupling, the wrong regime
  for the continuum limit. That is where our formal work should start (Prompts 2.5 and 2.6).

**Next step:** Prompt 2.2, the literature map, which also checks each reference independently.

## 2026-12-09: Stage 1, workspace set up (Prompt 1.1)

**What we did**
- Created the folder structure and note files from CLAUDE.md, in the GitHub repository
  `edgarmutungisa/millenium-research`.
- Installed elan 4.5.0 and Lean 4 `v4.37.0-rc2`. Created the Lean project `yang_mills/lean`
  depending on Mathlib (pinned at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`) and
  downloaded the precompiled Mathlib cache (9,165 files). A full build takes about 11 seconds.
- Created a Python virtual environment with numpy 2.5.5, scipy 1.18.1, matplotlib 3.11.2 and
  python-sat 1.9.dev26 (pinned in `requirements.txt`). A small SAT test passed.
- Proved two test theorems in `yang_mills/lean/YangMills/Basic.lean`, both KNOWN and elementary:
  the sum of the first n odd numbers is n², and a product of two orthogonal matrices is orthogonal.
  `#print axioms` on both gives `[propext, Classical.choice, Quot.sound]`, the three standard axioms.
- For contrast, a deliberately fake proof of 2 + 2 = 5 using `sorry` gave
  `depends on axioms: [sorryAx]`. That is the signature of an unfinished proof.
- Cloud environment `millenium-research` created, with network access to the Lean and
  Mathlib download hosts.

**What we learned**
- A clean proof shows only the three standard axioms; any `sorryAx` or unfamiliar axiom means
  the "proof" is not a proof.
- Mathlib already has orthogonal matrix groups, a first sign that it has the matrix groups that
  lattice gauge theory needs (to be checked properly in Prompt 2.5).

**Next step:** Prompt 2.1, the official Yang-Mills problem statement (Jaffe and Witten).
