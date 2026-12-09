# Learning Path for the Yang-Mills Programme

Author: Mutungisa Edgar
Date: 9 December 2026
Background assumed: applied mathematics and engineering (calculus, differential equations, matrices,
some statistics). Not assumed: proof-writing, abstract algebra, measure theory, quantum physics.

Every book below has been checked to exist, with this edition and publisher, against Crossref
(9 December 2026). Time estimates assume about **10 hours a week** alongside MSc work. They are
honest estimates for real understanding, not skimming.

## Two tracks, run in parallel

**Track A (foundations)** is the mathematics a specialist would expect you to know.
**Track B (fast track to formal work)** is the minimum needed to start formalising strong-coupling
lattice results in Lean with me, which we begin in Prompt 2.5 without waiting for Track A to finish.
Track B is how we make real progress early. Track A is what eventually lets you judge, and defend,
what we have done.

## Track A: foundations, in order

| # | Topic | Why we need it | Source | Time |
|---|---|---|---|---|
| 1 | **Linear algebra for physics** (complex inner products, unitary and Hermitian matrices, eigenvalues, trace, determinant) | Gauge fields are matrices; SU(N) is defined by these properties | S. Axler, *Linear Algebra Done Right*, 4th ed., Springer UTM, 2024 (free open-access PDF), doi:10.1007/978-3-031-41026-0. Chapters 1–3, 5, 6, 7 | 6–8 weeks |
| 2 | **Proofs and real analysis** (how to read and write proofs; limits, continuity, uniform convergence) | Every result we claim must be a proof. Limits are the heart of the continuum problem | D. Velleman, *How to Prove It*, 3rd ed., CUP, 2019, doi:10.1017/9781108539890; then S. Abbott, *Understanding Analysis*, 2nd ed., Springer UTM, 2015, doi:10.1007/978-1-4939-2712-8 | 10–12 weeks |
| 3 | **Groups, Lie groups and Lie algebras** (matrix groups, SU(2), SU(3), exponential map, compactness, representations) | The gauge group G is a compact simple Lie group | B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222, 2015, doi:10.1007/978-3-319-13467-3. Chapters 1–4. Hall works entirely with matrices, which suits an engineer | 10–12 weeks |
| 4 | **Measure theory and probability** (measures, integration, Haar measure, expectations, Gibbs measures) | The lattice Yang-Mills theory *is* a probability measure | S. Axler, *Measure, Integration & Real Analysis*, Springer GTM 282, 2020 (free open access), doi:10.1007/978-3-030-33143-6; then R. Durrett, *Probability: Theory and Examples*, 5th ed., CUP, 2019, doi:10.1017/9781108591034, Chapters 1–2 | 12 weeks |
| 5 | **Functional analysis** (Hilbert spaces, bounded and unbounded operators, spectrum, self-adjointness) | The mass gap is a statement about the spectrum of an operator on a Hilbert space | E. Kreyszig, *Introductory Functional Analysis with Applications*, Wiley, 1978. Written for engineers and applied scientists | 10 weeks |
| 6 | **Quantum mechanics** (states, observables, Hamiltonians, ground state, energy gap) | The physical meaning of everything in the Clay statement | D. Griffiths and D. Schroeter, *Introduction to Quantum Mechanics*, 3rd ed., CUP, 2018, doi:10.1017/9781316995433; for the rigorous side, B. C. Hall, *Quantum Theory for Mathematicians*, Springer GTM 267, 2013, doi:10.1007/978-1-4614-7116-5 | 8 weeks |
| 7 | **Gauge theory geometry** (connections, curvature, gauge transformations, the Yang-Mills action) | What the classical theory is, before quantising | J. Baez and J. P. Muniain, *Gauge Fields, Knots and Gravity*, World Scientific, 1994, doi:10.1142/2324. Part II | 8 weeks |
| 8 | **Statistical mechanics of lattice systems and path integrals** (Gibbs measures, phase transitions, correlation decay, cluster expansions, Euclidean field theory) | The Euclidean route to QFT, and the techniques behind every strong-coupling proof | S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete Mathematical Introduction*, CUP, 2017, doi:10.1017/9781316882603. Chapters 1–3, 5 | 10 weeks |
| 9 | **Lattice gauge theory** (Wilson action, Wilson loops, strong-coupling expansion, Monte Carlo) | Our main setting for experiments and formalisation | C. Gattringer and C. B. Lang, *Quantum Chromodynamics on the Lattice*, Springer Lecture Notes in Physics 788, 2010, doi:10.1007/978-3-642-01850-3, Chapters 2–4; then S. Chatterjee, *Yang-Mills for probabilists*, arXiv:1803.01950. Reference: I. Montvay and G. Münster, *Quantum Fields on a Lattice*, CUP, 1994 | 8 weeks |
| 10 | **Constructive quantum field theory** (OS axioms, reflection positivity, reconstruction, cluster expansions in QFT) | The exact framework the Clay problem is stated in | J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987; E. Seiler, Lecture Notes in Physics 159, Springer, 1982 | 6 months+ |
| 11 | **Functional inequalities and Markov dynamics** (Poincaré and log-Sobolev inequalities, Bakry–Émery) | The method of Shen–Zhu–Zhu (2022), our likely formalisation target | D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Springer Grundlehren 348, 2014, doi:10.1007/978-3-319-00227-9 | 3 months |

**Total for Track A: roughly 2.5 to 3 years** at 10 hours a week. That is about the length of a
PhD's coursework phase, and it is honest. It is also what specialists in this area did.

## Track B: fast track to formal work (starts now, runs alongside)

1. **Lean basics.** *Mathematics in Lean* by J. Avigad and P. Massot (free online, Lean community),
   Chapters 1–3, and *Theorem Proving in Lean 4* for reference. About 4 weeks, and I write most of
   the Lean while you read and check the statements.
2. **Topic 1 above** (linear algebra), with SU(2) as the running example.
3. **Lattice gauge theory in one page:** finite lattice, link variables, plaquettes, the Wilson
   action, gauge invariance. Prompts 2.4 and 2.5 teach this directly, by simulation and by formalisation.
4. **Haar measure and the lattice Yang-Mills measure**, taught as needed in Prompt 2.5.
5. **The cluster expansion or the Bakry–Émery argument**, taught as needed in Prompt 2.6.

Track B lets us start formal work within weeks. The rule is that every Lean statement we write must
be explained to you in plain English before we trust it (CLAUDE.md, rule 2). That way your
understanding keeps pace with the code.

## Lesson files

- `yang_mills/notes/lessons/01_linear_algebra.md`: Topic 1, Lesson 1, with three exercises.
