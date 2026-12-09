# Reading List and Literature Map

Author: Mutungisa Edgar
Last updated: 9 December 2026

## How to read this file

Every entry has a status label.

- **KNOWN**: we have checked that the paper exists with these authors, title and journal, against
  the arXiv API or the Crossref database (on 2026-12-09, using `tools/check_refs.py`). The summary
  of its result comes from the paper's own abstract unless marked otherwise. We have **not** yet
  read the full proofs.
- **KNOWN (cited by Clay)**: listed in the bibliography of the official Jaffe–Witten problem
  description and also confirmed in Crossref.
- **UNVERIFIED**: we have not been able to confirm this detail. Do not rely on it.
- **CLAIM, NOT ASSESSED**: a paper claiming a major result that we have not examined and that, as
  far as the specialist literature shows, is not generally accepted.

"Leaves open" lines are our own summary (INTERPRETATION), based on the abstracts and on the Clay
description's survey.

---

## Official problem statements

- **A. Jaffe and E. Witten, *Quantum Yang–Mills Theory*.** Official Clay problem description.
  https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf. Also printed in
  J. Carlson, A. Jaffe and A. Wiles (eds.), *The Millennium Prize Problems*, CMI and AMS, 2006.
  Gives: the exact problem statement (Section 4), the axioms required ([45, 35] in its
  bibliography), the exclusion of weak existence (footnote 2), and the authors' survey of what is
  known. Status: KNOWN, read in full on 2026-12-09. Summary in `yang_mills/notes/problem_statement.md`.
- **S. Cook, *The P versus NP Problem*.** Official Clay problem description. To be read in
  Prompt 3.1. Status: not yet read.

---

## Yang-Mills existence and mass gap

### 0. Axioms

| Source | Gives us | Status |
|---|---|---|
| R. Streater and A. Wightman, *PCT, Spin and Statistics and All That*, W. A. Benjamin, 1964 | The Wightman axioms (Minkowski space) | KNOWN (cited by Clay [45]); not yet in Crossref check |
| K. Osterwalder and R. Schrader, Axioms for Euclidean Green's functions, Comm. Math. Phys. 31 (1973) 83–112; II, Comm. Math. Phys. 42 (1975) 281–305 | Euclidean axioms; reconstruction of a Wightman theory | KNOWN (cited by Clay [35]) |

### 1. Constructive quantum field theory: what was built in 2 and 3 dimensions

**Key authors:** J. Glimm, A. Jaffe, T. Spencer, F. Guerra, L. Rosen, B. Simon, J. Feldman,
K. Osterwalder, D. Brydges, J. Fröhlich, E. Seiler.

| Year | Reference | Main result | Status |
|---|---|---|---|
| 1968–72 | J. Glimm and A. Jaffe, The λφ⁴₂ quantum field theory without cutoffs, I–IV; e.g. II, Ann. of Math. 91 (1970) 362–401, doi:10.2307/1970582 | First construction of an interacting QFT, in 2 spacetime dimensions | KNOWN (cited by Clay [15]) |
| 1974 | J. Glimm, A. Jaffe and T. Spencer, The Wightman axioms and particle structure in the P(φ)₂ quantum field model, Ann. of Math. 100 (1974) 585–632, doi:10.2307/1970959 | The 2D models satisfy the Wightman axioms and have particles with a mass gap | KNOWN (cited by Clay [19]) |
| 1975 | F. Guerra, L. Rosen and B. Simon, The P(φ)₂ Euclidean quantum field theory as classical statistical mechanics, Ann. of Math. 101 (1975) 111–259 | The Euclidean / probabilistic route to the same models | KNOWN (cited by Clay [22]); not separately checked in Crossref |
| 1973, 1976 | Glimm and Jaffe, Positivity of the φ⁴₃ Hamiltonian, Fortschr. Phys. 21 (1973); J. Feldman and K. Osterwalder, Ann. Physics 97 (1976) 80–135 | φ⁴ theory built in 3 dimensions, with Wightman axioms and mass gap at weak coupling | KNOWN (cited by Clay [16, 10]); not separately checked |
| 1979–81 | D. Brydges, J. Fröhlich and E. Seiler, On the construction of quantized gauge fields I, Ann. Physics 121 (1979) 227–284, doi:10.1016/0003-4916(79)90098-8; II and III in Comm. Math. Phys. | 2D abelian Higgs model satisfies the OS axioms. Clay calls it "the only complete example of an interacting gauge theory satisfying the axioms" | KNOWN (cited by Clay [7]) |
| 1984 | T. Balaban, D. Brydges, J. Imbrie and A. Jaffe, The mass gap for Higgs models on a unit lattice, Ann. Physics 158 (1984) 281–319 | Mass gap for lattice Higgs models | KNOWN (cited by Clay [4]); not separately checked |
| 1987 | J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987 (Crossref finds chapters under doi prefix 10.1007/978-1-4612-4728-9) | The standard textbook of the field | KNOWN |
| 1982 | M. Aizenman, Comm. Math. Phys. 86 (1982) 1–48; J. Fröhlich, Nucl. Phys. B200 (1982) 281–296 | φ⁴ theory is trivial (non-interacting) in 5 or more dimensions | KNOWN (cited by Clay [1, 12]) |
| 2021 | M. Aizenman and H. Duminil-Copin, Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄ models, Ann. of Math. 194 (2021) 163–235, doi:10.4007/annals.2021.194.1.3, arXiv:1912.07973 | Lattice φ⁴ in 4D has Gaussian (non-interacting) scaling limits | KNOWN |

**Leaves open:** everything in 4 dimensions. The best-studied 4D candidate, φ⁴, turns out to be
trivial (Aizenman–Duminil-Copin 2021), which is one reason Yang-Mills, with asymptotic freedom, is
the natural 4D candidate.

### 2. Lattice gauge theory and the Wilson action

| Year | Reference | Main result | Status |
|---|---|---|---|
| 1974 | K. G. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445–2459, doi:10.1103/PhysRevD.10.2445 | Introduces lattice gauge theory and the gauge-invariant Wilson action; strong-coupling area law for Wilson loops as a criterion for confinement | KNOWN. (Clay cites Wilson's 1975 Erice lectures [48] instead; both exist, and the 1974 paper is the standard citation.) |
| 1978 | K. Osterwalder and E. Seiler, Gauge field theories on a lattice, Ann. Physics 110 (1978) 440–471, doi:10.1016/0003-4916(78)90039-8 | Reflection positivity of the Wilson lattice theory (so a Hilbert space and transfer matrix exist); at strong coupling, a convergent expansion giving exponential clustering (mass gap) and confinement | KNOWN (cited by Clay [36]). Summary of the strong-coupling results is from secondary sources; we have not read the paper yet |
| 1980 | M. Creutz, Monte Carlo study of quantized SU(2) gauge theory, Phys. Rev. D 21 (1980) 2308–2315, doi:10.1103/PhysRevD.21.2308 | First large Monte Carlo study of SU(2) lattice gauge theory: numerical evidence for confinement continuing to weak coupling. The heat-bath method we will use in Prompt 2.4 | KNOWN (cited by Clay [8]) |
| 1982 | E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics 159, Springer (doi prefix 10.1007/3-540-11559-5) | A full monograph on rigorous lattice gauge theory | KNOWN (existence); year 1982 is the standard citation, not shown by Crossref |

| 1985 | A. D. Kennedy and B. J. Pendleton, Improved heatbath method for Monte Carlo calculations in lattice gauge theories, Phys. Lett. B 156 (1985) 393–399, doi:10.1016/0370-2693(85)91632-6 | The SU(2) heat-bath algorithm used in our simulations | KNOWN |

**Leaves open:** these give rigorous results only at strong coupling (coarse lattice). The
continuum limit needs the opposite regime.

### 3. Balaban's renormalisation group programme

**Key author:** T. Balaban (series of papers in Comm. Math. Phys., 1984–1989). Expository work by
J. Dimock.

| Year | Reference | Main result | Status |
|---|---|---|---|
| 1985 | T. Balaban, Ultraviolet stability of three-dimensional lattice pure gauge field theories, Comm. Math. Phys. 102 (1985) 255–275, doi:10.1007/BF01229380 | Bounds on the 3D lattice gauge theory on a torus, uniform in the lattice spacing | KNOWN (cited by Clay [2]) |
| 1987 | T. Balaban, Renormalization group approach to lattice gauge field theories I, Comm. Math. Phys. 109 (1987) 249–301, doi:10.1007/BF01215223 | Start of the 4D analysis: effective actions in a small-field approximation, coupling constant renormalisation | KNOWN (cited by Clay [3]) |
| 1989 | T. Balaban, Large field renormalization II, Comm. Math. Phys. 122 (1989) 355–392, doi:10.1007/BF01238433 | Large-field part of the 4D analysis | KNOWN |
| 2013 | J. Dimock, The renormalization group according to Balaban I. Small fields, Rev. Math. Phys. 25 (2013) 1330010, doi:10.1142/S0129055X13300100, arXiv:1108.1335 | An expository account of Balaban's method, illustrated on the simpler φ⁴₃ model | KNOWN |
| 1993 | J. Magnen, V. Rivasseau and R. Sénéor, Construction of YM₄ with an infrared cutoff, Comm. Math. Phys. 155 (1993) 325–383, doi:10.1007/BF02097397 | A continuum (not lattice) construction of 4D Yang-Mills in finite volume | KNOWN (cited by Clay [29]) |

**Leaves open (per Clay, Section 6):** Balaban's bounds are uniform in the lattice spacing on a
finite torus, but the construction is not complete. It needs to be extended to expectations of
gauge-invariant observables, then to infinite volume, and nothing in it gives a mass gap uniform in
the volume.

### 4. Mass gap at strong coupling on the lattice

| Year | Reference | Main result | Status |
|---|---|---|---|
| 1978 | Osterwalder and Seiler (above) | Mass gap at strong coupling, by cluster expansion | KNOWN (see note above) |
| 2022/23 | H. Shen, R. Zhu and X. Zhu, A stochastic analysis approach to lattice Yang–Mills at strong coupling, Comm. Math. Phys. 400, 805–851, doi:10.1007/s00220-022-04609-1, arXiv:2204.12737 | For SU(N) with \|β\| < 1/(16(d−1)) ('t Hooft scaling βN), or SO(N) with \|β\| < (N−2)/(32(d−1)N), in any dimension d ≥ 2: a unique infinite-volume measure, log-Sobolev and Poincaré inequalities, exponential decay of correlations (a strictly positive mass gap), and large-N limits. Uses Langevin dynamics and the Bakry–Émery criterion | KNOWN. **Strong candidate for Prompt 2.6** |
| 2025 | R. Nissim, U(N) lattice Yang-Mills in the 't Hooft regime, arXiv:2510.22788 | Extends the above to U(N): mass gap, unique infinite-volume limit, large-N limit | KNOWN (arXiv preprint, not yet refereed as far as we know) |
| 2026 | H. Shen, Anisotropic lattice Yang-Mills: mass gap at semi-strong couplings, arXiv:2611.39042 | In 3D, mass gap for any β₁₂ with small β₁₃, β₂₃ (one plaquette direction arbitrary). Its abstract states that the lattice mass gap at general β is "so far an open problem" and, in d ≥ 3, proved "only in the strong coupling regime" | KNOWN (arXiv preprint, posted 2026-11-28) |

**Leaves open:** all of these are at fixed lattice spacing and small β (strong coupling). For a
continuum limit, asymptotic freedom says β must go to infinity as the spacing goes to zero. No
method carries the gap from small β to large β. Even the *lattice* mass gap at large β in 3D or 4D
is open (Shen 2026).

### 5. Two-dimensional Yang-Mills: exactly solvable

In two spacetime dimensions pure Yang-Mills has no propagating waves, and the theory can be solved
exactly (Witten 1991 explains this).

| Year | Reference | Main result | Status |
|---|---|---|---|
| 1975 | A. A. Migdal, Recursion equations in gauge field theories | Exact lattice recursion for 2D gauge theory; the lattice heat-kernel action | KNOWN to exist (Crossref finds a 1996 reprint, doi:10.1142/9789814317344_0017). Original journal details (Sov. Phys. JETP, 1975) UNVERIFIED |
| 1989 | L. Gross, C. King and A. Sengupta, Two dimensional Yang-Mills theory via stochastic differential equations, Ann. Physics 194 (1989) 65–112, doi:10.1016/0003-4916(89)90032-8 | Rigorous continuum construction in the plane | KNOWN |
| 1989 | B. K. Driver, YM₂: continuum expectations, lattice convergence, and lassos, Comm. Math. Phys. 123 (1989) 575–616, doi:10.1007/BF01218586 | Wilson loop expectations in the continuum; lattice converges to continuum | KNOWN |
| 1991 | E. Witten, On quantum gauge theories in two dimensions, Comm. Math. Phys. 141 (1991) 153–209, doi:10.1007/BF02100009 | Exact formulas on any surface; link to volumes of moduli spaces | KNOWN |
| 1997 | A. Sengupta, *Gauge Theory on Compact Surfaces*, Mem. Amer. Math. Soc. 126 (1997), no. 600, doi:10.1090/memo/0600 | Construction on compact surfaces | KNOWN |
| 2003 | T. Lévy, *Yang-Mills Measure on Compact Surfaces*, Mem. Amer. Math. Soc. 166 (2003), no. 790, doi:10.1090/memo/0790, arXiv:math/0101239 | Construction as a measure on connections modulo gauge, on any compact surface | KNOWN |
| 2019 | I. Chevyrev, Yang–Mills measure on the two-dimensional torus as a random distribution, Comm. Math. Phys. 372 (2019) 1027–1058, doi:10.1007/s00220-019-03567-5, arXiv:1808.09196 | The 2D measure realised as a random distributional 1-form | KNOWN |
| 2022 | A. Chandra, I. Chevyrev, M. Hairer and H. Shen, Langevin dynamic for the 2D Yang–Mills measure, Publ. Math. IHÉS 136 (2022) 1–147, doi:10.1007/s10240-022-00132-0, arXiv:2006.04987 | Stochastic quantisation in 2D: a Markov process for the Yang-Mills heat flow with noise | KNOWN |
| 2024 | A. Chandra, I. Chevyrev, M. Hairer and H. Shen, Stochastic quantisation of Yang-Mills-Higgs in 3D, Invent. Math. 237 (2024) 541–696, doi:10.1007/s00222-024-01264-2, arXiv:2201.03487 | Local-in-time solutions in 3D; a state space for 3D gauge fields | KNOWN |
| 2026 | J. Piazza and H. Shen, Log-Sobolev inequality for 2D SU(N) lattice gauge theory at all couplings, arXiv:2610.35286 | In 2D, a volume-uniform log-Sobolev inequality at every β | KNOWN (arXiv preprint) |

**Leaves open:** 2D is a model where everything can be computed, but it has no propagating degrees
of freedom, so its "gap" says little about 4D. It is our best test case for numerical code (Prompt 2.4).

### 6. Recent probabilistic work on lattice gauge theories (2015 onwards)

**Key authors:** S. Chatterjee (Stanford), S. Cao, A. Adhikari, J. Jafarov, R. Basu, S. Ganguly,
M. P. Forsström, J. Lenells, F. Viklund, M. Park, S. Sheffield, H. Shen, R. Zhu, X. Zhu.

| Year | Reference | Main result | Status |
|---|---|---|---|
| 2018 | S. Chatterjee, Yang-Mills for probabilists, arXiv:1803.01950 | Survey: restates core parts of the construction problem as problems in probability. **Best entry point for us** | KNOWN (arXiv; journal version not checked) |
| 2019 | S. Chatterjee, Rigorous solution of strongly coupled SO(N) lattice gauge theory in the large N limit, Comm. Math. Phys. 366 (2019) 203–268, doi:10.1007/s00220-019-03353-3, arXiv:1502.07719 | Wilson loop expectations at strong coupling, large N, any dimension, as a sum over lattice string trajectories (a gauge–string duality) | KNOWN |
| 2016 | S. Chatterjee and J. Jafarov, The 1/N expansion for SO(N) lattice gauge theory at strong coupling, arXiv:1604.04777 | Rigorous 1/N expansion of Wilson loops at strong coupling | KNOWN (arXiv) |
| 2018 | R. Basu and S. Ganguly, SO(N) lattice gauge theory, planar and beyond, Comm. Pure Appl. Math. 71 (2018) 2016–2064, doi:10.1002/cpa.21788, arXiv:1608.04379 | Extends Chatterjee's large-N results | KNOWN |
| 2020 | S. Chatterjee, Wilson loops in Ising lattice gauge theory, Comm. Math. Phys. 377 (2020) 307–340, doi:10.1007/s00220-020-03738-9, arXiv:1811.09770 | First rigorous leading-order Wilson loop computation at *weak* coupling in a 4D lattice gauge theory (group Z₂) | KNOWN |
| 2020 | S. Cao, Wilson loop expectations in lattice gauge theories with finite gauge groups, Comm. Math. Phys. 380 (2020) 1439–1505, doi:10.1007/s00220-020-03912-z, arXiv:2001.05627 | Extends the weak-coupling result to finite gauge groups | KNOWN |
| 2020 | M. P. Forsström, J. Lenells and F. Viklund, Wilson loops in finite Abelian lattice gauge theories, arXiv:2001.07453 | Refined weak-coupling computation for Z_n, without cluster expansions | KNOWN (arXiv) |
| 2021 | S. Chatterjee, A probabilistic mechanism for quark confinement, Comm. Math. Phys. 385 (2021) 1007–1039, doi:10.1007/s00220-021-04086-y, arXiv:2006.16229 | Defines centre symmetry rigorously and proves that unbroken centre symmetry implies confinement | KNOWN |
| 2022 | A. Adhikari and S. Cao, Correlation decay for finite lattice gauge theories at weak coupling, arXiv:2202.10375 | Exponential decay of correlations at weak coupling, for finite (possibly non-abelian) gauge groups | KNOWN (arXiv). Note: finite groups, not continuous ones like SU(2) |
| 2023 | S. Cao, M. Park and S. Sheffield, Random surfaces and lattice Yang-Mills, arXiv:2307.06790 | Wilson loop expectations for any compact Lie group as sums over random surfaces | KNOWN (arXiv) |

**Leaves open:** weak-coupling results exist only for *finite* gauge groups, where there are no
continuous symmetries and no asymptotic freedom. For continuous groups such as SU(2), rigorous
results remain at strong coupling or large N.

---

## Where the gap is between what is proved and what Clay asks for

(INTERPRETATION, based on the entries above.) Proved: 2D Yang-Mills completely, as a continuum
theory; interacting QFTs in 2D and 3D (but not gauge theories in 3D or 4D); lattice Yang-Mills
in any dimension at **strong coupling**, including a mass gap, a unique infinite-volume limit and
confinement; and Balaban's bounds, uniform in the lattice spacing, on a **finite** 4D torus. Clay
asks for the opposite corner. The continuum limit in 4D forces the lattice coupling to **weak**
coupling (β → ∞, by asymptotic freedom), in **infinite** volume, with full rotation invariance
restored, the OS or Wightman axioms checked for the limit, and a gap that does not shrink to zero as
the volume grows. And all this for every compact simple group. No rigorous result even gives a mass
gap for lattice SU(2) at large β in 3D or 4D, at fixed lattice spacing: Shen's November 2026 abstract
calls this "so far an open problem". The distance from the best theorems to the prize is therefore
two independent breakthroughs: a weak-coupling, infinite-volume construction, and a gap uniform in
volume. Jaffe and Witten write that present methods do not point the way to either.

---

## Warning: unrefereed and unaccepted "solutions"

A search of general databases (Consensus, 2026-12-09) returns many 2025–2026 documents, mostly on
Zenodo (an open repository with no peer review), that claim to solve or nearly solve the mass gap
problem. Some appear in physics journals. Examples include Faizal et al., *Fortschritte der Physik*
(2026) and *Int. J. Geom. Methods Mod. Phys.* (2026), and several Zenodo uploads. Status: CLAIM, NOT
ASSESSED. We have not examined them. None is recognised by the specialist community as a
solution: a specialist arXiv paper from November 2026 (Shen, above) still treats even the lattice
mass gap at general coupling as open, and the Clay problem remains listed as unsolved. We will not
cite such documents as mathematical evidence, under rule 4 of CLAUDE.md.

**Directly relevant to our own plans:** A. Novickis, *A Machine-Checked Proof of the
Strong-Coupling Mass Gap in U(1) Lattice Gauge Theory* (Zenodo, 2026). It claims a Lean 4 + Mathlib
proof of a strong-coupling mass gap for U(1) lattice gauge theory. Status: UNVERIFIED, not peer
reviewed, not examined. We must read it before Prompt 2.6, both to avoid duplicating it and to
check honestly what it proves. U(1) is abelian, so it is not a Clay gauge group in any case.

---

## P versus NP

### Foundations

### Barriers

### Circuit lower bounds and geometric complexity theory

## Lean, Mathlib and formalisation
