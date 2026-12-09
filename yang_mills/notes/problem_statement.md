# The Yang-Mills Existence and Mass Gap Problem

Author: Mutungisa Edgar
Date: 9 December 2026
Source: A. Jaffe and E. Witten, *Quantum Yang–Mills Theory*, official Clay Mathematics Institute
problem description, https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf
(read in full on 9 December 2026; the PDF itself carries no date). Bracketed numbers such as [45]
refer to that document's own bibliography, listed at the end of this note.

Claim labels follow CLAUDE.md: **KNOWN** (published, with citation), **OURS AND VERIFIED**
(checked in Lean), **CONJECTURE / IDEA** (not checked). This note contains no results of our own.
Where it gives our reading of the official text, that is marked **INTERPRETATION**.

---

## 1. The official statement, word for word

Section 4 of the Clay description ("The Problem") reads:

> To establish existence of four-dimensional quantum gauge theory with gauge group G, one should
> define a quantum field theory (in the above sense) with local quantum field operators in
> correspondence with the gauge-invariant local polynomials in the curvature F and its covariant
> derivatives, such as Tr F_ij F_kl(x). Correlation functions of the quantum field operators should
> agree at short distances with the predictions of asymptotic freedom and perturbative
> renormalization theory, as described in textbooks. Those predictions include among other things
> the existence of a stress tensor and an operator product expansion, having prescribed local
> singularities predicted by asymptotic freedom.
>
> Since the vacuum vector Ω is Poincaré invariant, it is an eigenstate with zero energy, namely
> HΩ = 0. The positive energy axiom asserts that in any quantum field theory, the spectrum of H is
> supported in the region [0, ∞). A quantum field theory has a mass gap Δ if H has no spectrum in
> the interval (0, Δ) for some Δ > 0. The supremum of such Δ is the mass m, and we require m < ∞.
>
> **Yang–Mills Existence and Mass Gap.** Prove that for any compact simple gauge group G, a
> non-trivial quantum Yang–Mills theory exists on R⁴ and has a mass gap Δ > 0. Existence includes
> establishing axiomatic properties at least as strong as those cited in [45, 35].

Reference [45] is Streater and Wightman's book (the Wightman axioms). Reference [35] is the two
Osterwalder–Schrader papers (the Euclidean axioms). Footnote 2 of the description adds one more
condition:

> We specifically exclude weak-existence (compactness) as the solution to the existence part of the
> Millennium problem, unless one also uses other techniques to establish properties of the limit
> (such as the existence of a mass gap and the axioms).

---

## 2. The problem in plain English

**Fields.** Physics describes many things with *fields*, quantities that take a value at every point
of space and time, such as the temperature across Lake Victoria or the wind speed over Kabale. The
electric and magnetic fields are the classic examples in physics. James Clerk Maxwell's equations
describe them, and they explain light as waves in the electromagnetic field.

**Yang-Mills theory** is a generalisation of Maxwell's theory found by Yang and Mills in 1954 [50].
In Maxwell's theory the field at each point is described by ordinary numbers. In Yang-Mills theory
it is described by matrices, and matrices do not commute: A × B is usually not B × A. That one
change makes the equations *nonlinear*: the field interacts with itself, so waves can scatter off
each other, which light waves never do. A version of this theory with 3 × 3 matrices, called
quantum chromodynamics (QCD), describes the strong nuclear force that holds protons and neutrons
together. (QCD adds quark fields to pure Yang-Mills; the Clay problem is about pure Yang-Mills,
with no quarks.)

**Quantum.** At the scale of atoms and smaller, nature is quantum: energy comes in discrete
packets, and fields behave like collections of particles. The quantum version of Maxwell's theory
(quantum electrodynamics) is one of the most accurately tested theories in science. Physicists
use the quantum version of Yang-Mills theory every day, and it agrees with experiment. But nobody
has ever written down a mathematically complete definition of it in four dimensions (three of space
and one of time). The physicists' calculations work, yet the object they are calculating with has
never been proved to exist.

**The mass gap.** Picture a guitar string. It cannot vibrate with less than a certain lowest
frequency, so it has a lowest note. Now picture light. Very long radio waves carry very little
energy, and there is no smallest amount of energy a light wave can carry. In the language of the
problem, light has *no mass gap*: excitations exist with energy arbitrarily close to zero.
Classical Yang-Mills waves are also massless, travelling at the speed of light, just like light
[Clay description, Section 1]. Yet physicists believe that once the theory is made quantum,
something changes: every possible excitation above the empty state (the *vacuum*) has to carry at
least some fixed positive amount of energy Δ. That minimum is the mass gap. Because E = mc², a
minimum energy is the same thing as a lightest particle with positive mass. The mass gap is the
reason the strong nuclear force reaches only across the width of an atomic nucleus, while
electromagnetism reaches across the universe [Clay description, Section 1].

**The problem, in one sentence:** build quantum Yang-Mills theory in four dimensions as a genuine
mathematical object meeting the standard rules for a quantum field theory, and prove that its
lowest excitation above the vacuum has strictly positive energy. This must be done for every
compact simple gauge group, not just for one convenient example.

---

## 3. The precise statement, unpacked

### 3.1 "For any compact simple gauge group G"

A **gauge group** is the group of matrices the field takes values in. **Compact** means, roughly,
that the group is closed and bounded, like a sphere rather than a plane. **Simple** means it cannot
be split into smaller independent pieces; in particular it is non-abelian (its elements do not all
commute). The main examples are SU(N) for N ≥ 2, the N × N unitary matrices with determinant 1.
SU(2) and SU(3) are the cases physicists care about most. The group U(1) of Maxwell's theory is
*excluded*, because it is abelian and so not simple.

INTERPRETATION: the proof must work for every such G, or for each one separately. A proof for
SU(2) alone would be a major result, but it would not settle the problem as stated.

### 3.2 "A non-trivial quantum Yang-Mills theory exists on R⁴"

Existence has five parts, all from Section 4 and footnote 2 of the description.

**(E1) It is a quantum field theory "in the above sense".** Section 3 of the description gives
that sense. There must be a Hilbert space H (the space of all possible states of the system). The
Poincaré group (all translations, rotations and Lorentz boosts of spacetime) must act on it.
The energy must be non-negative, 0 ≤ H. There must be a vacuum vector Ω, unique up to a phase.
Field operators in regions that no light signal can connect must commute. KNOWN: Clay
description, Section 3.

**(E2) It satisfies axioms "at least as strong as" those in [45] and [35].** These are two
equivalent rulebooks for what counts as a quantum field theory.

- *Wightman axioms* [45] work directly in real (Minkowski) spacetime. In summary: a Hilbert space
  with a unitary representation of the Poincaré group; the energy-momentum spectrum lies in the
  forward light cone (no negative energies); a unique vacuum; fields are operator-valued
  *tempered distributions* (operators that must be averaged over small regions of spacetime
  rather than evaluated at a single point); the fields transform correctly under the Poincaré
  group; locality (spacelike-separated fields commute); and the fields acting on the vacuum
  generate all states. KNOWN: Streater and Wightman [45].
- *Osterwalder–Schrader (OS) axioms* [35] work in Euclidean spacetime, where time is replaced
  by imaginary time and the geometry becomes ordinary four-dimensional Euclidean space. They are
  stated for the Euclidean correlation functions (*Schwinger functions*). In summary: a growth
  and regularity condition; Euclidean invariance; *reflection positivity* (a positivity
  condition under reflecting time); symmetry; and clustering. The main theorem of [35] says that
  Schwinger functions satisfying these axioms can be turned back into a Wightman theory in real
  spacetime. The 1975 paper adds the growth condition that this reconstruction needs. KNOWN:
  Osterwalder and Schrader [35]; see also Section 3 of the Clay description.

Why the Euclidean route matters: in Euclidean space the theory becomes a probability measure, a
weighted average over all possible field configurations, with weight proportional to exp(−S),
where S is the action [Clay description, Section 3, describing Symanzik [46]]. Probability
theory is much better developed than the operator theory needed in real time. Lattice approaches
work in this Euclidean setting.

**(E3) It contains the right local observables.** There must be local quantum operators
corresponding to gauge-invariant polynomials in the field strength F and its derivatives, for
example Tr F_ij F_kl(x). KNOWN: Clay description, Section 4. Footnote 1 of the description warns
that the match between classical polynomials and quantum operators is not exactly one-to-one,
because of renormalisation.

**(E4) It has the right short-distance behaviour.** Its correlation functions must agree, at
short distances, with the predictions of *asymptotic freedom* and perturbative renormalisation
theory. Those predictions include a stress tensor and an operator product expansion. KNOWN: Clay
description, Section 4.

INTERPRETATION: this is what rules out cheap answers. One cannot exhibit some unrelated
four-dimensional theory with a mass gap and call it Yang-Mills; the theory constructed must
behave at short distances the way physicists' perturbative calculations say Yang-Mills does.
This is also, in our reading, what "non-trivial" means in practice. The theory must not be a free
(non-interacting) theory, and the asymptotic-freedom condition forces genuine interaction. The
description does not define "non-trivial" separately.

**(E5) Weak existence is not enough.** Showing only that a sequence of approximations has a
convergent subsequence (a compactness argument) does not count, unless the properties of the
limit, including the axioms and the mass gap, are also proved. KNOWN: Clay description,
footnote 2.

### 3.3 "Has a mass gap Δ > 0"

Let H be the Hamiltonian, the operator that measures energy. The vacuum has zero energy, HΩ = 0,
and all energies are non-negative. The theory has a **mass gap** if, for some Δ > 0, H has no
spectrum in the open interval (0, Δ). In other words, the energy spectrum is contained in
{0} ∪ [Δ, ∞). The largest such Δ is called the mass m, and the problem requires m < ∞.
KNOWN: Clay description, Section 4.

INTERPRETATION of the condition m < ∞: it excludes a degenerate theory whose only state is the
vacuum, which would have no spectrum above 0 at all and so a "gap" of every size. The theory must
actually have excitations, and the lightest one has mass m.

**A consequence (clustering).** Section 5 of the description notes that a mass gap forces
correlations to decay exponentially with distance: for any C < Δ and any local operator O with
zero vacuum expectation,

  |⟨Ω, O(x) O(y) Ω⟩| ≤ exp(−C |x − y|) once |x − y| is large enough.

KNOWN: Clay description, Section 5, equation (2). This matters for us. On the lattice, the usual
evidence for a mass gap is exactly this kind of exponential decay of correlations, and it is
the property we will try to formalise first (Prompt 2.6).

### 3.4 What a complete solution must deliver

| # | Requirement | Where it comes from |
|---|---|---|
| 1 | Holds for every compact simple gauge group G | Section 4, main statement |
| 2 | A Hilbert space, Poincaré symmetry, positive energy, unique vacuum, locality | Section 3; [45] |
| 3 | Axioms at least as strong as Wightman or Osterwalder–Schrader | Section 4; [45, 35] |
| 4 | Local gauge-invariant operators such as Tr F_ij F_kl(x) | Section 4 |
| 5 | Short-distance agreement with asymptotic freedom, including a stress tensor and an operator product expansion | Section 4 |
| 6 | Non-trivial (interacting) theory on all of R⁴, not a torus or a box | Section 4 |
| 7 | Mass gap: spectrum of H in {0} ∪ [Δ, ∞) with Δ > 0, and m < ∞ | Section 4 |
| 8 | Not mere weak existence by compactness | Footnote 2 |

---

## 4. Why it is hard

The problem is at least as much about *building* the theory as about *proving the gap*. Jaffe and
Witten say so directly: a solution "requires both understanding one of the deep unsolved physics
mysteries, the existence of a mass gap, and also producing a mathematically complete example of
quantum gauge field theory in four-dimensional space-time" [Clay description, Section 2].

**1. No interacting quantum field theory in four dimensions has ever been built.** In the
description's words, "at present we do not know any non-trivial relativistic field theory that
satisfies the Wightman (or any other reasonable) axioms in four dimensions" [Section 6]. The
toolbox of constructive quantum field theory worked in two and three dimensions in the 1970s
[15, 16, 19, 22]. In four dimensions the infinities that appear at short distances are
borderline, and the standard estimates stop closing. KNOWN.

**2. The simplest four-dimensional candidate is believed to fail.** The quartic scalar theory
(φ⁴), the standard test case, is proved to be trivial (non-interacting) in five or more dimensions
[1, 12]. In four dimensions it is believed, though not fully proved, to be trivial as well
[Section 6.2]. Yang-Mills is the natural candidate *because* it has asymptotic freedom: the
interaction weakens at short distances, which gives some hope of control. KNOWN (the dimension 4
case is described in the source as resting on "reasonable (but not entirely proved) assumptions").

**3. Gauge symmetry complicates everything.** A gauge theory has a huge redundancy: many field
configurations describe the same physical state. To integrate over fields one must handle this
redundancy, by fixing a gauge, and the gauge choices interact with the renormalisation in
complicated ways [Section 6.5]. Wilson's lattice formulation [48] avoids gauge fixing and keeps
reflection positivity [36], which is why lattice methods are the main route. But it then
requires two limits: lattice spacing to zero (the *continuum limit*) and volume to infinity (the
*infinite-volume limit*). KNOWN.

**4. The furthest rigorous progress stops short.** Balaban's renormalisation group programme
[2, 3] obtained estimates uniform in the lattice spacing for lattice Yang-Mills on a torus, in
three and then four dimensions. That is a major step toward the continuum limit in finite volume,
but the construction is not complete [Section 6]. KNOWN.

**5. The gap must be uniform in the volume, and nobody knows how to prove that.** Even if the
theory were built on a four-dimensional torus (a finite box), the gap must survive as the box grows
to all of R⁴. The description is blunt: "even if this were accomplished, no present ideas point the
direction to establish the existence of a mass gap that is uniform in the volume. Nor do present
methods suggest how to obtain the existence of the infinite volume limit" [Section 6]. And:
"New ideas are needed to prove the existence of a mass gap that is uniform in the volume of
space-time" [Section 6.5]. KNOWN (as the experts' assessment).

**6. The gap is invisible in the classical theory and in perturbation theory.** Classical
Yang-Mills waves are massless [Section 1]. Perturbation theory, expanding in powers of a small
coupling, starts from massless waves, so it cannot see a gap at any finite order. The gap is a
non-perturbative, purely quantum effect. The description suggests that proving it "may require a
non-classical change of variables or 'duality transformation'" [Section 6.6]. KNOWN (as a
statement of the difficulty); the proposed remedies are CONJECTURE / IDEA in the source itself.

**7. Where rigorous gap results do exist, they are in the wrong regime.** Mass gaps can be
proved for lattice gauge theory at *strong* coupling, where the lattice is coarse (Osterwalder
and Seiler [36]). Physicists call such models "highly oversimplified" [Section 1]. The continuum
limit needs *weak* coupling, and there is no known way to carry the strong-coupling argument
across. KNOWN in outline; the precise statements will be checked in Prompt 2.2.

**Summary for us.** This problem needs a new idea for the existence part and another for the gap
part, in a setting where the experts who wrote the problem say current methods do not point the
way. A realistic first goal for this workspace is narrower: understand the lattice setting,
formalise it in Lean, and machine-check a known strong-coupling result (Prompts 2.5 and 2.6).
That would be a genuine, publishable contribution to formalised mathematics. It would not be
progress on the Millennium problem itself, and we will say so plainly whenever we describe it.

---

## 5. Natural extensions the description mentions (not required)

Section 5 lists further goals beyond the prize problem: an isolated one-particle state (an upper
gap), confinement, other asymptotically free gauge theories with matter, chiral symmetry
breaking, and extending existence from R⁴ to any four-manifold. These are not part of the prize.

---

## 6. References cited in this note

Numbers in brackets are those of the Clay description's bibliography. Each is listed there; we
have not yet checked each one independently (Prompt 2.2 does this).

- [Clay] A. Jaffe and E. Witten, *Quantum Yang–Mills Theory*, official problem description,
  Clay Mathematics Institute. Also printed in J. Carlson, A. Jaffe and A. Wiles (eds.), *The
  Millennium Prize Problems*, Clay Mathematics Institute and American Mathematical Society, 2006.
- [1] M. Aizenman, Geometric analysis of φ⁴ fields and Ising models, Comm. Math. Phys. 86 (1982), 1–48.
- [2] T. Balaban, Ultraviolet stability of three-dimensional lattice pure gauge field theories,
  Comm. Math. Phys. 102 (1985), 255–275.
- [3] T. Balaban, Renormalization group approach to lattice gauge field theories. I: generation of
  effective actions in a small field approximation and a coupling constant renormalization in 4D,
  Comm. Math. Phys. 109 (1987), 249–301.
- [12] J. Fröhlich, On the triviality of λφ⁴_d theories and the approach to the critical point,
  Nucl. Phys. B200 (1982), 281–296.
- [15] J. Glimm and A. Jaffe, The λφ⁴₂ quantum field theory without cut-offs, I–IV, Phys. Rev. 176
  (1968); Ann. Math. 91 (1970); Acta Math. 125 (1970); J. Math. Phys. 13 (1972).
- [16] J. Glimm and A. Jaffe, Positivity of the φ⁴₃ Hamiltonian, Fortschr. Phys. 21 (1973), 327–376.
- [19] J. Glimm, A. Jaffe and T. Spencer, The Wightman axioms and particle structure in the P(φ)₂
  quantum field model, Ann. Math. 100 (1974), 585–632.
- [22] F. Guerra, L. Rosen and B. Simon, The P(φ)₂ Euclidean quantum field theory as classical
  statistical mechanics, Ann. Math. 101 (1975), 111–259.
- [35] K. Osterwalder and R. Schrader, Axioms for Euclidean Green's functions, Comm. Math. Phys. 31
  (1973), 83–112, and Comm. Math. Phys. 42 (1975), 281–305.
- [36] K. Osterwalder and E. Seiler, Gauge theories on the lattice, Ann. Phys. 110 (1978), 440–471.
- [45] R. Streater and A. Wightman, *PCT, Spin and Statistics and All That*, W. A. Benjamin,
  New York, 1964.
- [46] K. Symanzik, Euclidean quantum field theory, in *Local Quantum Theory*, R. Jost (ed.),
  Academic Press, New York, 1969, 152–226.
- [48] K. G. Wilson, Quarks and strings on a lattice, in *New Phenomena in Subnuclear Physics*,
  Proceedings of the 1975 Erice School, A. Zichichi (ed.), Plenum Press, New York, 1977.
- [50] C. N. Yang and R. L. Mills, Conservation of isotopic spin and isotopic gauge invariance,
  Phys. Rev. 96 (1954), 191–195.

Note on [48]: Wilson's lattice action is most often cited from K. G. Wilson, Confinement of
quarks, Phys. Rev. D 10 (1974), 2445–2459. The Clay description cites the Erice lectures instead.
We will confirm both in Prompt 2.2.
