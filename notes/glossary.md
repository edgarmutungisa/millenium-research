# Glossary

Author: Mutungisa Edgar

Plain-language definitions of every term we use, in alphabetical order.
Each entry says where to read more.

## Tools and verification

**Axiom (in Lean).** A statement Lean accepts without proof. Mathlib relies on three standard
ones: `propext` (logically equivalent statements are equal), `Classical.choice` (the axiom of
choice) and `Quot.sound` (used to build quotient types). Any other axiom in a `#print axioms`
output means a proof is resting on an unchecked assumption.
Read more: *Theorem Proving in Lean 4*, chapter "Axioms and Computation".

**elan.** The installer and version manager for Lean, much as `pyenv` is for Python.

**Lake.** Lean's build tool and package manager. It downloads dependencies such as Mathlib and
compiles the project.

**Lean 4.** A programming language and proof assistant. A proof written in Lean is checked
line by line by a small trusted program, the kernel, so an accepted proof leaves no gap in the
logic, provided the statement says what we intended.
Read more: *Theorem Proving in Lean 4* (lean-lang.org documentation).

**Mathlib.** The main library of formalised mathematics for Lean 4, built by the Lean
community. It covers algebra, analysis, measure theory, topology and much more.

**`#print axioms`.** A Lean command that lists every axiom a theorem ultimately depends on.
We run it on every main theorem as the final check that nothing was assumed.

**`sorry`.** A Lean placeholder meaning "proof to be filled in later". Lean accepts it with a
warning, so a file containing `sorry` proves nothing. It shows up as `sorryAx` in
`#print axioms`.

## Physics and mathematics (added with Prompt 2.1, 2026-12-09)

Sources: "Clay" means the official problem description by Jaffe and Witten. Full details of
every source are in `notes/reading_list.md`.

**Asymptotic freedom.** In Yang-Mills theory the strength of the interaction shrinks at very
short distances (high energies), so the field behaves almost classically there. At long
distances the interaction grows strong. Discovered by Gross and Wilczek and by Politzer in 1973.
Read more: Clay, Section 1.

**Chiral symmetry breaking.** A property of QCD with quarks: the vacuum keeps only part of the
symmetry that the quark fields have. Not part of the Clay problem. Read more: Clay, Section 1.

**Clustering.** Correlations between measurements at two far-apart points die away, here
exponentially fast with distance. A mass gap implies it. Read more: Clay, Section 5.

**Compact group.** A group whose elements form a closed and bounded set, like the circle or a
sphere, rather than an infinite line. Compactness is what allows averaging over the group with
a probability measure (see Haar measure, to come in Prompt 2.5).

**Confinement.** The observed fact that quarks are never seen on their own, only inside bound
states such as protons. Not part of the Clay problem, though closely related.

**Constructive quantum field theory (CQFT).** The programme, begun in the 1960s and 1970s by
Glimm, Jaffe and others, of building quantum field theories as rigorous mathematical objects. It
succeeded in two and three spacetime dimensions. Read more: Glimm and Jaffe, *Quantum Physics*.

**Continuum limit.** Taking the spacing of a lattice approximation to zero so that the lattice
theory approaches a theory on continuous spacetime.

**Correlation function.** The average of a product of field values at several points. It
measures how values at different places are related. Quantum field theories are largely
described by their correlation functions.

**Curvature / field strength (F).** The quantity built from the gauge field that measures the
actual physical field, the analogue of the electric and magnetic fields. For Yang-Mills,
F = dA + A ∧ A. The extra term A ∧ A makes the theory nonlinear.

**Euclidean field theory.** A version of quantum field theory in which time t is replaced by
imaginary time (t = −iτ). Spacetime then looks like ordinary four-dimensional space, and the
theory becomes a problem in probability. Read more: Clay, Section 3.

**Gauge field (connection, A).** The basic field of a gauge theory. In electromagnetism it is
the electromagnetic potential. In Yang-Mills theory it takes values in the Lie algebra of the
gauge group (matrices).

**Gauge group.** The group of symmetry transformations of a gauge theory: U(1) for
electromagnetism, SU(3) for the strong force. The Clay problem requires a compact simple group.

**Gauge invariance / gauge symmetry.** The field can be changed at each point of spacetime by a
group element without changing anything physical. Physical quantities must be gauge invariant.
This built-in redundancy is what makes gauge theories hard to quantise rigorously.

**Hamiltonian (H).** The operator that measures the total energy of a quantum system. Its
spectrum is the set of possible energies.

**Hilbert space.** The space of all possible states of a quantum system: a vector space with an
inner product, possibly infinite-dimensional. Read more: any functional analysis text (Prompt 2.3).

**Infinite-volume limit.** Letting the finite box (or torus) on which a theory is defined grow
to fill all of space.

**Lattice gauge theory.** Wilson's approximation of a gauge theory, in which spacetime is
replaced by a grid of points, and the gauge field by group elements on the links between
neighbouring points. It keeps exact gauge invariance. Read more: Clay, Section 6.5.

**Lie algebra.** The "infinitesimal" version of a Lie group: the space of directions in which you
can move away from the identity element. For SU(N) it is the anti-Hermitian N × N matrices with
trace zero.

**Lie group.** A group that is also a smooth space, such as the rotations of three-dimensional
space or the group SU(N).

**Mass gap.** A strictly positive lower bound Δ on the energy of every state other than the
vacuum: the spectrum of H lies in {0} ∪ [Δ, ∞). Equivalently, the lightest particle has positive
mass. Read more: Clay, Section 4.

**Minkowski spacetime.** The spacetime of special relativity: three space dimensions and one
time dimension, with the time direction carrying the opposite sign in the distance formula.

**Non-trivial (quantum field theory).** Interacting, as opposed to free. A free theory describes
particles that pass through each other without scattering. The Clay problem requires an
interacting theory with the short-distance behaviour of Yang-Mills.

**Operator product expansion.** A rule describing what happens when two local quantum operators
are brought to the same point: their product is expanded as a sum of single local operators with
singular coefficients. Required by the Clay statement (Section 4).

**Osterwalder–Schrader (OS) axioms.** Axioms for Euclidean correlation functions (Schwinger
functions). Their key condition is reflection positivity. The reconstruction theorem turns a
Euclidean theory satisfying them into a Wightman theory. Read more: Osterwalder and Schrader
(1973, 1975).

**Perturbation theory.** Computing quantities as a power series in a small coupling constant. In
quantum field theory these series usually diverge, and they cannot see a mass gap.

**Poincaré group.** All the symmetries of Minkowski spacetime: translations in space and time,
rotations, and Lorentz boosts (changes of uniformly moving reference frame).

**Quantum field theory (QFT).** The framework combining quantum mechanics with fields. Particles
appear as excitations of fields.

**Reflection positivity.** A positivity condition on Euclidean correlation functions under
reflection of the time coordinate. It is what allows a Hilbert space and a positive Hamiltonian
to be rebuilt from a Euclidean theory. Wilson's lattice gauge theory has it (Osterwalder and
Seiler, 1978).

**Renormalisation.** The procedure of adjusting the parameters of a theory as the
short-distance cut-off is removed, so that physical predictions stay finite.

**Renormalisation group.** A method of studying a theory scale by scale: average out
short-distance fluctuations, rescale, and track how the effective description changes. Balaban's
work on lattice Yang-Mills uses it.

**Schwinger functions.** The correlation functions of a Euclidean field theory.

**Simple group.** Here, a Lie group whose Lie algebra cannot be split into smaller independent
pieces. Simple groups are non-abelian. Examples: SU(N) for N ≥ 2. U(1) is not simple.

**Spectrum (of an operator).** The generalisation of the set of eigenvalues to operators on
infinite-dimensional spaces. For the Hamiltonian it is the set of possible energies.

**Stress tensor (stress-energy tensor).** The local field that measures the density and flow of
energy and momentum. The Clay statement requires one.

**SU(N).** The special unitary group: N × N complex matrices U with U*U = I and det U = 1. SU(2)
and SU(3) are the key gauge groups in physics.

**Tempered distribution.** A generalised function, such as the Dirac delta, that only makes sense
once averaged against smooth, rapidly decaying test functions. Quantum fields are
operator-valued distributions: they cannot be evaluated at a single point.

**Torus (T⁴).** A box with opposite faces identified (periodic boundary conditions). It is the
standard finite-volume approximation to R⁴.

**Vacuum (Ω).** The lowest-energy state of a quantum field theory, with energy 0: the "empty"
state.

**Weak existence (compactness).** Showing only that a sequence of approximations has a
convergent subsequence, without control of the limit. The Clay problem explicitly says this does
not count by itself (footnote 2).

**Wightman axioms.** The standard rules for a relativistic quantum field theory in Minkowski
spacetime: Hilbert space, Poincaré symmetry, positive energy, unique vacuum, fields as
operator-valued tempered distributions, locality, and cyclicity of the vacuum. Read more:
Streater and Wightman (1964).

**Wilson action.** Wilson's gauge-invariant action for lattice gauge theory, built from products
of link variables around the smallest squares (plaquettes) of the lattice. Read more: Wilson (1974).

**Yang-Mills theory.** The generalisation of Maxwell's electromagnetism to a non-abelian gauge
group, introduced by Yang and Mills in 1954. Its quantum version is the subject of the Clay problem.
