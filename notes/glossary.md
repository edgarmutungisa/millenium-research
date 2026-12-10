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

## Literature map terms (added with Prompt 2.2, 2026-12-09)

**Area law.** A Wilson loop's expectation decays like exp(−σ × area enclosed). This is Wilson's
criterion for confinement. Compare the perimeter law, decay like exp(−c × perimeter), which means
no confinement.

**Bakry–Émery criterion.** A curvature-type condition on a probability measure that guarantees a
log-Sobolev inequality. Shen, Zhu and Zhu (2022) verify it for lattice Yang-Mills at strong
coupling, and that gives the mass gap.

**Centre symmetry.** A symmetry of lattice gauge theory coming from the centre of the gauge group
(the elements that commute with everything, e.g. ±I in SU(2)). Chatterjee (2021) proved that if it
is unbroken, the theory confines.

**Cluster expansion (polymer expansion).** A way of writing a partition function or correlation as
a sum over connected pieces ("clusters" or "polymers") that converges when the interaction between
distant pieces is weak. The classical tool for strong-coupling results.

**Coupling constant (g) and inverse coupling (β).** The number measuring how strongly the field
interacts with itself. On the lattice one uses β ∝ 1/g². **Strong coupling** means g large, β small:
a coarse lattice, where rigorous proofs work. **Weak coupling** means g small, β large: the regime
the continuum limit needs.

**Gibbs measure.** A probability measure on configurations with weight proportional to exp(−action).
The lattice Yang-Mills measure is one. An "infinite-volume Gibbs measure" is its limit on the whole
infinite lattice.

**Langevin dynamics / stochastic quantisation.** Constructing a measure as the long-time
equilibrium of a random dynamical system (gradient flow of the action plus noise). Proposed by
Parisi and Wu. Recent work uses it to build 2D Yang-Mills and to study lattice Yang-Mills.

**Large N limit ('t Hooft scaling).** Studying SU(N) or SO(N) gauge theory as N → ∞ with βN or
g²N held fixed. The theory simplifies in this limit and is expected to relate to string theory.

**Log-Sobolev inequality / Poincaré inequality.** Functional inequalities bounding how much a
function can vary relative to its "energy". For a lattice measure, a Poincaré inequality uniform in
volume implies exponential decay of correlations, which is one form of the mass gap.

**Plaquette.** The smallest square of a lattice, made of four links. The Wilson action is a sum
over plaquettes.

**String tension (σ).** The constant in the area law. Physically, the energy per unit length of the
"string" of field binding a quark to an antiquark.

**Transfer matrix.** On a lattice, the operator that moves the system forward by one step in
(Euclidean) time. Reflection positivity makes it a positive operator, and the gap between its two
largest eigenvalues is the lattice mass gap.

**Triviality.** A would-be interacting theory whose continuum limit turns out to be free
(Gaussian). φ⁴ in 4D is trivial (Aizenman–Duminil-Copin 2021).

**Wilson loop.** The trace of the product of link variables around a closed loop on the lattice. It
is gauge invariant, and its expectation measures the force between static charges.

## Linear algebra terms (added with Prompt 2.3, 2026-12-09)

**Adjoint (conjugate transpose, A* or A†).** Transpose a matrix, then take the complex conjugate of
each entry. It satisfies ⟨Au, v⟩ = ⟨u, A*v⟩. Read more: Axler, *Linear Algebra Done Right*, Ch. 7.

**Complex conjugate (z̄).** For z = x + iy, z̄ = x − iy, and |z|² = z z̄.

**Determinant.** A number attached to a square matrix, equal to the product of its eigenvalues. A
matrix is invertible exactly when its determinant is not zero.

**Eigenvalue / eigenvector.** A number λ and a non-zero vector v with Av = λv: a direction that the
matrix only stretches.

**Inner product (complex).** ⟨u, v⟩ = Σ ūᵢvᵢ. It gives lengths and angles in ℂⁿ.

**Trace (Tr).** The sum of the diagonal entries of a square matrix, equal to the sum of its
eigenvalues. Key property: Tr(AB) = Tr(BA), so Tr(gMg⁻¹) = Tr(M). This is the reason Wilson's
lattice action is gauge invariant.

**Unitary matrix.** A matrix with U*U = I. It preserves lengths and angles, and its eigenvalues lie
on the unit circle.

## Simulation terms (added with Prompt 2.4, 2026-12-09)

**Autocorrelation.** Successive configurations in a Markov chain are not independent. Error bars
must allow for this, for example by binning.

**Creutz ratio χ(R,T).** −ln[W(R,T) W(R−1,T−1) / (W(R,T−1) W(R−1,T))], a combination of four
Wilson loops that cancels perimeter and corner terms and estimates the string tension.

**Effective mass.** ln[C(t)/C(t+1)] for a correlator C(t). A plateau at a positive value is the
numerical signature of an energy gap.

**Haar measure.** The unique "uniform" probability distribution on a compact group: it is unchanged
when every element is multiplied by a fixed group element. Read more: Hall, *Lie Groups*, and
Prompt 2.5.

**Heat bath.** A Monte Carlo update that replaces one variable by an exact sample from its
conditional distribution given all the others.

**Markov chain Monte Carlo (MCMC).** Generating samples from a complicated probability distribution
by running a random process whose long-run distribution is the target.

**Polyakov loop.** A Wilson line that winds once around a periodic direction of the lattice.

**Thermalisation (equilibration).** The initial sweeps discarded so that the chain has forgotten its
starting configuration.

**Topological charge (Q).** For 2D U(1) on a torus, the integer Q with Σ_p θ_p = 2πQ. At weak coupling
local updates almost never change Q ("topological freezing").

## Formalisation terms (added with Prompt 2.5, 2026-12-09)

**Boltzmann weight.** exp(−S(U)), the unnormalised probability weight of a configuration U.

**Borel σ-algebra.** The collection of sets generated by open sets; the standard choice of
"measurable sets" on a topological space.

**Class function.** A function on a group with f(ghg⁻¹) = f(h); for example the trace of a matrix group.

**Gauge transformation.** A choice g(x) of group element at every site, acting on links by
U_μ(x) ↦ g(x) U_μ(x) g(x+μ)⁻¹. Physical quantities do not change under it.

**Partition function (Z).** The normalising constant ∫ exp(−S(U)) dU that turns the Boltzmann
weight into a probability measure.

**Second countable.** A topological space whose topology can be generated by countably many open
sets. Needed technically so that continuous functions on a product space are measurable.

## Terms added with Prompt 2.6 (2026-12-09)

**Area law.** The Wilson loop expectation decays like exp(−σ · Area) for large loops. It is the
lattice signature of confinement. σ is the *string tension*.

**Character (of an abelian group).** A continuous homomorphism χ from the group to the unit circle
in ℂ. For U(1) the basic character is e^{iθ} ↦ e^{iθ}.

**Elitzur's theorem.** A local gauge symmetry cannot be spontaneously broken: any quantity that is
not gauge invariant, such as a single link variable, has zero expectation. (Elitzur, Phys. Rev. D 12,
1975.)

**Free boundary (open lattice).** The lattice is a rectangle with edges, not wrapped round into a
torus. In 2D this makes the plaquette variables independent.

**Measure-preserving map.** A change of variables that sends one probability distribution exactly
to another. Proving a map is measure preserving is how we show "these new variables are still
Haar distributed".

**Pushforward (image) measure.** The distribution of a function of a random variable. If U has law
μ, then φ(U) has law μ∘φ⁻¹, written `μ.map φ` in Lean.

**Stokes theorem (discrete).** In an abelian group, the product of the link variables around the
boundary of a region equals the product of the plaquette variables inside it.

**Unimodular group.** A group whose left and right Haar measures agree. Every compact group is
unimodular; this is why Haar measure on SU(N) is also right-invariant.

**Commutant.** The set of matrices that commute with every element of a group. For SU(N) it is
just the multiples of the identity, which is why the average of a conjugation-invariant random
SU(N) matrix must be a number times the identity.

**Wilson loop (non-abelian).** The ordered product of the link matrices around a closed path. In a
non-commutative group the order matters; its trace is gauge invariant. Its expectation measures
the force between static quarks.

**Word (in a group).** A product of letters, some fixed elements and some variables, in a fixed
order. Our proof writes the Wilson loop as a word in which each plaquette variable appears once.

**Telescoping product.** A product in which neighbouring factors cancel, such as
(a⁻¹b)(b⁻¹c)(c⁻¹d) = a⁻¹d. Used to collapse the row-by-row identity into one formula.

**Area law.** The expected Wilson loop decays like q^(area) with q < 1. In Wilson's picture this
signals confinement: the energy of a quark and antiquark grows linearly with their separation.

**Full support.** A measure has full support if every non-empty open set has positive measure.
Haar measure on a compact group has full support, and so does any law with a positive density
with respect to it.

**Strong coupling.** Small β in the lattice action, meaning neighbouring plaquettes are only weakly
tied together. Expansions in β converge there, and rigorous results in four dimensions exist.
The continuum limit needs the opposite regime, β → ∞ (weak coupling).

**Perimeter law.** The Wilson loop decays like q^(length of loop). It is weaker than an area law
and does not by itself indicate confinement.

**Cluster (polymer) expansion.** A way of writing the logarithm of a partition function as a
convergent sum over connected clusters. It is the standard tool for proving a mass gap at strong
coupling.


**Polymer.** In a strong-coupling expansion, the set of active plaquettes connected to an
observable (here, those touching the loop's cluster of links). Terms vanish unless the polymer is
large enough to "screen" the loop.

**Lattice animal.** A connected set of cells (here plaquettes) on a lattice. The number of lattice
animals of size n containing a fixed cell grows at most exponentially, like C^n. That fact is what
makes cluster expansions converge.

**Kotecký–Preiss criterion.** A simple condition on polymer weights, of the form
"Σ over polymers touching a given one of weight × e^(size) is small", that guarantees a cluster
expansion converges. Our `growSum_le` uses the same induction idea. Source: Kotecký and Preiss,
Commun. Math. Phys. 103 (1986) 491–498.

**Centre twist (cut).** Multiplying a chosen set of links by an element of the centre of SU(N)
(a multiple of the identity). Haar measure is unchanged, so any expansion term that the twist
multiplies by a factor other than 1 must be zero.

**Closed lattice path.** A list of links, each traversed forwards or backwards, in which every
link ends at the site where the next one starts and the last one ends where the first started.
The holonomy of a closed path is the ordered product of its link variables; its trace is the
Wilson loop. Read more: Montvay and Münster, *Quantum Fields on a Lattice*, chapter 3.
