# Lattice Gauge Theory Experiments (Prompt 2.4)

Author: Mutungisa Edgar, Kabale University
Date: 9 December 2026

**These simulations give numerical evidence, not proof.** Nothing here is a theorem. Where the
simulations agree with exact results, that confirms the *code*, not any new mathematics.

## Files

| File | Purpose |
|---|---|
| `lattice.py` | Simulation engine: U(1) and SU(2), any dimension, Wilson action, exact heat-bath updates on a checkerboard |
| `run_2d.py` | 2D runs: plaquette scan, Wilson loops, plaquette correlations, Polyakov loop correlators |
| `run_4d.py` | 4D SU(2) plaquette scan on an 8⁴ lattice |
| `check_topology.py` | Diagnosis of a U(1) anomaly (topological freezing), see below |
| `plot_results.py` | Figures, reading only the saved JSON results |
| `results/*.json` | All numbers shown in the figures |
| `figures/` | Figures at 600 dpi (PNG, LZW TIFF) and vector PDF |

Reproduce: `python run_2d.py && python run_4d.py && python check_topology.py && python plot_results.py`
from this folder, using the workspace virtual environment. Runtime: about 2 minutes for 2D, 3 minutes for 4D.
Random seeds are fixed (20261209 and 4041).

## What was simulated

**Lattice gauge theory in one paragraph.** Space-time is replaced by a square grid. Every link
between neighbouring points carries a group element U (a phase e^{iθ} for U(1), a 2 × 2 SU(2)
matrix for SU(2)). Around each smallest square, a *plaquette*, we multiply the four link matrices
to get U_p. Wilson's action rewards plaquettes that are close to the identity:
S = −β Σ_p (1/N) Re Tr U_p, with N = 1 for U(1) and N = 2 for SU(2). The probability of a whole
configuration is proportional to exp(−S) times Haar measure on every link. A large inverse coupling
β (weak coupling) forces the plaquettes towards the identity; small β (strong coupling) leaves them
nearly random.

**Update method.** The *heat bath* replaces one link at a time by a fresh random sample from its
exact conditional distribution given its neighbours. For U(1) this conditional is a von Mises
distribution. For SU(2) we use the Kennedy–Pendleton algorithm, the standard method in lattice
QCD (Gattringer and Lang 2010, Ch. 4). Links that share no plaquette are updated together
(checkerboard), which keeps the update exact.

**Checks built in.** A random gauge transformation leaves the plaquettes and Wilson loops
unchanged to within 10⁻¹⁶, and the β = 0 run reproduces the Haar measure (⟨P⟩ = 0).

## Exact two-dimensional results used for comparison (KNOWN)

On an infinite 2D lattice with the Wilson action, different plaquettes are independent random
variables (after gauge fixing). Hence, with w(β) the single-plaquette expectation:

- w = I₁(β)/I₀(β) for U(1) and w = I₂(β)/I₁(β) for SU(2) (I_n are modified Bessel functions);
- a Wilson loop enclosing area A has ⟨W⟩ = w^A: an exact area law, with string tension σ = −ln w;
- the Polyakov loop correlator on an L × T torus is C(t) ≈ w^{Lt} + w^{L(T−t)}, so the energy
  gap read from it is exactly σL;
- connected correlations between distinct plaquettes vanish.

Sources: Gattringer and Lang (2010), Ch. 3; Migdal (1975); Driver (1989). On a finite torus the
corrections to these formulas are small for the sizes used here.

## Results

![Figure 1](figures/fig1_2d_lattice.png)

**Figure 1. Two dimensional U(1) and SU(2) lattice gauge theory against exact results.**
(a) Average plaquette against inverse coupling β on a 32 × 32 lattice; points are simulations with
95% intervals (smaller than the markers), lines are the exact single plaquette values. (b) Wilson loop
expectations against loop area for square and rectangular loops up to 5 × 5 on a 32 × 32 lattice,
2000 sweeps; lines show the exact area law w to the power A. (c) String tension from Creutz ratios
χ(R,R) compared with the exact value −ln w (dashed). (d) Polyakov loop correlator on a 4 × 48
lattice, 20000 sweeps, with the exact prediction. (e) Effective mass ln[C(t)/C(t+1)], which estimates
the energy gap between the vacuum and the first excited state, compared with the exact value σL
(dashed). (f) Connected correlation between plaquettes a distance r apart, in units of 10⁻⁴; the
variance at r = 0 is printed in the panel. Points for the two groups are offset slightly in panels
c, e and f for legibility.

| Quantity | Group, β | Simulation (± one standard error) | Exact |
|---|---|---|---|
| String tension, Creutz ratio χ(2,2) | U(1), 4 | 0.1470 ± 0.0014 | 0.1467 |
| String tension, Creutz ratio χ(2,2) | SU(2), 8 | 0.1988 ± 0.0009 | 0.1994 |
| Energy gap σL, effective mass at t = 1 | U(1), 4, L = 4 | 0.587 ± 0.007 | 0.5869 |
| Energy gap σL, effective mass at t = 1 | SU(2), 8, L = 4 | 0.785 ± 0.010 | 0.7975 |

All values are read from `results/results_2d.json`. Over the 10-point plaquette scans, χ² = 16.0 for
U(1) and 21.9 for SU(2).

![Figure 2](figures/fig2_4d_plaquette.png)

**Figure 2. Four dimensional SU(2) lattice gauge theory.** (a) Average plaquette on an 8 to the
power 4 lattice (200 sweeps after 100 for equilibration, 95% intervals smaller than the markers),
with the single plaquette value I₂(β)/I₁(β), which is exact in two dimensions and is the leading
term of the strong coupling expansion in four. (b) Difference between the two.

## What the measurements mean physically

- **Average plaquette.** It measures how ordered the field is: near 0 at strong coupling (random
  links), near 1 at weak coupling (links close to the identity).
- **Wilson loop and string tension.** ⟨W⟩ for an R × T loop measures the energy of a static
  charge–anticharge pair at distance R, held for time T: ⟨W⟩ ~ exp(−V(R) T). An *area law*
  (⟨W⟩ ~ e^{−σRT}) means V(R) = σR: the energy grows linearly with distance, so the charges can
  never be pulled apart. That is confinement. The Creutz ratio cancels perimeter and corner effects
  to isolate σ.
- **Correlation functions and the mass gap.** For an observable O measured on time slices,
  ⟨O(0) O(t)⟩ − ⟨O⟩² = Σ_n |⟨0|O|n⟩|² e^{−(E_n−E_0)t}. At large t the slowest decay wins, so the
  decay rate is the energy gap E₁ − E₀ in the sector O can reach. **A mass gap shows up in data
  as straight lines on a log plot of correlators, with a slope that does not go to zero.** Panel (e)
  is the "effective mass", the local slope, and a plateau at a positive value is the signature of a
  gap.

## What these 2D results do and do not show

- In 2D the gap measured here is σL, the energy of a closed loop of flux wound around the spatial
  circle. It **grows** with L, and local observables (plaquettes) are completely uncorrelated
  (panel f). In other words, 2D Yang-Mills has no propagating particles ("glueballs") at all. This is
  why 2D is exactly solvable, and also why it tells us little about the 4D mass gap problem.
- Panel (f) shows a tiny negative correlation of order −3 × 10⁻⁵ at r ≥ 1, close to the size of the
  error bars. **IDEA (not checked):** on a closed torus the plaquette variables are tied by a
  global constraint (for U(1) the plaquette angles must add up to 2πQ), which pushes pairs of
  plaquettes slightly apart, by roughly −variance/volume ≈ −4 × 10⁻⁵ for U(1). This would be a
  finite-volume effect that vanishes on the infinite lattice.
- In 4D (Figure 2) the plaquettes interact. The simulation follows the single-plaquette curve at
  small β (strong coupling) and leaves it sharply between β ≈ 1.5 and 2.5. That region is where
  the strong-coupling expansion stops being useful, and it is exactly the regime that every
  rigorous strong-coupling theorem in our reading list cannot reach.

## A problem we found and fixed: topological freezing

The first U(1) run at β = 12 disagreed with the exact answer by 9.8 standard errors. Diagnosis
(`check_topology.py`, `results/topology_check.json`): on a 2D torus the U(1) plaquette angles add up
to 2πQ, where Q, the *topological charge*, is an integer. A random ("hot") start fell into the
sector Q = −3 and stayed there for all 400 sweeps (Q was exactly −3 throughout). In that sector
each plaquette angle is shifted by about 2πQ/V, and the predicted plaquette w cos(2πQ/V) = 0.95722
matches the measured 0.95723. A start from the identity ("cold", Q = 0) gives 0.95740 ± 0.00011
against the exact 0.95738. The scans now start U(1) cold. **Lesson:** at weak coupling local
Monte Carlo updates can become stuck, and a result can look precise and still be wrong. The same
problem, critical slowing down and frozen topology, is a well-known obstacle in 4D lattice QCD.

## Limitations

- Error bars use 20 bins and may be too small at large β, where the Markov chain is slower. The
  SU(2) plaquette scan has χ² = 21.9 over 10 points (one point at −3.3σ), consistent with error
  bars underestimated by a factor of about 1.5. A longer run with an autocorrelation analysis would
  settle this.
- Lattices are small (32² in 2D, 8⁴ in 4D) and runs are short. The 4D results are qualitative.
- U(1) results are for the sector Q = 0 at large β, not an average over all sectors.
- No continuum limit is attempted. That would need a scale-setting study well beyond this exercise.

## References

All are in `notes/reading_list.md` with their verification status: Wilson (1974); Creutz (1980);
Migdal (1975); Driver (1989); Gattringer and Lang (2010). Kennedy and Pendleton (1985), Phys. Lett. B 156, 393–399,
doi:10.1016/0370-2693(85)91632-6, the source of the SU(2) heat-bath algorithm (KNOWN, Crossref checked).
