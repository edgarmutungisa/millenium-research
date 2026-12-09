# Dead Ends

Author: Mutungisa Edgar

Approaches that failed, with the date, what we tried and the exact reason it failed.

## Yang-Mills

### 2026-12-09: Formalising Shen–Zhu–Zhu (2022) directly (blocked, not failed)

- **What we considered.** Making the Shen–Zhu–Zhu strong-coupling mass gap (Comm. Math. Phys. 400,
  805–851) our first Lean target.
- **Why we stopped.** Their proof checks the Bakry–Émery curvature condition on a product of Lie
  groups and runs Langevin SDEs on SU(N). Mathlib has no Ricci curvature, no Laplace–Beltrami
  operator on Lie groups, and no SDEs on manifolds. Building those first would take years.
- **Status.** Blocked by missing library infrastructure, not refuted. Revisit if Mathlib gains
  Riemannian geometry, or if we find a route (for example Dobrushin) that avoids it.

## P versus NP
