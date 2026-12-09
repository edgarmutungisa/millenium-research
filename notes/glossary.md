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
