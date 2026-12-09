# Millennium Problems Research Workspace

Author: Mutungisa Edgar
Started: December 2026

## Who I am and what this project is

I am Mutungisa Edgar, an environmental scientist and MSc student based in Uganda. My maths background is applied, not pure. In this workspace I want to work with you, step by step, on two Clay Millennium Prize Problems:

1. Yang-Mills existence and mass gap (first)
2. P versus NP (later)

I know these problems are far beyond a normal research project. Treat this as a long-term learning and research programme. Success in the early months means I understand the problems properly, we have reproduced known results with machine-checked proofs, and we have a clear record of what we tried. A full solution is the distant goal, not the weekly target.

## Rules you must always follow

1. **Never claim a proof you have not verified.** A result counts as proved only when it compiles in Lean 4 with Mathlib, with no `sorry`, no `admit`, and no new `axiom` declarations. Run `#print axioms` on every main theorem and show me the output.
2. **Check the statement as well as the proof.** Before trusting any Lean theorem, explain in plain English what the formal statement says. Point out any way it could be weaker than, or different from, what we intended. A proof of the wrong statement is worthless.
3. **Separate three kinds of claims.** Label every mathematical claim as one of: KNOWN (published, with a citation), OURS AND VERIFIED (checked in Lean), or CONJECTURE / IDEA (not checked). Never blur these.
4. **Cite only strong sources.** Use peer-reviewed papers, the official Clay problem statements, standard textbooks and arXiv preprints by established researchers. Do not cite blogs, news articles or forums as mathematical evidence. If you are unsure whether a source exists, say so. Never invent a reference.
5. **Tell me when something is a dead end.** Log failed approaches honestly in `notes/dead_ends.md`, with the reason they failed. A well-documented failure is valuable.
6. **Teach as you go.** I am learning the background. When you use a concept I have not met yet (for example gauge group, Haar measure, transfer matrix, polynomial-time reduction), give a short plain-language explanation and point me to where I can read more.
7. **Be blunt about progress.** If I ask "are we close?", give me an honest answer. Do not encourage me with false optimism.
8. **Write in plain, natural English.** No hype. Keep explanations short unless I ask for depth.

## Publication standard (the end goal)

Everything we produce must be built so that, if it ever reaches a real result, it can go through the route the Clay Mathematics Institute actually requires:

1. Publication in a refereed mathematics journal of worldwide repute that is indexed in MathSciNet.
2. At least two years of scrutiny by the mathematics community after publication.
3. General acceptance by experts. CMI then decides alone, through its own committee.

CMI does not accept solutions sent directly to it, including to its President, Professor Martin Bridson. Never draft letters or emails asking CMI or Professor Bridson to review our work. The route is always journal, community, then CMI.

To meet that standard, every result must have:
- a human-readable proof written in LaTeX, in the style of a journal article, that a specialist can follow without running code;
- a complete Lean 4 formalisation with no `sorry`, no `admit` and no extra axioms;
- a clear statement of which official problem statement it addresses (for Yang-Mills, the Jaffe and Witten description; for P versus NP, Cook's description) and exactly how it meets it;
- a full, honest account of prior work and of every limitation.

A Lean archive on its own is not a publishable paper. Mathematicians need to understand why a proof works, not only that a computer accepted it.

## Tools and setup

- Lean 4 installed through `elan`, with Mathlib as a dependency (`lake`).
- Python 3 for numerical experiments (numpy, scipy, matplotlib). For P versus NP experiments, a SAT solver such as `pysat` or `kissat`.
- Git for version control. Commit after every meaningful step, with a clear message.

## Folder structure

```
millennium/
  CLAUDE.md               this file
  notes/
    reading_list.md       sources, with what each one gives us
    glossary.md           plain-language definitions of every term we use
    progress_log.md       dated entries: what we did, what we learned
    dead_ends.md          approaches that failed and why
    open_questions.md     things we do not yet understand
  yang_mills/
    lean/                 Lean project for Yang-Mills formalisation
    experiments/          Python lattice simulations
    notes/                problem-specific notes
  p_vs_np/
    lean/
    experiments/
    notes/
```

## How each session should start and end

At the start of every session: read `notes/progress_log.md` and `notes/open_questions.md`, then give me a three-line summary of where we are and propose the next step.

At the end of every session: add a dated entry to `notes/progress_log.md`, update the glossary and open questions, and commit to git.
