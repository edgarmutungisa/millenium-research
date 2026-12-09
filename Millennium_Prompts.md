# Claude Code Prompts: Yang-Mills, then P versus NP

Author: Mutungisa Edgar
December 2026

## How to use these prompts

1. Create an empty folder called `millennium` and put the file `CLAUDE.md` in it.
2. Open Claude Code inside that folder.
3. Paste the prompts below one at a time, in order. Do not move to the next prompt until the current step is done and you understand the output.
4. Most stages will take several sessions. Prompt 0 at the start of each new session brings Claude back up to speed.

---

## Prompt 0: Start of every session

```
Read CLAUDE.md, notes/progress_log.md and notes/open_questions.md.
Give me a three-line summary of where we are, what we learned last time,
and the single most sensible next step. Wait for my go-ahead before starting.
```

---

## Stage 1: Set up the workspace

### Prompt 1.1: Build the environment

```
Set up this research workspace following CLAUDE.md.
1. Create the full folder structure and empty note files with headings.
2. Install Lean 4 through elan and create a Lean project in yang_mills/lean
   that depends on Mathlib. Download the Mathlib cache so builds are fast.
3. Create a Python virtual environment with numpy, scipy, matplotlib and python-sat.
4. Prove a trivial test theorem in Lean, run #print axioms on it, and show me
   the output so I can see what a clean, verified proof looks like.
5. Initialise git and make the first commit.
Explain each step in one or two sentences as you go.
```

---

## Stage 2: Yang-Mills existence and mass gap

### Prompt 2.1: Understand the official problem

```
Explain the Yang-Mills existence and mass gap problem exactly as the Clay
Mathematics Institute states it in the official problem description by
Arthur Jaffe and Edward Witten.
1. State the problem in plain English for someone with university calculus
   and basic physics.
2. Then state it precisely: what "existence" means (a quantum Yang-Mills theory
   on four-dimensional space for any compact simple gauge group, satisfying
   axioms at least as strong as the Wightman or Osterwalder-Schrader axioms),
   and what "mass gap" means.
3. Explain why it is hard: why the problem is as much about building the
   theory rigorously as about proving the gap.
Save the result to yang_mills/notes/problem_statement.md and add every new
term to notes/glossary.md.
```

### Prompt 2.2: Map what is already known

```
Build a literature map for the Yang-Mills problem in notes/reading_list.md.
Cover at least these threads, and for each give the key authors, the main
result, its year, and what it leaves open:
- Constructive quantum field theory (Glimm and Jaffe and others) and what was
  achieved in two and three dimensions.
- Lattice gauge theory and the Wilson action.
- Balaban's renormalisation group programme for lattice Yang-Mills.
- Known mass gap results at strong coupling on the lattice
  (for example Osterwalder and Seiler).
- Two-dimensional Yang-Mills, which is exactly solvable.
- Recent probabilistic work on lattice gauge theories (for example Chatterjee
  and collaborators) from 2018 onwards.
Label everything KNOWN with a citation. If you are not certain a paper exists
or says what you think, mark it UNVERIFIED rather than guessing.
Finish with a short paragraph: where exactly is the gap between what is
proved and what Clay asks for?
```

### Prompt 2.3: Build my learning path

```
Based on the literature map, design a learning path for me. My background is
applied maths and engineering, not pure maths. List the topics I need in order
(for example linear algebra, Lie groups and Lie algebras, measure theory,
functional analysis, basic quantum mechanics, path integrals, lattice gauge
theory, constructive field theory). For each topic give one standard textbook
or lecture-note source and a realistic time estimate.
Then teach me the first topic with short explanations and three small
exercises. Check my answers when I send them.
```

### Prompt 2.4: Lattice experiments

```
Write a Python Monte Carlo simulation of lattice gauge theory, starting simple:
1. U(1) lattice gauge theory in two dimensions, then SU(2) in two dimensions.
2. Use the Wilson action and a heat-bath or Metropolis update.
3. Measure the average plaquette and Wilson loops, and estimate the string
   tension and a mass gap from correlation functions.
4. Compare the two-dimensional results against the exact known answers.
5. Plot the results and save figures to yang_mills/experiments/figures.
Explain what each measurement means physically and what a mass gap looks like
in the data. Be clear that simulations give evidence, not proof.
```

### Prompt 2.5: Formalise the basics in Lean

```
Start formalising lattice gauge theory in Lean 4 with Mathlib, in yang_mills/lean.
1. First check what Mathlib already has: compact groups, Haar measure,
   matrix Lie groups such as the special unitary group, finite graphs.
   Report what exists and what is missing.
2. Define a finite lattice, gauge fields as group-valued link variables,
   plaquettes, and the Wilson action.
3. Prove gauge invariance of the Wilson action.
4. Define the lattice Yang-Mills probability measure on a finite lattice
   using Haar measure.
Every theorem must compile with no sorry. Run #print axioms on each main
theorem. Explain each definition in plain English and say whether it matches
the standard textbook definition.
```

### Prompt 2.6: Reproduce a known result formally

```
Choose the most achievable known theorem from our literature map to formalise
completely, for example a strong-coupling mass gap or exponential decay of
correlations for lattice gauge theory at large coupling on a finite or
infinite lattice. Before writing any Lean:
1. Write the informal proof in notes, step by step, citing the source.
2. Break it into lemmas and estimate the difficulty of each.
3. Tell me honestly whether this is achievable in weeks or months.
Then formalise it lemma by lemma, committing after each one.
```

### Prompt 2.7: Research loop (use repeatedly)

```
Research session on Yang-Mills. Review open_questions.md and dead_ends.md.
Propose three concrete ideas that move us from the strong-coupling regime
toward weak coupling or toward the continuum limit. For each idea:
- explain it plainly,
- name the closest published work and how our idea differs,
- give the most likely reason it will fail.
Then let me pick one, and test it with a small experiment or a small Lean
lemma. Log the result, success or failure, before we stop.
```

---

## Stage 3: P versus NP (start only when I say so)

### Prompt 3.1: Understand the official problem

```
Set up the p_vs_np folder, with a Lean project depending on Mathlib.
Explain P versus NP as stated in Stephen Cook's official Clay problem
description:
1. Plain English, with everyday examples such as timetabling and route planning.
2. Precise definitions: Turing machines, polynomial time, the classes P and NP,
   polynomial-time reductions, NP-completeness and the Cook-Levin theorem.
3. Why most researchers believe P is not equal to NP.
Save to p_vs_np/notes/problem_statement.md and update the glossary.
```

### Prompt 3.2: Study the barriers

```
Explain the three main known barriers to proving P is not equal to NP:
relativisation (Baker, Gill and Solovay, 1975), natural proofs (Razborov and
Rudich, 1997) and algebrisation (Aaronson and Wigderson, 2009).
For each barrier: what it says, which proof techniques it rules out, and an
example of a technique it blocks. Then summarise which research directions
are believed to avoid all three, for example geometric complexity theory and
certain circuit lower bound approaches, and what the current state of each is.
Add everything to the reading list with citations.
```

### Prompt 3.3: Formalise the definitions

```
In p_vs_np/lean, check what Mathlib already has on computability, Turing
machines and complexity classes. Report what exists. Then:
1. Formalise (or reuse) definitions of P, NP and polynomial-time reductions.
2. Formalise a small known result, such as a simple reduction between two
   NP problems, fully verified with no sorry.
3. Write the formal statement of "P is not equal to NP" and explain in plain
   English whether it matches the Clay statement exactly.
```

### Prompt 3.4: Small-scale experiments

```
Use a SAT solver to explore circuit complexity for small Boolean functions:
1. Find the minimum circuit size for small functions (for example parity and
   majority on a few inputs) by encoding the search as SAT.
2. Tabulate how minimum circuit size grows with the number of inputs.
3. Explain what this does and does not tell us about P versus NP, and how it
   relates to the natural proofs barrier.
```

### Prompt 3.5: Research loop (use repeatedly)

```
Research session on P versus NP. Review open_questions.md and dead_ends.md.
Propose three concrete ideas. For each, check it against all three barriers
and say plainly whether any barrier already rules it out. Only pursue ideas
that survive. Test the chosen idea with a small experiment or Lean lemma,
then log the result.
```

---

## Stage 4: Checks (use whenever a result looks exciting)

### Prompt 4.1: Red team review

```
Act as a sceptical expert referee. Take our latest claimed result and try
hard to break it:
1. Is the Lean statement exactly what we think? Look for hidden weakening,
   trivially true hypotheses, wrong definitions or vacuous conditions.
2. Run #print axioms and confirm there is no sorry or extra axiom.
3. Is the result already known? Search the reading list and tell me.
4. What is the honest significance: new, known, or trivial?
Report your verdict plainly.
```

### Prompt 4.2: Independent verification

```
Treat our main Lean result as if someone else wrote it.
1. Rebuild the project from a clean clone, with the Mathlib version pinned.
2. Run #print axioms on every main theorem.
3. Write a separate, short file that states the main theorem using only
   standard Mathlib definitions, and confirm our theorem proves exactly
   that statement.
4. List any definitions we wrote ourselves that the main statement depends
   on, and explain why each one matches the standard mathematical meaning.
Report anything that a hostile referee could attack.
```

---

## Stage 5: Publication pipeline (only after Stage 4 passes)

This stage applies to any result we get, including partial results such as a
new formalised theorem about lattice gauge theory. Smaller results should go
through this route first; it builds the track record a big claim would need.

### Prompt 5.1: Write the paper

```
Write a journal-style paper in LaTeX (amsart class) in a new folder called paper/.
Author: Mutungisa Edgar, Kabale University, Uganda. Add an acknowledgement
that states plainly that AI tools (Claude) were used and how.
Structure:
1. Abstract stating the exact result and its limits in plain terms.
2. Introduction: the problem, the official statement, what was known before,
   and precisely what we add.
3. Definitions and the exact theorem statement.
4. Full human-readable proof, with every step justified and every lemma cited
   or proved.
5. Description of the Lean formalisation, with the repository link and the
   #print axioms output.
6. Limitations and open questions.
7. References: peer-reviewed or established arXiv sources only, every one
   checked to exist.
Do not overstate the result anywhere. If it is a partial result, say so in
the title and abstract.
```

### Prompt 5.2: Referee report on our own paper

```
Act as the toughest referee a top journal would choose. Write a full referee
report on paper/main.tex: correctness, novelty, clarity, missing citations,
overclaims. Recommend accept, revise or reject, with reasons. Then fix every
issue you raised and show me a list of changes.
```

### Prompt 5.3: Prepare for expert review and submission

```
Prepare the submission package:
1. A public GitHub repository with the Lean code, pinned versions and build
   instructions.
2. An arXiv-ready version of the paper.
3. A list of five to ten active researchers who work on exactly this area,
   based on their published papers, who could be asked for informal feedback
   or collaboration before journal submission. Give the paper of theirs that
   makes them relevant.
4. A short, modest email I could send them asking for feedback.
5. Three suitable refereed journals indexed in MathSciNet, with their scope
   and submission requirements.
Do not include the Clay Mathematics Institute or Professor Martin Bridson.
CMI does not accept direct submissions; it only acts after publication and
community acceptance.
```

### Prompt 4.3: Monthly progress report

```
Write a one-page progress report in notes/monthly_report.md: what I have
learned, what we have verified, what failed, and an honest assessment of
distance to the goal. Include the next month's plan.
```
