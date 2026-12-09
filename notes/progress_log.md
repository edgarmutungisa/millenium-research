# Progress Log

Author: Mutungisa Edgar

Dated entries, newest first: what we did and what we learned.

## 2026-12-09: Stage 2, official Yang-Mills problem statement (Prompt 2.1)

**What we did**
- Read the official Clay description by Jaffe and Witten in full, from claymath.org (the host was
  added to the cloud environment for this).
- Wrote `yang_mills/notes/problem_statement.md`: the official statement word for word, a plain
  English version, a precise breakdown of "existence" into five parts (E1 to E5) and of "mass gap",
  an eight-point checklist of what a full solution must deliver, and seven reasons the problem is hard.
- Added 45 terms to the glossary and the official sources to the reading list.

**What we learned**
- The prize asks for two things at once: *build* four-dimensional quantum Yang-Mills as a rigorous
  theory satisfying the Wightman or Osterwalder–Schrader axioms, with the right short-distance
  behaviour (asymptotic freedom), and *prove* a mass gap. It must hold for every compact simple
  gauge group, on all of R⁴.
- Weak existence by compactness is explicitly excluded (footnote 2).
- Jaffe and Witten themselves write that no current ideas point to a mass gap that is uniform in
  the volume. No interacting relativistic quantum field theory has ever been built in four dimensions.
- The only rigorous gap results are for lattice gauge theory at strong coupling, the wrong regime
  for the continuum limit. That is where our formal work should start (Prompts 2.5 and 2.6).

**Next step:** Prompt 2.2, the literature map, which also checks each reference independently.

## 2026-12-09: Stage 1, workspace set up (Prompt 1.1)

**What we did**
- Created the folder structure and note files from CLAUDE.md, in the GitHub repository
  `edgarmutungisa/millenium-research`.
- Installed elan 4.5.0 and Lean 4 `v4.37.0-rc2`. Created the Lean project `yang_mills/lean`
  depending on Mathlib (pinned at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`) and
  downloaded the precompiled Mathlib cache (9,165 files). A full build takes about 11 seconds.
- Created a Python virtual environment with numpy 2.5.5, scipy 1.18.1, matplotlib 3.11.2 and
  python-sat 1.9.dev26 (pinned in `requirements.txt`). A small SAT test passed.
- Proved two test theorems in `yang_mills/lean/YangMills/Basic.lean`, both KNOWN and elementary:
  the sum of the first n odd numbers is n², and a product of two orthogonal matrices is orthogonal.
  `#print axioms` on both gives `[propext, Classical.choice, Quot.sound]`, the three standard axioms.
- For contrast, a deliberately fake proof of 2 + 2 = 5 using `sorry` gave
  `depends on axioms: [sorryAx]`. That is the signature of an unfinished proof.
- Cloud environment `millenium-research` created, with network access to the Lean and
  Mathlib download hosts.

**What we learned**
- A clean proof shows only the three standard axioms; any `sorryAx` or unfamiliar axiom means
  the "proof" is not a proof.
- Mathlib already has orthogonal matrix groups, a first sign that it has the matrix groups that
  lattice gauge theory needs (to be checked properly in Prompt 2.5).

**Next step:** Prompt 2.1, the official Yang-Mills problem statement (Jaffe and Witten).
