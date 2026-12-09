# Millennium Problems Research Workspace

Author: Mutungisa Edgar, Kabale University, Uganda
Started: December 2026

A long-term learning and research programme on two Clay Millennium Prize Problems:
Yang-Mills existence and mass gap (first), then P versus NP. Working rules are in `CLAUDE.md`;
the session prompts are in `Millennium_Prompts.md`.

Nothing in this repository is a claimed solution. Every result is labelled KNOWN,
OURS AND VERIFIED (machine-checked in Lean 4 with no `sorry` and no extra axioms), or CONJECTURE / IDEA.

## Layout

- `notes/` reading list, glossary, progress log, dead ends, open questions
- `yang_mills/lean/` Lean 4 + Mathlib project (build instructions inside)
- `yang_mills/experiments/` Python lattice simulations
- `p_vs_np/` reserved for Stage 3

## Python setup

```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
```
