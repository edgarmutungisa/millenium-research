# YangMills (Lean 4 project)

Author: Mutungisa Edgar

Lean 4 formalisation work for the Yang-Mills existence and mass gap programme.

## Pinned versions

- Lean toolchain: see `lean-toolchain` (currently `leanprover/lean4:v4.37.0-rc2`)
- Mathlib and its dependencies: exact commits pinned in `lake-manifest.json`

## Build

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
cd yang_mills/lean
lake exe cache get   # download precompiled Mathlib
lake build
```

A clean build ends with `Build completed successfully`. Every main theorem is followed by
`#print axioms`; an acceptable result lists only `propext`, `Classical.choice` and `Quot.sound`.
