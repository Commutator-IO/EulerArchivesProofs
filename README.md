# Lean proofs of Euler's works

Lean 4 proofs, built on [Mathlib](https://github.com/leanprover-community/mathlib4), of statements
read in Leonhard Euler's works, cited by Eneström number (E26) as the
[Euler Archive](https://scholarlycommons.pacific.edu/euler-works/) does. The statements are those
of the transcriptions of the companion repository euler-project, made from the scans of the
original printings.

A proof here says that what the reading states **holds together**, not that it is what the page
says. Each file's header says what the page states, what the file proves, and where the two differ
— including where Euler is wrong (E26 lists 41 and 47 among the exponents giving perfect numbers;
the file proves that they do not). No proof uses `sorry`, `native_decide` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`; the CI checks it.

## Layout

- `Euler/<Topic>/E026.lean`: one file per work, in topic directories as in Mathlib
  (`NumberTheory/`, `Analysis/`, `Combinatorics/`, `Geometry/`), the namespace `Euler.E026`.
- `Euler/Attr.lean`: the source attribute, `@[euler "E26, 105"]` — the work and the page of its
  original printing. An annotation only.

## Build

```bash
lake exe cache get
lake build
```

Lean v4.36.0, Mathlib `6c9a0a0` (`lakefile.toml`), the pin of QuillenArchivesProofs and
GrothendieckArchivesProofs. Every warning is an error, so a `sorry` fails the build.

The general lemmas first proved here for E026, E036, E041, E072 and E798 (Legendre symbol at 3,
the two-modulus Chinese remainder criterion, odd reciprocal powers, perfect powers, the product of
`p/(p − 1)`, the ratio `σ(n)/n`) now live in lean-pool's `NumberTheoryToolkit`, and the Euler
theorems call them under their own names.
For E819, the embedded Steffen flex is imported from lean-pool's `FlexibleDihedralAngles`.

## Licence

Apache 2.0 (`LICENSE`); see `NOTICE`.
