/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-!
# Euler, E792: which primes have 2 or 7 for the residue of a cube (§§ 406–411, pp. 551–552)

Leonhard Euler, « Tractatus de numerorum doctrina capita XVI, quae supersunt », Commentationes
arithmeticae collectae 2 (1849), pp. 503–575.

**What the pages state.** By induction on the primes `6q + 1 = 3xx + yy`: `2` is the residue of a
cube exactly when the prime is of the form `27pp + qq`. A marginal note says when `7` is the
residue of a cube, the prime being `3pp + qq`: « debet esse » `p = 3m` and `q = 7n`, or
`p ± q = 21n`, or `4p ± q = 7n`, or `p = 21m`, or `p ± 2q = 7n`.

**What this file proves.** The condition of the marginal note is not sufficient. The prime
`13 = 3·2² + 1²` satisfies `4p − q = 7`, but the cubes leave only the residues `0`, `1`,
`5`, `8`, `12` modulo `13`, and `7` is not one of them (`seven_not_sufficient`). The rule for `2` is
checked for the primes `6q + 1` below `500` (`rule_two_below`).

**Two slips.** P. 538: among the residues of squares for the divisor `23` the table has `11` and
not `12`; it is the reverse (`residues_23`). P. 568, § 532: if `8(2p + 1)` divides `Aᵖ − 1`, then
`A` is said to be the residue of a square for it. For `p = 6`, `104` divides `3⁶ − 1`, and `3` is
not (`divisor_104`).

**Limits.** The rule for `2` is a theorem, by cubic reciprocity (Gauss, Jacobi); the general proof
is not given here. Euler says « debet esse », so he may have meant a necessary condition only.
-/

namespace Euler.E792

/-- **p. 552**: `4p − q = 7` holds for `13 = 3pp + qq` with `p = 2`, `q = 1`, but `7` is not
the residue of a cube modulo `13`. -/
@[euler "E792, 551–552"]
theorem seven_not_sufficient : (13 : ℕ).Prime ∧ 13 = 3 * 2 ^ 2 + 1 ^ 2 ∧ 7 ∣ 4 * 2 - 1 ∧
    ∀ c : ZMod 13, c ^ 3 ≠ 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

/-- **pp. 551–552**: for a prime `6q + 1` below `500`, `2` is the residue of a cube exactly when the
prime is of the form `27pp + qq`. -/
@[euler "E792, 551–552"]
theorem rule_two_below : ∀ p ∈ Finset.range 500, p.Prime → p % 6 = 1 →
    ((∃ c ∈ Finset.range p, c ^ 3 % p = 2) ↔
      ∃ x ∈ Finset.range 5, ∃ y ∈ Finset.range 23, p = 27 * x ^ 2 + y ^ 2) := by
  decide +kernel

/-- **p. 538**: `9² = 3·23 + 12`, and no square leaves `11`. -/
@[euler "E792, 538"]
theorem residues_23 : 9 ^ 2 = 3 * 23 + 12 ∧ ∀ c : ZMod 23, c ^ 2 ≠ 11 := by
  exact ⟨by norm_num, by decide⟩

/-- **p. 568, § 532**: `p = 6`, where `2p + 1 = 13` is prime, and `A = 3`. -/
@[euler "E792, 568"]
theorem divisor_104 : (2 * 6 + 1).Prime ∧ 8 * (2 * 6 + 1) ∣ 3 ^ 6 - 1 ∧
    ∀ c : ZMod (8 * (2 * 6 + 1)), c ^ 2 ≠ 3 := by
  exact ⟨by norm_num, by norm_num, by decide⟩

end Euler.E792
