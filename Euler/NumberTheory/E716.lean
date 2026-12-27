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
# Euler, E716: `ab(ma² + nb²) = cd(mc² + nd²)` (§§ 17–22, pp. 52–54)

Leonhard Euler, « Resolutio formulae Diophanteae ab(maa + nbb) = cd(mcc + ndd) per numeros
rationales », Nova acta academiae scientiarum Petropolitanae 13 (1795/6, printed 1802), pp. 45–63.

**What the pages state.** For any `q`, with `α = nq²/(nq² - m)`, `β = m/(nq² - m)`,
`s = (3α + β)/2` and `z = -3/(4α + β(4α - 1)²)`, the numbers with `a/c = 1 + sz`,
`b/c = q(1 + z)` and `d = aq` solve the equation (§ 17). Examples for `m = 1` and `n = 2` or `3`
follow (§§ 18–22); the last (`n = 3`, `q = 2`, p. 54) is `523, 11936, 13954, 1046`.

**What this file proves.** The rule is right: cleared of denominators it is an identity
(`solution`). So are the four examples of §§ 18–21 (`examples_eighteen_to_twentyone`). The last
one is not a solution (`last_example_false`): in the denominator of `z`, `48 · 121 + 37²` is
`7177`, printed `6977` (`denominator`). The rule gives `923, 12736, 14354, 1846`
(`last_example_corrected`).

**Limits.** Euler's derivation (§§ 4–16) and his other solutions are left out.
-/

namespace Euler.E716

/-- The equation `ab(ma² + nb²) = cd(mc² + nd²)`. -/
def Solves {R : Type*} [CommRing R] (m n a b c d : R) : Prop :=
  a * b * (m * a ^ 2 + n * b ^ 2) = c * d * (m * c ^ 2 + n * d ^ 2)

section Rule

variable {R : Type*} [CommRing R] (m n q : R)

/-- The number `a` of § 17, cleared of denominators. -/
def a : R := (m + n * q ^ 2) * (18 * m * n * q ^ 2 - m ^ 2 - n ^ 2 * q ^ 4)

/-- The number `b` of § 17, cleared of denominators. -/
def b : R := 2 * q * (4 * m ^ 3 + m ^ 2 * n * q ^ 2 + 10 * m * n ^ 2 * q ^ 4 + n ^ 3 * q ^ 6)

/-- The number `c` of § 17, cleared of denominators. -/
def c : R := 2 * (m ^ 3 + 10 * m ^ 2 * n * q ^ 2 + m * n ^ 2 * q ^ 4 + 4 * n ^ 3 * q ^ 6)

/-- **Euler's rule** (§ 17) gives a solution for every `m`, `n` and `q`. -/
@[euler "E716, 52-53"]
theorem solution : Solves m n (a m n q) (b m n q) (c m n q) (a m n q * q) := by
  unfold Solves a b c
  ring

end Rule

/-- The numbers of `solution` are those of § 17: `a/c = 1 + sz` and `b/c = q(1 + z)`. -/
@[euler "E716, 52"]
theorem rule_eq {m n q : ℚ} (h : n * q ^ 2 - m ≠ 0) (hc : c m n q ≠ 0) :
    let α := n * q ^ 2 / (n * q ^ 2 - m)
    let β := m / (n * q ^ 2 - m)
    let s := (3 * α + β) / 2
    let z := -3 / (4 * α + β * (4 * α - 1) ^ 2)
    a m n q / c m n q = 1 + s * z ∧ b m n q / c m n q = q * (1 + z) := by
  intro α β s z
  have hd : 4 * α + β * (4 * α - 1) ^ 2 = c m n q / (2 * (n * q ^ 2 - m) ^ 3) := by
    simp only [α, β, c]
    field_simp
    ring
  have hz : z = -6 * (n * q ^ 2 - m) ^ 3 / c m n q := by
    simp only [z]
    rw [hd]
    field_simp
    ring
  constructor
  · rw [hz]
    simp only [s, α, β]
    field_simp
    unfold a c
    ring
  · rw [hz]
    field_simp
    unfold b c
    ring

/-- The examples of §§ 18–21. -/
@[euler "E716, 53-54"]
theorem examples_eighteen_to_twentyone :
    Solves (1 : ℤ) 2 31 36 38 31 ∧ Solves (1 : ℤ) 2 62 38 72 31 ∧
      Solves (1 : ℤ) 3 22 31 37 22 ∧ Solves (1 : ℤ) 3 2674 1382 2752 1337 := by
  unfold Solves
  norm_num

/-- The sum of § 22: `7177`, where the print has `6977`. -/
@[euler "E716, 54"]
theorem denominator : 48 * 121 + 37 ^ 2 = 7177 := by norm_num

/-- **The last example is wrong**: `523, 11936, 13954, 1046` (§ 22) is not a solution. -/
@[euler "E716, 54"]
theorem last_example_false : ¬ Solves (1 : ℤ) 3 523 11936 13954 1046 := by
  unfold Solves
  norm_num

/-- The last example put right: Euler's rule for `m = 1`, `n = 3`, `q = 2`. -/
@[euler "E716, 54"]
theorem last_example_corrected :
    (a 1 3 2, b 1 3 2, c 1 3 2, a 1 3 2 * 2) = ((923, 12736, 14354, 1846) : ℤ × ℤ × ℤ × ℤ) ∧
      Solves (1 : ℤ) 3 923 12736 14354 1846 := by
  unfold Solves a b c
  norm_num

end Euler.E716
