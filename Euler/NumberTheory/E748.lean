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
# Euler, E748: a product of four formulas made a square (§§ 18–19, pp. 83–84)

Leonhard Euler, « Investigatio quadrilateri in quo singulorum angulorum sinus datam inter se teneant
rationem », Mémoires de l'académie des sciences de St.-Pétersbourg 5 (1815), pp. 73–95.

**What the pages state.** `P`, `Q`, `R` are the sums of the squares `aa, bb, cc, dd`, of their
products two by two and three by three, and `S = abcd`. To make `z⁴ − Pz³v + Qzzvv − Rzv³ + SSv⁴` a
square, its root is put `zz − ½Pzv + Svv`, whence `(Q − ¼PP)z = (R − PS)v`; and `4Q − PP` is said to
have four simple factors.

**What this file proves.** In the square of the root the product `2Szzvv` was left out: the
condition is `(Q − ¼PP − 2S)z = (R − PS)v` (`condition`). With this term the splitting into four
factors of p. 84 is right (`factors`), and without it it is not (`printed_false`). `R − PS` has the
factors `ad − bc`, `ac − bd`, `ab − cd` (`denominator`).

**Limits.** What follows from `v : z` for the quadrilateral is not treated.
-/

namespace Euler.E748

/-- **p. 83, § 18**, corrected, after division by `zzv²`-terms that agree. -/
@[euler "E748, 83"]
theorem condition {P Q R S v z : ℚ} (hv : v ≠ 0) (hz : z ≠ 0) :
    z ^ 4 - P * z ^ 3 * v + Q * z ^ 2 * v ^ 2 - R * z * v ^ 3 + S ^ 2 * v ^ 4 =
      (z ^ 2 - 1 / 2 * P * z * v + S * v ^ 2) ^ 2 ↔
    (Q - 1 / 4 * P ^ 2 - 2 * S) * z = (R - P * S) * v := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (Q - 1 / 4 * P ^ 2 - 2 * S) * z)]
  rw [show z ^ 4 - P * z ^ 3 * v + Q * z ^ 2 * v ^ 2 - R * z * v ^ 3 + S ^ 2 * v ^ 4 -
      (z ^ 2 - 1 / 2 * P * z * v + S * v ^ 2) ^ 2 =
      z * v ^ 2 * ((Q - 1 / 4 * P ^ 2 - 2 * S) * z - (R - P * S) * v) by ring]
  simp [hv, hz]

/-- **p. 84, § 19**: the four factors, with the term that was left out. -/
@[euler "E748, 83"]
theorem factors (a b c d : ℚ) :
    4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 +
      c ^ 2 * d ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 8 * (a * b * c * d) =
    (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) := by
  ring

/-- **p. 84, § 19**: `a = b = c = d = 1`, where the factors are `0` and `4Q − PP` is `8`. -/
@[euler "E748, 83"]
theorem printed_false : (4 * (1 + 1 + 1 + 1 + 1 + 1) - (1 + 1 + 1 + 1) ^ 2 : ℚ) = 8 ∧
    ((1 + 1 + 1 + 1) * (1 + 1 - 1 - 1) * (1 + 1 - 1 - 1) * (1 + 1 - 1 - 1) : ℚ) = 0 := by
  norm_num

/-- **p. 84, § 19**: the factors of `R − PS`. -/
@[euler "E748, 83"]
theorem denominator (a b c d : ℚ) :
    a ^ 2 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 2 * d ^ 2 + a ^ 2 * c ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2 -
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * b * c * d) =
    -((a * b - c * d) * (a * c - b * d) * (a * d - b * c)) := by
  ring

end Euler.E748
