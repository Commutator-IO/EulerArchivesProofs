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
# Euler, E167: the right triangle of Fermat (§§ 11 and 16, pp. 54 and 57)

Leonhard Euler, « Solutio problematis difficillimi a Fermatio propositi », Novi Commentarii
academiae scientiarum Petropolitanae 2 (1751), pp. 49–67.

**What the pages state.** A right triangle is wanted, each of whose legs less the area is a
square. P. 54: with `d = 1`, `r = (cc + 1)²`, `q = 2c(cc + 1)`, the number `y = 2qq − rr` is
positive as soon as `c > 1`. P. 57: `x = 576`, `y = 2·7·41·17²`, `z = 90983/2` give the triangle
`2x/z`, `y/z`.

**What this file proves.** For `c > 1`, `y` is positive exactly when `c < 1 + √2` (`page_54`); for
`c = 3` it is negative (`three`). P. 57: `313` has not been squared; the right `z` is `28118255/2`,
which does give a triangle, and `90983/2` does not (`page_57`).

**Limits.** That the problem has infinitely many solutions is not treated.
-/

namespace Euler.E167

/-- **p. 54, § 11**, corrected: for which `c` the number `y` is positive. -/
@[euler "E167, 54"]
theorem page_54 {c : ℝ} (hc : 1 < c) :
    0 < 2 * (2 * c * (c ^ 2 + 1)) ^ 2 - ((c ^ 2 + 1) ^ 2) ^ 2 ↔ c < 1 + √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e : 2 * (2 * c * (c ^ 2 + 1)) ^ 2 - ((c ^ 2 + 1) ^ 2) ^ 2 =
      ((c ^ 2 + 1) ^ 2 * (2 * √2 * c + (c ^ 2 + 1)) * (c - √2 + 1)) * (1 + √2 - c) := by
    linear_combination ((c ^ 2 + 1) ^ 2 * (-4 * c ^ 2 + (2 * √2 * c + (c ^ 2 + 1)))) * h2
  have hp : 0 < (c ^ 2 + 1) ^ 2 * (2 * √2 * c + (c ^ 2 + 1)) * (c - √2 + 1) := by
    have : √2 < 2 := by nlinarith
    have : 0 < c - √2 + 1 := by linarith
    positivity
  rw [e, mul_pos_iff_of_pos_left hp, sub_pos]

/-- **p. 54, § 11**: `c = 3`, where after division by `4` one has `r = 25`, `q = 15`. -/
@[euler "E167, 54"]
theorem three : (2 * (2 * 3 * (3 ^ 2 + 1)) ^ 2 - ((3 ^ 2 + 1) ^ 2) ^ 2 : ℤ) = 4 ^ 2 * -175 ∧
    (2 * 15 ^ 2 - 25 ^ 2 : ℤ) = -175 := by
  norm_num

/-- **p. 57, § 16**: the two legs `2x/z`, `y/z`, the area `xy/zz` and the hypotenuse. With the `z`
of the page the first leg less the area is negative. -/
@[euler "E167, 57"]
theorem page_57 :
    let x : ℚ := 576
    let y : ℚ := 2 * 7 * 41 * 17 ^ 2
    let z : ℚ := x + y * (-24 - 289) ^ 2 / (-34) ^ 2
    z = 28118255 / 2 ∧ x + y * 313 / (-34) ^ 2 = 90983 / 2 ∧
    IsSquare ((2 * x / z) ^ 2 + (y / z) ^ 2) ∧
    IsSquare (2 * x / z - x * y / z ^ 2) ∧ IsSquare (y / z - x * y / z ^ 2) ∧
    2 * x / (90983 / 2) - x * y / (90983 / 2) ^ 2 < 0 := by
  refine ⟨by norm_num, by norm_num, ⟨165890 / (28118255 / 2), by norm_num⟩,
    ⟨253776 / 28118255, by norm_num⟩, ⟨3054254 / 28118255, by norm_num⟩, by norm_num⟩

end Euler.E167
