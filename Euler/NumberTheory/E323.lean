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
# Euler, E323: the equation pp − 61qq = 1 (§§ 10 and 37–39, pp. 34–35 and 59–61)

Leonhard Euler, « De usu novi algorithmi in problemate Pelliano solvendo », Novi Commentarii
academiae scientiarum Petropolitanae 11 (1765, printed 1767), pp. 28–66.

**What the pages state.** The partial quotients of `√61` read the same backwards, so one may stop
half-way: the fractions `164/21` and `453/58` give `x = 58·453 + 21·164 = 29718` and
`y = 58² + 21² = 3805`, with `xx − 61yy = −1`; then `p = 2xx + 1 = 1766319049` and
`q = 2xy = 226153980`.

**What this file proves.** These equations (`sixty_one`), and the general step from a solution of
`xx − lyy = −1` to one of `pp − lqq = 1` (`double`).

**Two slips.** P. 63: the numbers for `l = 367` are wrong (`three_sixty_seven`). P. 64: for `l = 53`
the last doubling was forgotten (`fifty_three`).

**Limits.** That these are the least numbers is not proved here.
-/

namespace Euler.E323

/-- **p. 59, § 37**: if `xx − lyy = −1`, then `p = 2xx + 1`, `q = 2xy` give `pp − lqq = 1`. -/
@[euler "E323, 59"]
theorem double {l x y : ℤ} (h : x ^ 2 - l * y ^ 2 = -1) :
    (2 * x ^ 2 + 1) ^ 2 - l * (2 * x * y) ^ 2 = 1 := by
  linear_combination 4 * x ^ 2 * h

/-- **pp. 34–35 and 59–61**: Euler's numbers for `l = 61`. -/
@[euler "E323, 34–35, 59–61"]
theorem sixty_one : (58 * 453 + 21 * 164 : ℤ) = 29718 ∧ (58 ^ 2 + 21 ^ 2 : ℤ) = 3805 ∧
    (29718 : ℤ) ^ 2 - 61 * 3805 ^ 2 = -1 ∧ 2 * (29718 : ℤ) ^ 2 + 1 = 1766319049 ∧
    2 * (29718 : ℤ) * 3805 = 226153980 ∧
    (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by
  norm_num

/-- **pp. 63–64**: for `pp = 367qq + 1` the numbers of the page are wrong, and others satisfy. -/
@[euler "E323, 63"]
theorem three_sixty_seven : (110413985786 : ℤ) ^ 2 ≠ 367 * 5763448635 ^ 2 + 1 ∧
    (19019995568 : ℤ) ^ 2 = 367 * 992835687 ^ 2 + 1 := by
  norm_num

/-- **p. 64**: the entry `53` of the table. The page has `182² + 1` in place of `2·182² + 1`. -/
@[euler "E323, 64"]
theorem fifty_three : (33125 : ℤ) ^ 2 ≠ 53 * 9100 ^ 2 + 1 ∧ (33125 : ℤ) = 182 ^ 2 + 1 ∧
    (2 * 182 ^ 2 + 1 : ℤ) = 66249 ∧ (66249 : ℤ) ^ 2 = 53 * 9100 ^ 2 + 1 := by
  norm_num

end Euler.E323
