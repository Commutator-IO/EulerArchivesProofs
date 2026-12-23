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
# Euler, E515: seven squares at once (§§ 2–3 and 13, pp. 86 and 91–92)

Leonhard Euler, « De casibus quibusdam maxime memorabilibus in analysi indeterminata », Acta
Academiae Scientiarum Imperialis Petropolitanae 1778: II.

**What the pages state.** If `V = 0`, a quartic in `x`, `y`, `z`, `v`, then seven expressions such
as `xxyy - zzvv` are squares (§ 3). Example II (§ 13) gives two solutions: `x = 112`, `v = 672`,
`y = 39`, `z = 25`, and `x = 112`, `v = 672`, `y = 39·89`, `z = 25·89`.

**What this file proves.** § 3 is right (`seven_squares`). Both solutions of Example II are wrong:
`V` is not `0`, and `xxyy - zzvv` is even negative (`printed_one`, `printed_two`). The page itself
has `x = 5·896`, `v = 3·896`, `y = 39 (180 ± 44)`, `z = 25 (180 ± 44)`; worked out, these give
`x = 20`, `v = 12`, `y = 39`, `z = 25` and `x = 560`, `v = 336`, `y = 663`, `z = 425`
(`corrected_one`, `corrected_two`, `page_values`).
-/

namespace Euler.E515

/-- Euler's quartic `V` (**§ 2**). -/
def V (x y z v : ℚ) : ℚ :=
  x ^ 4 + y ^ 4 + z ^ 4 - 2 * x ^ 2 * y ^ 2 - 2 * x ^ 2 * z ^ 2 - 2 * y ^ 2 * z ^ 2 +
    2 * x ^ 2 * v ^ 2 + 2 * y ^ 2 * v ^ 2 + 2 * z ^ 2 * v ^ 2 + v ^ 4

/-- **§ 3**: if `V = 0`, the seven expressions are squares, with the roots given. -/
@[euler "E515, 86"]
theorem seven_squares {x y z v : ℚ} (h : V x y z v = 0) :
    x ^ 2 * y ^ 2 - z ^ 2 * v ^ 2 = ((x ^ 2 + y ^ 2 - z ^ 2 + v ^ 2) / 2) ^ 2 ∧
    x ^ 2 * z ^ 2 - y ^ 2 * v ^ 2 = ((x ^ 2 + z ^ 2 - y ^ 2 + v ^ 2) / 2) ^ 2 ∧
    y ^ 2 * z ^ 2 - x ^ 2 * v ^ 2 = ((y ^ 2 + z ^ 2 - x ^ 2 + v ^ 2) / 2) ^ 2 ∧
    x ^ 2 * y ^ 2 - v ^ 2 * (x ^ 2 + y ^ 2) = ((x ^ 2 + y ^ 2 - z ^ 2 - v ^ 2) / 2) ^ 2 ∧
    x ^ 2 * z ^ 2 - v ^ 2 * (x ^ 2 + z ^ 2) = ((x ^ 2 + z ^ 2 - y ^ 2 - v ^ 2) / 2) ^ 2 ∧
    y ^ 2 * z ^ 2 - v ^ 2 * (y ^ 2 + z ^ 2) = ((y ^ 2 + z ^ 2 - x ^ 2 - v ^ 2) / 2) ^ 2 ∧
    x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 =
      ((x ^ 2 + y ^ 2 + z ^ 2 + v ^ 2) / 2) ^ 2 := by
  unfold V at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linear_combination -(1 / 4) * h

/-- The first printed solution of Example II is wrong. -/
@[euler "E515, 92"]
theorem printed_one : V 112 39 25 672 ≠ 0 ∧ (112 : ℚ) ^ 2 * 39 ^ 2 - 25 ^ 2 * 672 ^ 2 < 0 := by
  norm_num [V]

/-- The second printed solution of Example II is wrong. -/
@[euler "E515, 92"]
theorem printed_two : V 112 (39 * 89) (25 * 89) 672 ≠ 0 ∧
    (112 : ℚ) ^ 2 * (39 * 89) ^ 2 - (25 * 89) ^ 2 * 672 ^ 2 < 0 := by
  norm_num [V]

/-- The first solution, corrected. -/
@[euler "E515, 92"]
theorem corrected_one : V 20 39 25 12 = 0 := by norm_num [V]

/-- The second solution, corrected. -/
@[euler "E515, 92"]
theorem corrected_two : V 560 663 425 336 = 0 := by norm_num [V]

/-- The values that the page has before the last step are multiples of the corrected solutions. -/
@[euler "E515, 92"]
theorem page_values :
    ((5 * 896, 3 * 39 * 60 + 39 * 44, 3 * 25 * 60 + 25 * 44, 3 * 896) : ℕ × ℕ × ℕ × ℕ) =
      (224 * 20, 224 * 39, 224 * 25, 224 * 12) ∧
    ((5 * 896, 3 * 39 * 60 - 39 * 44, 3 * 25 * 60 - 25 * 44, 3 * 896) : ℕ × ℕ × ℕ × ℕ) =
      (8 * 560, 8 * 663, 8 * 425, 8 * 336) := by
  decide

end Euler.E515
