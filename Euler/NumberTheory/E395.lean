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
# Euler, E395: an approximation to the cube root of 2 (§ 14, p. 200)

Leonhard Euler, « De inventione quotcunque mediarum proportionalium citra radicum extractionem »,
Novi Commentarii academiae scientiarum Petropolitanae 14 (1770), pp. 188–214.

**What the page states.** `12700/10080` is less than the cube root of `2` by `1/24097248` only, less
than one twenty-millionth.

**What this file proves.** The difference lies between `1/2409789` and `1/2409788` (`page_200`): ten
times as much.
-/

namespace Euler.E395

/-- **p. 200, § 14**: `x` is the cube root of `2`. -/
@[euler "E395, 200"]
theorem page_200 {x : ℝ} (hx : x ^ 3 = 2) :
    1 / 2409789 < x - 12700 / 10080 ∧ x - 12700 / 10080 < 1 / 2409788 := by
  have h0 : 0 ≤ x := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg x]
  constructor
  · have : (12700 / 10080 + 1 / 2409789 : ℝ) < x :=
      lt_of_pow_lt_pow_left₀ 3 h0 (by rw [hx]; norm_num)
    linarith
  · have : x < (12700 / 10080 + 1 / 2409788 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hx]; norm_num)
    linarith

end Euler.E395
