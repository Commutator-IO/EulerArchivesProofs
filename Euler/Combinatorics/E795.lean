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
# Euler, E795: a square of 36 cells (p. 151)

Leonhard Euler, « De quadratis magicis », Commentationes arithmeticae 2 (1849), pp. 593–602; here
the printing in Opera postuma 1 (1862), pp. 140–151.

**What the page states.** The square of six Latin and six Greek letters is to have every pair of
them once.

**What this file proves.** The pairs `bβ` and `eε` stand twice in it, `bε` and `eβ` not at all, and
the 32 others once (`page_151`).
-/

namespace Euler.E795

/-- The square of p. 151, by rows. The Latin letters `a … f` and the Greek ones `α … ζ` are numbered
from `0` to `5`. -/
def square : List (ℕ × ℕ) :=
  [(0, 0), (0, 5), (0, 1), (5, 4), (5, 2), (5, 3),
   (5, 0), (5, 5), (5, 1), (0, 4), (0, 2), (0, 3),
   (1, 0), (1, 5), (1, 1), (4, 4), (4, 2), (4, 3),
   (4, 5), (4, 0), (4, 4), (1, 1), (1, 3), (1, 2),
   (2, 5), (2, 0), (2, 4), (3, 1), (3, 3), (3, 2),
   (3, 5), (3, 0), (3, 4), (2, 1), (2, 3), (2, 2)]

/-- **p. 151**: how many times each pair stands in the square. -/
@[euler "E795, 151"]
theorem page_151 : square.length = 36 ∧ square.count (1, 1) = 2 ∧ square.count (4, 4) = 2 ∧
    square.count (1, 4) = 0 ∧ square.count (4, 1) = 0 ∧
    ∀ i ∈ List.range 6, ∀ j ∈ List.range 6,
      (i, j) ∉ [(1, 1), (4, 4), (1, 4), (4, 1)] → square.count (i, j) = 1 := by
  decide +kernel

end Euler.E795
