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
# Euler, E426: a ship of double size (§ 59, p. 66)

Leonhard Euler, « Théorie complette de la construction et de la manoeuvre des vaisseaux »,
St. Petersburg 1773.

**What the page states.** The stability is `(M/V)[MN] − M·OG`, where `M` is the weight, `V` the
volume under water, `[MN]` the moment of the water section and `OG` a height (§ 58). A ship built
with all its dimensions doubled has, Euler says, eight times the weight and therefore eight times
the stability.

**What this file proves.** When all the dimensions are multiplied by `k`, `M` and `V` are multiplied
by `k³`, `[MN]` by `k⁴` and `OG` by `k`, and the stability by `k⁴` (`page_66`); for `k = 2` by `16`.
-/

namespace Euler.E426

/-- The stability by § 58, with `I` for `[MN]` and `h` for `OG`. -/
noncomputable def stability (M V I h : ℝ) : ℝ := M / V * I - M * h

/-- **§ 59, p. 66**: the stability of a ship whose dimensions are multiplied by `k`. -/
@[euler "E426, 66"]
theorem page_66 (M I h : ℝ) {V k : ℝ} (hV : V ≠ 0) (hk : k ≠ 0) :
    stability (k ^ 3 * M) (k ^ 3 * V) (k ^ 4 * I) (k * h) = k ^ 4 * stability M V I h := by
  unfold stability
  field_simp

/-- **§ 59, p. 66**: twice the dimensions, sixteen times the stability. -/
@[euler "E426, 66"]
theorem doubled (M I h : ℝ) {V : ℝ} (hV : V ≠ 0) :
    stability (2 ^ 3 * M) (2 ^ 3 * V) (2 ^ 4 * I) (2 * h) = 16 * stability M V I h := by
  rw [page_66 M I h hV two_ne_zero]
  norm_num

end Euler.E426
