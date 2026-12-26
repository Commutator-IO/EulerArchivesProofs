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
# Euler, E202: the opening of the pipes (§ 83, p. 298)

Leonhard Euler, « Application de la machine hydraulique de M. Segner à toutes sortes d'ouvrages et
de ses avantages sur les autres machines hydrauliques dont on se sert ordinairement », Mémoires de
l'académie des sciences de Berlin 7 (1753), pp. 271–304.

**What the page states.** The area of the openings is `8/(7√(19/6)) = 0,413` of a square foot, or
`59½` square inches.

**What this file proves.** The fraction is `0,642` of a square foot, `92½` square inches; `0,413` is
its square (`page_298`).
-/

open Real

namespace Euler.E202

/-- **§ 83, p. 298**: the area in square feet, in square inches, and its square. -/
@[euler "E202, 298"]
theorem page_298 : |8 / (7 * √(19 / 6)) - 0.642| < 0.0005 ∧
    |144 * (8 / (7 * √(19 / 6))) - 92.5| < 0.05 ∧
    |(8 / (7 * √(19 / 6))) ^ 2 - 0.4125| < 0.0001 := by
  have h1 : (1.77951 : ℝ) < √(19 / 6) := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : √(19 / 6) < (1.77952 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3 : √(19 / 6) ^ 2 = 19 / 6 := sq_sqrt (by norm_num)
  have h0 : 0 < √(19 / 6) := by positivity
  have h4 : 0.64222 < 8 / (7 * √(19 / 6)) := by
    rw [lt_div_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith
  have h5 : 8 / (7 * √(19 / 6)) < 0.64224 := by
    rw [div_lt_iff₀ (by positivity)]; norm_num at h1 ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [div_pow, mul_pow, h3]; norm_num [abs_lt]

end Euler.E202
