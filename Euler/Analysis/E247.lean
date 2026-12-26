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
# Euler, E247: the root of a cubic (p. 237)

Leonhard Euler, « De seriebus divergentibus », Novi Commentarii academiae scientiarum Petropolitanae
5 (1760), pp. 205–237.

**What the page states.** The rest of the continued fraction is estimated by the equation
`2q³ + 3qq − 22q − 12 = 0`, from which nearly `q = 3,06`.

**What this file proves.** The only positive root lies between `2,938` and `2,939` (`page_237`).
-/

namespace Euler.E247

/-- **p. 237**: the positive root. -/
@[euler "E247, 237"]
theorem page_237 : ∃! q : ℝ, 0 < q ∧ 2 * q ^ 3 + 3 * q ^ 2 - 22 * q - 12 = 0 ∧
    2.938 < q ∧ q < 2.939 := by
  have hc : ContinuousOn (fun q : ℝ ↦ 2 * q ^ 3 + 3 * q ^ 2 - 22 * q - 12)
      (Set.Icc 2.938 2.939) := by fun_prop
  obtain ⟨q, hq, h⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  simp only at h
  refine ⟨q, ⟨by linarith [hq.1], h, hq.1, hq.2⟩, fun r ⟨hr, h2, h3, h4⟩ ↦ ?_⟩
  have e : (r - q) * (2 * (r ^ 2 + r * q + q ^ 2) + 3 * (r + q) - 22) = 0 := by
    linear_combination h2 - h
  have p : 2 * (r ^ 2 + r * q + q ^ 2) + 3 * (r + q) - 22 ≠ 0 := by nlinarith [hq.1]
  linarith [(mul_eq_zero.1 e).resolve_right p]

/-- **p. 237**: a positive root is always between these bounds, so `3,06` is not near one. -/
@[euler "E247, 237"]
theorem bounds {q : ℝ} (hq : 0 < q) (h : 2 * q ^ 3 + 3 * q ^ 2 - 22 * q - 12 = 0) :
    2.938 < q ∧ q < 2.939 := by
  constructor
  · by_contra h1
    have h2 : q ≤ 2.938 := not_lt.1 h1
    have : q * (2 * q ^ 2 + 3 * q - 22) ≤ q * (2 * 2.938 ^ 2 + 3 * 2.938 - 22) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hq.le
    norm_num at this
    nlinarith
  · by_contra h1
    have h2 : 2.939 ≤ q := not_lt.1 h1
    have : q * (2 * 2.939 ^ 2 + 3 * 2.939 - 22) ≤ q * (2 * q ^ 2 + 3 * q - 22) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hq.le
    norm_num at this
    nlinarith

end Euler.E247
