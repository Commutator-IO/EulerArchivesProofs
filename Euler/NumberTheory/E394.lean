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
# Euler, E394: two conditions on two numbers (§ 27, p. 186)

Leonhard Euler, « De partitione numerorum in partes tam numero quam specie datas », Novi Commentarii
academiae scientiarum Petropolitanae 14 (1770), pp. 168–187.

**What the page states.** Two conditions `ap + bq = n`, `αp + βq = ν` never leave more than one
solution.

**What this file proves.** This is right when `aβ` and `bα` are different (`unique`), and false
otherwise: `p + q = 3` and `2p + 2q = 6` have two solutions in positive numbers (`fails`).
-/

namespace Euler.E394

/-- **p. 186, § 27**: two solutions in positive numbers. -/
@[euler "E394, 186"]
theorem fails : ∀ x ∈ [((1, 2) : ℕ × ℕ), (2, 1)],
    1 * x.1 + 1 * x.2 = 3 ∧ 2 * x.1 + 2 * x.2 = 6 := by
  decide

/-- **p. 186, § 27**, corrected. -/
@[euler "E394, 186"]
theorem unique {a b α β n ν p q p' q' : ℤ} (hd : a * β ≠ b * α) (h₁ : a * p + b * q = n)
    (h₂ : α * p + β * q = ν) (h₃ : a * p' + b * q' = n) (h₄ : α * p' + β * q' = ν) :
    p = p' ∧ q = q' := by
  have hd' : a * β - b * α ≠ 0 := sub_ne_zero.2 hd
  constructor
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hd')
    linear_combination β * h₁ - b * h₂ - β * h₃ + b * h₄
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hd')
    linear_combination a * h₂ - α * h₁ - a * h₄ + α * h₃

end Euler.E394
