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
# Euler, E540: the number `e^θ` (§ 12, p. 40)

Leonhard Euler, « Nova methodus fractiones quascumque rationales in fractiones simplices resolvendi
», Acta academiae scientiarum Petropolitanae 1780: I (1783), pp. 32–46.

**What the page states.** `e^θ = (1 + √5)/2 + √((1 + √5)/2) = 2.0581710`.

**What this file proves.** The two parts are `1.618…` and `1.272…`, and the sum is `2.8900…`
(`page_40`). It does satisfy the equation `e^θ + e^(−θ) = 1 + √5` of the page (`equation`).
-/

namespace Euler.E540

/-- **p. 40, § 12**: the value of the sum. -/
@[euler "E540, 40"]
theorem page_40 : 2.89 < (1 + √5) / 2 + √((1 + √5) / 2) ∧
    (1 + √5) / 2 + √((1 + √5) / 2) < 2.8901 := by
  have h1 : 2.23606 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √5 < 2.23607 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : 1.27201 < √((1 + √5) / 2) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have h4 : √((1 + √5) / 2) < 1.27203 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  norm_num at *
  constructor <;> linarith

/-- **p. 40, § 12**: the equation that it solves. -/
@[euler "E540, 40"]
theorem equation : let v := (1 + √5) / 2 + √((1 + √5) / 2); v + 1 / v = 1 + √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : √((1 + √5) / 2) ^ 2 = (1 + √5) / 2 := Real.sq_sqrt (by positivity)
  have hv : (1 + √5) / 2 + √((1 + √5) / 2) ≠ 0 := by positivity
  simp only
  field_simp
  linear_combination 4 * hs - h5

end Euler.E540
