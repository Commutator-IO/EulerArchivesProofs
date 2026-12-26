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
# Euler, E616: a continued fraction with half the members (§§ 9–10, pp. 41–43)

Leonhard Euler, « De transformatione seriei divergentis `1 − mx + m(m + n)xx − …` in fractionem
continuam », Nova Acta academiae scientiarum imperialis Petropolitanae 2 (1788), pp. 36–45.

**What the pages state.** `1 + α/(1 + β/P) = 1 + α − αβ/(β + P)` (§ 9). The series is
`S = 1/(1 + a/(1 + b/(1 + …)))`, and by this rule `S = 1 + a − ab/(1 + a + 2b − …)` (§ 10).

**What this file proves.** The rule is right (`section_9`). It gives `1/S`, and not `S`
(`section_10`): for positive numbers `S` is less than `1` and the new fraction greater than `1`.
-/

namespace Euler.E616

/-- **§ 9, p. 42**: the rule. -/
@[euler "E616, 41, 42"]
theorem section_9 {α β P : ℝ} (hβ : 0 < β) (hP : 0 < P) :
    1 + α / (1 + β / P) = 1 + α - α * β / (β + P) := by
  have : 1 + β / P ≠ 0 := by positivity
  field_simp
  ring

/-- **§ 10, p. 43**: `P` is what follows, `1 + (a + b)/(1 + 2b/…)`, positive. -/
@[euler "E616, 43"]
theorem section_10 {a b P S : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < P)
    (hS : S = 1 / (1 + a / (1 + b / P))) :
    1 + a - a * b / (b + P) = 1 / S ∧ S < 1 ∧ 1 < 1 + a - a * b / (b + P) := by
  have h : 1 < 1 + a / (1 + b / P) := lt_add_of_pos_right _ (by positivity)
  rw [← section_9 hb hP, hS, one_div_one_div]
  exact ⟨rfl, by rw [div_lt_one (by linarith)]; exact h, h⟩

end Euler.E616
