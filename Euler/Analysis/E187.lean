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
# Euler, E187: a sign in the motion of the apogee of the Moon (§ XLIII, p. 318)

Leonhard Euler, « Theoria motus lunae », Berolini 1753.

**What the pages state.** The longitude of the apogee has a term `A' sin (2η − v)`. By §§ XXXV and
XXXVI (pp. 311–312), `(2α − β) A' = 9/(4mg)`, that is nearly `A' = −A/g`. By § XLII (p. 317),
`A = −0,013995`. On p. 318 stands `A' = −0,013995/g = −0,25703`, or `−53018″ = −14° 43′ 38″`.

**What this file proves.** `A'` is positive, by the first formula (`page_318`) and by the second
(`from_A`). The size is right: `0,25703` (`from_A`) and `53018″` (`seconds`). The term is, but for
one, the greatest in the list, so that the longitude of the apogee is wrong by up to twice
`14° 43′`.

**Limits.** The formulas of pp. 311–312 are taken as given, with the numbers of pp. 316–317. The
transcription notes that `D'` and `E'` on the same page are calculated with the right sign.
-/

namespace Euler.E187

/-- **p. 318, § XLIII**: from `(2α − β) A' = 9/(4mg)`, with the numbers of § XLI, `A'` is between
`+0,2568` and `+0,2572`. The page has `−0,25703`. -/
@[euler "E187, 318"]
theorem page_318 {A' : ℚ}
    (h : (2 * 12.4847 - 13.0644) * A' = 9 / (4 * 13.5039 * 0.05445)) :
    0.2568 < A' ∧ A' < 0.2572 := by
  norm_num at h ⊢
  constructor <;> linarith

/-- **p. 318, § XLIII**: from `A' = −A/g` and `A = −0,013995` comes `+0,25703`, to the last figure
printed. -/
@[euler "E187, 318"]
theorem from_A : |(-(-0.013995) / 0.05445 : ℚ) - 0.25703| < 0.00001 := by norm_num [abs_lt]

/-- `0,25703` of the radius is `53018″`, within 3″, and `53018″ = 14° 43′ 38″`. -/
@[euler "E187, 318"]
theorem seconds : |0.25703 * (180 * 3600 / Real.pi) - 53018| < 3 ∧
    (53018 : ℕ) = 14 * 3600 + 43 * 60 + 38 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h0 := Real.pi_pos
  refine ⟨?_, by norm_num⟩
  have e : 0.25703 * (180 * 3600 / Real.pi) = 166555.44 / Real.pi := by ring
  rw [e, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith

end Euler.E187
