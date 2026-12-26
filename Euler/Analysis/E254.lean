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
# Euler, E254: an integral extended beyond its bounds (§ 48, p. 145)

Leonhard Euler, « De expressione integralium per factores », Novi Commentarii academiae scientiarum
Petropolitanae 6 (1761), pp. 115–154.

**What the page states.** The integral of `yᵐ⁻¹dy/(1 + yⁿ)` from `0` to infinity is
`π/(n sin (mπ/n))`, and keeps this value when `2in + m` is written for `m`.

**What this file proves.** For `n = 3`, `m = 1`, `i = 1` the value would be `2π/(3√3)`; the integral
of `y⁶dy/(1 + y³)` is infinite (`page_145`).

**Limits.** The right case, `0 < m < n`, is not treated.
-/

open MeasureTheory

namespace Euler.E254

/-- **p. 145, § 48**: `y⁶/(1 + y³)` has no finite integral from `0` to infinity. -/
@[euler "E254, 145"]
theorem page_145 : ¬ IntegrableOn (fun y : ℝ ↦ y ^ 6 / (1 + y ^ 3)) (Set.Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun y : ℝ ↦ y ^ 6 / (1 + y ^ 3)) (Set.Ioi 1) :=
    h.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ioi 1) := by
    refine Integrable.mono' h1 aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy ↦ ?_)
    have hy1 : (1 : ℝ) < y := hy
    have h3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1.le
    rw [Real.norm_of_nonneg (by norm_num), div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  rw [integrableOn_const_iff] at h2
  simp at h2

end Euler.E254
