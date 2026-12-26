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
# Euler, E507: the power `x^(1/n)` against the logarithm (§ 9, pp. 105–106)

Leonhard Euler, « De infinities infinitis gradibus tam infinite magnorum quam infinite parvorum »,
Acta academiae scientiarum Petropolitanae 1778: I (1780), pp. 102–118.

**What the pages state.** `v = x^(1/n)/lx` is infinite with `x`. For `v` has also the value
`n x^(1/n)/(lx)²`, and `vv` divided by it gives `v = n x^(1/n)`.

**What this file proves.** The quotient is `x^(1/n)/n` (`quotient`). The conclusion is right for
every whole `n` (`infinite`).
-/

open Filter Topology

namespace Euler.E507

/-- **p. 106**: the division, `X` being `x^(1/n)` and `L` the logarithm of `x`. -/
@[euler "E507, 105"]
theorem quotient {X L n : ℝ} (hX : X ≠ 0) (hL : L ≠ 0) (hn : n ≠ 0) :
    (X / L) ^ 2 / (n * X / L ^ 2) = X / n := by
  field_simp

/-- **p. 105, § 9**: the statement itself. -/
@[euler "E507, 105"]
theorem infinite {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ ↦ x ^ (1 / (n : ℝ)) / Real.log x) atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / (n : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)
  refine h.inv_tendsto_nhdsGT_zero.congr fun x ↦ ?_
  simp

end Euler.E507
