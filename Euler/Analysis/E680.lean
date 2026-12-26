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
# Euler, E680: the integral of a power (§ 6, p. 567)

Leonhard Euler, « De aequationibus differentialibus cuiuscunque gradus, quae denuo differentiatae
integrari possunt », Institutiones calculi integralis 4 (1794), pp. 564–577.

**What the page states.** `y = m(m − 1)²aa∫q^(2m − 2)dq + b`, that is
`y = ½m(m − 1)aaq^(2m − 1) + b`.

**What this file proves.** The coefficient is `m(m − 1)²/(2m − 1)` (`corrected`). For `m = 2` the
page has `1` in place of `2/3` (`printed_false`).
-/

namespace Euler.E680

/-- **p. 567, § 6**, corrected; here `m = k + 1`. -/
@[euler "E680, 567"]
theorem corrected (k : ℕ) (a b q : ℝ) :
    HasDerivAt (fun q ↦ (k + 1) * k ^ 2 / (2 * k + 1) * a ^ 2 * q ^ (2 * k + 1) + b)
      ((k + 1) * k ^ 2 * a ^ 2 * q ^ (2 * k)) q := by
  refine (((hasDerivAt_pow (2 * k + 1) q).const_mul _).add_const b).congr_deriv ?_
  have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **p. 567, § 6**: `m = 2`, `a = 1`, `b = 0`, `q = 1`. -/
@[euler "E680, 567"]
theorem printed_false :
    ¬ HasDerivAt (fun q : ℝ ↦ 2 * (2 - 1) / 2 * q ^ 3) (2 * (2 - 1) ^ 2 * 1 ^ 2) 1 := by
  intro h
  have h2 := h.unique ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (2 * (2 - 1) / 2))
  norm_num at h2

end Euler.E680
