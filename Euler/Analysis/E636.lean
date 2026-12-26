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
# Euler, E636: a product of two tangents (§ 28, p. 43)

Leonhard Euler, « De multiplicatione angulorum per factores expedienda », Nova Acta academiae
scientiarum Petropolitanae 5 (1789), pp. 27–51.

**What the page states.** `ϱ` being a right angle, a product of tangents is `1`; its first case is
`tan (ϱ + Φ) tan (ϱ − Φ) = 1`.

**What this file proves.** This product is `−cot² Φ` (`page_43`), and is never `1`
(`never_one`). The next case, `tan (½ϱ + Φ) tan (½ϱ − Φ) = 1`, is right (`second_case`).
-/

open Real

namespace Euler.E636

/-- **p. 43, § 28**: the case `i = 1`. -/
@[euler "E636, 43"]
theorem page_43 (φ : ℝ) : tan (π / 2 + φ) * tan (π / 2 - φ) = -(tan φ)⁻¹ ^ 2 := by
  rw [tan_pi_div_two_sub, show π / 2 + φ = π / 2 - -φ by ring, tan_pi_div_two_sub, tan_neg,
    inv_neg]
  ring

/-- **p. 43, § 28**: the product is never `1`. -/
@[euler "E636, 43"]
theorem never_one (φ : ℝ) : tan (π / 2 + φ) * tan (π / 2 - φ) ≠ 1 := by
  rw [page_43]
  nlinarith [sq_nonneg (tan φ)⁻¹]

/-- **p. 43, § 28**: the case `i = 2`, when both tangents are finite and not `0`. -/
@[euler "E636, 43"]
theorem second_case {φ : ℝ} (h : tan (π / 4 + φ) ≠ 0) :
    tan (π / 4 + φ) * tan (π / 4 - φ) = 1 := by
  rw [show π / 4 - φ = π / 2 - (π / 4 + φ) by ring, tan_pi_div_two_sub, mul_inv_cancel₀ h]

end Euler.E636
