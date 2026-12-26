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
# Euler, E649: a pendulum on a cylindrical axis at the end of its swing (§ 15, p. 153)

Leonhard Euler, « De motu oscillatorio penduli circa axem cylindricum plano horizontali incumbentem
», Nova Acta academiae scientiarum imperialis Petropolitanae 6 (1790), pp. 145–153.

**What the page states.** The pressure on the support is `Π = M(1 − aS sin Φ + aR cos Φ)`. At the
greatest excursion `Φ = ζ`, `R = 0` and `S = a sin ζ/(kk + aa + cc − 2ac cos ζ)`. Hence `Π/M = 1`.

**What this file proves.** With these values `Π/M = 1 − aa sin²ζ/(kk + aa + cc − 2ac cos ζ)`, which
is less than `1` (`page_153`).

**Limits.** The formula for the pressure is Euler's.
-/

open Real

namespace Euler.E649

/-- **§ 15, p. 153**: the pressure at the end of the swing. -/
@[euler "E649, 153"]
theorem page_153 {a c k ζ R S : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) (hζ : sin ζ ≠ 0) (hR : R = 0)
    (hS : S = a * sin ζ / (k ^ 2 + a ^ 2 + c ^ 2 - 2 * a * c * cos ζ)) :
    1 - a * S * sin ζ + a * R * cos ζ =
      1 - a ^ 2 * sin ζ ^ 2 / (k ^ 2 + a ^ 2 + c ^ 2 - 2 * a * c * cos ζ) ∧
    1 - a * S * sin ζ + a * R * cos ζ < 1 := by
  have hp : 0 < k ^ 2 + a ^ 2 + c ^ 2 - 2 * a * c * cos ζ := by
    have h1 : 0 < k ^ 2 := by positivity
    have h2 := sin_sq_add_cos_sq ζ
    nlinarith [sq_nonneg (a - c * cos ζ), sq_nonneg (c * sin ζ)]
  have e : 1 - a * S * sin ζ + a * R * cos ζ =
      1 - a ^ 2 * sin ζ ^ 2 / (k ^ 2 + a ^ 2 + c ^ 2 - 2 * a * c * cos ζ) := by
    rw [hS, hR]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 < a ^ 2 * sin ζ ^ 2 / (k ^ 2 + a ^ 2 + c ^ 2 - 2 * a * c * cos ζ) := by positivity
  linarith

end Euler.E649
