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
# Euler, E586: sums of polygonal numbers and divisibility (§ 19, p. 14)

Leonhard Euler, « Considerationes super theoremate Fermatiano de resolutione numerorum in numeros
polygonales », Opuscula analytica 2 (1785), pp. 3–15.

**What the page states.** Let `[n]` be the number of ways in which `n` is a sum of `π` terms of
the series `0, α, β, γ, …`. From `n([n] + [n − α] + …) = (π + 1)(α[n − α] + β[n − β] + …)`
Euler concludes that `α[n − α] + β[n − β] + …` is always divisible by `n`, unless `π + 1` is, and
that `[n] + [n − α] + …` is always divisible by `π + 1`, unless `n` is.

**What this file proves.** For three triangular numbers and `n = 6` the equation holds, but the
first sum is `21`, not divisible by `6`, though `6` does not divide `4`; the second is `14`, not
divisible by `4`, though `4` does not divide `6` (`fails`). Both rules follow from the equation when
`n` and `π + 1` have no common factor (`first_rule`, `second_rule`).

**Limits.** The equation itself is not proved in general.
-/

namespace Euler.E586

/-- The number of ways in which `n` is a sum of three of the numbers `0, 1, 3, 6`, the order
counting; up to `9` these are all the triangular numbers that matter. -/
def ways (n : ℕ) : ℕ :=
  (([0, 1, 3, 6] ×ˢ [0, 1, 3, 6] ×ˢ [0, 1, 3, 6]).filter fun x => x.1 + x.2.1 + x.2.2 = n).length

/-- **p. 14, § 19**: triangular numbers, `π = 3`, `n = 6`. The equation holds and both rules fail.
-/
@[euler "E586, 14"]
theorem fails :
    6 * (ways 6 + ways 5 + ways 3 + ways 0) =
      (3 + 1) * (1 * ways 5 + 3 * ways 3 + 6 * ways 0) ∧
    1 * ways 5 + 3 * ways 3 + 6 * ways 0 = 21 ∧ ¬ 6 ∣ 21 ∧ ¬ 6 ∣ 3 + 1 ∧
    ways 6 + ways 5 + ways 3 + ways 0 = 14 ∧ ¬ 3 + 1 ∣ 14 ∧ ¬ 3 + 1 ∣ 6 := by
  decide +kernel

/-- **p. 14, § 19**, corrected: the first rule, for `n` prime to `π + 1`. -/
@[euler "E586, 14"]
theorem first_rule {n π S T : ℕ} (h : n * S = (π + 1) * T) (hc : n.Coprime (π + 1)) : n ∣ T :=
  hc.dvd_of_dvd_mul_left ⟨S, h.symm⟩

/-- **p. 14, § 19**, corrected: the second rule, for `n` prime to `π + 1`. -/
@[euler "E586, 14"]
theorem second_rule {n π S T : ℕ} (h : n * S = (π + 1) * T) (hc : n.Coprime (π + 1)) :
    π + 1 ∣ S :=
  hc.symm.dvd_of_dvd_mul_left ⟨T, h⟩

end Euler.E586
