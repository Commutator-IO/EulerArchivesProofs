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
# Euler, E502: the height of a mountain (p. 146)

Leonhard Euler, « Sur l'effet de la réfraction dans les observations terrestres », Acta academiae
scientiarum imperialis Petropolitanae 1777: II (1780), pp. 129–158.

**What the page states.** With `θ = η − Φ` one has `DK = a − a sin θ/sin η + g cos η − s cot η`.
Euler puts `sin θ = sin η − Φ cos η`, and finds `DK = g cos η`.

**What this file proves.** There remains `a(1 − cos Φ)`, besides a term of the third order in `Φ`
(`page_146`). For the distance `s = 24000` toises, `Φ = s/a` and the radius `a = 3269297` it is `88`
toises (`mountain`), and it must be taken from the height.
-/

open Real

namespace Euler.E502

/-- **p. 146**: the interval `DK`. -/
@[euler "E502, 146"]
theorem page_146 {a s η Φ g : ℝ} (hη : sin η ≠ 0) :
    a - a * sin (η - Φ) / sin η + g * cos η - s * (cos η / sin η) =
      g * cos η + a * (1 - cos Φ) - (s - a * sin Φ) * (cos η / sin η) := by
  rw [sin_sub]
  field_simp
  ring

/-- **p. 146**: the term that is left out, for the mountain of the example. -/
@[euler "E502, 146"]
theorem mountain : |3269297 * (1 - cos (24000 / 3269297)) - 88| < 0.2 := by
  have h := cos_bound (x := 24000 / 3269297) (by rw [abs_of_nonneg] <;> norm_num)
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24000 / 3269297), abs_le] at h
  norm_num at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

end Euler.E502
