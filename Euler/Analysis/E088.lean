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
# Euler, E88: light is nowhere slowed to half (§ 115, p. 237)

Leonhard Euler, « Nova theoria lucis et colorum », Opuscula varii argumenti 1 (1746), pp. 169–244.

**What the page states.** The pulses of light run `647367344` feet in a second in the æther. In the
transparent body that refracts the most, « quia ratio sinus anguli incidentiæ ad sinum anguli
refracti semper minor est quam dupla », their speed is nowhere less than half of that. In § 100 the
transparent bodies are air, water, glass, crystal and diamond.

**What this file proves.** The two halves of the sentence say the same thing: in Euler's theory the
speeds are as the sines, so that the speed in the body is at least the half exactly when the ratio
is at most `2` (`half_iff`). For the diamond Newton has the ratio `100 : 41`, more than `2`
(`newton`), and with it the speed is about `265` million feet, less than the half, `324` million
(`speed`). A ray that enters a body with a ratio greater than `2` has there an angle below `30°`
(`refracted_lt`), in the diamond too (`diamond_refracted_lt`).

**Limits.** The ratio of the diamond is a measured number, taken from Newton's *Opticks* (Book II,
Part III, Prop. X); no proof can give it. Euler's conclusion in this section, that the pulses follow
each other in very great numbers, does not depend on the slip.
-/

namespace Euler.E088

open Real

/-- Feet that light runs in a second in the æther, by p. 237. -/
def aether : ℝ := 647367344

/-- Newton's ratio of the sines for the diamond. -/
noncomputable def diamond : ℝ := 100 / 41

/-- In Euler's theory the speed `v` in the body and `c` outside are as the sines: `c/v = m`. The
speed is at least the half of `c` exactly when `m ≤ 2`. -/
@[euler "E88, 237"]
theorem half_iff {c v m : ℝ} (hc : 0 < c) (hm : 0 < m) (h : c = m * v) : c / 2 ≤ v ↔ m ≤ 2 := by
  have hv : 0 < v := by
    rw [h] at hc
    exact pos_of_mul_pos_right hc hm.le
  rw [h]
  constructor
  · intro h1
    nlinarith
  · intro h1
    nlinarith

/-- **p. 237**: the ratio is not always less than `2`. -/
@[euler "E88, 237"]
theorem newton : 2 < diamond := by norm_num [diamond]

/-- **p. 237**: in the diamond the speed is less than the half of `647367344` feet. -/
@[euler "E88, 237"]
theorem speed {v : ℝ} (h : aether = diamond * v) :
    265420611 < v ∧ v < 265420612 ∧ v < aether / 2 := by
  have e : v = 41 / 100 * aether := by
    rw [h, diamond]
    ring
  rw [e]
  norm_num [aether]

/-- If the ratio of the sines is greater than `2`, the angle in the body is less than `30°`. -/
@[euler "E88, 237"]
theorem refracted_lt {m i r : ℝ} (hm : 2 < m) (hr0 : 0 ≤ r) (hr : r ≤ π / 2)
    (h : sin i = m * sin r) : r < π / 6 := by
  by_contra! h1
  have h2 : 1 / 2 ≤ sin r := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hr h1
  nlinarith [sin_le_one i]

/-- The same for the diamond. -/
@[euler "E88, 237"]
theorem diamond_refracted_lt {i r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ π / 2)
    (h : sin i = diamond * sin r) : r < π / 6 :=
  refracted_lt newton hr0 hr h

end Euler.E088
