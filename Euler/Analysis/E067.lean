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
# Euler, E67: the stars that never set (p. 29)

Leonhard Euler, « Beantwortung verschiedener Fragen über die Beschaffenheit, Bewegung und Würckung
der Cometen », Berlin 1744.

**What the page states.** A star or comet does not set when its declination is greater than the
height of the pole.

**What this file proves.** It does not set when its declination and the height of the pole make
together more than a right angle, and only then (`page_29`). At Berlin, where the pole is `52° 30'`
high, a declination of `40°` is enough (`berlin`).
-/

open Real

namespace Euler.E067

/-- **p. 29**: `φ` is the height of the pole, `δ` the declination and `t` the hour angle; the left
side is the sine of the height of the star. -/
@[euler "E67, 29"]
theorem page_29 {φ δ : ℝ} (h1 : 0 ≤ φ) (h2 : φ ≤ π / 2) (h3 : 0 ≤ δ) (h4 : δ ≤ π / 2) :
    (∀ t, 0 < sin φ * sin δ + cos φ * cos δ * cos t) ↔ π / 2 < φ + δ := by
  have c1 : 0 ≤ cos φ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h2
  have c2 : 0 ≤ cos δ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h4
  constructor
  · intro h
    by_contra h5
    have h6 := h π
    have h7 : 0 ≤ cos (φ + δ) :=
      cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (not_lt.1 h5)
    rw [cos_pi] at h6
    rw [cos_add] at h7
    linarith
  · intro h t
    have h7 : cos (φ + δ) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos])
    rw [cos_add] at h7
    nlinarith [mul_nonneg (mul_nonneg c1 c2) (by linarith [neg_one_le_cos t] : 0 ≤ 1 + cos t)]

/-- **p. 29**: at Berlin a star of the declination `40°` never sets. -/
@[euler "E67, 29"]
theorem berlin (t : ℝ) : 0 < sin (52.5 * π / 180) * sin (40 * π / 180) +
    cos (52.5 * π / 180) * cos (40 * π / 180) * cos t :=
  (page_29 (by positivity) (by linarith [pi_pos]) (by positivity) (by linarith [pi_pos])).2
    (by linarith [pi_pos]) t

end Euler.E067
