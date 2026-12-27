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
# Euler, E425: a sign in the action of Venus on the Earth (§§ 32–35, pp. 447–451)

Leonhard Euler, « De perturbatione motus terrae ab actione Veneris oriunda », Novi commentarii
academiae scientiarum Petropolitanae 16 (1772), pp. 426–467.

**What the pages state.** `a = 1` and `b = 0,72340` are the distances of the Earth and of Venus from
the Sun, `p` the elongation, `t = p/m` with `m = 0,62549`, and `w` the distance of the two planets.
By § 32, `U = aa(a − b cos p)/w³` and `V = −aab sin p/w³`. The table of p. 451 gives the logarithms
of `V` and of `2V cos t + U sin t`. The latter has the sign `+` for all elongations from `5°` to
`75°`.

**What this file proves.** Up to `p = 30°` the sum `2V cos t + U sin t` is negative (`page_451`).
With the sign of `V` changed it is positive, as in the table (`changed`): the table does not follow
the formula of p. 447.

**Limits.** The six lines of the table from `5°` to `30°` are covered. What the slip does to the
tables of integrals and to the last table, by which the Earth is displaced, is not computed here.
-/

namespace Euler.E425

open Real

/-- The distance of Venus from the Sun, that of the Earth being 1 (p. 447, § 33). -/
noncomputable def b : ℝ := 0.72340

/-- The ratio of the elongation to the motion of the Earth (p. 447, § 33). -/
noncomputable def m : ℝ := 0.62549

/-- The distance of Venus from the Earth. -/
noncomputable def w (p : ℝ) : ℝ := √(1 - 2 * b * cos p + b ^ 2)

/-- **p. 447, § 32**. -/
noncomputable def U (p : ℝ) : ℝ := (1 - b * cos p) / w p ^ 3

/-- **p. 447, § 32**: `V`, with the sign `−`. -/
noncomputable def V (p : ℝ) : ℝ := -(b * sin p) / w p ^ 3

theorem w_pos (p : ℝ) : 0 < w p := by
  refine sqrt_pos.2 ?_
  rw [b]
  nlinarith [cos_le_one p]

/-- **p. 451, § 35**: for elongations up to `30°` the sum is negative; the table has `+`. -/
@[euler "E425, 451"]
theorem page_451 {p : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 6) :
    2 * V p * cos (p / m) + U p * sin (p / m) < 0 := by
  have hw := pow_pos (w_pos p) 3
  have e : 2 * V p * cos (p / m) + U p * sin (p / m) =
      ((1 - b * cos p) * sin (p / m) - 2 * b * sin p * cos (p / m)) / w p ^ 3 := by
    rw [V, U]
    ring
  rw [e]
  refine div_neg_of_neg_of_pos ?_ hw
  have hp : p < 0.5237 := by linarith [pi_lt_d4]
  have hs : p ^ 2 < 0.2743 := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = p / m := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht, m]; positivity
  have t1 : t ≤ 1.5988 * p := by
    rw [ht, m, div_le_iff₀ (by norm_num)]
    linarith
  rw [← ht, b]
  have c1 : 0.64 < 1 - t ^ 2 / 2 := by nlinarith
  have a1 := sin_le t0.le
  have a2 := one_sub_sq_div_two_le_cos (x := t)
  have a3 := one_sub_sq_div_two_le_cos (x := p)
  have a4 : 0.95 * p ≤ sin p := by nlinarith [sin_gt_sub_cube h0]
  have a5 : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 (by nlinarith [pi_gt_three])
  have b1 : (1 - 0.72340 * cos p) * sin t ≤ 0.3759 * (1.5988 * p) :=
    mul_le_mul (by linarith) (a1.trans t1) a5.le (by norm_num)
  have b2 : 0.95 * p * 0.64 ≤ sin p * cos t :=
    mul_le_mul a4 (by linarith) (by norm_num) (by linarith)
  linarith

/-- **p. 451, § 35**: with the sign of `V` changed the sum is positive, as the table has it. -/
@[euler "E425, 451"]
theorem changed {p : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 6) :
    0 < 2 * -V p * cos (p / m) + U p * sin (p / m) := by
  have hw := pow_pos (w_pos p) 3
  have t0 : 0 < p / m := by rw [m]; positivity
  have t1 : p / m ≤ π / 2 - π / 6 := by
    rw [m, div_le_iff₀ (by norm_num)]
    linarith [pi_pos]
  have s1 := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have s2 := sin_pos_of_pos_of_lt_pi t0 (by linarith [pi_pos])
  have s3 := cos_pos_of_mem_Ioo (x := p / m) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hU : 0 < U p := div_pos (by rw [b]; linarith [cos_le_one p]) hw
  have hV : 0 < -V p := by
    rw [V, neg_div, neg_neg, b]
    positivity
  positivity

end Euler.E425
