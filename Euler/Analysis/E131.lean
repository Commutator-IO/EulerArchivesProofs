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
# Euler, E131: a difference of two logarithms, and the transit of 1740 (§§ 99–103, pp. 217–221)

Leonhard Euler, « Emendatio tabularum astronomicarum per loca planetarum geocentrica », Commentarii
academiae scientiarum Petropolitanae 12 (1750), pp. 109–221.

**What the page states.** For the geocentric latitude of Mercury on the noon before the conjunction
of 1740 the logarithm `8,2580776` is to be subtracted from `15,7625437`; there remains `7,4044661`,
and the latitude is `8′ 44″`.

**What this file proves.** There remains `7,5044661` (`page_217`). The sine is thereby greater in
the ratio `10^(1/10)`, or `1,2589`, and the small angle nearly so: `8′ 44″`, or `524″`, becomes
`659″` or `660″`, that is `10′ 59″` (`latitude`).

**The transit (pp. 220–221).** Euler concludes that Mercury will not cross the sun at the
conjunction of April 1740. From his numbers the conclusion follows: the daily motion, the time of
the conjunction, the latitude `16′ 31″` and the least distance `16′ 11″` are right, but for the
printed `83″` that stands for `53″` (`page_220`, `page_221`). With the latitude put right, the least
distance is above `19′ 30″` (`corrected`). The transit did take place, on 2 May 1740 (new style).

**Limits.** The latitude of the conjunction is taken as Euler takes it, by proportion over the day;
the parallax at Obdorsk is his `8″`. That the transit took place is not proved here.
-/

namespace Euler.E131

/-- **§ 99, p. 217**: the subtraction. -/
@[euler "E131, 217"]
theorem page_217 : (15.7625437 - 8.2580776 : ℚ) = 7.5044661 ∧
    (7.5044661 - 7.4044661 : ℚ) = 1 / 10 := by
  norm_num

/-- **§ 99, p. 217**: the angle, in seconds. -/
@[euler "E131, 217"]
theorem latitude : 659 < 524 * (10 : ℝ) ^ (1 / 10 : ℝ) ∧ 524 * (10 : ℝ) ^ (1 / 10 : ℝ) < 660 := by
  have h : ((10 : ℝ) ^ (1 / 10 : ℝ)) ^ 10 = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have l : 1.2585 < (10 : ℝ) ^ (1 / 10 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
    rw [h]; norm_num
  have u : (10 : ℝ) ^ (1 / 10 : ℝ) < 1.2593 := by
    refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [h]; norm_num
  constructor <;> linarith

/-! ### The transit of 1740 (§§ 102–103, pp. 220–221)

Angles are in seconds of arc, times in hours. -/

/-- **§ 102, p. 220**: `13° 41′ 51″` less `11° 23′ 58″` is `2° 17′ 53″`, not the printed
`2° 17′ 83″`; less `49′ 21″` it leaves the daily motion `1° 28′ 32″`. By the rule of three Mercury
has receded by `49′ 21″` after `13ʰ 22′` and a fraction, in which time the latitude changes by
`7′ 47″` and a fraction, `13′ 59″` being its daily change; `8′ 44″` becomes `16′ 31″`, or `16′ 23″`
at Obdorsk. -/
@[euler "E131, 220"]
theorem page_220 : (49311 - 41038 : ℚ) = 2 * 3600 + 17 * 60 + 53 ∧
    (8273 - 2961 : ℚ) = 3600 + 28 * 60 + 32 ∧
    (13 * 60 + 22 : ℚ) < 24 * 60 * 2961 / 5312 ∧ (24 * 60 * 2961 / 5312 : ℚ) < 13 * 60 + 23 ∧
    (7 * 60 + 47 : ℚ) < 839 * 2961 / 5312 ∧ (839 * 2961 / 5312 : ℚ) < 7 * 60 + 48 ∧
    (8 * 60 + 44 + (7 * 60 + 47) : ℚ) = 16 * 60 + 31 ∧ (16 * 60 + 31 - 8 : ℚ) = 16 * 60 + 23 := by
  norm_num

/-- **§ 103, p. 221**: with the latitude `16′ 23″` at the conjunction, changing by `35″` an hour,
while Mercury moves away from the sun by `3′ 41″` an hour, the least distance of the centres is
`16′ 11″`, as printed: it is never below `970″`, and comes below `971″`. It is greater than `16′`,
the apparent semidiameter of the sun by the tables; so Mercury passes outside the sun. -/
@[euler "E131, 221"]
theorem page_221 : (16 * 60 : ℝ) < 970 ∧
    (∀ t : ℝ, (970 : ℝ) ^ 2 ≤ (983 - 35 * t) ^ 2 + (221 * t) ^ 2) ∧
    ∃ t : ℝ, (983 - 35 * t) ^ 2 + (221 * t) ^ 2 < (16 * 60 + 11) ^ 2 := by
  refine ⟨by norm_num, fun t ↦ ?_, 983 * 35 / 50066, by norm_num⟩
  nlinarith [sq_nonneg (t - 983 * 35 / 50066)]

/-- **§§ 100–103**, with the latitude `10′ 59″` (`latitude`) in place of `8′ 44″`: the daily change
is `16′ 14″`, the latitude at the conjunction lies between `20′ 1″` and `20′ 2″`, and at Obdorsk the
least distance of the centres is above `19′ 30″`. By Euler's own elements Mercury passes farther
outside the sun still. -/
@[euler "E131, 221"]
theorem corrected : (13 * 60 + 59 + (10 * 60 + 59 - (8 * 60 + 44)) : ℚ) = 16 * 60 + 14 ∧
    (20 * 60 + 1 : ℚ) < 659 + 974 * 2961 / 5312 ∧ (659 + 974 * 2961 / 5312 : ℚ) < 20 * 60 + 2 ∧
    ∀ t : ℝ, (19 * 60 + 30 : ℝ) ^ 2 ≤
      (659 + 974 * 2961 / 5312 - 8 - 974 / 24 * t) ^ 2 + (5312 / 24 * t) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun t ↦ ?_⟩
  nlinarith [sq_nonneg (t - (659 + 974 * 2961 / 5312 - 8) * (974 / 24) /
    ((974 / 24) ^ 2 + (5312 / 24) ^ 2))]

end Euler.E131
