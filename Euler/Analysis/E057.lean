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
# Euler, E57: numbers of the prize memoir on the tides (§§ 38, 41, 66, pp. 266, 269, 292)

Leonhard Euler, « Inquisitio physica in causam fluxus ac refluxus maris », Pièces qui ont remporté
le prix de l'Académie royale des sciences en 1740 (Paris, 1741), pp. 235–350.

**What the pages state.** § 38: with `S = 227512`, `a = 20620` and a semidiameter of the Earth of
19695539 feet, `S/a³ = 0,5072` feet. § 41: at the perigee of the Moon, for a mean distance 60½ and
the eccentricity 550/10000, `S/a³ = L·104,44` feet; `88,94` at the mean distance, `75,74` at the
apogee. § 66: at the latitude 45°, `N = Mm/(4 − m²)`, `M` and `m` being the sine and the cosine of
23° 29′, is the sine of 6° 33′.

**What this file proves.** § 38: the number is 0,5111 (`sun`), not 0,5072 (`sun_printed`). § 41: it
is 105,39 (`perigee`), not 104,44 (`perigee_printed`), while the two others are right (`mean`,
`apogee`). § 66: `N` is greater than the sine of 6° 33′ (`quadrature`); the angle is about 6° 39′,
and 27 minutes of time instead of 26.

**Limits.** These three calculations, from the data of the pages. The errors are small and do not
touch the theory; the printed values are used in the pages that follow. -/

namespace Euler.E057

open Real

/-- `S/a³` for the Sun, in feet, is 0,5111. -/
@[euler "E57, 266"]
theorem sun : |(227512 : ℝ) / 20620 ^ 3 * 19695539 - 0.5111| < 0.00005 := by
  rw [abs_lt]
  constructor <;> norm_num

/-- It is not 0,5072. -/
@[euler "E57, 266"]
theorem sun_printed : (227512 : ℝ) / 20620 ^ 3 * 19695539 > 0.5072 + 0.003 := by
  norm_num

/-- `S/(La³)` for the Moon at its perigee is 105,39. -/
@[euler "E57, 269"]
theorem perigee : |(19695539 : ℝ) / (60.5 * (1 - 550 / 10000)) ^ 3 - 105.39| < 0.005 := by
  rw [abs_lt]
  constructor <;> norm_num

/-- It is not 104,44. -/
@[euler "E57, 269"]
theorem perigee_printed : (19695539 : ℝ) / (60.5 * (1 - 550 / 10000)) ^ 3 > 104.44 + 0.9 := by
  norm_num

/-- At the mean distance the printed value is right. -/
@[euler "E57, 269"]
theorem mean : |(19695539 : ℝ) / 60.5 ^ 3 - 88.94| < 0.005 := by
  rw [abs_lt]
  constructor <;> norm_num

/-- At the apogee too. -/
@[euler "E57, 269"]
theorem apogee : |(19695539 : ℝ) / (60.5 * (1 + 550 / 10000)) ^ 3 - 75.74| < 0.005 := by
  rw [abs_lt]
  constructor <;> norm_num

/-- § 66: `Mm/(4 − m²)` is greater than the sine of 6° 33′. -/
@[euler "E57, 292"]
theorem quadrature :
    let ω := (23 + 29 / 60) * (π / 180)
    sin ((6 + 33 / 60) * (π / 180)) < sin ω * cos ω / (4 - cos ω ^ 2) := by
  intro ω
  have h1 : 0.4098 < ω := by simp only [ω]; linarith [pi_gt_d4]
  have h2 : ω < 0.4099 := by simp only [ω]; linarith [pi_lt_d4]
  have h3 : sin ((6 + 33 / 60) * (π / 180)) < 0.11433 :=
    (sin_lt (by positivity)).trans (by linarith [pi_lt_d4])
  have hc : 0.9159 < cos ω := by nlinarith [one_sub_sq_div_two_le_cos (x := ω)]
  have hs : 0.396 < sin ω := by
    have hb := (abs_le.1 (sin_bound (x := ω) (by rw [abs_le]; constructor <;> linarith))).1
    rw [abs_of_pos (by linarith : 0 < ω)] at hb
    have a2 : ω ^ 2 < 0.16802 := by nlinarith
    have a3 : ω ^ 3 < 0.06888 := by nlinarith
    have a5 : ω ^ 5 < 0.1 := by
      rw [show ω ^ 5 = ω ^ 2 * ω ^ 3 by ring]
      nlinarith [pow_pos (by linarith : 0 < ω) 3]
    linarith
  have hc1 := cos_le_one ω
  refine h3.trans ?_
  rw [lt_div_iff₀ (by nlinarith)]
  nlinarith

end Euler.E057
