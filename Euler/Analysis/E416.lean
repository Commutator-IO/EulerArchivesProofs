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
# Euler, E416: the changes a comet makes in the orbit of the Earth (§§ 41–43)

« Meditationes in quæstionem utrum motus medius planetarum semper maneat æque velox, an successu
temporis quampiam mutationem patiatur? & quæ sit ejus causa? », Recueil des pièces qui ont remporté
les prix de l'Académie royale des sciences 8 (1771), pp. 1–44. The lists give the work to Leonhard
Euler; the plate is signed by his son Charles.

**What the pages state.** The mass of the comet is `m` times that of the Earth, and `n = m/200000`.
The semi-axis `100000` grows by `690000n = 69m/20`, the semi-parameter, « 97144 » before, by
`700000n = 7m/2`. The excentricity `0,0169` becomes `0,0169 − 0,000044m` (§ 41). The year grows in
the ratio of `1` to `1 + 207m/4000000`, by `27m` minutes (§ 42). Two angles change by `950000n″`,
said to be `47½m″` (§ 43).

**What this file proves.** With the semi-axis `100000` and the excentricity `0,0169` the
semi-parameter is `99971,44`; the one printed belongs to an excentricity ten times as great,
`0,169` (`semi_parameter`). The rate of change of the excentricity is `−0,000015m`
(`excentricity`); that of the author comes from the printed number (`excentricity_printed`). The
increase of the year is right (`year`). `950000n` is `4¾m`, ten times less than printed
(`tenfold`).

**Limits.** The changes of the semi-axis and of the semi-parameter are taken from the paper.
-/

namespace Euler.E416

open Real

/-- § 41. The semi-parameter of the orbit, and the excentricity that goes with the number printed.
-/
@[euler "E416, 32"]
theorem semi_parameter : |100000 * (1 - 0.0169 ^ 2) - (99971.44 : ℝ)| < 0.01 ∧
    |√(1 - 97144 / 100000) - 0.169| < 0.0001 := by
  refine ⟨by norm_num [abs_lt], ?_⟩
  rw [abs_lt]
  constructor
  · have h : (0.1689 : ℝ) < √(1 - 97144 / 100000) := lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · have h : √(1 - 97144 / 100000) < (0.1691 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

/-- The rate of the excentricity `√(1 − p/r)` as the mass `m` grows from nought, for a semi-axis
`100000 + 69m/20` and a semi-parameter `p + 7m/2`. -/
theorem hasDerivAt_excentricity {p : ℝ} (hp : p < 100000) :
    HasDerivAt (fun m : ℝ ↦ √(1 - (p + 7 / 2 * m) / (100000 + 69 / 20 * m)))
      (-((7 / 2 * 100000 - p * (69 / 20)) / 100000 ^ 2) / (2 * √(1 - p / 100000))) 0 := by
  have h1 : HasDerivAt (fun m : ℝ ↦ p + 7 / 2 * m) (7 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (7 / 2)).const_add p
  have h2 : HasDerivAt (fun m : ℝ ↦ 100000 + 69 / 20 * m) (69 / 20) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (69 / 20)).const_add 100000
  have h3 : 1 - (p + 7 / 2 * 0) / (100000 + 69 / 20 * 0) ≠ 0 := by
    have : p / 100000 < 1 := (div_lt_one (by norm_num)).2 hp
    norm_num
    linarith
  have h := ((h1.div h2 (by norm_num)).const_sub 1).sqrt h3
  simpa using h

/-- § 41. The excentricity `0,0169` diminishes at the rate `0,000015m`, not `0,000044m`. -/
@[euler "E416, 32"]
theorem excentricity : ∃ v : ℝ, HasDerivAt
    (fun m : ℝ ↦ √(1 - (100000 * (1 - 0.0169 ^ 2) + 7 / 2 * m) / (100000 + 69 / 20 * m))) v 0 ∧
      |v + 0.000015| < 0.000001 := by
  refine ⟨_, hasDerivAt_excentricity (by norm_num), ?_⟩
  rw [show (1 : ℝ) - 100000 * (1 - 0.0169 ^ 2) / 100000 = 0.0169 ^ 2 by norm_num,
    sqrt_sq (by norm_num)]
  norm_num [abs_lt]

/-- § 41. The author's `0,000044` is what the semi-parameter `97144` gives, if the excentricity in
the denominator is left at `0,0169`. -/
@[euler "E416, 32"]
theorem excentricity_printed :
    |((7 / 2 * 100000 - 97144 * (69 / 20)) / 100000 ^ 2 / (2 * 0.0169) : ℝ) - 0.000044| <
      0.000001 := by
  norm_num [abs_lt]

/-- § 42. The year of `525949` minutes grows by `27m` minutes. -/
@[euler "E416, 33"]
theorem year : (365 * 24 + 5) * 60 + 49 = 525949 ∧ (3 / 2 * (69 / 2000000) : ℝ) = 207 / 4000000 ∧
    |(525949 * (207 / 4000000) : ℝ) - 27| < 1 / 4 := by
  norm_num [abs_lt]

/-- § 43. With `n = m/200000`, `950000n` is `4¾m`, and not `47½m` unless there is no comet. -/
@[euler "E416, 33"]
theorem tenfold (m : ℝ) : 950000 * (m / 200000) = (4 + 3 / 4) * m ∧
    (950000 * (m / 200000) = (47 + 1 / 2) * m ↔ m = 0) := by
  refine ⟨by ring, fun h ↦ by linarith, fun h ↦ by simp [h]⟩

end Euler.E416
