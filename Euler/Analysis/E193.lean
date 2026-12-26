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
# Euler, E193: the apogee of an oblong Moon (§§ 36–38, pp. 251–252)

Leonhard Euler, « De perturbatione motus planetarum ab eorum figura non sphaerica oriunda », Novi
Comment. Acad. Petrop. 3 (1750/1), 1753, pp. 235–253.

**What the pages state.** The Moon is taken as two globes at the distances `a` and `b` from their
centre of gravity, on a rod that always points to the Earth; `h` is the mean distance. In an orbit
that is nearly a circle the mean motion is to that of the apogee as `1` to `1 − (1 − 3ab/hh)²`,
that is as `1` to `6ab/hh`. § 38: with `ab = 2.60568` and `a = b`, `a` would be `1¼`.

**What this file proves.** The force towards the Earth is as `1/zz + 3ab/z⁴`. With it the small
oscillations about the circle, of which the period is that of the anomaly, are as `cos νf`, `f`
being the angle described, with `νν = (1 − 3k)/(1 + 3k)` and `k = ab/hh` (`linear_orbit`). So the
motion of the apogee is `1 − ν` of the mean one, and for small `k` this is as `3k` (`apogee`), half
of Euler's `6k` (`apogee_euler`). In § 38 the square root of `2.60568` is between `1.61` and `1.62`
(`section_38`).

**Limits.** The force and the equation of the orbits, `u'' + u = (1 + 3ab uu)/LL` for `u = 1/z`,
are taken as given, and the orbit is studied by its linear equation about the circle. -/

namespace Euler.E193

open Real Filter Topology

/-- The right side of the equation of the orbits for `u = 1/z`; the constant `LL` is chosen so that
the circle `z = h` is an orbit. -/
noncomputable def rhs (c h u : ℝ) : ℝ := (1 + 3 * c * u ^ 2) / (h * (1 + 3 * c / h ^ 2))

/-- The number of oscillations of the distance in one revolution, for `k = ab/hh`. -/
noncomputable def ν (k : ℝ) : ℝ := √((1 - 3 * k) / (1 + 3 * k))

/-- The circle `u = 1/h` is an orbit, and `cos νf` satisfies the linear equation about it,
`w'' + w = (d rhs/du) w`. Here `c` stands for `ab`. -/
@[euler "E193, 251"]
theorem linear_orbit {c h : ℝ} (hh : 0 < h) (h0 : 0 ≤ c) (hc : 3 * (c / h ^ 2) < 1) :
    rhs c h (1 / h) = 1 / h ∧ ∃ ρ, HasDerivAt (rhs c h) ρ (1 / h) ∧
      ∀ f, HasDerivAt (fun f ↦ cos (ν (c / h ^ 2) * f))
          (-ν (c / h ^ 2) * sin (ν (c / h ^ 2) * f)) f ∧
        HasDerivAt (fun f ↦ -ν (c / h ^ 2) * sin (ν (c / h ^ 2) * f))
          (ρ * cos (ν (c / h ^ 2) * f) - cos (ν (c / h ^ 2) * f)) f := by
  have h1 : 0 < 1 + 3 * c / h ^ 2 := by positivity
  have h1' : h ^ 2 + 3 * c ≠ 0 := by positivity
  have h2 : ν (c / h ^ 2) ^ 2 = (1 - 3 * (c / h ^ 2)) / (1 + 3 * (c / h ^ 2)) :=
    sq_sqrt (div_nonneg (by linarith) (by positivity))
  refine ⟨?_, _, ((((hasDerivAt_pow 2 (1 / h)).const_mul (3 * c)).const_add 1).div_const _),
    fun f ↦ ⟨?_, ?_⟩⟩
  · rw [rhs]
    field_simp
  · have := ((hasDerivAt_id f).const_mul (ν (c / h ^ 2))).cos
    refine this.congr_deriv ?_
    simp only [id]
    ring
  · have := ((hasDerivAt_id f).const_mul (ν (c / h ^ 2))).sin.const_mul (-ν (c / h ^ 2))
    refine this.congr_deriv ?_
    simp only [id]
    have e : 3 * c * (((2 : ℕ) : ℝ) * (1 / h) ^ (2 - 1)) / (h * (1 + 3 * c / h ^ 2)) =
        1 - ν (c / h ^ 2) ^ 2 := by
      rw [h2]
      norm_num
      field_simp
      ring
    rw [e]
    ring

/-- **§ 36, put right**: the motion of the apogee, `1 − ν` of the mean one, is as `3ab/hh`. -/
@[euler "E193, 251"]
theorem apogee : HasDerivAt (fun k ↦ 1 - ν k) 3 0 := by
  have h1 : HasDerivAt (fun k : ℝ ↦ (1 - 3 * k) / (1 + 3 * k)) (-6) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul 3).const_sub 1).div
      (((hasDerivAt_id (0 : ℝ)).const_mul 3).const_add 1) (by norm_num)).congr_deriv ?_
    norm_num
  refine ((h1.sqrt (by norm_num)).const_sub 1).congr_deriv ?_
  norm_num

/-- **§ 36**: Euler's value is as `6ab/hh`. -/
@[euler "E193, 251"]
theorem apogee_euler : HasDerivAt (fun k : ℝ ↦ 1 - (1 - 3 * k) ^ 2) 6 0 := by
  refine (((((hasDerivAt_id (0 : ℝ)).const_mul 3).const_sub 1).pow 2).const_sub 1).congr_deriv ?_
  norm_num

/-- **§ 38**: the square root of `2.60568` is not `1¼`. -/
@[euler "E193, 252"]
theorem section_38 : 1.61 < √2.60568 ∧ √2.60568 < 1.62 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

end Euler.E193
