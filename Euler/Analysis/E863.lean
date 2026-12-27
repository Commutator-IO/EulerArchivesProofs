/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-! # Euler and Johann Bernoulli, E863: the ball shot upwards, and a scale (letters 2 and 10, pp.
352, 385)

« Der Briefwechsel zwischen Leonhard Euler und Johann I Bernoulli », Bibliotheca Mathematica, 3.
Folge, 4 (1903), pp. 344–388.

**What the pages state.** In a postscript of 9 January 1728 Johann Bernoulli writes that his son
Daniel believes that a ball shot upwards in the air with an infinite velocity takes only a finite
time to rise, « sed fallitur », for he finds this time infinite. On p. 385 Euler gives the twelve
tones of an octave, the divisors of `2ⁿ·3³·5²`, as
`480, 512, 540, 576, 600, 620, 675, 720, 768, 800, 864, 900`.

**What this file proves.** For a resistance as the square of the velocity Daniel Bernoulli is
right: the time of rising is `(c/g) arctang (V/c)`, always less than `πc/2g`, for every initial
velocity `V` (`time_of_rise`). It is the height, `(c²/2g) log (1 + V²/c²)`, that grows without
limit (`height_of_rise`, `height_unbounded`). In the scale, `620` should be `640`; the eleven other
numbers are right (`scale`).

**Limits.** The postscript does not name the law of resistance; the square of the velocity is the
law of nos. 6–8 of the same letter. `c` is the greatest velocity of the falling ball.

**Already known.** The literature was not searched.
-/

namespace Euler.E863

open Real Filter

/-- The time `T` of rising: `v` is the velocity, with `v' = −g (1 + v²/c²)`, `v 0 = V`, `v T = 0`.
-/
@[euler "E863, 352"]
theorem time_of_rise (g c V T : ℝ) (hg : 0 < g) (hc : 0 < c) (hT : 0 ≤ T) (v : ℝ → ℝ)
    (hv : ∀ t ∈ Set.Icc 0 T, HasDerivAt v (-g * (1 + v t ^ 2 / c ^ 2)) t) (h0 : v 0 = V)
    (h1 : v T = 0) : T = c / g * arctan (V / c) ∧ T < π * c / (2 * g) := by
  have hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ c / g * arctan (v s / c) + s) 0 t := by
    intro t ht
    refine ((((hv t ht).div_const c).arctan.const_mul (c / g)).add
      (hasDerivAt_id t)).congr_deriv ?_
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) T (Set.right_mem_Icc.2 hT)
  simp only [h0, h1, zero_div, arctan_zero, mul_zero, add_zero, zero_add] at h
  refine ⟨h, ?_⟩
  rw [h, show π * c / (2 * g) = c / g * (π / 2) by field_simp]
  exact mul_lt_mul_of_pos_left (arctan_lt_pi_div_two _) (by positivity)

/-- The height reached. -/
@[euler "E863, 352"]
theorem height_of_rise (g c V T : ℝ) (hg : 0 < g) (hc : 0 < c) (hT : 0 ≤ T) (v x : ℝ → ℝ)
    (hv : ∀ t ∈ Set.Icc 0 T, HasDerivAt v (-g * (1 + v t ^ 2 / c ^ 2)) t)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (v t) t) (h0 : v 0 = V) (h1 : v T = 0) :
    x T - x 0 = c ^ 2 / (2 * g) * log (1 + V ^ 2 / c ^ 2) := by
  have hd : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ x s + c ^ 2 / (2 * g) * log (1 + v s ^ 2 / c ^ 2)) 0 t := by
    intro t ht
    have hp : 1 + v t ^ 2 / c ^ 2 ≠ 0 := by positivity
    refine ((hx t ht).add (((((hv t ht).pow 2).div_const (c ^ 2)).const_add 1).log
      hp |>.const_mul (c ^ 2 / (2 * g)))).congr_deriv ?_
    simp only [Pi.pow_apply]
    generalize v t = u at *
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) T (Set.right_mem_Icc.2 hT)
  simp only [h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    log_one, mul_zero] at h
  linarith

/-- The height is as great as one wishes if the initial velocity is great enough. -/
@[euler "E863, 352"]
theorem height_unbounded (g c : ℝ) (hg : 0 < g) (hc : 0 < c) :
    Tendsto (fun V : ℝ ↦ c ^ 2 / (2 * g) * log (1 + V ^ 2 / c ^ 2)) atTop atTop := by
  refine Tendsto.const_mul_atTop (by positivity) (tendsto_log_atTop.comp ?_)
  exact tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity))

/-- The divisors of `2ⁿ·3³·5²` from `480` to `960`, the last excluded, for `n ≥ 9`. -/
@[euler "E863, 385"]
theorem scale (n : ℕ) (hn : 9 ≤ n) (d : ℕ) :
    (d ∣ 2 ^ n * 3 ^ 3 * 5 ^ 2 ∧ 480 ≤ d ∧ d < 960) ↔
      d ∈ ({480, 512, 540, 576, 600, 640, 675, 720, 768, 800, 864, 900} : Finset ℕ) := by
  have key : ∀ d < 960, (d ∣ 2 ^ 9 * 675 ∧ 480 ≤ d) ↔
      d ∈ ({480, 512, 540, 576, 600, 640, 675, 720, 768, 800, 864, 900} : Finset ℕ) := by
    decide +kernel
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine (key d h3).1 ⟨?_, h2⟩
    rw [mul_assoc] at h1
    obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 h1
    obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb (by norm_num)
    have hk : 2 ^ k < 2 ^ 10 := by nlinarith
    have hk := (Nat.pow_lt_pow_iff_right one_lt_two).1 hk
    exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) hb
  · intro h
    have h3 : d < 960 := by
      revert d
      decide
    obtain ⟨h1, h2⟩ := (key d h3).2 h
    refine ⟨h1.trans ?_, h2, h3⟩
    rw [mul_assoc]
    exact mul_dvd_mul (pow_dvd_pow 2 hn) (by norm_num)

end Euler.E863
