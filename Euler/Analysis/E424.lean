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
# Euler, E424: a pulse of density in a hyperbolic tube (§§ 101–106, 115)

Leonhard Euler, « Sectio quarta de motu aeris in tubis », Novi Commentarii academiae scientiarum
Petropolitanae 16 (1771), printed 1772, pp. 281–425.

**What the pages state.** In a tube whose section at the distance `S` from a point `I` is `ff/SS`,
let `Ss = v` be the small displacement of the air which was at `S`, and `1 + l` its density, that of
the air at rest being `1` (`l` is small). In § 101 Euler gives the motion by two arbitrary
functions. In § 106 he expresses it by the « scale of densities » `SQ = σ(S) = l₀(S)/SS`,
where `l₀` is the density at the
beginning. For air which starts from rest his density after the time `t` is, with `T = S + ct` and
`t = S - ct` for the two points of the axis,
`l = ½ SS (σ(S + ct) + σ(S - ct))`.

**What this file proves.** Here `W = v - SS ∫ l₀/SS` is the displacement from the state of rest.

* `isMotion`: the density of the motion which starts from rest with the density `l₀ = SS σ` is
  `½ S ((S+ct) σ(S+ct) + (S-ct) σ(S-ct)) - ½ ct ∫ σ`, the integral from `S - ct` to `S + ct`;
* `density_sub_euler`: Euler's formula differs from it by
  `½ ct (S (σ(S-ct) - σ(S+ct)) + ∫ σ)`; he had kept the distance `S` for the ordinates at the
  points `S ± ct`, where the distances `S ± ct` are required;
* `euler_not_motion`: for `σ = 1` no motion from rest has the density of Euler's formula;
* `pulse`, `euler_pulse`: when a pulse of no total area `∫ σ` has come from `S + ct` to `S`, its
  density is `½ S/(S + ct)` times what it was; Euler's formula has the square of the ratio.


**The tube open at both ends (§ 120, p. 395).** The motion is said to come back after the time that
belongs to a cylinder of the same length. None of the simple oscillations of the hyperbolic tube has
a tone of the cylinder (`page_395`).

**Limits.** The formula is shown to give a motion; that this motion is the only one is not proved.
The ends of the tube, and the motions with an initial
velocity (where Euler's formula is right), are not treated.
-/

open MeasureTheory
namespace Euler.E424

/-- A small motion of the air in a tube of section `ff/SS`, for the distances `S > 0`: `W S t` is
the displacement from the state of rest, `l S t` the excess of the density. The density comes from
the displacement (the air which filled a slice fills it still), and the acceleration from the change
of the density along the tube. -/
structure IsMotion (c : ℝ) (W l : ℝ → ℝ → ℝ) : Prop where
  density : ∀ S t, 0 < S → HasDerivAt (fun x => W x t) (2 * W S t / S - l S t) S
  force : ∃ u l' : ℝ → ℝ → ℝ, ∀ S t, 0 < S → HasDerivAt (fun x => l x t) (l' S t) S ∧
    HasDerivAt (fun τ => W S τ) (u S t) t ∧ HasDerivAt (fun τ => u S τ) (-c ^ 2 * l' S t) t
  rest : ∀ S, 0 < S → HasDerivAt (fun τ => W S τ) 0 0

/-- The area of the scale of densities. -/
noncomputable def area (σ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, σ y

/-- The displacement from the state of rest. -/
noncomputable def disp (c : ℝ) (σ : ℝ → ℝ) (S t : ℝ) : ℝ :=
  -(S * ((S + c * t) * area σ (S + c * t) + (S - c * t) * area σ (S - c * t))) / 2

/-- The density, by the correct formula. -/
noncomputable def density (c : ℝ) (σ : ℝ → ℝ) (S t : ℝ) : ℝ :=
  S * ((S + c * t) * σ (S + c * t) + (S - c * t) * σ (S - c * t)) / 2 -
    c * t * (area σ (S + c * t) - area σ (S - c * t)) / 2

/-- The density, by Euler's formula of § 106. -/
noncomputable def eulerDensity (c : ℝ) (σ : ℝ → ℝ) (S t : ℝ) : ℝ :=
  S ^ 2 * (σ (S + c * t) + σ (S - c * t)) / 2

variable {c : ℝ} {σ : ℝ → ℝ}

theorem hasDerivAt_area (hσ : Continuous σ) (x : ℝ) : HasDerivAt (area σ) (σ x) x :=
  intervalIntegral.integral_hasDerivAt_right (hσ.intervalIntegrable _ _)
    hσ.stronglyMeasurable.stronglyMeasurableAtFilter hσ.continuousAt

theorem area_sub (hσ : Continuous σ) (a b : ℝ) : area σ b - area σ a = ∫ y in a..b, σ y :=
  intervalIntegral.integral_interval_sub_left (hσ.intervalIntegrable _ _)
    (hσ.intervalIntegrable _ _)

theorem density_zero (S : ℝ) : density c σ S 0 = S ^ 2 * σ S := by
  simp [density]; ring

theorem euler_zero (S : ℝ) : eulerDensity c σ S 0 = S ^ 2 * σ S := by
  simp [eulerDensity]; ring

/-- The correct formula gives a motion, which starts from rest. -/
@[euler "E424, 383"]
theorem isMotion {σ' : ℝ → ℝ} (h : ∀ x, HasDerivAt σ (σ' x) x) :
    IsMotion c (disp c σ) (density c σ) := by
  have hσ : Continuous σ := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have hA := hasDerivAt_area hσ
  have p1 (S t : ℝ) : HasDerivAt (fun x => x + c * t) 1 S := (hasDerivAt_id S).add_const _
  have m1 (S t : ℝ) : HasDerivAt (fun x => x - c * t) 1 S := (hasDerivAt_id S).sub_const _
  have p2 (S t : ℝ) : HasDerivAt (fun τ => S + c * τ) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add S
  have m2 (S t : ℝ) : HasDerivAt (fun τ => S - c * τ) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub S
  have hu (S t : ℝ) : HasDerivAt (fun τ => disp c σ S τ)
      (-(c * S * (area σ (S + c * t) + (S + c * t) * σ (S + c * t) -
        area σ (S - c * t) - (S - c * t) * σ (S - c * t))) / 2) t := by
    have a := (p2 S t).mul ((hA (S + c * t)).comp t (p2 S t))
    have b := (m2 S t).mul ((hA (S - c * t)).comp t (m2 S t))
    exact ((((a.add b).const_mul S).neg.div_const 2).congr_deriv (by
      simp only [Function.comp_apply]; ring))
  refine ⟨fun S t hS => ?_, ⟨fun S t => -(c * S * (area σ (S + c * t) +
        (S + c * t) * σ (S + c * t) - area σ (S - c * t) - (S - c * t) * σ (S - c * t))) / 2,
      fun S t => S * (2 * σ (S + c * t) + (S + c * t) * σ' (S + c * t) + 2 * σ (S - c * t) +
        (S - c * t) * σ' (S - c * t)) / 2, fun S t _ => ⟨?_, hu S t, ?_⟩⟩, fun S _ => ?_⟩
  · have a := (p1 S t).mul ((hA (S + c * t)).comp S (p1 S t))
    have b := (m1 S t).mul ((hA (S - c * t)).comp S (m1 S t))
    refine (((hasDerivAt_id S).mul (a.add b)).neg.div_const 2).congr_deriv ?_
    have := hS.ne'
    simp only [Function.comp_apply, disp, density, id, Pi.add_apply, Pi.mul_apply]
    field_simp
    ring
  · have a := (p1 S t).mul ((h (S + c * t)).comp S (p1 S t))
    have b := (m1 S t).mul ((h (S - c * t)).comp S (m1 S t))
    have d := ((hA (S + c * t)).comp S (p1 S t)).sub ((hA (S - c * t)).comp S (m1 S t))
    refine ((((hasDerivAt_id S).mul (a.add b)).div_const 2).sub
      ((d.const_mul (c * t)).div_const 2)).congr_deriv ?_
    simp only [Function.comp_apply, id, Pi.add_apply, Pi.mul_apply]
    ring
  · have a := (p2 S t).mul ((h (S + c * t)).comp t (p2 S t))
    have b := (m2 S t).mul ((h (S - c * t)).comp t (m2 S t))
    have d := (((hA (S + c * t)).comp t (p2 S t)).add a).sub ((hA (S - c * t)).comp t (m2 S t))
    refine (((d.sub b).const_mul (c * S)).neg.div_const 2).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  · exact (hu S 0).congr_deriv (by simp)

/-- What Euler's formula lacks. -/
@[euler "E424, 383"]
theorem density_sub_euler (hσ : Continuous σ) (S t : ℝ) :
    eulerDensity c σ S t - density c σ S t = c * t * (S * (σ (S - c * t) - σ (S + c * t)) +
      ∫ y in (S - c * t)..(S + c * t), σ y) / 2 := by
  rw [← area_sub hσ]; simp only [eulerDensity, density]; ring

/-- No motion from rest keeps the density `SS`, unless nothing is propagated. -/
theorem eq_zero_of_density {W l : ℝ → ℝ → ℝ} (hW : IsMotion c W l)
    (hl : ∀ S t, 0 < S → l S t = S ^ 2) :
    c = 0 := by
  obtain ⟨u, l', h⟩ := hW.force
  have hl' (S t : ℝ) (hS : 0 < S) : l' S t = 2 * S := by
    have e : (fun x => l x t) =ᶠ[nhds S] fun x => x ^ 2 := by
      filter_upwards [lt_mem_nhds hS] with x hx using hl x t hx
    have := (h S t hS).1.unique (((hasDerivAt_pow 2 S)).congr_of_eventuallyEq e)
    simpa using this
  have hu (S t : ℝ) (hS : 0 < S) : u S t = -(2 * c ^ 2 * S * t) := by
    have k : ∀ τ, HasDerivAt (fun τ => u S τ + 2 * c ^ 2 * S * τ) 0 τ := fun τ => by
      refine ((h S τ hS).2.2.add ((hasDerivAt_id τ).const_mul (2 * c ^ 2 * S))).congr_deriv ?_
      rw [hl' S τ hS]; ring
    have := is_const_of_deriv_eq_zero (fun τ => (k τ).differentiableAt) (fun τ => (k τ).deriv) t 0
    have h0 : u S 0 = 0 := (h S 0 hS).2.1.unique (hW.rest S hS)
    simp only [h0, mul_zero, add_zero] at this
    linarith
  have hWt (S t : ℝ) (hS : 0 < S) : W S t = W S 0 - c ^ 2 * S * t ^ 2 := by
    have k : ∀ τ, HasDerivAt (fun τ => W S τ + c ^ 2 * S * τ ^ 2) 0 τ := fun τ => by
      refine ((h S τ hS).2.1.add ((hasDerivAt_pow 2 τ).const_mul (c ^ 2 * S))).congr_deriv ?_
      rw [hu S τ hS]; push_cast; ring
    have := is_const_of_deriv_eq_zero (fun τ => (k τ).differentiableAt) (fun τ => (k τ).deriv) t 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    linarith
  have e : (fun x => W x 1) =ᶠ[nhds 1] fun x => W x 0 - c ^ 2 * x := by
    filter_upwards [lt_mem_nhds one_pos] with x hx
    rw [hWt x 1 hx]; ring
  have a := (hW.density 1 1 one_pos).unique
    (((hW.density 1 0 one_pos).sub
      ((hasDerivAt_id (1 : ℝ)).const_mul (c ^ 2))).congr_of_eventuallyEq e)
  rw [hl 1 1 one_pos, hl 1 0 one_pos, hWt 1 1 one_pos] at a
  have : c ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- Euler's formula is not right: for `σ = 1` it is the density of no motion from rest. -/
@[euler "E424, 383"]
theorem euler_not_motion (hc : c ≠ 0) (W : ℝ → ℝ → ℝ) :
    ¬ IsMotion c W (eulerDensity c fun _ => 1) := fun h =>
  hc (eq_zero_of_density h fun S t _ => by simp only [eulerDensity]; ring)

/-- The true density for `σ = 1`. -/
@[euler "E424, 383"]
theorem density_one (S t : ℝ) : density c (fun _ => 1) S t = S ^ 2 - (c * t) ^ 2 := by
  simp only [density, area, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A pulse which has come from `S + ct` to `S`: its density is lessened in the ratio of the
distances, that is as the diameter of the tube increases. -/
@[euler "E424, 391"]
theorem pulse (hσ : Continuous σ) {S t : ℝ} (h0 : σ (S - c * t) = 0)
    (hA : ∫ y in (S - c * t)..(S + c * t), σ y = 0) :
    density c σ S t = S / (S + c * t) * density c σ (S + c * t) 0 / 2 := by
  rw [density_zero, density, area_sub hσ, hA, h0]; field_simp; ring

/-- Euler has the square of the ratio, « aa/SS ». -/
@[euler "E424, 391"]
theorem euler_pulse {S t : ℝ} (hT : S + c * t ≠ 0) (h0 : σ (S - c * t) = 0) :
    eulerDensity c σ S t = (S / (S + c * t)) ^ 2 * eulerDensity c σ (S + c * t) 0 / 2 := by
  rw [euler_zero, eulerDensity, h0]; field_simp; ring

/-- **p. 395**: in the hyperbolic tube, whose section at the distance `x` from the centre is as
`1/x²`, the excess `s` of the density in a simple oscillation satisfies `s″ − (2/x)s′ + n²s = 0`.
Let the tube be open at `a` and `b`, so that `s` vanishes there. The tones of a cylinder of the
length `b − a`, for which `n(b − a)` is a multiple of `π`, do not occur: `s` begins with no slope,
which means rest. -/
@[euler "E424, 395"]
theorem page_395 {a b n : ℝ} {s s' : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hn : 0 < n) (k : ℤ)
    (hk : n * (b - a) = k * Real.pi) (h : ∀ x ∈ Set.Icc a b, HasDerivAt s (s' x) x)
    (h' : ∀ x ∈ Set.Icc a b, HasDerivAt s' (2 / x * s' x - n ^ 2 * s x) x)
    (s0 : s a = 0) (s1 : s b = 0) : s' a = 0 := by
  let u : ℝ → ℝ := fun x ↦ (1 + n ^ 2 * b * x) * Real.sin (n * (x - b)) -
    n * (x - b) * Real.cos (n * (x - b))
  let u' : ℝ → ℝ := fun x ↦ n ^ 2 * x * (Real.sin (n * (x - b)) + n * b * Real.cos (n * (x - b)))
  have hθ : ∀ x, HasDerivAt (fun x ↦ n * (x - b)) n x := fun x ↦ by
    simpa using ((hasDerivAt_id' x).sub_const b).const_mul n
  have hu : ∀ x, HasDerivAt u (u' x) x := fun x ↦ by
    have l : HasDerivAt (fun x : ℝ ↦ 1 + n ^ 2 * b * x) (n ^ 2 * b) x := by
      simpa using ((hasDerivAt_id' x).const_mul (n ^ 2 * b)).const_add 1
    refine ((l.fun_mul (hθ x).sin).fun_sub ((hθ x).fun_mul (hθ x).cos)).congr_deriv ?_
    simp only [u']
    ring
  have hu' : ∀ x, 0 < x → HasDerivAt u' (2 / x * u' x - n ^ 2 * u x) x := fun x hx ↦ by
    have l : HasDerivAt (fun x : ℝ ↦ n ^ 2 * x) (n ^ 2) x := by
      simpa using (hasDerivAt_id' x).const_mul (n ^ 2)
    refine (l.fun_mul ((hθ x).sin.fun_add ((hθ x).cos.const_mul (n * b)))).congr_deriv ?_
    simp only [u, u']
    field_simp
    ring
  have w : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun x ↦ (s x * u' x - s' x * u x) / x ^ 2) 0 x := fun x hx ↦ by
    have x0 : 0 < x := ha.trans_le hx.1
    refine ((((h x hx).fun_mul (hu' x x0)).fun_sub ((h' x hx).fun_mul (hu x))).fun_div
      (hasDerivAt_pow 2 x) (by positivity)).congr_deriv ?_
    field_simp
    push_cast
    ring
  have c := constant_of_has_deriv_right_zero (fun x hx ↦ (w x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (w x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) b ⟨hab.le, le_rfl⟩
  have ub : u b = 0 := by simp [u]
  have ua : u a ≠ 0 := by
    have e : n * (a - b) = -(k * Real.pi) := by linarith
    have hs : Real.sin (n * (a - b)) = 0 := by rw [e, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
    have hc : Real.cos (n * (a - b)) ≠ 0 := fun hc ↦ by
      have := Real.sin_sq_add_cos_sq (n * (a - b))
      rw [hs, hc] at this
      norm_num at this
    simp only [u, hs, mul_zero, zero_sub]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hn.ne' (by linarith)) hc)
  have ha2 : a ^ 2 ≠ 0 := by positivity
  simp only [s0, s1, ub, zero_mul, mul_zero, sub_zero, zero_div, zero_sub] at c
  have c2 := (div_eq_zero_iff.1 c.symm).resolve_right ha2
  exact (mul_eq_zero.1 (neg_eq_zero.1 c2)).resolve_right ua

end Euler.E424
