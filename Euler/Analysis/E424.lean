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
  density is `½ S/(S + ct)` times what it was; Euler's formula has the square of the ratio;
* `IsFlow` is the pair of equations without the condition of rest. `IsFlow.unique`: two motions
  with two continuous derivatives (in `S` and `t` together) which start with the same displacements
  and velocities coincide, with their densities, as long as `S - ct` and `S + ct` are positive. This
  is Euler's « quamdiu puncta `T` et `t` non extra tubum cadunt » (p. 379), the tube being the whole
  half-line `S > 0`. The proof: `v = W/S` satisfies `v_tt = c² v_SS`, and `∂ₜv ± c ∂ₛv` keeps its
  value along the lines `S ∓ ct = const` (`char_const`);
* `isFlow_vel`, `hasDerivAt_velDisp`: the part of the motion which comes from the initial velocity
  `Υ` is right as Euler gives it (§ 106): with `φ = Υ/cS`, the displacement `½ S ∫ φ`, the density
  `½ ∫ φ - ½ S (φ(S + ct) - φ(S - ct))` and the velocity `½ cS (φ(S + ct) + φ(S - ct))`, the
  integrals from `S - ct` to `S + ct`;
* `motion_unique`, `motion_density_unique`: the smooth motion which starts with the density `SS σ`
  and the velocity `cS φ` has the density `density c σ + velDensity c φ` (the corrected formula for
  the first part, Euler's for the second), as long as `S ± ct` are positive; `motion_rest_unique`
  is the case of rest, so that `isMotion` gives the only motion. The displacement is fixed by the
  density only up to `a SS`, the air at rest (`isFlow_static`).

**The tube open at both ends (§ 120, p. 395).** The motion is said to come back after the time that
belongs to a cylinder of the same length. None of the simple oscillations of the hyperbolic tube has
a tone of the cylinder (`page_395`).

**Limits.** Uniqueness is proved among the motions with two continuous derivatives, and only where
`S > |ct|`, before the disturbance has reached the centre `I` of the hyperbola; what happens after
depends on what is assumed at `I`, which is not treated. The ends `A`, `B` of the tube (§§ 107–110
and the reflexions that follow), where the scales are continued beyond the tube, are not treated
either: the tube is the whole half-line `S > 0`.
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

/-- The partial derivative in the first variable. -/
theorem hasDerivAt_fst_of_fderiv {D : ℝ × ℝ → ℝ} {D' : ℝ × ℝ →L[ℝ] ℝ} {S t : ℝ}
    (h : HasFDerivAt D D' (S, t)) : HasDerivAt (fun x => D (x, t)) (D' (1, 0)) S :=
  h.comp_hasDerivAt S ((hasDerivAt_id S).prodMk (hasDerivAt_const S t))

/-- The partial derivative in the second variable. -/
theorem hasDerivAt_snd_of_fderiv {D : ℝ × ℝ → ℝ} {D' : ℝ × ℝ →L[ℝ] ℝ} {S t : ℝ}
    (h : HasFDerivAt D D' (S, t)) : HasDerivAt (fun τ => D (S, τ)) (D' (0, 1)) t :=
  h.comp_hasDerivAt t ((hasDerivAt_const t S).prodMk (hasDerivAt_id t))

/-- A function which vanishes on the half-line `t = 0, S > 0` has no slope along it. -/
theorem fst_deriv_eq_zero {D : ℝ × ℝ → ℝ} (h0 : ∀ S, 0 < S → D (S, 0) = 0) {k : ℝ} (hk : 0 < k)
    (hD : DifferentiableAt ℝ D (k, 0)) : fderiv ℝ D (k, 0) (1, 0) = 0 := by
  have e : (fun x => D (x, 0)) =ᶠ[nhds k] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hk] with x hx using h0 x hx
  exact (hasDerivAt_fst_of_fderiv hD.hasFDerivAt).unique
    ((hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq e)

/-- Along the line `S + ct = k` the quantity `(∂ₜW + c ∂ₛW - cW/S)/S`, that is `∂ₜv + c ∂ₛv` for
`v = W/S`, keeps its value; it vanishes at the beginning, hence everywhere on that line while it
stays on the side `S > 0`. -/
theorem char_const {D : ℝ × ℝ → ℝ} {c : ℝ} (hD : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 D q)
    (hw : ∀ q : ℝ × ℝ, 0 < q.1 → fderiv ℝ (fderiv ℝ D) q (0, 1) (0, 1) =
      c ^ 2 * (fderiv ℝ (fderiv ℝ D) q (1, 0) (1, 0) - 2 * fderiv ℝ D q (1, 0) / q.1 +
        2 * D q / q.1 ^ 2))
    (h0 : ∀ S, 0 < S → D (S, 0) = 0) (h1 : ∀ S, 0 < S → fderiv ℝ D (S, 0) (0, 1) = 0)
    {S t : ℝ} (hS : 0 < S) (hT : 0 < S + c * t) :
    fderiv ℝ D (S, t) (0, 1) + c * fderiv ℝ D (S, t) (1, 0) - c * D (S, t) / S = 0 := by
  set k := S + c * t with hk
  let P : ℝ × ℝ → ℝ := fun q =>
    fderiv ℝ D q (0, 1) + c * fderiv ℝ D q (1, 0) - c * D q / q.1
  let φ : ℝ → ℝ := fun τ => P (k - c * τ, τ) / (k - c * τ)
  let I : Set ℝ := {τ | 0 < k - c * τ}
  have hI : Convex ℝ I := by
    rw [convex_iff_ordConnected]
    refine ⟨fun x hx y hy τ hτ => ?_⟩
    simp only [I, Set.mem_ofPred_eq] at hx hy ⊢
    rcases le_total 0 c with h | h <;> nlinarith [hτ.1, hτ.2]
  have hφ : ∀ τ ∈ I, HasDerivAt φ 0 τ := by
    intro τ hτ
    simp only [I, Set.mem_ofPred_eq] at hτ
    have a4 : HasDerivAt (fun τ => k - c * τ) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_sub k
    have hγ : HasDerivAt (fun τ => (k - c * τ, τ)) (-c, 1) τ := a4.prodMk (hasDerivAt_id τ)
    have hq := hD (k - c * τ, τ) hτ
    have hF := (hq.differentiableAt (by norm_num)).hasFDerivAt
    have hH := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have a1 := (hH.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _)).comp_hasDerivAt
      (f := fun τ => (k - c * τ, τ)) τ hγ
    have a2 := (hH.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) _)).comp_hasDerivAt
      (f := fun τ => (k - c * τ, τ)) τ hγ
    have a3 := hF.comp_hasDerivAt (f := fun τ => (k - c * τ, τ)) τ hγ
    have hne := hτ.ne'
    refine (((a1.add (a2.const_mul c)).sub ((a3.const_mul c).div a4 hne)).div a4
      hne).congr_deriv ?_
    have v : ((-c, 1) : ℝ × ℝ) = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have sy := hq.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
    have w := hw (k - c * τ, τ) hτ
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply, zero_add, v, map_add,
      map_smul, smul_eq_mul] at w ⊢
    rw [sy, w]
    field_simp
    ring
  have h0I : (0 : ℝ) ∈ I := by simp [I, hT]
  have htI : t ∈ I := by simp only [I, Set.mem_ofPred_eq, hk]; linarith
  have e := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ => (hφ τ hτ).hasDerivWithinAt) (fun _ _ => by simp : ∀ τ ∈ I, ‖(0 : ℝ)‖ ≤ 0)
    h0I htI
  have hk0 : φ 0 = 0 := by
    have hd := ((hD (k, 0) hT).differentiableAt (by norm_num))
    simp only [φ, P, mul_zero, sub_zero, h1 k hT, fst_deriv_eq_zero h0 hT hd, h0 k hT]
    simp
  have hSt : k - c * t = S := by rw [hk]; ring
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hk0] at e
  simp only [φ, P, hSt] at e
  rcases div_eq_zero_iff.1 e with e | e
  · exact e
  · exact absurd e hS.ne'

/-- The equations of a small motion in the tube of section `ff/SS`, without the condition that it
starts from rest. -/
structure IsFlow (c : ℝ) (W l : ℝ → ℝ → ℝ) : Prop where
  density : ∀ S t, 0 < S → HasDerivAt (fun x => W x t) (2 * W S t / S - l S t) S
  force : ∃ u l' : ℝ → ℝ → ℝ, ∀ S t, 0 < S → HasDerivAt (fun x => l x t) (l' S t) S ∧
    HasDerivAt (fun τ => W S τ) (u S t) t ∧ HasDerivAt (fun τ => u S τ) (-c ^ 2 * l' S t) t

/-- A motion from rest satisfies the equations. -/
theorem IsMotion.isFlow {W l : ℝ → ℝ → ℝ} (h : IsMotion c W l) : IsFlow c W l :=
  ⟨h.density, h.force⟩

/-- The equations are linear: the difference of two motions is a motion. -/
theorem IsFlow.sub {W₁ l₁ W₂ l₂ : ℝ → ℝ → ℝ} (h₁ : IsFlow c W₁ l₁) (h₂ : IsFlow c W₂ l₂) :
    IsFlow c (fun S t => W₁ S t - W₂ S t) (fun S t => l₁ S t - l₂ S t) := by
  obtain ⟨u₁, m₁, k₁⟩ := h₁.force
  obtain ⟨u₂, m₂, k₂⟩ := h₂.force
  refine ⟨fun S t hS => ((h₁.density S t hS).sub (h₂.density S t hS)).congr_deriv (by ring),
    ⟨fun S t => u₁ S t - u₂ S t, fun S t => m₁ S t - m₂ S t, fun S t hS => ⟨?_, ?_, ?_⟩⟩⟩
  · exact (k₁ S t hS).1.sub (k₂ S t hS).1
  · exact (k₁ S t hS).2.1.sub (k₂ S t hS).2.1
  · exact ((k₁ S t hS).2.2.sub (k₂ S t hS).2.2).congr_deriv (by ring)

/-- The sum of two motions is a motion. -/
theorem IsFlow.add {W₁ l₁ W₂ l₂ : ℝ → ℝ → ℝ} (h₁ : IsFlow c W₁ l₁) (h₂ : IsFlow c W₂ l₂) :
    IsFlow c (fun S t => W₁ S t + W₂ S t) (fun S t => l₁ S t + l₂ S t) := by
  obtain ⟨u₁, m₁, k₁⟩ := h₁.force
  obtain ⟨u₂, m₂, k₂⟩ := h₂.force
  refine ⟨fun S t hS => ((h₁.density S t hS).add (h₂.density S t hS)).congr_deriv (by ring),
    ⟨fun S t => u₁ S t + u₂ S t, fun S t => m₁ S t + m₂ S t, fun S t hS => ⟨?_, ?_, ?_⟩⟩⟩
  · exact (k₁ S t hS).1.add (k₂ S t hS).1
  · exact (k₁ S t hS).2.1.add (k₂ S t hS).2.1
  · exact ((k₁ S t hS).2.2.add (k₂ S t hS).2.2).congr_deriv (by ring)

/-- The derivative of a partial derivative, in the first variable. -/
theorem hasDerivAt_fderiv_fst {D : ℝ × ℝ → ℝ} {S t : ℝ} (h : ContDiffAt ℝ 2 D (S, t))
    (v : ℝ × ℝ) : HasDerivAt (fun x => fderiv ℝ D (x, t) v)
      (fderiv ℝ (fderiv ℝ D) (S, t) (1, 0) v) S := by
  have hH := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  simpa using hasDerivAt_fst_of_fderiv (hH.clm_apply (hasFDerivAt_const v _))

/-- The derivative of a partial derivative, in the second variable. -/
theorem hasDerivAt_fderiv_snd {D : ℝ × ℝ → ℝ} {S t : ℝ} (h : ContDiffAt ℝ 2 D (S, t))
    (v : ℝ × ℝ) : HasDerivAt (fun τ => fderiv ℝ D (S, τ) v)
      (fderiv ℝ (fderiv ℝ D) (S, t) (0, 1) v) t := by
  have hH := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  simpa using hasDerivAt_snd_of_fderiv (hH.clm_apply (hasFDerivAt_const v _))

/-- For a smooth motion, `∂ₜₜW = c² (∂ₛₛW - 2 ∂ₛW/S + 2W/S²)`, that is `v = W/S` satisfies
`∂ₜₜv = c² ∂ₛₛv`. -/
theorem IsFlow.wave {W l : ℝ → ℝ → ℝ} (h : IsFlow c W l)
    (hW : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W) q) (q : ℝ × ℝ)
    (hq : 0 < q.1) :
    fderiv ℝ (fderiv ℝ (Function.uncurry W)) q (0, 1) (0, 1) =
      c ^ 2 * (fderiv ℝ (fderiv ℝ (Function.uncurry W)) q (1, 0) (1, 0) -
        2 * fderiv ℝ (Function.uncurry W) q (1, 0) / q.1 + 2 * Function.uncurry W q / q.1 ^ 2) := by
  obtain ⟨S, t⟩ := q
  simp only at hq ⊢
  obtain ⟨u, l', k⟩ := h.force
  have d1 : ∀ x, 0 < x → fderiv ℝ (Function.uncurry W) (x, t) (1, 0) = 2 * W x t / x - l x t :=
    fun x hx => (hasDerivAt_fst_of_fderiv ((hW (x, t) hx).differentiableAt
      (by norm_num)).hasFDerivAt).unique (h.density x t hx)
  have d2 : ∀ τ, fderiv ℝ (Function.uncurry W) (S, τ) (0, 1) = u S τ :=
    fun τ => (hasDerivAt_snd_of_fderiv ((hW (S, τ) hq).differentiableAt
      (by norm_num)).hasFDerivAt).unique (k S τ hq).2.1
  have e1 : (fun x => fderiv ℝ (Function.uncurry W) (x, t) (1, 0)) =ᶠ[nhds S]
      fun x => 2 * W x t / x - l x t := by
    filter_upwards [lt_mem_nhds hq] with x hx using d1 x hx
  have h11 := (hasDerivAt_fderiv_fst (hW (S, t) hq) (1, 0)).unique
    (((((h.density S t hq).const_mul 2).div (hasDerivAt_id S) hq.ne').sub
      (k S t hq).1).congr_of_eventuallyEq e1)
  have h22 := (hasDerivAt_fderiv_snd (hW (S, t) hq) (0, 1)).unique
    (by simpa only [d2] using (k S t hq).2.2)
  rw [h11, h22, d1 S hq]
  simp only [Function.uncurry_apply_pair, id]
  field_simp
  ring

/-- A smooth motion which starts with no displacement and no velocity has none while the points
`S ± ct` stay on the side `S > 0`. -/
theorem IsFlow.eq_zero {W l : ℝ → ℝ → ℝ} (h : IsFlow c W l)
    (hW : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W) q)
    (h0 : ∀ S, 0 < S → W S 0 = 0) (h1 : ∀ S, 0 < S → HasDerivAt (fun τ => W S τ) 0 0)
    {S t : ℝ} (hS : |c * t| < S) : W S t = 0 ∧ l S t = 0 := by
  set D := Function.uncurry W
  have d0 : ∀ S, 0 < S → D (S, 0) = 0 := h0
  have d1 : ∀ S, 0 < S → fderiv ℝ D (S, 0) (0, 1) = 0 := fun S hS =>
    (hasDerivAt_snd_of_fderiv ((hW (S, 0) hS).differentiableAt (by norm_num)).hasFDerivAt).unique
      (h1 S hS)
  have hw := h.wave hW
  have hw' : ∀ q : ℝ × ℝ, 0 < q.1 → fderiv ℝ (fderiv ℝ D) q (0, 1) (0, 1) =
      (-c) ^ 2 * (fderiv ℝ (fderiv ℝ D) q (1, 0) (1, 0) - 2 * fderiv ℝ D q (1, 0) / q.1 +
        2 * D q / q.1 ^ 2) := fun q hq => by rw [neg_sq]; exact hw q hq
  -- where `S > |ct|` the velocity vanishes
  have hv : ∀ S t, |c * t| < S → fderiv ℝ D (S, t) (0, 1) = 0 := by
    intro S t h
    have hS : 0 < S := (abs_nonneg _).trans_lt h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    have p := char_const (t := t) hW hw d0 d1 hS (by linarith)
    have q := char_const (t := t) hW hw' d0 d1 hS (by linarith)
    linear_combination (p + q) / 2
  have hz : ∀ x, |c * t| < x → W x t = 0 := by
    intro S hS
    have hS0 : 0 < S := (abs_nonneg _).trans_lt hS
    let J : Set ℝ := {τ | |c * τ| < S}
    have hJ : Convex ℝ J := by
      rw [convex_iff_ordConnected]
      refine ⟨fun x hx y hy τ hτ => ?_⟩
      simp only [J, Set.mem_ofPred_eq, abs_lt] at hx hy ⊢
      rcases le_total 0 c with h | h <;> constructor <;> nlinarith [hτ.1, hτ.2]
    have hd : ∀ τ ∈ J, HasDerivAt (fun τ => W S τ) 0 τ := fun τ hτ => by
      have := hasDerivAt_snd_of_fderiv ((hW (S, τ) hS0).differentiableAt (by norm_num)).hasFDerivAt
      rw [hv S τ hτ] at this
      exact this
    have e := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hd τ hτ).hasDerivWithinAt) (fun _ _ => by simp : ∀ τ ∈ J, ‖(0 : ℝ)‖ ≤ 0)
      (by simpa [J] using hS0 : (0 : ℝ) ∈ J) hS
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, h0 S hS0] at e
  have hS0 : 0 < S := (abs_nonneg _).trans_lt hS
  have e := hz S hS
  refine ⟨e, ?_⟩
  have ev : (fun x => W x t) =ᶠ[nhds S] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hS] with x hx using hz x hx
  have := (h.density S t hS0).unique ((hasDerivAt_const S (0 : ℝ)).congr_of_eventuallyEq ev)
  rw [e] at this
  simpa using this

/-- **p. 379**: two smooth motions which start with the same displacements and velocities are the
same, with the same density, « quamdiu puncta `T` et `t` non extra tubum cadunt », here as long as
`S - ct` and `S + ct` are positive. -/
@[euler "E424, 379"]
theorem IsFlow.unique {W₁ l₁ W₂ l₂ : ℝ → ℝ → ℝ} (h₁ : IsFlow c W₁ l₁) (h₂ : IsFlow c W₂ l₂)
    (s₁ : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W₁) q)
    (s₂ : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W₂) q)
    (e₀ : ∀ S, 0 < S → W₁ S 0 = W₂ S 0) {V : ℝ → ℝ}
    (v₁ : ∀ S, 0 < S → HasDerivAt (fun τ => W₁ S τ) (V S) 0)
    (v₂ : ∀ S, 0 < S → HasDerivAt (fun τ => W₂ S τ) (V S) 0) {S t : ℝ} (hS : |c * t| < S) :
    W₁ S t = W₂ S t ∧ l₁ S t = l₂ S t := by
  have := (h₁.sub h₂).eq_zero (fun q hq => (s₁ q hq).sub (s₂ q hq))
    (fun S hS => by simp [e₀ S hS]) (fun S hS => by simpa using (v₁ S hS).fun_sub (v₂ S hS)) hS
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- The displacement of Euler's velocity part (§ 106): `½ S ∫ φ`, from `S - ct` to `S + ct`. -/
noncomputable def velDisp (c : ℝ) (φ : ℝ → ℝ) (S t : ℝ) : ℝ :=
  S * (area φ (S + c * t) - area φ (S - c * t)) / 2

/-- Euler's density of the velocity part (§ 106): `½ ∫ φ - ½ S (φ(S + ct) - φ(S - ct))`. -/
noncomputable def velDensity (c : ℝ) (φ : ℝ → ℝ) (S t : ℝ) : ℝ :=
  (area φ (S + c * t) - area φ (S - c * t)) / 2 - S * (φ (S + c * t) - φ (S - c * t)) / 2

/-- **p. 383**: the velocity of this part is Euler's `½ cS (φ(S + ct) + φ(S - ct))`; at the
beginning it is `cS φ(S) = Υ`. -/
@[euler "E424, 383"]
theorem hasDerivAt_velDisp {φ : ℝ → ℝ} (hφ : Continuous φ) (S t : ℝ) :
    HasDerivAt (fun τ => velDisp c φ S τ) (c * S * (φ (S + c * t) + φ (S - c * t)) / 2) t := by
  have hA := hasDerivAt_area hφ
  have p2 : HasDerivAt (fun τ => S + c * τ) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add S
  have m2 : HasDerivAt (fun τ => S - c * τ) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub S
  exact ((((hA _).comp t p2).sub ((hA _).comp t m2)).const_mul S |>.div_const 2).congr_deriv
    (by ring)

/-- **p. 383**: Euler's part of the motion which comes from the velocity is right: the
displacement `½ S ∫ φ` and the density `½ ∫ φ - ½ S (φ(S + ct) - φ(S - ct))` (the integrals from
`S - ct` to `S + ct`, `φ = Υ/cS` the scale of velocities) satisfy the equations. -/
@[euler "E424, 383"]
theorem isFlow_vel {φ φ' : ℝ → ℝ} (h : ∀ x, HasDerivAt φ (φ' x) x) :
    IsFlow c (velDisp c φ) (velDensity c φ) := by
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have hA := hasDerivAt_area hφ
  have p1 (S t : ℝ) : HasDerivAt (fun x => x + c * t) 1 S := (hasDerivAt_id S).add_const _
  have m1 (S t : ℝ) : HasDerivAt (fun x => x - c * t) 1 S := (hasDerivAt_id S).sub_const _
  have p2 (S t : ℝ) : HasDerivAt (fun τ => S + c * τ) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add S
  have m2 (S t : ℝ) : HasDerivAt (fun τ => S - c * τ) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub S
  refine ⟨fun S t hS => ?_, ⟨fun S t => c * S * (φ (S + c * t) + φ (S - c * t)) / 2,
      fun S t => -S * (φ' (S + c * t) - φ' (S - c * t)) / 2, fun S t _ => ⟨?_,
        hasDerivAt_velDisp hφ S t, ?_⟩⟩⟩
  · have d := ((hA _).comp S (p1 S t)).sub ((hA _).comp S (m1 S t))
    refine (((hasDerivAt_id S).mul d).div_const 2).congr_deriv ?_
    have := hS.ne'
    simp only [Function.comp_apply, Pi.sub_apply, velDisp, velDensity, id]
    field_simp
    ring
  · have d := ((hA _).comp S (p1 S t)).sub ((hA _).comp S (m1 S t))
    have e := ((h _).comp S (p1 S t)).sub ((h _).comp S (m1 S t))
    refine ((d.div_const 2).sub (((hasDerivAt_id S).mul e).div_const 2)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.sub_apply, id]
    ring
  · have e := ((h _).comp t (p2 S t)).add ((h _).comp t (m2 S t))
    refine ((e.const_mul (c * S)).div_const 2).congr_deriv ?_
    ring

/-- The area of a scale with a continuous slope has two continuous derivatives. -/
theorem contDiff_area (hσ : ContDiff ℝ 1 σ) : ContDiff ℝ 2 (area σ) := by
  have hA := hasDerivAt_area hσ.continuous
  have hd : deriv (area σ) = σ := funext fun x => (hA x).deriv
  exact contDiff_succ_iff_deriv.2 ⟨fun x => (hA x).differentiableAt, by simp, hd ▸ hσ⟩

/-- The displacement of `isMotion` is smooth. -/
theorem contDiff_disp (hσ : ContDiff ℝ 1 σ) : ContDiff ℝ 2 (Function.uncurry (disp c σ)) := by
  have hA := contDiff_area hσ
  change ContDiff ℝ 2 fun q : ℝ × ℝ => -(q.1 * ((q.1 + c * q.2) * area σ (q.1 + c * q.2) +
    (q.1 - c * q.2) * area σ (q.1 - c * q.2))) / 2
  fun_prop

/-- The displacement of the velocity part is smooth. -/
theorem contDiff_velDisp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 2 (Function.uncurry (velDisp c φ)) := by
  have hA := contDiff_area hφ
  change ContDiff ℝ 2 fun q : ℝ × ℝ => q.1 * (area φ (q.1 + c * q.2) - area φ (q.1 - c * q.2)) / 2
  fun_prop

/-- The velocity part starts with no displacement. -/
theorem velDisp_zero {φ : ℝ → ℝ} (S : ℝ) : velDisp c φ S 0 = 0 := by simp [velDisp]

/-- The velocity part starts with the natural density. -/
theorem velDensity_zero {φ : ℝ → ℝ} (S : ℝ) : velDensity c φ S 0 = 0 := by simp [velDensity]

/-- **p. 383**: the motion which starts with the displacement of `isMotion` and the velocity
`Υ = cS φ(S)` is, among the smooth motions, the sum of the two parts, as long as `S ± ct` are
positive. -/
@[euler "E424, 383"]
theorem motion_unique {φ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hφ : ContDiff ℝ 1 φ)
    {W l : ℝ → ℝ → ℝ} (h : IsFlow c W l)
    (hW : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W) q)
    (h0 : ∀ S, 0 < S → W S 0 = disp c σ S 0)
    (h1 : ∀ S, 0 < S → HasDerivAt (fun τ => W S τ) (c * S * φ S) 0) {S t : ℝ}
    (hS : |c * t| < S) :
    W S t = disp c σ S t + velDisp c φ S t ∧ l S t = density c σ S t + velDensity c φ S t := by
  have hd : ∀ x, HasDerivAt σ (deriv σ x) x := fun x =>
    ((hσ.differentiable (by norm_num)) x).hasDerivAt
  have he : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable (by norm_num)) x).hasDerivAt
  have hm := (isMotion (c := c) hd).isFlow.add (isFlow_vel (c := c) he)
  refine h.unique hm hW (fun q _ => ((contDiff_disp hσ).add (contDiff_velDisp hφ)).contDiffAt)
    (fun S hS => by simp [h0 S hS, velDisp_zero]) h1 (fun S hS => ?_) hS
  have := ((isMotion (c := c) hd).rest S hS).fun_add
    (hasDerivAt_velDisp (c := c) hφ.continuous S 0)
  simpa [two_mul, mul_add] using this

/-- The air at rest, displaced by `a SS`: its density is natural. -/
theorem isFlow_static (a : ℝ) : IsFlow c (fun S _ => a * S ^ 2) (fun _ _ => 0) := by
  refine ⟨fun S t hS => ?_, ⟨fun _ _ => 0, fun _ _ => 0, fun S t _ =>
    ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, by simpa using hasDerivAt_const t (0 : ℝ)⟩⟩⟩
  refine ((hasDerivAt_pow 2 S).const_mul a).congr_deriv ?_
  field_simp
  ring

/-- **p. 383**: the density is determined by the density `SS σ` and the velocity `cS φ` at the
beginning: for every smooth motion it is the corrected density of the first part plus Euler's
density of the second, as long as `S ± ct` are positive. -/
@[euler "E424, 383"]
theorem motion_density_unique {φ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hφ : ContDiff ℝ 1 φ)
    {W l : ℝ → ℝ → ℝ} (h : IsFlow c W l)
    (hW : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W) q)
    (h0 : ∀ S, 0 < S → l S 0 = S ^ 2 * σ S)
    (h1 : ∀ S, 0 < S → HasDerivAt (fun τ => W S τ) (c * S * φ S) 0) {S t : ℝ}
    (hS : |c * t| < S) :
    l S t = density c σ S t + velDensity c φ S t := by
  have hd : ∀ x, HasDerivAt σ (deriv σ x) x := fun x =>
    ((hσ.differentiable (by norm_num)) x).hasDerivAt
  -- the displacement at the beginning is found from the density, up to `a SS`
  let g : ℝ → ℝ := fun x => (W x 0 - disp c σ x 0) / x ^ 2
  have hg : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := fun x hx => by
    have hx : 0 < x := hx
    refine (((h.density x 0 hx).sub ((isMotion (c := c) hd).density x 0 hx)).div
      (hasDerivAt_pow 2 x) (by positivity)).congr_deriv ?_
    rw [h0 x hx, density_zero]
    simp only [Pi.sub_apply]
    field_simp
    ring
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, 0 < x → W x 0 = disp c σ x 0 + a * x ^ 2 := by
    refine ⟨g 1, fun x hx => ?_⟩
    have e := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hg τ hτ).hasDerivWithinAt)
      (fun _ _ => by simp : ∀ τ ∈ Set.Ioi (0 : ℝ), ‖(0 : ℝ)‖ ≤ 0)
      (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hx)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at e
    have : g x * x ^ 2 = W x 0 - disp c σ x 0 := by
      simp only [g]; field_simp
    rw [e] at this
    linarith
  have := motion_unique hσ hφ (h.sub (isFlow_static a))
    (fun q hq => by
      change ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Function.uncurry W q - a * q.1 ^ 2) q
      exact (hW q hq).sub (by fun_prop))
    (fun S hS => by simp only [ha S hS]; ring)
    (fun S hS => (h1 S hS).sub_const _) hS
  simpa using this.2

/-- **p. 383**: the motion which starts from rest with the density `l₀ = SS σ` is, among the
smooth motions, the one of `isMotion`: its density is `density c σ` as long as the points
`S ± ct` stay on the axis on the side of the tube. -/
@[euler "E424, 383"]
theorem motion_rest_unique (hσ : ContDiff ℝ 1 σ) {W l : ℝ → ℝ → ℝ} (h : IsMotion c W l)
    (hW : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 (Function.uncurry W) q)
    (h0 : ∀ S, 0 < S → l S 0 = S ^ 2 * σ S) {S t : ℝ} (hS : |c * t| < S) :
    l S t = density c σ S t := by
  have := motion_density_unique (φ := fun _ => 0) hσ contDiff_const h.isFlow hW h0
    (fun S hS => by simpa using h.rest S hS) hS
  simpa [velDensity, area] using this

end Euler.E424
