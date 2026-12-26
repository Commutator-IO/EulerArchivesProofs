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
# Euler, E15: five places of the first volume of the Mechanics

Leonhard Euler, « Mechanica sive motus scientia analytice exposita », vol. 1, St. Petersburg 1736.

**What the pages state.** A body that falls to a centre against a resistance `vᵐ/(λxᵐ)`, where `v`
is the height due to the speed, comes to the centre without speed, since the resistance is infinite
there (§ 491, p. 207). Several similar figures about a centre can be described only when the force
is as a power of the distance (§ 627, p. 256). In an ellipse described by a force as `1/y²` the
centre of force is the focus farther from the point `A` of departure when `c > ff/2a` (§ 651, p.
267). For the aphelia of the planets the height due to the speed is `c = 227512(E − D)/((E + D)E)`,
with six values (p. 271). When the projection of the path is an ellipse about the centre, the
angular motion in the projection is uniform (p. 359).

**What this file proves.** For `m = 1/2`, `λ = 10` the body that falls through the height `1` has at
the distance `x` at least the height of speed `4/5 − x`, so that it does not lose its motion
(`page_207`). Under every attraction a circle of any size is described (`page_256`). The centre of
force is the nearer focus when `c > ff/2a`, and the farther one when `c` is less (`page_267`). None
of the six values follows from the formula (`page_271`). In the ellipse the area grows evenly, and
the angle does so only when the two axes are equal (`page_359`).


**An oblique throw (§ 631, p. 262).** For a force as the distance Euler says that his method gives a
false curve when the body is not thrown at right angles. It gives the true ellipse (`page_262`).

**Limits.** In `page_207` the motion down to the centre is supposed to exist. In `page_256` only the
circles are treated, which are the exception that Euler's own § 612 gives.
-/

open Real

namespace Euler.E015

/-- **§ 491, p. 207**: the fall from the distance `1`, with `g = 1`, `m = 1/2`, `λ = 10`. -/
@[euler "E15, 207"]
theorem page_207 {v : ℝ → ℝ} (hc : ContinuousOn v (Set.Ioc 0 1)) (h1 : v 1 = 0)
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (-1 + √(v x) / (10 * √x)) x) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 4 / 5 - x ≤ v x := by
  have hs : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < √t := fun t ht ↦ sqrt_pos.2 ht.1
  have up : ∀ t ∈ Set.Ioo (0 : ℝ) 1, v t ≤ 1 - t := by
    intro t ht
    have hm : MonotoneOn (fun s ↦ v s + s) (Set.Icc t 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t 1)
        ((hc.mono fun s (hs : s ∈ Set.Icc t 1) ↦ ⟨ht.1.trans_le hs.1, hs.2⟩).add
          continuousOn_id) ?_ ?_
      · intro s h
        rw [interior_Icc] at h
        have e := (hd s ⟨ht.1.trans h.1, h.2⟩).add (hasDerivAt_id s)
        exact e.differentiableAt.differentiableWithinAt
      · intro s h
        rw [interior_Icc] at h
        have h' : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.trans h.1, h.2⟩
        have e := ((hd s h').add (hasDerivAt_id s)).deriv
        have p := hs s h'
        change 0 ≤ deriv (v + id) s
        rw [e]
        have : 0 ≤ √(v s) / (10 * √s) := by positivity
        linarith
    have := hm ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2.le
    simp only [h1] at this
    linarith
  have hm : AntitoneOn (fun s ↦ v s + s - √s / 5) (Set.Icc x 1) := by
    have dv : ∀ s ∈ Set.Ioo x 1, HasDerivAt (fun s ↦ v s + s - √s / 5)
        (-1 + √(v s) / (10 * √s) + 1 - 1 / (2 * √s) / 5) s := fun s h ↦
      ((hd s ⟨hx.1.trans h.1, h.2⟩).add (hasDerivAt_id' s)).sub
        ((hasDerivAt_sqrt (hx.1.trans h.1).ne').div_const 5)
    refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      (((hc.mono fun s (hs : s ∈ Set.Icc x 1) ↦ ⟨hx.1.trans_le hs.1, hs.2⟩).add continuousOn_id).sub
        (continuous_sqrt.div_const 5).continuousOn) ?_ ?_
    · intro s h
      rw [interior_Icc] at h
      exact (dv s h).differentiableAt.differentiableWithinAt
    · intro s h
      rw [interior_Icc] at h
      have h' : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans h.1, h.2⟩
      have p := hs s h'
      rw [(dv s h).deriv]
      have q : √(v s) ≤ 1 := by
        rw [sqrt_le_one]
        linarith [up s h', h'.1]
      have : -1 + √(v s) / (10 * √s) + 1 - 1 / (2 * √s) / 5 = (√(v s) - 1) / (10 * √s) := by
        field_simp
        ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have := hm ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2.le
  simp only [h1, sqrt_one] at this
  linarith [sqrt_nonneg x]

/-- **§ 627, p. 256**: under an attraction `F` a circle of radius `R` is described, whatever `F` is.
-/
@[euler "E15, 256"]
theorem page_256 (F : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (hF : 0 < F R) :
    ∃ ω, 0 < ω ∧ ∀ t, HasDerivAt (fun t ↦ R * cos (ω * t)) (-(R * ω * sin (ω * t))) t ∧
      HasDerivAt (fun t ↦ -(R * ω * sin (ω * t))) (-(F R) * (R * cos (ω * t) / R)) t ∧
      HasDerivAt (fun t ↦ R * sin (ω * t)) (R * ω * cos (ω * t)) t ∧
      HasDerivAt (fun t ↦ R * ω * cos (ω * t)) (-(F R) * (R * sin (ω * t) / R)) t := by
  refine ⟨√(F R / R), by positivity, fun t ↦ ?_⟩
  have h2 : √(F R / R) ^ 2 = F R / R := sq_sqrt (by positivity)
  generalize √(F R / R) = ω at h2 ⊢
  have h3 : F R = R * ω ^ 2 := by rw [h2]; field_simp
  have hl : HasDerivAt (fun t ↦ ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hl.cos.const_mul R).congr_deriv (by ring)
  · exact (hl.sin.const_mul (R * ω)).neg.congr_deriv (by field_simp)
  · exact (hl.sin.const_mul R).congr_deriv (by ring)
  · exact (hl.cos.const_mul (R * ω)).congr_deriv (by field_simp)

/-- **§ 651, p. 267**: `CA = a`, and `CB = aac/(ff − ac)` on the other side. -/
@[euler "E15, 267"]
theorem page_267 {a c f : ℝ} (ha : 0 < a) (h : a * c < f ^ 2) :
    (a < a ^ 2 * c / (f ^ 2 - a * c) ↔ f ^ 2 / (2 * a) < c) ∧
    (a ^ 2 * c / (f ^ 2 - a * c) < a ↔ c < f ^ 2 / (2 * a)) := by
  have hD : 0 < f ^ 2 - a * c := by linarith
  rw [lt_div_iff₀ hD, div_lt_iff₀ hD, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact lt_of_mul_lt_mul_left (by linarith : a * f ^ 2 < a * (c * (2 * a))) ha.le
  · nlinarith
  · exact lt_of_mul_lt_mul_left (by linarith : a * (c * (2 * a)) < a * f ^ 2) ha.le
  · nlinarith

/-- **p. 271**: the height due to the speed at the aphelion. -/
def height (E D : ℚ) : ℚ := 227512 * (E - D) / ((E + D) * E)

/-- **p. 271**: Mercury, Venus, the Earth, Mars, Jupiter and Saturn. The page has `7,368`, `7,598`,
`5,323`, `3,049`, `0,9633` and `0,5173`. -/
@[euler "E15, 271"]
theorem page_271 : |height 15991 3367 - 9.278| < 0.001 ∧ |height 29882 206 - 7.509| < 0.001 ∧
    |height 41312 743 - 5.313| < 0.001 ∧ |height 62959 5887 - 2.996| < 0.001 ∧
    |height 214870 10350 - 0.9615| < 0.0001 ∧ |height 394042 22391 - 0.5153| < 0.0001 := by
  norm_num [height, abs_lt]

/-- **p. 359**: for `x = a cos t`, `y = b sin t` the double area grows by `ab` in the unit of time.
The angle grows by `(xy' − yx')/(xx + yy)`, which is constant only in the circle. -/
@[euler "E15, 359"]
theorem page_359 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ t, a * cos t * (b * cos t) - b * sin t * (a * -sin t) = a * b) ∧
    ((∃ ω, ∀ t, (a * cos t * (b * cos t) - b * sin t * (a * -sin t)) /
      ((a * cos t) ^ 2 + (b * sin t) ^ 2) = ω) ↔ a = b) := by
  have h : ∀ t, a * cos t * (b * cos t) - b * sin t * (a * -sin t) = a * b := fun t ↦ by
    linear_combination a * b * sin_sq_add_cos_sq t
  refine ⟨h, fun ⟨ω, hω⟩ ↦ ?_, ?_⟩
  · have h0 := hω 0
    have h1 := hω (π / 2)
    rw [h] at h0 h1
    simp only [cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, mul_one, mul_zero] at h0 h1
    rw [← h1] at h0
    field_simp at h0
    nlinarith
  · rintro rfl
    refine ⟨1, fun t ↦ ?_⟩
    rw [h, div_eq_one_iff_eq]
    · linear_combination -a ^ 2 * sin_sq_add_cos_sq t
    · have : (a * cos t) ^ 2 + (a * sin t) ^ 2 = a ^ 2 := by
        linear_combination a ^ 2 * sin_sq_add_cos_sq t
      rw [this]
      positivity

/-- **§ 631, p. 262**: the path of a body drawn to a centre by a force as the distance, thrown in
any direction, and the equation that Euler's method gives when its constant `k` is rightly taken,
`1 = k(xx + zz) − C(zz − xx) − 2xz√(AA − CC)`, with `k > A`, and so an ellipse about the centre.
Here `s` is the root, with its sign. -/
@[euler "E015, 262"]
theorem page_262 {p₁ p₂ v₁ v₂ : ℝ} (h : p₁ * v₂ - p₂ * v₁ ≠ 0) :
    ∃ k C s : ℝ, √(C ^ 2 + s ^ 2) < k ∧ ∀ t : ℝ,
      1 = k * ((p₁ * Real.cos t + v₁ * Real.sin t) ^ 2 + (p₂ * Real.cos t + v₂ * Real.sin t) ^ 2) -
        C * ((p₂ * Real.cos t + v₂ * Real.sin t) ^ 2 - (p₁ * Real.cos t + v₁ * Real.sin t) ^ 2) -
        2 * (p₁ * Real.cos t + v₁ * Real.sin t) * (p₂ * Real.cos t + v₂ * Real.sin t) * s := by
  set D := p₁ * v₂ - p₂ * v₁ with hD
  have hD2 : 0 < D ^ 2 := by positivity
  refine ⟨(p₁ ^ 2 + v₁ ^ 2 + p₂ ^ 2 + v₂ ^ 2) / (2 * D ^ 2),
    (p₂ ^ 2 + v₂ ^ 2 - p₁ ^ 2 - v₁ ^ 2) / (2 * D ^ 2), (p₁ * p₂ + v₁ * v₂) / D ^ 2, ?_, fun t ↦ ?_⟩
  · have hs : 0 < p₁ ^ 2 + v₁ ^ 2 + p₂ ^ 2 + v₂ ^ 2 := by
      by_contra h1
      have a : p₁ ^ 2 = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg v₁, sq_nonneg v₂]
      have b : v₁ ^ 2 = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg v₁, sq_nonneg v₂]
      exact h (by rw [hD, pow_eq_zero_iff two_ne_zero |>.1 a, pow_eq_zero_iff two_ne_zero |>.1 b]
                  ring)
    rw [Real.sqrt_lt' (by positivity), ← sub_pos]
    have e : ((p₁ ^ 2 + v₁ ^ 2 + p₂ ^ 2 + v₂ ^ 2) / (2 * D ^ 2)) ^ 2 -
        (((p₂ ^ 2 + v₂ ^ 2 - p₁ ^ 2 - v₁ ^ 2) / (2 * D ^ 2)) ^ 2 +
          ((p₁ * p₂ + v₁ * v₂) / D ^ 2) ^ 2) = D ^ 2 / D ^ 4 := by
      field_simp
      rw [hD]; ring
    rw [e]
    positivity
  · have hc := Real.sin_sq_add_cos_sq t
    have e : ∀ E : ℝ, (p₁ ^ 2 + v₁ ^ 2 + p₂ ^ 2 + v₂ ^ 2) / (2 * E) *
        ((p₁ * Real.cos t + v₁ * Real.sin t) ^ 2 + (p₂ * Real.cos t + v₂ * Real.sin t) ^ 2) -
        (p₂ ^ 2 + v₂ ^ 2 - p₁ ^ 2 - v₁ ^ 2) / (2 * E) *
          ((p₂ * Real.cos t + v₂ * Real.sin t) ^ 2 - (p₁ * Real.cos t + v₁ * Real.sin t) ^ 2) -
        2 * (p₁ * Real.cos t + v₁ * Real.sin t) * (p₂ * Real.cos t + v₂ * Real.sin t) *
          ((p₁ * p₂ + v₁ * v₂) / E) =
        (p₁ * v₂ - p₂ * v₁) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) / E := fun E ↦ by ring
    rw [e, hc, mul_one, ← hD, div_self hD2.ne']

end Euler.E015
