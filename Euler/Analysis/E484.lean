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
# Euler, E484: a sign in the shift of the node (§§ 28–37, pp. 530–536)

Leonhard Euler, « De circulo maximo fixo in coelo constituendo, ad quem orbitae planetarum et
cometarum referantur », Novi Commentarii academiae scientiarum Petropolitanae 20 (1775, published
1776), pp. 509–540.

**What the pages state.** Two orbits cross in `N`, at the arcs `p` and `q` from their cardinal
points `P` and `Q`; they turn about these points, by `α` and `β` in a century. By §§ 32 and 34
(pp. 532–534) the inclination `i` grows by `α cos p − β cos q`, and the crossing goes from `P` to
the arc `p + (α sin p − β sin q cos i)/sin i`. For Mars (§ 35, p. 534) this arc diminishes by
`1180″`, whence `β sin q = 77″`; « certi sumus, motum secularem orbitae Martis maiorem esse quam
77 » (§ 36, p. 535). For Venus (§ 37, p. 536) he finds `88″`.

**What this file proves.** The inclination is right (`inclination`), and fixes the sense of the
motions. The arc is `p − (α sin p cos i − β sin q)/sin i` (`shift_first`), and on the other orbit
`q − (α sin p − β sin q cos i)/sin i` (`shift_second`): both fractions of the page have the wrong
sign, and are interchanged. There is such a shift (`shift_exists`). With the author's numbers
`β sin q` is between `1″` and `1,4″` for Mars (`mars`), and near `−64″` for Venus (`venus`). If the
inclination of Mars does not change, as in the tables he uses, its motion is less than `28″`
(`mars_motion`). His `77″` does come from his formula (`mars_printed`).

**Limits.** The motions are taken to the first order, as on the page. The data (`α = 48″`, the arcs
and the inclinations) are the author's; for Venus the arc is `2ˢ 21° 24′ 53″` and the change
`−1880″`, his own numbers rightly added (the page has `2ˢ 21° 4′ 53″` and `−680″`).
-/

namespace Euler.E484

open Real Filter Topology

/-! ### The two orbits

The rectangular coordinates have the first axis through `N`, where the orbits cross, the second in
the plane of the first orbit `PN`, and the third perpendicular to it. The arc `PN` is `p`, the arc
`QN` is `q`, the angle `PNQ` is `i`. The two orbits turn about `P` and `Q`, in the same sense,
through the angles `a` and `b`. -/

/-- The point of the first orbit, turned through `a`, at the arc `s` from `P`. -/
noncomputable def pt₁ (p a s : ℝ) : ℝ × ℝ × ℝ :=
  (cos s * cos p + sin s * cos a * sin p, -cos s * sin p + sin s * cos a * cos p, -sin s * sin a)

/-- The point of the second orbit, turned through `b`, at the arc `s` from `Q`. -/
noncomputable def pt₂ (i q b s : ℝ) : ℝ × ℝ × ℝ :=
  (cos s * cos q + sin s * cos b * sin q,
    (-cos s * sin q + sin s * cos b * cos q) * cos i + sin s * sin b * sin i,
    (-cos s * sin q + sin s * cos b * cos q) * sin i - sin s * sin b * cos i)

/-- The product of the cosines. -/
def dot (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The pole of the first orbit. -/
noncomputable def pole₁ (p a : ℝ) : ℝ × ℝ × ℝ := (sin p * sin a, cos p * sin a, cos a)

/-- The pole of the second orbit. -/
noncomputable def pole₂ (i q b : ℝ) : ℝ × ℝ × ℝ :=
  (sin q * sin b, cos q * sin b * cos i - cos b * sin i, cos q * sin b * sin i + cos b * cos i)

@[euler "E484, 532"]
theorem on_orbit₁ (p a s : ℝ) : dot (pt₁ p a s) (pole₁ p a) = 0 := by
  simp only [dot, pt₁, pole₁]
  linear_combination sin s * cos a * sin a * sin_sq_add_cos_sq p

@[euler "E484, 532"]
theorem on_orbit₂ (i q b s : ℝ) : dot (pt₂ i q b s) (pole₂ i q b) = 0 := by
  simp only [dot, pt₂, pole₂]
  linear_combination sin s * cos b * sin b * sin_sq_add_cos_sq q +
    ((-cos s * sin q + sin s * cos b * cos q) * cos q * sin b - sin s * sin b * cos b) *
      sin_sq_add_cos_sq i

/-- Before the motion the orbits cross in `N`, at the arcs `p` and `q`. -/
@[euler "E484, 532"]
theorem node (i p q : ℝ) : pt₁ p 0 p = (1, 0, 0) ∧ pt₂ i q 0 q = (1, 0, 0) := by
  have h1 := sin_sq_add_cos_sq p
  have h2 := sin_sq_add_cos_sq q
  constructor <;> ext <;> simp [pt₁, pt₂] <;> first | (left; ring) | linarith

/-- **p. 532, § 31**: the inclination grows by `α cos p − β cos q`, as the page has it. This fixes
the sense of the two motions. -/
@[euler "E484, 532"]
theorem inclination (i p q α β : ℝ) :
    HasDerivAt (fun n => dot (pole₁ p (α * n)) (pole₂ i q (β * n)))
      (-sin i * (α * cos p - β * cos q)) 0 := by
  have la : HasDerivAt (fun n : ℝ => α * n) α 0 := by simpa using (hasDerivAt_id' 0).const_mul α
  have lb : HasDerivAt (fun n : ℝ => β * n) β 0 := by simpa using (hasDerivAt_id' 0).const_mul β
  simp only [dot, pole₁, pole₂]
  refine ((((la.sin.const_mul (sin p)).fun_mul (lb.sin.const_mul (sin q))).fun_add
    ((la.sin.const_mul (cos p)).fun_mul (((lb.sin.const_mul (cos q)).mul_const (cos i)).fun_sub
      (lb.cos.mul_const (sin i))))).fun_add
    (la.cos.fun_mul (((lb.sin.const_mul (cos q)).mul_const (sin i)).fun_add
      (lb.cos.mul_const (cos i))))).congr_deriv ?_
  simp
  ring

/-- **p. 534, § 34**: the shift `x` of the node on the first orbit. Euler has
`Pn = p + (nα sin p − nβ sin q cos i)/sin i`. -/
@[euler "E484, 534"]
theorem shift_first {i p q α β x' : ℝ} (hi : sin i ≠ 0) {x : ℝ → ℝ} (h0 : x 0 = 0)
    (hx : HasDerivAt x x' 0)
    (h : ∀ᶠ n in 𝓝 0, dot (pt₁ p (α * n) (p + x n)) (pole₂ i q (β * n)) = 0) :
    x' = -(α * sin p * cos i - β * sin q) / sin i := by
  have la : HasDerivAt (fun n : ℝ => α * n) α 0 := by simpa using (hasDerivAt_id' 0).const_mul α
  have lb : HasDerivAt (fun n : ℝ => β * n) β 0 := by simpa using (hasDerivAt_id' 0).const_mul β
  have lx := hx.const_add p
  have H : HasDerivAt (fun n => dot (pt₁ p (α * n) (p + x n)) (pole₂ i q (β * n))) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h
  simp only [dot, pt₁, pole₂] at H
  have sa := lx.sin.fun_mul la.cos
  have K := ((((lx.cos.mul_const (cos p)).fun_add (sa.mul_const (sin p))).fun_mul
      (lb.sin.const_mul (sin q))).fun_add
    (((lx.cos.fun_neg.mul_const (sin p)).fun_add (sa.mul_const (cos p))).fun_mul
      (((lb.sin.const_mul (cos q)).mul_const (cos i)).fun_sub (lb.cos.mul_const (sin i))))).fun_add
    ((lx.sin.fun_neg.fun_mul la.sin).fun_mul
      (((lb.sin.const_mul (cos q)).mul_const (sin i)).fun_add (lb.cos.mul_const (cos i))))
  have E := H.unique K
  simp only [h0, mul_zero, sin_zero, cos_zero, add_zero] at E
  rw [eq_div_iff hi]
  linear_combination E + (β * sin q - x' * sin i) * sin_sq_add_cos_sq p

/-- **p. 534, § 34**: the shift `y` of the node on the second orbit. Euler has
`Qn = q + (nα sin p cos i − nβ sin q)/sin i`. -/
@[euler "E484, 534"]
theorem shift_second {i p q α β y' : ℝ} (hi : sin i ≠ 0) {y : ℝ → ℝ} (h0 : y 0 = 0)
    (hy : HasDerivAt y y' 0)
    (h : ∀ᶠ n in 𝓝 0, dot (pt₂ i q (β * n) (q + y n)) (pole₁ p (α * n)) = 0) :
    y' = -(α * sin p - β * sin q * cos i) / sin i := by
  have la : HasDerivAt (fun n : ℝ => α * n) α 0 := by simpa using (hasDerivAt_id' 0).const_mul α
  have lb : HasDerivAt (fun n : ℝ => β * n) β 0 := by simpa using (hasDerivAt_id' 0).const_mul β
  have ly := hy.const_add q
  have H : HasDerivAt (fun n => dot (pt₂ i q (β * n) (q + y n)) (pole₁ p (α * n))) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h
  simp only [dot, pt₂, pole₁] at H
  have sb := ly.sin.fun_mul lb.cos
  have sc := ly.sin.fun_mul lb.sin
  have r := (ly.cos.fun_neg.mul_const (sin q)).fun_add (sb.mul_const (cos q))
  have K := ((((ly.cos.mul_const (cos q)).fun_add (sb.mul_const (sin q))).fun_mul
      (la.sin.const_mul (sin p))).fun_add
    (((r.mul_const (cos i)).fun_add (sc.mul_const (sin i))).fun_mul
      (la.sin.const_mul (cos p)))).fun_add
    (((r.mul_const (sin i)).fun_sub (sc.mul_const (cos i))).fun_mul la.cos)
  have E := H.unique K
  simp only [h0, mul_zero, sin_zero, cos_zero, add_zero] at E
  rw [eq_div_iff hi]
  linear_combination -E - (α * sin p + y' * sin i) * sin_sq_add_cos_sq q

/-- There is such a shift: the orbits do cross near `N`. -/
@[euler "E484, 534"]
theorem shift_exists {i : ℝ} (p q α β : ℝ) (hi : sin i ≠ 0) :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧ DifferentiableAt ℝ x 0 ∧
      ∀ᶠ n in 𝓝 0, dot (pt₁ p (α * n) (p + x n)) (pole₂ i q (β * n)) = 0 := by
  let A : ℝ → ℝ := fun n => dot (cos p, -sin p, 0) (pole₂ i q (β * n))
  let B : ℝ → ℝ := fun n =>
    -dot (cos (α * n) * sin p, cos (α * n) * cos p, -sin (α * n)) (pole₂ i q (β * n))
  have hd : A 0 * sin p + B 0 * cos p = sin i := by
    simp only [A, B, dot, pole₂, mul_zero, sin_zero, cos_zero]
    linear_combination sin i * sin_sq_add_cos_sq p
  have hn : A 0 * cos p - B 0 * sin p = 0 := by
    simp only [A, B, dot, pole₂, mul_zero, sin_zero, cos_zero]
    ring
  have dA : Differentiable ℝ A := by unfold A dot pole₂; fun_prop
  have dB : Differentiable ℝ B := by unfold B dot pole₂; fun_prop
  have dD : Differentiable ℝ fun n => A n * sin p + B n * cos p := by fun_prop
  refine ⟨fun n => arctan ((A n * cos p - B n * sin p) / (A n * sin p + B n * cos p)), ?_, ?_, ?_⟩
  · simp only [hn, zero_div, arctan_zero]
  · exact (DifferentiableAt.fun_div (by fun_prop) (dD 0) (by rw [hd]; exact hi)).arctan
  · filter_upwards [(dD 0).continuousAt.eventually_ne (by simp only [hd]; exact hi)] with n hD
    set z := arctan ((A n * cos p - B n * sin p) / (A n * sin p + B n * cos p)) with hz
    have hc := (cos_arctan_pos ((A n * cos p - B n * sin p) / (A n * sin p + B n * cos p))).ne'
    rw [← hz] at hc
    have ht : sin z * (A n * sin p + B n * cos p) = cos z * (A n * cos p - B n * sin p) := by
      have := tan_arctan ((A n * cos p - B n * sin p) / (A n * sin p + B n * cos p))
      rw [← hz, tan_eq_sin_div_cos, div_eq_div_iff hc hD] at this
      linarith
    have : dot (pt₁ p (α * n) (p + z)) (pole₂ i q (β * n)) =
        cos (p + z) * A n - sin (p + z) * B n := by
      simp only [A, B, dot, pt₁]; ring
    rw [this, cos_add, sin_add]
    linear_combination -ht

/-! ### Mars and Venus -/

/-- Degrees, minutes and seconds, in parts of the radius. -/
noncomputable def deg (d m s : ℝ) : ℝ := (d + m / 60 + s / 3600) * (π / 180)

theorem deg_bounds {x y : ℝ} (h : 0 < x) (e : x = y * (π / 180)) :
    3.141592 * (y / 180) < x ∧ x < 3.141593 * (y / 180) := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hy : 0 < y := by
    by_contra hy
    have : y * (π / 180) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hy) (by positivity)
    linarith
  subst e
  constructor <;> nlinarith

theorem sin_small {x : ℝ} (h0 : 0 < x) :
    x - x ^ 3 / 4 < sin x ∧ sin x < x ∧ 1 - x ^ 2 / 2 ≤ cos x ∧ cos x ≤ 1 :=
  ⟨by linarith [sin_gt_sub_cube h0, pow_pos h0 3], sin_lt h0,
    one_sub_sq_div_two_le_cos, cos_le_one x⟩

/-- The inclination of Mars. -/
theorem mars_i : 0.03226 < sin (deg 1 50 57) ∧ sin (deg 1 50 57) < 0.032275 ∧
    0.99947 < cos (deg 1 50 57) ∧ cos (deg 1 50 57) ≤ 1 := by
  have h0 : 0 < deg 1 50 57 := by unfold deg; positivity
  obtain ⟨b1, b2⟩ := deg_bounds h0 rfl
  obtain ⟨s1, s2, s3, s4⟩ := sin_small h0
  generalize deg 1 50 57 = x at *
  norm_num at b1 b2
  have : x ^ 2 ≤ 0.032275 ^ 2 := by gcongr; linarith
  have : x ^ 3 ≤ 0.032275 ^ 3 := by gcongr; linarith
  refine ⟨by linarith, by linarith, by linarith, s4⟩

/-- The arc `p` of Mars, `60° − 5° 8′`. -/
theorem mars_p : 0.8177 < sin (deg 54 52 0) ∧ sin (deg 54 52 0) < 0.8215 ∧
    0 < cos (deg 54 52 0) ∧ cos (deg 54 52 0) < 0.5777 := by
  have h0 : 0 < deg 5 8 0 := by unfold deg; positivity
  have e : deg 54 52 0 = π / 3 - deg 5 8 0 := by unfold deg; ring
  obtain ⟨b1, b2⟩ := deg_bounds h0 rfl
  obtain ⟨s1, s2, s3, s4⟩ := sin_small h0
  rw [e, sin_sub, cos_sub, sin_pi_div_three, cos_pi_div_three]
  generalize deg 5 8 0 = x at *
  norm_num at b1 b2
  have q1 : 1.73205 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √3 < 1.73206 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have : x ^ 2 ≤ 0.0896 ^ 2 := by gcongr; linarith
  have : x ^ 3 ≤ 0.0896 ^ 3 := by gcongr; linarith
  have c1 : 0.99598 < cos x := by linarith
  have d1 : 0.0893 < sin x := by linarith
  have d2 : sin x < 0.0896 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **p. 534, § 35**: Mars. In a century the arc `Pn` diminishes by `1180″`; `α = 48″`. The part
`β sin q` of the motion of its orbit is then a little more than `1″`; Euler finds `77″`. -/
@[euler "E484, 534"]
theorem mars {B : ℝ}
    (h : -1180 = -(48 * sin (deg 54 52 0) * cos (deg 1 50 57) - B) / sin (deg 1 50 57)) :
    1 < B ∧ B < 1.4 := by
  obtain ⟨i1, i2, i3, i4⟩ := mars_i
  obtain ⟨p1, p2, -, -⟩ := mars_p
  rw [eq_div_iff (by linarith)] at h
  constructor <;> nlinarith

/-- **p. 534, § 35**: Euler's `77″` does follow from his formula. -/
@[euler "E484, 534"]
theorem mars_printed {B : ℝ}
    (h : -1180 = (48 * sin (deg 54 52 0) - B * cos (deg 1 50 57)) / sin (deg 1 50 57)) :
    77 < B ∧ B < 78 := by
  obtain ⟨i1, i2, i3, i4⟩ := mars_i
  obtain ⟨p1, p2, -, -⟩ := mars_p
  rw [eq_div_iff (by linarith)] at h
  constructor <;> nlinarith

/-- **p. 535, § 36**: « certi sumus, motum secularem orbitae Martis maiorem esse quam 77 ». If the
inclination does not change, as in both tables, the motion `β` is less than `28″`. -/
@[euler "E484, 535"]
theorem mars_motion {β q : ℝ} (hβ : 0 ≤ β)
    (h : -1180 = -(48 * sin (deg 54 52 0) * cos (deg 1 50 57) - β * sin q) / sin (deg 1 50 57))
    (h' : 48 * cos (deg 54 52 0) - β * cos q = 0) : β < 28 := by
  obtain ⟨b1, b2⟩ := mars h
  obtain ⟨-, -, p3, p4⟩ := mars_p
  have h1 : (β * cos q) ^ 2 ≤ 27.75 ^ 2 := by
    have : β * cos q = 48 * cos (deg 54 52 0) := by linarith
    rw [this]; gcongr; linarith
  have h2 : (β * sin q) ^ 2 ≤ 1.4 ^ 2 := by gcongr
  have h3 : β ^ 2 = (β * sin q) ^ 2 + (β * cos q) ^ 2 := by
    linear_combination -β ^ 2 * sin_sq_add_cos_sq q
  nlinarith

/-- **p. 536, § 37**: Venus. The arc is `2ˢ 21° 24′ 53″` and it diminishes by `1880″`. Then
`β sin q` is nearly `−64″`; Euler, with a slip in the addition besides, finds `88″`. -/
@[euler "E484, 536"]
theorem venus {B : ℝ}
    (h : -1880 = -(48 * sin (deg 81 24 53) * cos (deg 3 23 20) - B) / sin (deg 3 23 20)) :
    -64 < B ∧ B < -63.5 := by
  have h0 : 0 < deg 3 23 20 := by unfold deg; positivity
  obtain ⟨b1, b2⟩ := deg_bounds h0 rfl
  obtain ⟨s1, s2, s3, s4⟩ := sin_small h0
  have k0 : 0 < deg 8 35 7 := by unfold deg; positivity
  obtain ⟨c1, c2⟩ := deg_bounds k0 rfl
  have e : deg 81 24 53 = π / 2 - deg 8 35 7 := by unfold deg; ring
  rw [e, sin_pi_div_two_sub] at h
  generalize deg 3 23 20 = x at *
  generalize deg 8 35 7 = y at *
  norm_num at b1 b2 c1 c2
  have x2 : x ^ 2 ≤ 0.05915 ^ 2 := by gcongr; linarith
  have x3 : x ^ 3 ≤ 0.05915 ^ 3 := by gcongr; linarith
  have y2 : y ^ 2 ≤ 0.14985 ^ 2 := by gcongr; linarith
  have y2' : 0.14983 ^ 2 ≤ y ^ 2 := by gcongr; linarith
  have y4 : y ^ 4 ≤ 0.14985 ^ 4 := by gcongr; linarith
  have k1 : 0.9887 < cos y := by linarith [one_sub_sq_div_two_le_cos (x := y)]
  have k2 : cos y < 0.9889 := by
    have := (abs_le.1 (cos_bound (x := y) (by rw [abs_of_pos k0]; linarith))).2
    rw [abs_of_pos k0] at this
    linarith
  have i1 : 0.05909 < sin x := by linarith
  have i2 : sin x < 0.05915 := by linarith
  have i3 : 0.998 < cos x := by linarith
  rw [eq_div_iff (by linarith)] at h
  constructor <;> nlinarith

end Euler.E484
