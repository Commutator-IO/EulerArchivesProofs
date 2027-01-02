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
# Euler, E333: the curvature of surfaces (§§ 10–14, 21 and 23–29, pp. 129–142)

Leonhard Euler, « Recherches sur la courbure des surfaces », Mémoires de l'académie des sciences de
Berlin 16 (1767), pp. 119–143.

**What the pages state.** At a point of a surface with `dz = p dx + q dy`, take the sections by the
planes through the normal, `φ` being the angle with the one that is perpendicular to the base. § 10
gives the radius of curvature of each. §§ 26–29, the theorem that bears Euler's name: the sections
with the greatest and the least radius, `f` and `g`, are at right angles, and any other has the
radius `r = 2fg/(f + g − (f − g) cos 2φ)`. § 12: the tangent of the angle of the two sections
`s = 0` and `s = ∞` is `−1/(pq)`. § 13: when all the radii are equal. § 21: the radius
`v³/(vv cos²φ + nnaa sin²φ)` for an ellipsoid.

**What this file proves.** The formula of § 10 from that of § 14, and that its `φ` is the angle of
the sections (`section_10`, `section_10_angle`); the theorem, also where the least and the greatest
have opposite signs, for the curvatures `1/r` (`section_26`), and in Euler's form (`section_29`); §
13 (`section_13`). In § 12 the tangent is `−√(1 + pp + qq)/(pq)` (`section_12`), so the printed
value is always wrong (`section_12_printed`). In § 21 read `mnaa` for `nnaa` (`section_21`).

**The section itself.** The formula of § 14 from the section itself: for `z = f(x, y)` twice
continuously differentiable at the point, the plane through the normal in the direction
`dx : dy = a : b` cuts the surface, near the point, exactly along a curve `τ = h(σ)` of that plane
(orthonormal coordinates along the tangent and the downward normal, `section_frame`), given by the
implicit function theorem; `h'(0) = 0`, and its curvature `h''/(1 + h'²)^(3/2)` at the point is the
quotient `K` (`section_14`, from `section_14_of_curve`, which holds for any such curve). For the
ellipsoid, Euler's expression of § 18 is `K` with `p = −mx/z`, `q = −ny/z` and their derivatives,
above the base (`section_18_of_14`).

**Limits.** In `section_18_of_14` the values of `p`, `q` and of their derivatives for the ellipsoid
are written in, not computed in Lean from `z = √(aa − mxx − nyy)`, and the formula holds for `z > 0`
only, where the ellipsoid is a graph over the base. § 21, on the base `z = 0`, where the ellipsoid
is not a graph over it, is still drawn from the formula of § 18 (`section_21`); it is not derived
from the section.
-/

namespace Euler.E333

open Real

/-- `√(1 + pp + qq)`. -/
@[euler "E333, 129"]
noncomputable def u (p q : ℝ) : ℝ := √(1 + p ^ 2 + q ^ 2)

/-- The curvature `1/r`, with Euler's sign, of the normal section that leaves the point in the
direction `dx : dy = a : b`; `R`, `S`, `T` stand for `dp/dx`, `dp/dy`, `dq/dy`. -/
@[euler "E333, 131, 132"]
noncomputable def K (p q R S T a b : ℝ) : ℝ :=
  -(R * a ^ 2 + 2 * S * a * b + T * b ^ 2) /
    (u p q * (a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2))

/-- The direction of the section `φ`. -/
@[euler "E333, 129, 130"]
noncomputable def dx (p q φ : ℝ) : ℝ := p * cos φ - q * u p q * sin φ

/-- The direction of the section `φ`. -/
@[euler "E333, 129, 130"]
noncomputable def dy (p q φ : ℝ) : ℝ := q * cos φ + p * u p q * sin φ

theorem u_pos (p q : ℝ) : 0 < u p q := sqrt_pos.2 (by positivity)

theorem u_sq (p q : ℝ) : u p q ^ 2 = 1 + p ^ 2 + q ^ 2 := sq_sqrt (by positivity)

theorem length_sq (p q φ : ℝ) : dx p q φ ^ 2 + dy p q φ ^ 2 +
    (p * dx p q φ + q * dy p q φ) ^ 2 = (p ^ 2 + q ^ 2) * u p q ^ 2 := by
  simp only [dx, dy]
  linear_combination ((p ^ 2 + q ^ 2) * u p q ^ 2) * sin_sq_add_cos_sq φ -
    ((p ^ 2 + q ^ 2) * cos φ ^ 2) * u_sq p q

/-- **§ 10**: the curvature of the section `φ`. -/
@[euler "E333, 129, 130"]
theorem section_10 (p q R S T φ : ℝ) : K p q R S T (dx p q φ) (dy p q φ) =
    -(dx p q φ ^ 2 * R + dy p q φ ^ 2 * T + 2 * dx p q φ * dy p q φ * S) /
      (u p q ^ 3 * (p ^ 2 + q ^ 2)) := by
  rw [K, length_sq]
  congr 1 <;> ring

/-- **§§ 9 and 10**: `φ` is the angle between the tangents of the section and of the principal one,
which are perpendicular to the normal, so that it is the angle of the two planes: the scalar product
is the product of the lengths by `cos φ`. -/
@[euler "E333, 127, 128"]
theorem section_10_angle (p q φ : ℝ) :
    dx p q 0 * dx p q φ + dy p q 0 * dy p q φ +
      (p * dx p q 0 + q * dy p q 0) * (p * dx p q φ + q * dy p q φ) =
    √(dx p q 0 ^ 2 + dy p q 0 ^ 2 + (p * dx p q 0 + q * dy p q 0) ^ 2) *
      √(dx p q φ ^ 2 + dy p q φ ^ 2 + (p * dx p q φ + q * dy p q φ) ^ 2) * cos φ := by
  rw [length_sq, length_sq, mul_self_sqrt (by positivity), u_sq]
  simp only [dx, dy, cos_zero, sin_zero]
  ring

/-- **§§ 23 and 26**, for the general formula `P cos²φ + Q sin²φ + 2N sin φ cos φ`. -/
theorem axes (P Q N : ℝ) : ∃ φ₀ k₁ k₂ : ℝ, k₁ ≤ k₂ ∧ ∀ φ,
    P * cos (φ₀ + φ) ^ 2 + Q * sin (φ₀ + φ) ^ 2 + 2 * N * sin (φ₀ + φ) * cos (φ₀ + φ) =
      k₁ * cos φ ^ 2 + k₂ * sin φ ^ 2 := by
  -- the half of the angle whose cosine and sine are as `(Q − P)/2` and `−N`
  let c : ℂ := ⟨(Q - P) / 2, -N⟩
  have hc : ‖c‖ * cos c.arg = (Q - P) / 2 := Complex.norm_mul_cos_arg c
  have hs : ‖c‖ * sin c.arg = -N := Complex.norm_mul_sin_arg c
  refine ⟨c.arg / 2, (P + Q) / 2 - ‖c‖, (P + Q) / 2 + ‖c‖, by linarith [norm_nonneg c],
    fun φ ↦ ?_⟩
  have h2 : cos (c.arg / 2) ^ 2 - sin (c.arg / 2) ^ 2 = cos c.arg := by
    rw [← cos_two_mul']
    congr 1
    ring
  have h3 : 2 * sin (c.arg / 2) * cos (c.arg / 2) = sin c.arg := by
    rw [← sin_two_mul]
    congr 1
    ring
  have h4 := sin_sq_add_cos_sq (c.arg / 2)
  have h5 := sin_sq_add_cos_sq c.arg
  have h6 := sin_sq_add_cos_sq φ
  have e1 : P = (P + Q) / 2 - ‖c‖ * cos c.arg := by linarith
  have e2 : Q = (P + Q) / 2 + ‖c‖ * cos c.arg := by linarith
  have e3 : N = -(‖c‖ * sin c.arg) := by linarith
  have e4 : cos (c.arg / 2 + φ) ^ 2 - sin (c.arg / 2 + φ) ^ 2 =
      cos c.arg * (cos φ ^ 2 - sin φ ^ 2) - sin c.arg * (2 * sin φ * cos φ) := by
    rw [cos_add, sin_add, ← h2, ← h3]
    ring
  have e5 : 2 * sin (c.arg / 2 + φ) * cos (c.arg / 2 + φ) =
      sin c.arg * (cos φ ^ 2 - sin φ ^ 2) + cos c.arg * (2 * sin φ * cos φ) := by
    rw [cos_add, sin_add, ← h2, ← h3]
    linear_combination 0 * h4
  have e6 := sin_sq_add_cos_sq (c.arg / 2 + φ)
  generalize sin (c.arg / 2 + φ) = s at *
  generalize cos (c.arg / 2 + φ) = d at *
  generalize ‖c‖ = r at *
  generalize sin c.arg = σ at *
  generalize cos c.arg = γ at *
  generalize sin φ = x at *
  generalize cos φ = y at *
  linear_combination (d ^ 2 - (s ^ 2 + d ^ 2) / 2) * e1 + (s ^ 2 - (s ^ 2 + d ^ 2) / 2) * e2 +
    2 * s * d * e3 + (P + Q) / 2 * (e6 - h6) - r * γ * e4 - r * σ * e5 -
    r * (y ^ 2 - x ^ 2) * h5

/-- **§§ 26 and 27**, Euler's theorem on the curvature of surfaces: there is a section `φ₀` such
that the section at the angle `φ` with it has the curvature `k₁ cos²φ + k₂ sin²φ`. So `k₁` and `k₂`
are the least and the greatest, and belong to two sections at right angles. -/
@[euler "E333, 141, 142"]
theorem section_26 {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) (R S T : ℝ) : ∃ φ₀ k₁ k₂ : ℝ, k₁ ≤ k₂ ∧
    (∀ φ, K p q R S T (dx p q (φ₀ + φ)) (dy p q (φ₀ + φ)) = k₁ * cos φ ^ 2 + k₂ * sin φ ^ 2) ∧
      ∀ φ, k₁ ≤ K p q R S T (dx p q φ) (dy p q φ) ∧ K p q R S T (dx p q φ) (dy p q φ) ≤ k₂ := by
  have hpq : p ^ 2 + q ^ 2 ≠ 0 := by
    rcases h with h | h <;> positivity
  have hu := (u_pos p q).ne'
  obtain ⟨φ₀, k₁, k₂, hk, key⟩ := axes
    (-(p ^ 2 * R + q ^ 2 * T + 2 * p * q * S) / (u p q ^ 3 * (p ^ 2 + q ^ 2)))
    (-(u p q ^ 2 * (q ^ 2 * R + p ^ 2 * T - 2 * p * q * S)) / (u p q ^ 3 * (p ^ 2 + q ^ 2)))
    (-(u p q * (-(p * q * R) + p * q * T + (p ^ 2 - q ^ 2) * S)) / (u p q ^ 3 * (p ^ 2 + q ^ 2)))
  have e (φ : ℝ) : K p q R S T (dx p q (φ₀ + φ)) (dy p q (φ₀ + φ)) =
      k₁ * cos φ ^ 2 + k₂ * sin φ ^ 2 := by
    rw [← key, section_10, dx, dy]
    ring
  refine ⟨φ₀, k₁, k₂, hk, e, fun φ ↦ ?_⟩
  have := e (φ - φ₀)
  rw [add_sub_cancel] at this
  rw [this]
  have h1 := sin_sq_add_cos_sq (φ - φ₀)
  have h2 := mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (sin (φ - φ₀)))
  have h3 := mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (cos (φ - φ₀)))
  constructor
  · linear_combination h2 - k₁ * h1
  · linear_combination h3 + k₂ * h1

/-- **§ 29** (printed 30): the form of the theorem with the greatest and the least radius. -/
@[euler "E333, 142"]
theorem section_29 {f g φ : ℝ} (hf : 0 < f) (hg : 0 < g) :
    1 / (1 / f * cos φ ^ 2 + 1 / g * sin φ ^ 2) =
      2 * f * g / (f + g - (f - g) * cos (2 * φ)) := by
  have h := sin_sq_add_cos_sq φ
  have e : f + g - (f - g) * cos (2 * φ) = 2 * (g * cos φ ^ 2 + f * sin φ ^ 2) := by
    rw [cos_two_mul']
    linear_combination -(f + g) * h
  have h0 : 0 < g * cos φ ^ 2 + f * sin φ ^ 2 := by
    rcases eq_or_ne (sin φ) 0 with h1 | h1
    · have : cos φ ^ 2 = 1 := by
        rw [h1] at h
        linarith
      rw [this]
      positivity
    · positivity
  rw [e, show 1 / f * cos φ ^ 2 + 1 / g * sin φ ^ 2 =
    (g * cos φ ^ 2 + f * sin φ ^ 2) / (f * g) by field_simp]
  field_simp

/-- **§ 13**: all the sections have the same curvature `−c/u` if and only if `dp/dx`, `dq/dy`,
`dp/dy` are as `1 + pp`, `1 + qq`, `pq`. -/
@[euler "E333, 131"]
theorem section_13 (p q R S T c : ℝ) :
    (∀ a b, a ≠ 0 ∨ b ≠ 0 → K p q R S T a b = -c / u p q) ↔
      R = c * (1 + p ^ 2) ∧ T = c * (1 + q ^ 2) ∧ S = c * (p * q) := by
  have hu := (u_pos p q).ne'
  have e {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : K p q R S T a b = -c / u p q ↔
      R * a ^ 2 + 2 * S * a * b + T * b ^ 2 = c * (a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2) := by
    have h0 : a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2 ≠ 0 := by
      rcases h with h | h <;> positivity
    rw [K, div_eq_div_iff (mul_ne_zero hu h0) hu]
    constructor
    · intro h1
      refine mul_right_cancel₀ hu ?_
      linear_combination -h1
    · intro h1
      linear_combination -u p q * h1
  constructor
  · intro h
    have h1 := (e (.inl one_ne_zero)).1 (h 1 0 (.inl one_ne_zero))
    have h2 := (e (.inr one_ne_zero)).1 (h 0 1 (.inr one_ne_zero))
    have h3 := (e (.inl one_ne_zero)).1 (h 1 1 (.inl one_ne_zero))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ a b h
    rw [e h]
    ring

/-- **§ 12**: the angle of the section `s = 0`, that is `dx = 0`. -/
@[euler "E333, 130"]
theorem tan_zero {p q φ : ℝ} (hq : q ≠ 0) (h : dx p q φ = 0) :
    cos φ ≠ 0 ∧ tan φ = p / (q * u p q) := by
  have hu := (u_pos p q).ne'
  rw [dx] at h
  have hc : cos φ ≠ 0 := by
    intro hc
    have h1 := sin_sq_add_cos_sq φ
    rw [hc, mul_zero, zero_sub, neg_eq_zero] at h
    have : sin φ = 0 := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hq hu)
    rw [hc, this] at h1
    norm_num at h1
  refine ⟨hc, ?_⟩
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc (mul_ne_zero hq hu)]
  linear_combination -h

/-- **§ 12**: the angle of the section `s = ∞`, that is `dy = 0`. -/
@[euler "E333, 131"]
theorem tan_infinity {p q φ : ℝ} (hp : p ≠ 0) (h : dy p q φ = 0) :
    cos φ ≠ 0 ∧ tan φ = -q / (p * u p q) := by
  have h' : dx q (-p) φ = 0 := by
    have : u q (-p) = u p q := by
      rw [u, u]
      congr 1
      ring
    rw [dx, this, ← h, dy]
    ring
  have hu := (u_pos p q).ne'
  obtain ⟨hc, -⟩ := tan_zero (neg_ne_zero.2 hp) h'
  refine ⟨hc, ?_⟩
  rw [dy] at h
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc (mul_ne_zero hp hu)]
  linear_combination h

/-- **§ 12, put right**: the tangent of the angle of the sections `s = 0` and `s = ∞` is
`−√(1 + pp + qq)/(pq)`. -/
@[euler "E333, 130, 131"]
theorem section_12 {p q φ φ' : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h0 : dx p q φ = 0)
    (h1 : dy p q φ' = 0) : tan (φ' - φ) = -u p q / (p * q) := by
  obtain ⟨hc, h⟩ := tan_zero hq h0
  obtain ⟨hc', h'⟩ := tan_infinity hp h1
  have hu := (u_pos p q).ne'
  have h2 := u_sq p q
  have hpq : p ^ 2 + q ^ 2 ≠ 0 := by positivity
  have e : tan (φ' - φ) = (tan φ' - tan φ) / (1 + tan φ' * tan φ) := by
    refine tan_sub' ⟨fun k hk ↦ hc' ?_, fun k hk ↦ hc ?_⟩
    · exact cos_eq_zero_iff.2 ⟨k, hk⟩
    · exact cos_eq_zero_iff.2 ⟨k, hk⟩
  have e1 : 1 + -q / (p * u p q) * (p / (q * u p q)) = (p ^ 2 + q ^ 2) / u p q ^ 2 := by
    field_simp
    linear_combination h2
  have e2 : -q / (p * u p q) - p / (q * u p q) = -(p ^ 2 + q ^ 2) / (p * q * u p q) := by
    field_simp
    ring
  rw [e, h, h', e1, e2]
  field_simp

/-- **§ 12**: the printed value `−1/(pq)` is always wrong. -/
@[euler "E333, 131"]
theorem section_12_printed {p q φ φ' : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h0 : dx p q φ = 0)
    (h1 : dy p q φ' = 0) : tan (φ' - φ) ≠ -1 / (p * q) := by
  rw [section_12 hp hq h0 h1]
  intro h4
  have h2 : -u p q = -1 := by
    have : p * q ≠ 0 := mul_ne_zero hp hq
    exact (div_left_inj₀ this).1 h4
  have h3 := u_sq p q
  rw [neg_inj.1 h2] at h3
  have : 0 < p ^ 2 := by positivity
  nlinarith [sq_nonneg q]

/-- **§ 18**: the curvature for the ellipsoid `zz = aa − mxx − nyy`, with `vv = mmxx + nnyy + zz`.
-/
@[euler "E333, 136"]
noncomputable def ellipsoid (m n a x y z v φ : ℝ) : ℝ :=
  (a ^ 2 * (m ^ 3 * x ^ 2 + n ^ 3 * y ^ 2) - m * n * (m - n) ^ 2 * x ^ 2 * y ^ 2) /
      (v ^ 3 * (m ^ 2 * x ^ 2 + n ^ 2 * y ^ 2)) * cos φ ^ 2 -
    2 * m * n * (m - n) * x * y * z / (v ^ 2 * (m ^ 2 * x ^ 2 + n ^ 2 * y ^ 2)) * sin φ * cos φ +
    m * n * (m * x ^ 2 + n * y ^ 2) / (v * (m ^ 2 * x ^ 2 + n ^ 2 * y ^ 2)) * sin φ ^ 2

/-- **§ 21, put right**: on the base, `z = 0`, the radius is `v³/(vv cos²φ + mnaa sin²φ)`; and the
printed one, with `nnaa`, is wrong for the section by the base itself, unless `m = n`. -/
@[euler "E333, 137"]
theorem section_21 {m n a x y v : ℝ} (hn : 0 < n) (ha : 0 < a) (hv : 0 < v)
    (h : a ^ 2 = m * x ^ 2 + n * y ^ 2) (hv2 : v ^ 2 = m ^ 2 * x ^ 2 + n ^ 2 * y ^ 2) :
    (∀ φ, ellipsoid m n a x y 0 v φ =
      (v ^ 2 * cos φ ^ 2 + m * n * a ^ 2 * sin φ ^ 2) / v ^ 3) ∧
    (m ≠ n → ellipsoid m n a x y 0 v (π / 2) ≠
      (v ^ 2 * cos (π / 2) ^ 2 + n * n * a ^ 2 * sin (π / 2) ^ 2) / v ^ 3) := by
  have key (φ : ℝ) : ellipsoid m n a x y 0 v φ =
      (v ^ 2 * cos φ ^ 2 + m * n * a ^ 2 * sin φ ^ 2) / v ^ 3 := by
    have e : a ^ 2 * (m ^ 3 * x ^ 2 + n ^ 3 * y ^ 2) - m * n * (m - n) ^ 2 * x ^ 2 * y ^ 2 =
        v ^ 2 * v ^ 2 := by
      rw [h, hv2]
      ring
    rw [ellipsoid, e, ← hv2, ← h]
    field_simp
    ring
  refine ⟨key, fun hmn h1 ↦ hmn ?_⟩
  rw [key, cos_pi_div_two, sin_pi_div_two, div_left_inj₀ (by positivity)] at h1
  have h2 : (m - n) * (n * a ^ 2) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 (by positivity)

open Filter Topology

/-- The length `√(aa + bb + (pa + qb)²)` of the tangent `(a, b, pa + qb)`. -/
noncomputable def tangentLength (p q a b : ℝ) : ℝ := √(a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2)

/-- The point `σ e₁ + τ e₂` of the plane of the normal section, seen from the point `(x₀, y₀)`: `e₁`
is the unit tangent in the direction `dx : dy = a : b`, and `e₂ = (p, q, −1)/u` the unit normal
that points downwards. This is its projection on the base. -/
noncomputable def sectionBase (x₀ y₀ p q a b σ τ : ℝ) : ℝ × ℝ :=
  (x₀ + σ * (a / tangentLength p q a b) + τ * (p / u p q),
    y₀ + σ * (b / tangentLength p q a b) + τ * (q / u p q))

/-- The height of the same point. -/
noncomputable def sectionHeight (z₀ p q a b σ τ : ℝ) : ℝ :=
  z₀ + σ * ((p * a + q * b) / tangentLength p q a b) - τ * (1 / u p q)

theorem tangentLength_pos {p q a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < tangentLength p q a b := by
  apply sqrt_pos.2
  rcases hab with h | h <;> positivity

/-- The frame of the plane of the section: `e₁ = (a, b, pa + qb)/√(aa + bb + (pa + qb)²)` and
`e₂ = (p, q, −1)/u` are unit vectors, `e₂` is perpendicular to every tangent `(X, Y, pX + qY)` of
the surface, `e₁` among them, so that `σ` and `τ` are orthogonal coordinates in that plane. -/
theorem section_frame (p q : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (a / tangentLength p q a b) ^ 2 + (b / tangentLength p q a b) ^ 2 +
      ((p * a + q * b) / tangentLength p q a b) ^ 2 = 1 ∧
    (p / u p q) ^ 2 + (q / u p q) ^ 2 + (1 / u p q) ^ 2 = 1 ∧
    ∀ X Y : ℝ, X * (p / u p q) + Y * (q / u p q) + (p * X + q * Y) * -(1 / u p q) = 0 := by
  have hL := (tangentLength_pos (p := p) (q := q) hab).ne'
  have hL2 : tangentLength p q a b ^ 2 = a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2 :=
    sq_sqrt (by positivity)
  have hu := (u_pos p q).ne'
  refine ⟨?_, ?_, fun X Y ↦ by ring⟩
  · field_simp
    linear_combination -hL2
  · field_simp
    linear_combination -u_sq p q

/-- The derivation of **§ 14** from the section itself. Let the section of the surface by the plane
through the normal be, in that plane, the curve `τ = h(σ)`, `σ` along the tangent and `τ` along
the normal pointing downwards, both measured from the point; let `h` have the derivative `h'`
near the point, and `h'` the derivative `h₂` at it. Then `h'(0) = 0`, and `h₂`, which is then the
curvature `h''/(1 + h'²)^(3/2)` of the section at the point, is the quotient `K` of § 14. Here `fx`
and `fy` are `p` and `q` as functions of the point, with the derivatives `R, S` and `S, T` at it.
-/
@[euler "E333, 131, 132"]
theorem section_14_of_curve {f fx fy : ℝ × ℝ → ℝ} {x₀ y₀ z₀ p q R S T a b h₂ : ℝ}
    {h h' : ℝ → ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hf : ∀ᶠ z in 𝓝 (x₀, y₀), HasFDerivAt f
      (fx z • ContinuousLinearMap.fst ℝ ℝ ℝ + fy z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (hp : fx (x₀, y₀) = p) (hq : fy (x₀, y₀) = q)
    (hR : HasFDerivAt fx (R • ContinuousLinearMap.fst ℝ ℝ ℝ + S • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀, y₀))
    (hT : HasFDerivAt fy (S • ContinuousLinearMap.fst ℝ ℝ ℝ + T • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀, y₀))
    (h0 : h 0 = 0) (hh : ∀ᶠ σ in 𝓝 0, HasDerivAt h (h' σ) σ) (hh' : HasDerivAt h' h₂ 0)
    (hon : ∀ᶠ σ in 𝓝 0, f (sectionBase x₀ y₀ p q a b σ (h σ)) =
      sectionHeight z₀ p q a b σ (h σ)) :
    h' 0 = 0 ∧ h₂ = K p q R S T a b := by
  have hL := (tangentLength_pos (p := p) (q := q) hab).ne'
  have hu := (u_pos p q).ne'
  set L := tangentLength p q a b with hLdef
  set c : ℝ → ℝ × ℝ := fun σ ↦ sectionBase x₀ y₀ p q a b σ (h σ) with hc_def
  have hc : ∀ᶠ σ in 𝓝 0, HasDerivAt c (a / L + h' σ * (p / u p q), b / L + h' σ * (q / u p q))
      σ := by
    filter_upwards [hh] with σ hσ
    refine HasDerivAt.prodMk ?_ ?_
    · exact ((hasDerivAt_mul_const (a / L)).const_add x₀).add (hσ.mul_const (p / u p q))
    · exact ((hasDerivAt_mul_const (b / L)).const_add y₀).add (hσ.mul_const (q / u p q))
  have hc0 : c 0 = (x₀, y₀) := by simp [hc_def, sectionBase, h0]
  have hct : Tendsto c (𝓝 0) (𝓝 (x₀, y₀)) := by
    rw [← hc0]
    exact hc.self_of_nhds.continuousAt.tendsto
  set G' : ℝ → ℝ := fun σ ↦ fx (c σ) * (a / L + h' σ * (p / u p q)) +
    fy (c σ) * (b / L + h' σ * (q / u p q)) - ((p * a + q * b) / L - h' σ * (1 / u p q))
    with hG'
  have hG : ∀ᶠ σ in 𝓝 0, HasDerivAt
      (fun σ ↦ f (c σ) - sectionHeight z₀ p q a b σ (h σ)) (G' σ) σ := by
    filter_upwards [hh, hc, hct.eventually hf] with σ hσ hcσ hfσ
    have e1 := hfσ.comp_hasDerivAt σ hcσ
    have e2 : HasDerivAt (fun σ ↦ sectionHeight z₀ p q a b σ (h σ))
        ((p * a + q * b) / L - h' σ * (1 / u p q)) σ := by
      exact ((hasDerivAt_mul_const ((p * a + q * b) / L)).const_add z₀).sub
        (hσ.mul_const (1 / u p q))
    refine (e1.sub e2).congr_deriv ?_
    simp [hG']
  have hG0 : ∀ᶠ σ in 𝓝 0, G' σ = 0 := by
    filter_upwards [hG, hon.eventually_nhds] with σ hσ hon'
    have : HasDerivAt (fun σ ↦ f (c σ) - sectionHeight z₀ p q a b σ (h σ)) 0 σ := by
      refine (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hon'] with t ht
      simp [hc_def, ht]
    exact hσ.unique this
  have hu2 := u_sq p q
  have e0 : h' 0 = 0 := by
    have := hG0.self_of_nhds
    simp only [hG', hc0, hp, hq] at this
    have e : h' 0 * (L * u p q ^ 2) = 0 := by
      field_simp at this
      linear_combination this + L * h' 0 * hu2
    simpa [hu, hL] using e
  refine ⟨e0, ?_⟩
  -- the derivative of `G'` at the point
  have hR' : HasFDerivAt fx (R • ContinuousLinearMap.fst ℝ ℝ ℝ + S • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (c 0) := by rw [hc0]; exact hR
  have hT' : HasFDerivAt fy (S • ContinuousLinearMap.fst ℝ ℝ ℝ + T • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (c 0) := by rw [hc0]; exact hT
  have hx := hR'.comp_hasDerivAt (0 : ℝ) hc.self_of_nhds
  have hy := hT'.comp_hasDerivAt (0 : ℝ) hc.self_of_nhds
  have hD := ((hx.mul ((hh'.mul_const (p / u p q)).const_add (a / L))).add
    (hy.mul ((hh'.mul_const (q / u p q)).const_add (b / L)))).sub
    ((hh'.mul_const (1 / u p q)).const_sub ((p * a + q * b) / L))
  have hD0 : HasDerivAt G' 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hG0] with σ hσ
    exact hσ
  have hV := hD.unique hD0
  have hL2 : L ^ 2 = a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2 := sq_sqrt (by positivity)
  have hd : a ^ 2 + b ^ 2 + (p * a + q * b) ^ 2 ≠ 0 := by rw [← hL2]; positivity
  simp [hc0, hp, hq, e0] at hV
  rw [K, eq_div_iff (mul_ne_zero hu hd), ← hL2]
  field_simp at hV
  have e : u p q * (h₂ * (u p q * L ^ 2) + (R * a ^ 2 + 2 * S * a * b + T * b ^ 2)) = 0 := by
    linear_combination hV + h₂ * L ^ 2 * hu2
  linear_combination (mul_eq_zero.1 e).resolve_left hu

/-- A linear map of the plane is fixed by its values at `(1, 0)` and `(0, 1)`. -/
theorem clm_plane_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ × ℝ →L[ℝ] E) (v : ℝ × ℝ) : M v = v.1 • M (1, 0) + v.2 • M (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- **§ 14, from the section itself**: for a surface `z = f(x, y)`, `f` twice continuously
differentiable at the point, and a direction `dx : dy = a : b`, the plane through the normal cuts
the surface, near the point, exactly along a curve `τ = h(σ)` of that plane (`σ` along the
tangent, `τ` along the normal pointing downwards, both measured from the point), `h` twice
differentiable, with `h'(0) = 0`; and the curvature `h''/(1 + h'²)^(3/2)` of that curve at the
point is the quotient `K` of § 14 of the second fundamental form by the first, with Euler's sign
(positive when the section turns downwards). `p, q` are the first derivatives of `f` at the point,
`R, S, T` the second ones `∂²f/∂x²`, `∂²f/∂x∂y`, `∂²f/∂y²`. -/
@[euler "E333, 131, 132"]
theorem section_14 {f : ℝ × ℝ → ℝ} {x₀ y₀ p q R S T a b : ℝ} (hf : ContDiffAt ℝ 2 f (x₀, y₀))
    (hab : a ≠ 0 ∨ b ≠ 0) (hp : fderiv ℝ f (x₀, y₀) (1, 0) = p)
    (hq : fderiv ℝ f (x₀, y₀) (0, 1) = q)
    (hR : fderiv ℝ (fderiv ℝ f) (x₀, y₀) (1, 0) (1, 0) = R)
    (hS : fderiv ℝ (fderiv ℝ f) (x₀, y₀) (1, 0) (0, 1) = S)
    (hT : fderiv ℝ (fderiv ℝ f) (x₀, y₀) (0, 1) (0, 1) = T) :
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ ContDiffAt ℝ 2 h 0 ∧
      (∀ᶠ v in 𝓝 ((0 : ℝ), (0 : ℝ)), f (sectionBase x₀ y₀ p q a b v.1 v.2) =
        sectionHeight (f (x₀, y₀)) p q a b v.1 v.2 ↔ v.2 = h v.1) ∧
      deriv h 0 = 0 ∧ deriv (deriv h) 0 / (1 + deriv h 0 ^ 2) ^ (3 / 2 : ℝ) = K p q R S T a b := by
  -- the first derivative `f'` of `f` near the point, and its derivative at the point
  obtain ⟨f', ⟨U, hU, hf'⟩, hf'c⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.1 (show ContDiffAt ℝ ((1 : ℕ) + 1) f (x₀, y₀) from hf)
  have hf'e : ∀ᶠ z in 𝓝 (x₀, y₀), HasFDerivAt f (f' z) z := Filter.mem_of_superset hU hf'
  have hff : fderiv ℝ f =ᶠ[𝓝 (x₀, y₀)] f' := by
    filter_upwards [hf'e] with z hz
    exact hz.fderiv
  have hsymm := hf.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  rw [hff.fderiv_eq] at hR hS hT hsymm
  rw [← hsymm] at hS
  rw [hff.self_of_nhds] at hp hq
  have hD : HasFDerivAt f' (fderiv ℝ f' (x₀, y₀)) (x₀, y₀) :=
    (hf'c.differentiableAt (by simp)).hasFDerivAt
  set fx : ℝ × ℝ → ℝ := fun z ↦ f' z (1, 0)
  set fy : ℝ × ℝ → ℝ := fun z ↦ f' z (0, 1)
  have hfx : HasFDerivAt fx (R • ContinuousLinearMap.fst ℝ ℝ ℝ +
      S • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
    refine (hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x₀, y₀))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [clm_plane_apply (fderiv ℝ f' (x₀, y₀)) v]
    simp [← hR, ← hS, mul_comm]
  have hfy : HasFDerivAt fy (S • ContinuousLinearMap.fst ℝ ℝ ℝ +
      T • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
    refine (hD.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (x₀, y₀))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [clm_plane_apply (fderiv ℝ f' (x₀, y₀)) v]
    simp [← hT, ← hS, hsymm, mul_comm]
  have hfe : ∀ᶠ z in 𝓝 (x₀, y₀), HasFDerivAt f
      (fx z • ContinuousLinearMap.fst ℝ ℝ ℝ + fy z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    filter_upwards [hf'e] with z hz
    refine hz.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [clm_plane_apply (f' z) v]
    simp [fx, fy, mul_comm]
  have hu := (u_pos p q).ne'
  -- the equation of the section in its plane, and the implicit function theorem
  set F : ℝ × ℝ → ℝ := fun v ↦ f (sectionBase x₀ y₀ p q a b v.1 v.2) -
    sectionHeight (f (x₀, y₀)) p q a b v.1 v.2 with hF_def
  have hb0 : sectionBase x₀ y₀ p q a b 0 0 = (x₀, y₀) := by simp [sectionBase]
  have hF : ContDiffAt ℝ 2 F (0, 0) := by
    have hb : ContDiff ℝ 2 (fun v : ℝ × ℝ ↦ sectionBase x₀ y₀ p q a b v.1 v.2) := by
      unfold sectionBase
      fun_prop
    have hf0 : ContDiffAt ℝ 2 f (sectionBase x₀ y₀ p q a b ((0 : ℝ), (0 : ℝ)).1 (0, 0).2) := by
      simpa [hb0] using hf
    refine (hf0.comp ((0 : ℝ), (0 : ℝ)) hb.contDiffAt).sub ?_
    unfold sectionHeight
    fun_prop
  have hF0 : F (0, 0) = 0 := by simp [hF_def, hb0, sectionHeight]
  -- the derivative of `F` across the tangent is `u`
  have hτ : HasDerivAt (fun τ ↦ F (0, τ)) (u p q) 0 := by
    have hc : HasDerivAt (fun τ ↦ sectionBase x₀ y₀ p q a b 0 τ)
        (p / u p q, q / u p q) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using (hasDerivAt_mul_const (p / u p q)).const_add x₀
      · simpa using (hasDerivAt_mul_const (q / u p q)).const_add y₀
    have hf0 : HasFDerivAt f (fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fy (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (sectionBase x₀ y₀ p q a b 0 0) := by
      rw [hb0]
      exact hfe.self_of_nhds
    have e := (hf0.comp_hasDerivAt (0 : ℝ) hc).sub
      ((hasDerivAt_mul_const (1 / u p q)).const_sub (f (x₀, y₀)))
    have e' : (fun τ ↦ F (0, τ)) = f ∘ (fun τ ↦ sectionBase x₀ y₀ p q a b 0 τ) -
        fun τ ↦ f (x₀, y₀) - τ * (1 / u p q) := by
      funext τ
      simp [hF_def, sectionHeight]
    rw [e']
    refine e.congr_deriv ?_
    simp only [fx, fy, hp, hq]
    simp
    field_simp
    linear_combination -u_sq p q
  have hM1 : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = u p q := by
    have e := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    have e2 := e.unique hτ
    simpa using e2
  have hM : ∀ x : ℝ, (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) x = x * u p q := by
    intro x
    rw [← hM1, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hinv : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (u p q)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_
    · refine ContinuousLinearMap.ext_ring ?_
      rw [ContinuousLinearMap.comp_apply, hM]
      simp [hu]
    · refine ContinuousLinearMap.ext_ring ?_
      rw [ContinuousLinearMap.comp_apply, hM]
      simp [hu]
  set h := hF.implicitFunction (by simp) hinv
  have h0 : h 0 = 0 := hF.implicitFunction_apply_self (by simp) hinv
  have h2 : ContDiffAt ℝ 2 h 0 := hF.contDiffAt_implicitFunction (by simp) hinv
  have hiff : ∀ᶠ v in 𝓝 ((0 : ℝ), (0 : ℝ)), f (sectionBase x₀ y₀ p q a b v.1 v.2) =
      sectionHeight (f (x₀, y₀)) p q a b v.1 v.2 ↔ v.2 = h v.1 := by
    filter_upwards [hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with v hv
    rw [hF0] at hv
    rw [eq_comm (a := v.2), ← hv, hF_def, sub_eq_zero]
  -- the derivatives of `h`
  obtain ⟨g, ⟨V, hV, hg⟩, hgc⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.1 (show ContDiffAt ℝ ((1 : ℕ) + 1) h 0 from h2)
  have hh : ∀ᶠ σ in 𝓝 0, HasDerivAt h (g σ 1) σ :=
    Filter.mem_of_superset hV fun σ hσ ↦ (hg σ hσ).hasDerivAt
  have hh' : HasDerivAt (fun σ ↦ g σ 1) (deriv (fun σ ↦ g σ 1) 0) 0 :=
    ((hgc.differentiableAt (by simp)).clm_apply (differentiableAt_const _)).hasDerivAt
  have hd : deriv h =ᶠ[𝓝 0] fun σ ↦ g σ 1 := by
    filter_upwards [hh] with σ hσ
    exact hσ.deriv
  have hon : ∀ᶠ σ in 𝓝 0, f (sectionBase x₀ y₀ p q a b σ (h σ)) =
      sectionHeight (f (x₀, y₀)) p q a b σ (h σ) := by
    have ht : Tendsto (fun σ ↦ (σ, h σ)) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
      have := (continuousAt_id.prodMk h2.continuousAt).tendsto (x := (0 : ℝ))
      simpa [h0] using this
    filter_upwards [ht.eventually hiff] with σ hσ
    exact hσ.2 rfl
  obtain ⟨e0, e2⟩ := section_14_of_curve hab hfe hp hq hfx hfy h0 hh hh' hon
  refine ⟨h, h0, h2, hiff, ?_, ?_⟩
  · rw [hd.self_of_nhds]
    exact e0
  · rw [hd.self_of_nhds, hd.deriv_eq, ← e2]
    simp [e0]

/-- **§ 18 from § 14**: for the ellipsoid `zz = aa − mxx − nyy`, above the base (`z > 0`), with
`p = −mx/z`, `q = −ny/z` and their derivatives `dp/dx = −(mzz + mmxx)/z³`, `dp/dy = −mnxy/z³`,
`dq/dy = −(nzz + nnyy)/z³`, the curvature `K` of § 14 of the section `φ` is Euler's expression
of § 18 (`ellipsoid`). -/
@[euler "E333, 136"]
theorem section_18_of_14 {m n a x y z v φ : ℝ} (hz : 0 < z) (hv : 0 < v)
    (hxy : m * x ≠ 0 ∨ n * y ≠ 0) (h : z ^ 2 = a ^ 2 - m * x ^ 2 - n * y ^ 2)
    (hv2 : v ^ 2 = m ^ 2 * x ^ 2 + n ^ 2 * y ^ 2 + z ^ 2) :
    K (-(m * x / z)) (-(n * y / z)) (-(m * z ^ 2 + m ^ 2 * x ^ 2) / z ^ 3)
      (-(m * n * x * y) / z ^ 3) (-(n * z ^ 2 + n ^ 2 * y ^ 2) / z ^ 3)
      (dx (-(m * x / z)) (-(n * y / z)) φ) (dy (-(m * x / z)) (-(n * y / z)) φ) =
    ellipsoid m n a x y z v φ := by
  have hu : u (-(m * x / z)) (-(n * y / z)) = v / z := by
    rw [u, ← sqrt_sq (div_pos hv hz).le]
    congr 1
    field_simp
    linear_combination -hv2
  have hd : m ^ 2 * x ^ 2 + n ^ 2 * y ^ 2 ≠ 0 := by
    rcases hxy with h | h
    · have := pow_pos (sq_pos_of_ne_zero h) 1
      nlinarith [sq_nonneg (n * y)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (m * x)]
  have ha : a ^ 2 = z ^ 2 + m * x ^ 2 + n * y ^ 2 := by linear_combination -h
  rw [section_10, hu, dx, dy, hu, ellipsoid, ha]
  field_simp
  ring

end Euler.E333
