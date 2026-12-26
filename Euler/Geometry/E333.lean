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

**Limits.** The formula of § 14 for the curvature of a normal section, the quotient of the two
fundamental forms, is taken as the definition; it is not derived here from the section itself. For
the ellipsoid, § 21 is drawn from the formula of § 18.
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

end Euler.E333
