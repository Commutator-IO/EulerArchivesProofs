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
# Euler, E56: a term lost and a sign wrong (§§ 9, 26, pp. 166, 180)

Leonhard Euler, « Curvarum maximi minimive proprietate gaudentium inventio nova et facilis »,
Commentarii academiae scientiarum Petropolitanae 8 (1736, publ. 1741), pp. 159–190.

**What the pages state.** § 9: with `q = dy/ds` and `dx` constant, the equation
`2y dq² + q dy dq − qy ddq = ds dq − s ddq` becomes
`s ds² dds² + 2s dy² dds² = 3y ds dy dds² + s ds dy² d³s − y dy³ d³s`. § 26: the curve
`x = ap/(1+pp)²`, `y = (a+3app)/(2(1+pp)²)` has the equation
`y⁴ − 2y²x² + x⁴ = 18cx²y + 2cy³ − 27c²x²`.

**What this file proves.** § 9: the values of `dq` and `ddq` in terms of `ds`, `dds`, `d³s`
(`hasDerivAt_q`, `hasDerivAt_dq`), and with them the first equation is equivalent to the second
with the term `dx² dy² dds` added on the left (`equation`); without it the two agree only where
`dds = 0` (`printed_equation`). § 26: the term is `+2y²x²`, with `c = a/4` (`curve`); with the
printed sign no point of the curve satisfies the equation, unless `a = 0` or `p = 0`
(`printed_curve`).

**Limits.** `dy ≠ 0`. The first term of § 9 has a doubtful letter before it in the print, left out
here. The derivation of the curves themselves is not treated. -/

namespace Euler.E056

/-- With `S = ds/dx`, `p = dy/dx`, `S₂ = dds/dx²`: the values of `ddy` and of `dq`. -/
@[euler "E56, 166"]
theorem hasDerivAt_q {p S S₂ : ℝ → ℝ} (hS : ∀ x, S x ^ 2 = 1 + p x ^ 2) (hS0 : ∀ x, 0 < S x)
    (hp0 : ∀ x, p x ≠ 0) (dS : ∀ x, HasDerivAt S (S₂ x) x) (dp : Differentiable ℝ p) (x : ℝ) :
    HasDerivAt p (S x * S₂ x / p x) x ∧
      HasDerivAt (fun x ↦ p x / S x) (S₂ x / (p x * S x ^ 2)) x := by
  have h1 := (dS x).pow 2
  have h2 := ((dp x).hasDerivAt.pow 2).const_add 1
  have e : S ^ 2 = fun x ↦ 1 + (p ^ 2) x := by funext z; simpa using hS z
  rw [e] at h1
  have h3 := h1.unique h2
  have a := hS0 x
  have b := hp0 x
  have h4 : deriv p x = S x * S₂ x / p x := by
    rw [eq_div_iff b]
    push_cast at h3
    linarith
  have h5 := (dp x).hasDerivAt
  rw [h4] at h5
  refine ⟨h5, (h5.div (dS x) a.ne').congr_deriv ?_⟩
  have := hS x
  field_simp
  linear_combination S₂ x * this

/-- The value of `ddq`, with `S₃ = d³s/dx³`. -/
@[euler "E56, 166"]
theorem hasDerivAt_dq {p S S₂ : ℝ → ℝ} {S₃ : ℝ} (hS : ∀ x, S x ^ 2 = 1 + p x ^ 2)
    (hS0 : ∀ x, 0 < S x) (hp0 : ∀ x, p x ≠ 0) (dS : ∀ x, HasDerivAt S (S₂ x) x)
    (dp : Differentiable ℝ p) (x : ℝ) (dS₂ : HasDerivAt S₂ S₃ x) :
    HasDerivAt (fun x ↦ S₂ x / (p x * S x ^ 2))
      (S₃ / (p x * S x ^ 2) - S₂ x ^ 2 / (p x ^ 3 * S x) - 2 * S₂ x ^ 2 / (p x * S x ^ 3)) x := by
  have a := hS0 x
  have b := hp0 x
  refine (dS₂.div ((hasDerivAt_q hS hS0 hp0 dS dp x).1.mul ((dS x).pow 2))
    (mul_ne_zero b (by simpa using a.ne'))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- The equation of § 9 in `q`, for the values of `dq` and `ddq` just found, is the last one of the
section with the term `dx² dy² dds` added. -/
@[euler "E56, 166"]
theorem equation {y s p S A B : ℝ} (hS : S ^ 2 = 1 + p ^ 2) (hS0 : 0 < S) (hp : p ≠ 0) :
    2 * y * (A / (p * S ^ 2)) ^ 2 + p / S * p * (A / (p * S ^ 2)) -
        p / S * y * (B / (p * S ^ 2) - A ^ 2 / (p ^ 3 * S) - 2 * A ^ 2 / (p * S ^ 3)) =
      S * (A / (p * S ^ 2)) -
        s * (B / (p * S ^ 2) - A ^ 2 / (p ^ 3 * S) - 2 * A ^ 2 / (p * S ^ 3)) ↔
    s * S ^ 2 * A ^ 2 + 2 * s * p ^ 2 * A ^ 2 + p ^ 2 * A =
      3 * y * S * p * A ^ 2 + s * S * p ^ 2 * B - y * p ^ 3 * B := by
  have key : 2 * y * (A / (p * S ^ 2)) ^ 2 + p / S * p * (A / (p * S ^ 2)) -
        p / S * y * (B / (p * S ^ 2) - A ^ 2 / (p ^ 3 * S) - 2 * A ^ 2 / (p * S ^ 3)) -
      (S * (A / (p * S ^ 2)) -
        s * (B / (p * S ^ 2) - A ^ 2 / (p ^ 3 * S) - 2 * A ^ 2 / (p * S ^ 3))) =
      -(s * S ^ 2 * A ^ 2 + 2 * s * p ^ 2 * A ^ 2 + p ^ 2 * A -
        (3 * y * S * p * A ^ 2 + s * S * p ^ 2 * B - y * p ^ 3 * B)) / (p ^ 3 * S ^ 3) := by
    field_simp
    linear_combination (-2 * p * A ^ 2 * y - p ^ 2 * A * S) * hS
  rw [← sub_eq_zero, key, div_eq_zero_iff, neg_eq_zero, sub_eq_zero]
  exact or_iff_left (by positivity)

/-- The equation printed agrees with the right one only where `dds = 0`. -/
@[euler "E56, 166"]
theorem printed_equation {y s p S A B : ℝ} (hp : p ≠ 0)
    (h : s * S ^ 2 * A ^ 2 + 2 * s * p ^ 2 * A ^ 2 + p ^ 2 * A =
      3 * y * S * p * A ^ 2 + s * S * p ^ 2 * B - y * p ^ 3 * B)
    (h' : s * S ^ 2 * A ^ 2 + 2 * s * p ^ 2 * A ^ 2 =
      3 * y * S * p * A ^ 2 + s * S * p ^ 2 * B - y * p ^ 3 * B) : A = 0 := by
  have : p ^ 2 * A = 0 := by linarith
  simpa [hp] using this

/-- The curve of least resistance of § 26 satisfies `(x² + y²)² = 18cx²y + 2cy³ − 27c²x²`. -/
@[euler "E56, 180"]
theorem curve (a p : ℝ) :
    let x := a * p / (1 + p ^ 2) ^ 2
    let y := (a + 3 * a * p ^ 2) / (2 * (1 + p ^ 2) ^ 2)
    let c := a / 4
    y ^ 4 + 2 * y ^ 2 * x ^ 2 + x ^ 4 =
      18 * c * x ^ 2 * y + 2 * c * y ^ 3 - 27 * c ^ 2 * x ^ 2 := by
  have : 1 + p ^ 2 ≠ 0 := by positivity
  intro x y c
  simp only [x, y, c]
  field_simp
  ring

/-- With `−2y²x²`, as printed, no point of the curve satisfies the equation. -/
@[euler "E56, 180"]
theorem printed_curve {a p : ℝ} (ha : a ≠ 0) (hp : p ≠ 0) :
    let x := a * p / (1 + p ^ 2) ^ 2
    let y := (a + 3 * a * p ^ 2) / (2 * (1 + p ^ 2) ^ 2)
    let c := a / 4
    y ^ 4 - 2 * y ^ 2 * x ^ 2 + x ^ 4 ≠
      18 * c * x ^ 2 * y + 2 * c * y ^ 3 - 27 * c ^ 2 * x ^ 2 := by
  intro x y c h
  have h1 : y ^ 4 + 2 * y ^ 2 * x ^ 2 + x ^ 4 =
      18 * c * x ^ 2 * y + 2 * c * y ^ 3 - 27 * c ^ 2 * x ^ 2 := curve a p
  have h2 : (y * x) ^ 2 = 0 := by linarith
  have hx : x ≠ 0 := by simp only [x]; positivity
  have hy : y ≠ 0 := by
    simp only [y]
    rw [show a + 3 * a * p ^ 2 = a * (1 + 3 * p ^ 2) by ring]
    positivity
  exact mul_ne_zero hy hx (pow_eq_zero_iff two_ne_zero |>.1 h2)

end Euler.E056
