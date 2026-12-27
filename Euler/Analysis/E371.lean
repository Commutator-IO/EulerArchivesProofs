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
# Euler, E371: the Sun's parallax from the Moon's variation (§§ 23–37, pp. 140–157)

Leonhard Euler, « Considerationes de theoria motus Lunae perficienda et imprimis de eius
variatione », Novi Commentarii academiae scientiarum Petropolitanae 13 (1769), pp. 120–158.

**What the pages state.** The Moon moves in the ecliptic without eccentricity, the Sun uniformly.
With `η` the elongation, `ζ` the Sun's longitude, `x` the distance and `dΦ/dζ` the Moon's motion,
Euler puts (p. 141) `x = 1 + P + Q + R`, `dΦ/dζ = n + p + q + r` and sorts the two equations of
p. 140 by orders in a table (pp. 143–144). He solves the orders II and III, and says of the rest
(§ 30, p. 149): « Interim sequentia membra ita fiunt parva, vt pro vsu astronomico facile reiici
queant ». The terms with `c : a`, the Moon's distance to the Sun's, first come in order III. For
`η = 90°` they give a variation of `-34042″ · c/a` (p. 157). Mayer's tables have `-117″`, whence
`a/c = 291` and a solar parallax of `3435″/291`, or `11⅘″`.

**What this file proves.** Euler's number is right for order III (`variation_three`), with his
coefficients `F`, `G`, `𝔉`, `𝔊` (`orderThree`). But order IV of his own table, solved exactly in the
terms with `c/a` (`orderFour`), adds more than `11096″`, about a third (`variation_four`,
`not_negligible`). With it the same `117″` gives a parallax below `9″` in place of `11⅘″`
(`parallax_three`, `parallax_four`). These solutions are the only periodic ones, apart from a
constant that changes the mean motion (`unique`): the other solutions are those of Euler's footnote
on p. 143, with the angle `nη/(n - 1)`.

**Conventions.** `Q`, `q`, `R`, `r` here are only the factors of `c/a` in Euler's letters. The
constant `A`, which Euler leaves free (p. 146), is taken so that `n` is the mean motion in order II;
it does not enter in order III. The table is taken as printed, with `-2nQp` for the misprint `-2nQq`
of p. 144. That the elongation follows the mean one by the integrals of `variation` is Euler's
expansion of § 35, with the product of `p` and `q` that `rr` contains, which belongs to order IV.

**Limits.** The orders after IV are not treated. Computed numerically they go on adding, each about
two fifths of the one before, and lead to about `52100″` and a parallax of `7,7″`; nothing of that
is proved here, nor that the series converges.
-/

namespace Euler.E371

open Real Set

noncomputable section

/-- Euler's value of the mean motion of the Moon against the Sun's (§ 31). -/
def n : ℝ := 13.25586

/-! ### Order II: `P = A + B cos² η`, `p = 𝔄 + 𝔅 cos² η` (p. 146) -/

/-- `B` of p. 146. -/
def B : ℝ := -3 * (2 * n - 1) / ((n - 1) * (n - 2) * (3 * n - 2))

/-- `𝔅` of p. 146. -/
def b : ℝ := 3 / (2 * (n - 1)) - 2 * n * B

/-- The free constant `A`, chosen so that `p` has the mean `0`. -/
def A : ℝ := 2 / (3 * n) * (1 / (2 * n) + (n - 1) ^ 2 / n * B + b / 2)

/-- `𝔄` of p. 146. -/
def a : ℝ := 1 / (2 * n) - 3 / 2 * n * A + (n - 1) ^ 2 / n * B

/-! ### Order III: `Q = F cos η + G cos³ η`, `q = 𝔉 cos η + 𝔊 cos³ η` (p. 148) -/

/-- `G` of p. 148, without the factor `c/a`. -/
def G : ℝ := -5 * (5 * n - 3) / (2 * (n - 1) * (2 * n - 3) * (4 * n - 3))

/-- `F` of p. 148, without the factor `c/a`. -/
def F : ℝ := -(6 * (n - 1) ^ 2 * G + 3 * (5 * n - 3) / (2 * (n - 1))) / (2 * n - 1)

/-- `𝔉` of p. 148, without the factor `c/a`. -/
def f : ℝ := -2 * n * F - 3 / (2 * (n - 1))

/-- `𝔊` of p. 148, without the factor `c/a`. -/
def g : ℝ := -2 * n * G + 5 / (2 * (n - 1))

/-! ### Order IV, the terms with `c/a`: `R` and `r` go to `cos⁵ η` -/

/-- Coefficient of `cos η` in the integral of the known part of the first equation. -/
def t₁ : ℝ := (4 * n - 2) * a * F + a * f + (n - 1) * A * f + 3 * A

/-- The same for `cos³ η`. -/
def t₃ : ℝ := ((4 * n - 2) * (3 * a * G + b * F + 2 * B * f) +
  (n - 1) * (3 * A * g + B * f + 2 * b * F) - 3 * F + 3 * B - 15 * A) / 3 + (a * g + b * f)

/-- The same for `cos⁵ η`. -/
def t₅ : ℝ := ((4 * n - 2) * (3 * b * G + 2 * B * g) + (n - 1) * (3 * B * g + 2 * b * G) -
  3 * G - 15 * B) / 5 + b * g

/-- Coefficient of `cos η` in the known part of the second equation, `r` being eliminated. -/
def u₁ : ℝ := 2 * n * t₁ / (n - 1) + (2 * (n - 1) * (a * (6 * G - F) + 2 * B * f) +
  (n - 1) * (2 * b * F + 2 * B * f) - 2 * a * f - 2 * n * A * f - 2 * n * a * F +
  6 * n ^ 2 * A * F + F + 9 * A)

/-- The same for `cos³ η`. -/
def u₃ : ℝ := 2 * n * t₃ / (n - 1) +
  (2 * (n - 1) * (-9 * a * G + b * (6 * G - F) - 4 * B * f + 2 * B * g) +
  (n - 1) * (6 * b * G - 2 * b * F + 6 * B * g - 2 * B * f) - 2 * (a * g + b * f) -
  2 * n * (A * g + B * f) - 2 * n * (a * G + b * F) + 6 * n ^ 2 * (A * G + B * F) +
  G - 3 * F + 9 * B - 15 * A)

/-- The same for `cos⁵ η`. -/
def u₅ : ℝ := 2 * n * t₅ / (n - 1) + (2 * (n - 1) * (-9 * b * G - 4 * B * g) +
  (n - 1) * (-6 * b * G - 6 * B * g) - 2 * b * g - 2 * n * B * g - 2 * n * b * G +
  6 * n ^ 2 * B * G - 3 * G - 15 * B)

/-- Coefficient of `cos⁵ η` in `R`. -/
def R₅ : ℝ := u₅ / (25 * (n - 1) ^ 2 - n ^ 2)

/-- Coefficient of `cos³ η` in `R`. -/
def R₃ : ℝ := (u₃ + 20 * (n - 1) ^ 2 * R₅) / (9 * (n - 1) ^ 2 - n ^ 2)

/-- Coefficient of `cos η` in `R`. -/
def R₁ : ℝ := (u₁ + 6 * (n - 1) ^ 2 * R₃) / ((n - 1) ^ 2 - n ^ 2)

/-- Coefficient of `cos η` in `r`. -/
def r₁ : ℝ := -2 * n * R₁ - t₁ / (n - 1)

/-- Coefficient of `cos³ η` in `r`. -/
def r₃ : ℝ := -2 * n * R₃ - t₃ / (n - 1)

/-- Coefficient of `cos⁵ η` in `r`. -/
def r₅ : ℝ := -2 * n * R₅ - t₅ / (n - 1)

/-- `k₀ + k₂ cos² η`. -/
def even (k₀ k₂ η : ℝ) : ℝ := k₀ + k₂ * cos η ^ 2

/-- `k₁ cos η + k₃ cos³ η + k₅ cos⁵ η`. -/
def odd (k₁ k₃ k₅ η : ℝ) : ℝ := k₁ * cos η + k₃ * cos η ^ 3 + k₅ * cos η ^ 5

/-- Order II of the table, both equations (pp. 143–144). -/
def OrderTwo (P p : ℝ → ℝ) : Prop := ∀ η,
  2 * n * (n - 1) * deriv P η + (n - 1) * deriv p η + 3 * sin η * cos η = 0 ∧
  (n - 1) ^ 2 * deriv (deriv P) η - 2 * n * p η - 3 * n ^ 2 * P η + (1 - 3 * cos η ^ 2) = 0

/-- Order III of the table, both equations, the terms with `c/a`. -/
def OrderThree (Q q : ℝ → ℝ) : Prop := ∀ η,
  2 * n * (n - 1) * deriv Q η + (n - 1) * deriv q η
    - 3 / 2 * sin η * (1 - 5 * cos η ^ 2) = 0 ∧
  (n - 1) ^ 2 * deriv (deriv Q) η - 2 * n * q η - 3 * n ^ 2 * Q η
    + 3 / 2 * (3 * cos η - 5 * cos η ^ 3) = 0

/-- The known part of the first equation of order IV, the terms with `c/a`. -/
def known₁ (P p Q q : ℝ → ℝ) (η : ℝ) : ℝ :=
  2 * n * p η * deriv Q η + 2 * n * q η * deriv P η + 2 * (n - 1) * p η * deriv Q η
    + 2 * (n - 1) * q η * deriv P η + p η * deriv q η + q η * deriv p η
    + (n - 1) * P η * deriv q η + (n - 1) * Q η * deriv p η + 3 * Q η * sin η * cos η
    - 3 * P η * sin η * (1 - 5 * cos η ^ 2)

/-- The known part of the second equation of order IV, the terms with `c/a`. -/
def known₂ (P p Q q : ℝ → ℝ) (η : ℝ) : ℝ :=
  2 * (n - 1) * p η * deriv (deriv Q) η + 2 * (n - 1) * q η * deriv (deriv P) η
    + (n - 1) * deriv p η * deriv Q η + (n - 1) * deriv q η * deriv P η - 2 * p η * q η
    - 2 * n * P η * q η - 2 * n * Q η * p η + 6 * n ^ 2 * P η * Q η
    + Q η * (1 - 3 * cos η ^ 2) + 3 * P η * (3 * cos η - 5 * cos η ^ 3)

/-- Order IV of the table, both equations, the terms with `c/a`. -/
def OrderFour (P p Q q R r : ℝ → ℝ) : Prop := ∀ η,
  2 * n * (n - 1) * deriv R η + (n - 1) * deriv r η + known₁ P p Q q η = 0 ∧
  (n - 1) ^ 2 * deriv (deriv R) η - 2 * n * r η - 3 * n ^ 2 * R η + known₂ P p Q q η = 0

theorem deriv_even (k₀ k₂ : ℝ) : deriv (even k₀ k₂) = fun η ↦ -(2 * k₂) * (sin η * cos η) := by
  funext η
  refine HasDerivAt.deriv ?_
  refine ((((hasDerivAt_cos η).fun_pow 2).const_mul k₂).const_add k₀).congr_deriv ?_
  push_cast
  ring

theorem deriv_deriv_even (k₀ k₂ η : ℝ) :
    deriv (deriv (even k₀ k₂)) η = 2 * k₂ * (sin η ^ 2 - cos η ^ 2) := by
  rw [deriv_even]
  refine HasDerivAt.deriv ?_
  convert ((hasDerivAt_sin η).mul (hasDerivAt_cos η)).const_mul (-(2 * k₂)) using 1
  ring

theorem deriv_odd (k₁ k₃ k₅ : ℝ) : deriv (odd k₁ k₃ k₅) =
    fun η ↦ -sin η * (k₁ + 3 * k₃ * cos η ^ 2 + 5 * k₅ * cos η ^ 4) := by
  funext η
  refine HasDerivAt.deriv ?_
  refine ((((hasDerivAt_cos η).const_mul k₁).fun_add (((hasDerivAt_cos η).fun_pow 3).const_mul
    k₃)).fun_add (((hasDerivAt_cos η).fun_pow 5).const_mul k₅)).congr_deriv ?_
  push_cast
  ring

theorem deriv_deriv_odd (k₁ k₃ k₅ η : ℝ) : deriv (deriv (odd k₁ k₃ k₅)) η =
    (6 * k₃ - k₁) * cos η + (20 * k₅ - 9 * k₃) * cos η ^ 3 - 25 * k₅ * cos η ^ 5 := by
  rw [deriv_odd]
  refine HasDerivAt.deriv ?_
  refine ((hasDerivAt_sin η).fun_neg.fun_mul ((((((hasDerivAt_cos η).fun_pow 2).const_mul
    (3 * k₃)).const_add k₁).fun_add (((hasDerivAt_cos η).fun_pow 4).const_mul
    (5 * k₅))))).congr_deriv ?_
  push_cast
  linear_combination (6 * k₃ * cos η + 20 * k₅ * cos η ^ 3) * sin_sq_add_cos_sq η

/-- **pp. 145–146** (§ 27): Euler's solution of order II. -/
@[euler "E371, 145–146"]
theorem orderTwo : OrderTwo (even A B) (even a b) := by
  intro η
  have h1 : (n - 1) * b = 3 / 2 - 2 * n * (n - 1) * B := by
    simp only [b, B, n]; norm_num
  have h2 : 2 * (n - 1) ^ 2 * B - 2 * n * a - 3 * n ^ 2 * A + 1 = 0 := by
    simp only [a, A, b, B, n]; norm_num
  have h3 : -4 * (n - 1) ^ 2 * B - 2 * n * b - 3 * n ^ 2 * B - 3 = 0 := by
    simp only [b, B, n]; norm_num
  rw [deriv_deriv_even, deriv_even, deriv_even]
  simp only [even]
  constructor
  · linear_combination -(2 * (sin η * cos η)) * h1
  · linear_combination h2 + cos η ^ 2 * h3 + 2 * (n - 1) ^ 2 * B * sin_sq_add_cos_sq η

/-- **pp. 146–148** (§§ 28–29): Euler's solution of order III, in the terms with `c/a`. -/
@[euler "E371, 146–148"]
theorem orderThree : OrderThree (odd F G 0) (odd f g 0) := by
  intro η
  have h1 : (n - 1) * f = -2 * n * (n - 1) * F - 3 / 2 := by
    simp only [f, F, G, n]; norm_num
  have h2 : (n - 1) * g = -2 * n * (n - 1) * G + 5 / 2 := by
    simp only [g, G, n]; norm_num
  have h3 : (n - 1) ^ 2 * (6 * G - F) - 2 * n * f - 3 * n ^ 2 * F + 9 / 2 = 0 := by
    simp only [f, F, G, n]; norm_num
  have h4 : -9 * (n - 1) ^ 2 * G - 2 * n * g - 3 * n ^ 2 * G - 15 / 2 = 0 := by
    simp only [g, G, n]; norm_num
  rw [deriv_deriv_odd, deriv_odd, deriv_odd]
  simp only [odd]
  constructor
  · linear_combination -sin η * h1 - 3 * sin η * cos η ^ 2 * h2
  · linear_combination cos η * h3 + cos η ^ 3 * h4

/-- **p. 149** (§ 30): the next order of the table of pp. 143–144, which Euler leaves out, solved
in the terms with `c/a`. -/
@[euler "E371, 149"]
theorem orderFour : OrderFour (even A B) (even a b) (odd F G 0) (odd f g 0)
    (odd R₁ R₃ R₅) (odd r₁ r₃ r₅) := by
  intro η
  have hn : n - 1 ≠ 0 := by norm_num [n]
  have h5 : R₅ * (25 * (n - 1) ^ 2 - n ^ 2) = u₅ := div_mul_cancel₀ _ (by norm_num [n])
  have h3 : R₃ * (9 * (n - 1) ^ 2 - n ^ 2) = u₃ + 20 * (n - 1) ^ 2 * R₅ :=
    div_mul_cancel₀ _ (by norm_num [n])
  have h1 : R₁ * ((n - 1) ^ 2 - n ^ 2) = u₁ + 6 * (n - 1) ^ 2 * R₃ :=
    div_mul_cancel₀ _ (by norm_num [n])
  have e1 : (n - 1) * r₁ = -2 * n * (n - 1) * R₁ - t₁ := by rw [r₁]; field_simp
  have e3 : (n - 1) * r₃ = -2 * n * (n - 1) * R₃ - t₃ := by rw [r₃]; field_simp
  have e5 : (n - 1) * r₅ = -2 * n * (n - 1) * R₅ - t₅ := by rw [r₅]; field_simp
  simp only [known₁, known₂, deriv_deriv_odd, deriv_deriv_even]
  simp only [deriv_odd, deriv_even, odd, even]
  constructor
  · rw [t₁] at e1
    rw [t₃] at e3
    rw [t₅] at e5
    linear_combination -sin η * e1 - 3 * sin η * cos η ^ 2 * e3 - 5 * sin η * cos η ^ 4 * e5
  · rw [u₁] at h1
    rw [u₃] at h3
    rw [u₅] at h5
    rw [r₁, r₃, r₅]
    linear_combination -cos η * h1 - cos η ^ 3 * h3 - cos η ^ 5 * h5 +
      (4 * (n - 1) * B * (f * cos η + g * cos η ^ 3) +
        2 * (n - 1) * b * cos η * (F + 3 * G * cos η ^ 2) +
        2 * (n - 1) * B * cos η * (f + 3 * g * cos η ^ 2)) * sin_sq_add_cos_sq η

/-! ### The variation at `η = 90°` and the parallax (pp. 154–157) -/

/-- What an inequality of the motion makes of the elongation from `η = 0` to `90°`, in seconds. -/
def variation (w : ℝ → ℝ) : ℝ := 648000 / π * ∫ η in (0)..(π / 2), w η

/-- The terms with `c/a` of order III in `dη/dζ` over the mean motion: `q/(n - 1)`. -/
def three (η : ℝ) : ℝ := odd f g 0 η / (n - 1)

/-- Those of order IV, by the expansion of § 35: `r/(n - 1) - 2pq/(n - 1)²`. -/
def four (η : ℝ) : ℝ :=
  odd r₁ r₃ r₅ η / (n - 1) - 2 * even a b η * odd f g 0 η / (n - 1) ^ 2

/-- The expansion of § 35 for the motion `N + s(p) + s²(eq) + s³(er)`, the order II being `s`, the
order III `s²`, and `e` standing for `c/a`. The derivative of the inverse of the motion by `e` is
`-s²q/N² - s³(r/N² - 2pq/N³)`, up to `s⁴`. -/
@[euler "E371, 154"]
theorem expansion {N p q r s : ℝ} (hN : N ≠ 0) (h : N + s * p ≠ 0) :
    HasDerivAt (fun e : ℝ ↦ (N + s * p + s ^ 2 * (e * q) + s ^ 3 * (e * r))⁻¹)
      (-s ^ 2 * (q / N ^ 2) - s ^ 3 * (r / N ^ 2 - 2 * p * q / N ^ 3) +
        s ^ 4 * ((2 * N ^ 2 * p * r - 3 * N * p ^ 2 * q + s * p ^ 2 * (N * r - 2 * p * q)) /
          (N ^ 3 * (N + s * p) ^ 2))) 0 := by
  have h1 : HasDerivAt (fun e : ℝ ↦ N + s * p + s ^ 2 * (e * q) + s ^ 3 * (e * r))
      (s ^ 2 * q + s ^ 3 * r) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const q).const_mul (s ^ 2)).const_add (N + s * p)
      |>.fun_add (((hasDerivAt_id' (0 : ℝ)).mul_const r).const_mul (s ^ 3))).congr_deriv ?_
    ring
  refine (h1.fun_inv (by simpa using h)).congr_deriv ?_
  simp only [zero_mul, mul_zero, add_zero]
  field_simp
  ring

theorem integral_odd (k₁ k₃ k₅ : ℝ) :
    ∫ η in (0)..(π / 2), odd k₁ k₃ k₅ η = k₁ + 2 / 3 * k₃ + 8 / 15 * k₅ := by
  have h : ∀ η ∈ uIcc 0 (π / 2), HasDerivAt (fun η ↦ k₁ * sin η +
      k₃ * (sin η - sin η ^ 3 / 3) + k₅ * (sin η - 2 / 3 * sin η ^ 3 + sin η ^ 5 / 5))
      (odd k₁ k₃ k₅ η) η := by
    intro η _
    have s := hasDerivAt_sin η
    refine (((s.const_mul k₁).fun_add ((s.fun_sub ((s.fun_pow 3).div_const 3)).const_mul
      k₃)).fun_add (((s.fun_sub ((s.fun_pow 3).const_mul (2 / 3))).fun_add
      ((s.fun_pow 5).div_const 5)).const_mul k₅)).congr_deriv ?_
    have e : cos η ^ 2 = 1 - sin η ^ 2 := by linarith [sin_sq_add_cos_sq η]
    rw [odd, show cos η ^ 5 = cos η * (cos η ^ 2) ^ 2 by ring,
      show cos η ^ 3 = cos η * cos η ^ 2 by ring, e]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by unfold odd; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sin_pi_div_two, sin_zero]
  ring

/-- **p. 157** (§ 37): order III gives Euler's `-34042″ · c/a`. -/
@[euler "E371, 157"]
theorem variation_three : variation three ∈ Ioo (-34043 : ℝ) (-34042) := by
  have e : three = odd (f / (n - 1)) (g / (n - 1)) 0 := by
    funext η
    simp only [three, odd]
    ring
  rw [variation, e, integral_odd, div_mul_eq_mul_div]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [lt_div_iff₀ pi_pos]
    have : (-34043 * 3.141592 : ℝ) <
        648000 * (f / (n - 1) + 2 / 3 * (g / (n - 1)) + 8 / 15 * 0) := by
      simp only [f, g, F, G, n]; norm_num
    linarith
  · rw [div_lt_iff₀ pi_pos]
    have : 648000 * (f / (n - 1) + 2 / 3 * (g / (n - 1)) + 8 / 15 * 0) <
        (-34042 * 3.141593 : ℝ) := by
      simp only [f, g, F, G, n]; norm_num
    linarith

/-- **p. 149** (§ 30): the next order, called small enough to be rejected, adds `-11096″ · c/a`. -/
@[euler "E371, 149"]
theorem variation_four : variation four ∈ Ioo (-11097 : ℝ) (-11096) := by
  have e : four = odd (r₁ / (n - 1) - 2 * a * f / (n - 1) ^ 2)
      (r₃ / (n - 1) - 2 * (a * g + b * f) / (n - 1) ^ 2)
      (r₅ / (n - 1) - 2 * b * g / (n - 1) ^ 2) := by
    funext η
    simp only [four, odd, even]
    ring
  rw [variation, e, integral_odd, div_mul_eq_mul_div]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [lt_div_iff₀ pi_pos]
    refine lt_trans (b := (-11097 * 3.141592 : ℝ)) (by linarith) ?_
    simp only [r₁, r₃, r₅, R₁, R₃, R₅, u₁, u₃, u₅, t₁, t₃, t₅, f, g, F, G, a, A, b, B, n]
    norm_num
  · rw [div_lt_iff₀ pi_pos]
    refine lt_trans (b := (-11096 * 3.141593 : ℝ)) ?_ (by linarith)
    simp only [r₁, r₃, r₅, R₁, R₃, R₅, u₁, u₃, u₅, t₁, t₃, t₅, f, g, F, G, a, A, b, B, n]
    norm_num

/-- **p. 149** (§ 30): the order left out is more than `3/10` of the order kept. -/
@[euler "E371, 149"]
theorem not_negligible : 3 / 10 * |variation three| < |variation four| := by
  obtain ⟨h1, h2⟩ := variation_three
  obtain ⟨h3, h4⟩ := variation_four
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
  linarith

/-- The Sun's parallax in seconds, when the variation at `90°` is `v · c/a` by the theory and
`-117″` by Mayer's tables, and the Moon's parallax is `3435″`. -/
def parallax (v : ℝ) : ℝ := 3435 / (v / -117)

/-- **p. 157** (§ 37): `11⅘″` by order III alone. -/
@[euler "E371, 157"]
theorem parallax_three : |parallax (variation three) - (11 + 4 / 5)| < 1 / 100 := by
  obtain ⟨h1, h2⟩ := variation_three
  have e : parallax (variation three) = 401895 / -variation three := by
    rw [parallax, div_div_eq_mul_div, neg_eq_neg_one_mul, div_neg_eq_neg_div]
    ring
  rw [e, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by linarith),
    div_lt_iff₀ (by linarith)]
  constructor <;> linarith

/-- **p. 157** (§ 37): with the next order it falls below `9″`. -/
@[euler "E371, 157"]
theorem parallax_four : parallax (variation three + variation four) ∈ Ioo (8.9 : ℝ) 8.91 := by
  obtain ⟨h1, h2⟩ := variation_three
  obtain ⟨h3, h4⟩ := variation_four
  have e : parallax (variation three + variation four) =
      401895 / -(variation three + variation four) := by
    rw [parallax, div_div_eq_mul_div, div_neg, ← neg_div]
    norm_num
  rw [e, mem_Ioo, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> linarith

/-! ### No other periodic solution (note of p. 143) -/

/-- `y'' = -k²y` has no solution of period `2π` but zero, when `k` is not a whole number. -/
theorem eq_zero_of_periodic {k : ℝ} (hk : k ≠ 0) (hc : cos (2 * π * k) ≠ 1) {y z : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (z t) t) (hz : ∀ t, HasDerivAt z (-k ^ 2 * y t) t)
    (hyp : y.Periodic (2 * π)) (hzp : z.Periodic (2 * π)) (t : ℝ) : y t = 0 := by
  have hl (t : ℝ) : HasDerivAt (fun t ↦ k * t) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hU (t : ℝ) : HasDerivAt (fun t ↦ k * y t * cos (k * t) - z t * sin (k * t)) 0 t := by
    refine ((((hy t).const_mul k).fun_mul (hl t).cos).fun_sub
      ((hz t).fun_mul (hl t).sin)).congr_deriv ?_
    ring
  have hV (t : ℝ) : HasDerivAt (fun t ↦ k * y t * sin (k * t) + z t * cos (k * t)) 0 t := by
    refine ((((hy t).const_mul k).fun_mul (hl t).sin).fun_add
      ((hz t).fun_mul (hl t).cos)).congr_deriv ?_
    ring
  have cU (t : ℝ) := is_const_of_deriv_eq_zero (fun t ↦ (hU t).differentiableAt)
    (fun t ↦ (hU t).deriv) t 0
  have cV (t : ℝ) := is_const_of_deriv_eq_zero (fun t ↦ (hV t).differentiableAt)
    (fun t ↦ (hV t).deriv) t 0
  have y0 : y (2 * π) = y 0 := by simpa using hyp 0
  have z0 : z (2 * π) = z 0 := by simpa using hzp 0
  have eU := cU (2 * π)
  have eV := cV (2 * π)
  simp only [mul_zero, cos_zero, sin_zero, y0, z0, mul_comm k (2 * π)] at eU eV
  have hs := sin_sq_add_cos_sq (2 * π * k)
  have hd : 2 * (1 - cos (2 * π * k)) ≠ 0 := by
    intro h
    exact hc (by linarith)
  have hy0 : k * y 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (cos (2 * π * k) - 1) * eU + sin (2 * π * k) * eV - k * y 0 * hs
  have hz0 : z 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (cos (2 * π * k) - 1) * eV - sin (2 * π * k) * eU - z 0 * hs
  have a1 := cU t
  have a2 := cV t
  simp only [mul_zero, cos_zero, sin_zero, hy0, hz0] at a1 a2
  have : k * y t = 0 := by
    linear_combination cos (k * t) * a1 + sin (k * t) * a2 - k * y t * sin_sq_add_cos_sq (k * t)
  exact (mul_eq_zero.1 this).resolve_left hk

/-- **p. 143**, note: two solutions of the equations of one order, `R` and `S` of period `2π`, with
the same known parts `K`, `L`, differ by constants only, `d` in `R` and `-3nd/2` in `r`. In Euler's
note the other solutions have the angle `nη/(n - 1)`. -/
@[euler "E371, 143"]
theorem unique {K L R r S s : ℝ → ℝ}
    (hR : ContDiff ℝ 2 R) (hr : Differentiable ℝ r) (hS : ContDiff ℝ 2 S)
    (hs : Differentiable ℝ s) (pR : R.Periodic (2 * π)) (pS : S.Periodic (2 * π))
    (h : ∀ η, 2 * n * (n - 1) * deriv R η + (n - 1) * deriv r η + K η = 0 ∧
      (n - 1) ^ 2 * deriv (deriv R) η - 2 * n * r η - 3 * n ^ 2 * R η + L η = 0)
    (h' : ∀ η, 2 * n * (n - 1) * deriv S η + (n - 1) * deriv s η + K η = 0 ∧
      (n - 1) ^ 2 * deriv (deriv S) η - 2 * n * s η - 3 * n ^ 2 * S η + L η = 0) :
    ∃ d : ℝ, ∀ η, S η = R η + d ∧ s η = r η - 3 / 2 * n * d := by
  have hn : n - 1 ≠ 0 := by norm_num [n]
  have hn0 : n ≠ 0 := by norm_num [n]
  have dR := hR.differentiable (by norm_num)
  have dS := hS.differentiable (by norm_num)
  have ddR : Differentiable ℝ (deriv R) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hR).2.2.differentiable (by norm_num)
  have ddS : Differentiable ℝ (deriv S) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hS).2.2.differentiable (by norm_num)
  have hc (η : ℝ) : HasDerivAt (fun η ↦ 2 * n * (S η - R η) + (s η - r η)) 0 η := by
    refine ((((dS η).hasDerivAt.fun_sub (dR η).hasDerivAt).const_mul (2 * n)).fun_add
      ((hs η).hasDerivAt.fun_sub (hr η).hasDerivAt)).congr_deriv ?_
    refine (mul_eq_zero.1 ?_).resolve_left hn
    linear_combination (h' η).1 - (h η).1
  obtain ⟨c, hc⟩ : ∃ c, ∀ η, 2 * n * (S η - R η) + (s η - r η) = c :=
    ⟨_, fun η ↦ is_const_of_deriv_eq_zero (fun t ↦ (hc t).differentiableAt)
      (fun t ↦ (hc t).deriv) η 0⟩
  have p' {T : ℝ → ℝ} (hT : T.Periodic (2 * π)) : (deriv T).Periodic (2 * π) := by
    intro η
    rw [← deriv_comp_add_const, show (fun x ↦ T (x + 2 * π)) = T from funext hT]
  have hz (η : ℝ) := eq_zero_of_periodic (k := n / (n - 1)) (div_ne_zero hn0 hn)
    (y := fun η ↦ S η - R η - 2 * c / n) (z := fun η ↦ deriv S η - deriv R η) (by
      intro h1
      obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
      have h2 : (m : ℝ) = n / (n - 1) := by
        have := pi_pos
        field_simp at hm ⊢
        linarith
      have h3 : (1 : ℝ) < m := by rw [h2]; norm_num [n]
      have h4 : (m : ℝ) < 2 := by rw [h2]; norm_num [n]
      have h5 : 1 < m := by exact_mod_cast h3
      have h6 : m < 2 := by exact_mod_cast h4
      omega)
    (fun t ↦ ((dS t).hasDerivAt.fun_sub (dR t).hasDerivAt).sub_const _)
    (fun t ↦ ((ddS t).hasDerivAt.fun_sub (ddR t).hasDerivAt).congr_deriv (by
      field_simp
      linear_combination (h' t).2 - (h t).2 + 2 * n * hc t))
    (fun t ↦ by simp only [pS t, pR t]) (fun t ↦ by simp only [p' pS t, p' pR t]) η
  refine ⟨2 * c / n, fun η ↦ ⟨by linarith [hz η], ?_⟩⟩
  have e : S η - R η = 2 * c / n := by linarith [hz η]
  have := hc η
  rw [e] at this
  field_simp at this ⊢
  linarith

end

end Euler.E371
