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
# Euler, E611: curves similar to their evolutes (§§ 24–28, pp. 89–92)

Leonhard Euler, « Investigatio curvarum quae similes sint suis evolutis vel primis, vel secundis,
vel tertiis, vel adeo ordinis cuiuscunque », Nova Acta Academiae Scientiarum Imperialis
Petropolitanae 1 (1787), pp. 75–116.

**What the pages state.** The curve with the radius of curvature `r = c e^(ζφ) sin(γ + ηφ)`, where
`φ` is the inclination, has the coordinates `x` and `y` with `dx = r dφ sin φ`, `dy = r dφ cos φ`,
given in § 24. For `p = y sin φ − x cos φ` Euler finds a sum of two terms.

**What this file proves.** The values of `x` and `y` are right (`coordinates`), and so is that of
`t = y cos φ + x sin φ` (`section_24_t`). In `p` the second term must have the sign `−`
(`section_24_p`); as printed, with `+`, the value is right only where that term vanishes
(`section_24_printed`). For the logarithmic spiral `ζ = 1`, `η = 0`, `γ = π/2` it is wrong
everywhere (`spiral`). The slip passes into §§ 26–28. -/

namespace Euler.E611

open Real

/-- **§ 24**: the abscissa. In the denominators `2(αα ± 2α sin ω + 1) = 2(ζζ + (η ± 1)²)`. -/
@[euler "E611, 89"]
noncomputable def X (c γ ζ η φ : ℝ) : ℝ :=
  -c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) * exp (ζ * φ) *
      (ζ * cos (γ + (η + 1) * φ) + (η + 1) * sin (γ + (η + 1) * φ)) +
    c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) * exp (ζ * φ) *
      (ζ * cos (γ + (η - 1) * φ) + (η - 1) * sin (γ + (η - 1) * φ))

/-- **§ 24**: the ordinate. -/
@[euler "E611, 89"]
noncomputable def Y (c γ ζ η φ : ℝ) : ℝ :=
  c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) * exp (ζ * φ) *
      (ζ * sin (γ + (η + 1) * φ) - (η + 1) * cos (γ + (η + 1) * φ)) +
    c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) * exp (ζ * φ) *
      (ζ * sin (γ + (η - 1) * φ) - (η - 1) * cos (γ + (η - 1) * φ))

theorem primitives (γ ζ m φ : ℝ) :
    HasDerivAt (fun φ ↦ exp (ζ * φ) * (ζ * cos (γ + m * φ) + m * sin (γ + m * φ)))
      (exp (ζ * φ) * (ζ ^ 2 + m ^ 2) * cos (γ + m * φ)) φ ∧
    HasDerivAt (fun φ ↦ exp (ζ * φ) * (ζ * sin (γ + m * φ) - m * cos (γ + m * φ)))
      (exp (ζ * φ) * (ζ ^ 2 + m ^ 2) * sin (γ + m * φ)) φ := by
  have h1 : HasDerivAt (fun φ ↦ ζ * φ) ζ φ := by simpa using (hasDerivAt_id φ).const_mul ζ
  have h2 : HasDerivAt (fun φ ↦ γ + m * φ) m φ := by
    simpa using ((hasDerivAt_id φ).const_mul m).const_add γ
  constructor
  · refine (h1.exp.mul ((h2.cos.const_mul ζ).add (h2.sin.const_mul m))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  · refine (h1.exp.mul ((h2.sin.const_mul ζ).sub (h2.cos.const_mul m))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring

theorem angles (γ η φ : ℝ) :
    γ + (η + 1) * φ = γ + η * φ + φ ∧ γ + (η - 1) * φ = γ + η * φ - φ := by
  constructor <;> ring

/-- **§ 24**: `dx = r dφ sin φ` and `dy = r dφ cos φ`, with `r = c e^(ζφ) sin(γ + ηφ)`. -/
@[euler "E611, 89"]
theorem coordinates {c γ ζ η : ℝ} (h1 : ζ ^ 2 + (η + 1) ^ 2 ≠ 0) (h2 : ζ ^ 2 + (η - 1) ^ 2 ≠ 0)
    (φ : ℝ) :
    HasDerivAt (X c γ ζ η) (c * exp (ζ * φ) * sin (γ + η * φ) * sin φ) φ ∧
    HasDerivAt (Y c γ ζ η) (c * exp (ζ * φ) * sin (γ + η * φ) * cos φ) φ := by
  obtain ⟨a1, a2⟩ := primitives γ ζ (η + 1) φ
  obtain ⟨b1, b2⟩ := primitives γ ζ (η - 1) φ
  obtain ⟨e1, e2⟩ := angles γ η φ
  constructor
  · refine (((a1.const_mul (-c / (2 * (ζ ^ 2 + (η + 1) ^ 2)))).add
      (b1.const_mul (c / (2 * (ζ ^ 2 + (η - 1) ^ 2))))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun φ ↦ ?_)
    · rw [e1, e2, cos_add, cos_sub]
      field_simp
      ring
    · simp only [X, Pi.add_apply]
      ring
  · refine (((a2.const_mul (c / (2 * (ζ ^ 2 + (η + 1) ^ 2)))).add
      (b2.const_mul (c / (2 * (ζ ^ 2 + (η - 1) ^ 2))))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun φ ↦ ?_)
    · rw [e1, e2, sin_add, sin_sub]
      field_simp
      ring
    · simp only [Y, Pi.add_apply]
      ring

/-- **§ 24, 1°**: the value of `t`. -/
@[euler "E611, 89"]
theorem section_24_t (c γ ζ η φ : ℝ) : Y c γ ζ η φ * cos φ + X c γ ζ η φ * sin φ =
    c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) * exp (ζ * φ) *
        (ζ * sin (γ + η * φ) - (η + 1) * cos (γ + η * φ)) +
      c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) * exp (ζ * φ) *
        (ζ * sin (γ + η * φ) - (η - 1) * cos (γ + η * φ)) := by
  obtain ⟨e1, e2⟩ := angles γ η φ
  rw [X, Y, e1, e2, cos_add, cos_sub, sin_add, sin_sub]
  generalize c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) = B
  rw [neg_div]
  generalize c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) = A
  linear_combination (A * exp (ζ * φ) *
        (ζ * sin (γ + η * φ) - (η + 1) * cos (γ + η * φ)) +
      B * exp (ζ * φ) *
        (ζ * sin (γ + η * φ) - (η - 1) * cos (γ + η * φ))) * sin_sq_add_cos_sq φ

/-- **§ 24, 2°, put right**: the value of `p`, with `−` before the second term. -/
@[euler "E611, 89, 90"]
theorem section_24_p (c γ ζ η φ : ℝ) : Y c γ ζ η φ * sin φ - X c γ ζ η φ * cos φ =
    c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) * exp (ζ * φ) *
        (ζ * cos (γ + η * φ) + (η + 1) * sin (γ + η * φ)) -
      c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) * exp (ζ * φ) *
        (ζ * cos (γ + η * φ) + (η - 1) * sin (γ + η * φ)) := by
  obtain ⟨e1, e2⟩ := angles γ η φ
  rw [X, Y, e1, e2, cos_add, cos_sub, sin_add, sin_sub]
  generalize c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) = B
  rw [neg_div]
  generalize c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) = A
  linear_combination (A * exp (ζ * φ) *
        (ζ * cos (γ + η * φ) + (η + 1) * sin (γ + η * φ)) -
      B * exp (ζ * φ) *
        (ζ * cos (γ + η * φ) + (η - 1) * sin (γ + η * φ))) * sin_sq_add_cos_sq φ

/-- **§ 24, 2°**: the printed value, with `+`, is right only where the second term vanishes. -/
@[euler "E611, 89"]
theorem section_24_printed {c γ ζ η φ : ℝ} (hc : c ≠ 0) (h2 : ζ ^ 2 + (η - 1) ^ 2 ≠ 0) :
    Y c γ ζ η φ * sin φ - X c γ ζ η φ * cos φ =
      c / (2 * (ζ ^ 2 + (η + 1) ^ 2)) * exp (ζ * φ) *
          (ζ * cos (γ + η * φ) + (η + 1) * sin (γ + η * φ)) +
        c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) * exp (ζ * φ) *
          (ζ * cos (γ + η * φ) + (η - 1) * sin (γ + η * φ)) ↔
      ζ * cos (γ + η * φ) + (η - 1) * sin (γ + η * φ) = 0 := by
  rw [section_24_p]
  have h0 : c / (2 * (ζ ^ 2 + (η - 1) ^ 2)) * exp (ζ * φ) ≠ 0 :=
    mul_ne_zero (div_ne_zero hc (mul_ne_zero two_ne_zero h2)) (exp_pos _).ne'
  constructor
  · intro h
    refine (mul_eq_zero.1 ?_).resolve_left h0
    linarith
  · intro h
    rw [h]
    ring

/-- **§ 28**: for the logarithmic spiral `r = c e^φ` the printed value of `p` is wrong for every
`φ`. -/
@[euler "E611, 92"]
theorem spiral {c : ℝ} (hc : c ≠ 0) (φ : ℝ) :
    Y c (π / 2) 1 0 φ * sin φ - X c (π / 2) 1 0 φ * cos φ ≠
      c / (2 * (1 ^ 2 + (0 + 1) ^ 2)) * exp (1 * φ) *
          (1 * cos (π / 2 + 0 * φ) + (0 + 1) * sin (π / 2 + 0 * φ)) +
        c / (2 * (1 ^ 2 + (0 - 1) ^ 2)) * exp (1 * φ) *
          (1 * cos (π / 2 + 0 * φ) + (0 - 1) * sin (π / 2 + 0 * φ)) := by
  rw [Ne, section_24_printed hc (by norm_num)]
  simp

end Euler.E611
