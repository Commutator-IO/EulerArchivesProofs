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
# Euler, E162: a repeated factor of the denominator (§ 29, pp. 32–33)

Leonhard Euler, « Methodus integrandi formulas differentiales rationales unicam variabilem
involventes », Commentarii academiae scientiarum Petropolitanae 14 (1751), pp. 3–91.

**What the pages state.** Let the denominator `Q` have the factor `(1 + px)²`. Put `−1/p` for `x` in
`1·2 P p³ dx²/ddQ`, and let `V` be the function of `p` that results. Then the part of `P/Q` that
comes from the factor has the coefficients `d(V/p)/dp` for `p/(1 + px)` and `V/pp` for
`p/(1 + px)²`.

**What this file proves.** For `P = 1`, `Q = (1 + x)²(1 + 2x)` and `p = 1` the rule gives `−8` and
`−1` (`rule`). The coefficients are `−2` and `−1` (`right`), and with `−8` no last term `c/(1 + 2x)`
can make the sum equal to `P/Q` (`wrong`).

**A slip.** P. 81: the rule for the divisors of `1 + xᵏ` fails for `k = 3` (`page_81`).

**Limits.** The second form that Euler gives of the rule, with the quotient `(1 + px)²/Q` worked out
first, is right by the note of the transcription; it is not treated here.
-/

namespace Euler.E162

/-- The denominator of the example. -/
@[euler "E162, 32"]
def Q (x : ℝ) : ℝ := (1 + x) ^ 2 * (1 + 2 * x)

/-- Euler's `V` for `P = 1`, a function of `p`. -/
@[euler "E162, 32"]
noncomputable def V (p : ℝ) : ℝ := 1 * 2 * 1 * p ^ 3 / deriv (deriv Q) (-1 / p)

theorem deriv2_Q (x : ℝ) : deriv (deriv Q) x = 10 + 12 * x := by
  have h1 : deriv Q = fun x ↦ 4 + 10 * x + 6 * x ^ 2 := by
    funext x
    refine ((((hasDerivAt_id x).const_add 1).pow 2).mul
      (((hasDerivAt_id x).const_mul 2).const_add 1)).deriv.trans ?_
    simp
    ring
  rw [h1]
  refine ((((hasDerivAt_id x).const_mul 10).const_add 4).add
    ((hasDerivAt_pow 2 x).const_mul 6)).deriv.trans ?_
  simp
  ring

/-- **§ 29**: the rule gives the coefficients `−8` and `−1`. -/
@[euler "E162, 32, 33"]
theorem rule : deriv (fun p ↦ V p / p) 1 = -8 ∧ V 1 / 1 ^ 2 = -1 := by
  constructor
  · have h : HasDerivAt (fun p : ℝ ↦ p ^ 3 / (5 * p - 6)) (-8) 1 := by
      refine ((hasDerivAt_pow 3 (1 : ℝ)).div (((hasDerivAt_id (1 : ℝ)).const_mul 5).sub_const 6)
        (by norm_num)).congr_deriv ?_
      norm_num
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 6 / 5 by norm_num)]
      with p hp
    have h0 : p ≠ 0 := hp.1.ne'
    have h1 : 5 * p - 6 ≠ 0 := by linarith [hp.2]
    have h2 : 10 + 12 * (-1 / p) ≠ 0 := by
      rw [show 10 + 12 * (-1 / p) = 2 * (5 * p - 6) / p by field_simp; ring]
      positivity
    rw [V, deriv2_Q, show 10 + 12 * (-1 / p) = 2 * (5 * p - 6) / p by field_simp; ring]
    field_simp
  · rw [V, deriv2_Q]
    norm_num

/-- **§ 29, put right**: the coefficients are `−2` and `−1`. -/
@[euler "E162, 32, 33"]
theorem right {x : ℝ} (h1 : 1 + x ≠ 0) (h2 : 1 + 2 * x ≠ 0) :
    1 / Q x = -2 / (1 + x) + -1 / (1 + x) ^ 2 + 4 / (1 + 2 * x) := by
  rw [Q, div_add_div _ _ h1 (pow_ne_zero 2 h1), div_add_div _ _ (by positivity) h2,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **§ 29** is false: with `−8` the sum is not `1/Q`, whatever the last term. -/
@[euler "E162, 32, 33"]
theorem wrong : ¬ ∃ c : ℝ, ∀ x : ℝ, 1 + x ≠ 0 → 1 + 2 * x ≠ 0 →
    1 / Q x = -8 / (1 + x) + -1 / (1 + x) ^ 2 + c / (1 + 2 * x) := by
  rintro ⟨c, h⟩
  have h0 := h 0 (by norm_num) (by norm_num)
  have h1 := h 1 (by norm_num) (by norm_num)
  norm_num [Q] at h0 h1
  linarith

/-- **p. 81**: `k = 3`, `ψ = π/3`. Then `1 + cos kψ = 0`, and `1 + 2x cos ψ + xx` is said to divide
`1 + x³`. It does not; it divides `1 − x³`. -/
@[euler "E162, 81"]
theorem page_81 : 1 + Real.cos (3 * (Real.pi / 3)) = 0 ∧
    (∀ x : ℝ, 1 + 2 * x * Real.cos (Real.pi / 3) + x * x = 1 + x + x ^ 2) ∧
    (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ) ∣ 1 - Polynomial.X ^ 3 ∧
    ¬ (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ) ∣ 1 + Polynomial.X ^ 3 := by
  have hd : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ) ∣ 1 - Polynomial.X ^ 3 :=
    ⟨1 - Polynomial.X, by ring⟩
  refine ⟨?_, fun x ↦ ?_, hd, fun h ↦ ?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num), Real.cos_pi]
    norm_num
  · rw [Real.cos_pi_div_three]
    ring
  · have h2 : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ) ∣ Polynomial.C 2 := by
      have := dvd_add hd h
      rwa [show (1 - Polynomial.X ^ 3 + (1 + Polynomial.X ^ 3) : Polynomial ℝ) = Polynomial.C 2 by
        rw [show (Polynomial.C 2 : Polynomial ℝ) = 2 from rfl]; ring] at this
    have h3 := Polynomial.natDegree_le_of_dvd h2 (Polynomial.C_ne_zero.2 two_ne_zero)
    have h4 : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
      compute_degree!
    rw [h4, Polynomial.natDegree_C] at h3
    omega

end Euler.E162
