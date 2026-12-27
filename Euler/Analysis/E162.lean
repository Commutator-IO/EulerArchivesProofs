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

**The right rule.** Let `Q = (1 + px)² R`, where `R` is not zero for `x = −1/p`. Then the
coefficients are those of `P/R` worked out first, its value for `1/(1 + px)²` and its derivative
divided by `p` for `1/(1 + px)`, both for `x = −1/p` (`right_rule`).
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

/-- **§ 29**, with the quotient `S = P/R` worked out first: the part of `P/((1 + px)² R)` that
belongs to the repeated factor is `S(a)/(1 + px)² + S'(a)/(p (1 + px))`, for `a = −1/p`. What is
left has the denominator `R`. -/
@[euler "E162, 32, 33"]
theorem right_rule (P R : Polynomial ℝ) {p : ℝ} (hp : p ≠ 0) (hR : R.eval (-1 / p) ≠ 0) :
    ∃ N : Polynomial ℝ, ∀ x, 1 + p * x ≠ 0 → R.eval x ≠ 0 →
      P.eval x / ((1 + p * x) ^ 2 * R.eval x) =
        P.eval (-1 / p) / R.eval (-1 / p) / (1 + p * x) ^ 2 +
        deriv (fun x ↦ P.eval x / R.eval x) (-1 / p) / p / (1 + p * x) +
        N.eval x / R.eval x := by
  obtain ⟨a, ha⟩ : ∃ a, a = -1 / p := ⟨_, rfl⟩
  rw [← ha] at hR ⊢
  have hpa : 1 + p * a = 0 := by rw [ha]; field_simp; ring
  have hd : deriv (fun x ↦ P.eval x / R.eval x) a =
      (P.derivative.eval a * R.eval a - P.eval a * R.derivative.eval a) / R.eval a ^ 2 :=
    ((P.hasDerivAt a).div (R.hasDerivAt a) hR).deriv
  rw [hd]
  set s := P.eval a / R.eval a with hs
  set t := (P.derivative.eval a * R.eval a - P.eval a * R.derivative.eval a) / R.eval a ^ 2 with ht
  let W : Polynomial ℝ :=
    P - (Polynomial.C s + Polynomial.C t * (Polynomial.X - Polynomial.C a)) * R
  have hW : (Polynomial.X - Polynomial.C a) ^ 2 ∣ W := by
    by_cases h0 : W = 0
    · rw [h0]
      exact dvd_zero _
    rw [← Polynomial.le_rootMultiplicity_iff h0]
    refine (Polynomial.one_lt_rootMultiplicity_iff_isRoot h0).2 ⟨?_, ?_⟩
    · simp only [W, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hs]
      field_simp
      ring
    · simp only [W, Polynomial.IsRoot.def, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one, hs, ht]
      field_simp
      ring
  obtain ⟨M, hM⟩ := hW
  refine ⟨Polynomial.C (1 / p ^ 2) * M, fun x hx hRx ↦ ?_⟩
  have h1 := congrArg (Polynomial.eval x) hM
  simp only [W, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow] at h1
  have h2 : x - a = (1 + p * x) / p := by
    field_simp
    linear_combination (-1 : ℝ) * hpa
  rw [h2] at h1
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have h3 : P.eval x = (s + t * ((1 + p * x) / p)) * R.eval x +
      ((1 + p * x) / p) ^ 2 * M.eval x := by linear_combination h1
  rw [h3]
  field_simp

end Euler.E162
