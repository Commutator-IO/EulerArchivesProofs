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
# Euler, E806: seven statements of the notebooks that fail (pp. 160–257)

Leonhard Euler, « Fragmenta arithmetica ex Adversariis mathematicis depromta », Opera postuma 1
(1862), pp. 157–266, extracts from the notebooks made by P. H. and N. Fuss.

**What the pages state.** P. 160: if `pp + nqq` divides `xx + nyy`, the quotient is of the same
form. P. 189, a test: from `2N` take the greatest square `(5n)²` that ends in `5`, and to the rest
`R` add `100(n − 1)`, `200(n − 2)`, and so on; if there is one square only among these numbers, `N`
is prime or divisible by this square. P. 203: `2ⁿ⁺² = xx + 7` for `n = 1`, `2`, `3`, `5`, `13`, and
one may safely affirm it for `n = 213`. P. 213: `x = 8yy ± 2y` gives all the numbers that make
`8x + 1` a square. P. 236: three fourth powers do not make a fourth power, nor four fifth powers a
fifth. P. 246: when `m` and `n` are sums of two squares, there are always `p` and `q` with
`mnpp − 1 = qq`. P. 257: `17` is among the `n` for which `xx + nyy` and `yy + nxx` are never
squares together.

**What this file proves.** Each fails. `15 = 2² + 11·1²` divides `45 = 1² + 11·2²`, and the quotient
`3` is not of the form (`quotient`). For `N = 333 = 9·37` the only square is `441` (`test_333`).
`2²¹⁵ − 7` is not a square (`not_213`), though the five cases before are right (`five_cases`).
The formula of p. 213 gives even numbers only, and misses `1`, `3` and `15` (`triangular`).
`95800⁴ + 217519⁴ + 414560⁴ = 422481⁴` and `27⁵ + 84⁵ + 110⁵ + 133⁵ = 144⁵` (`sums_of_powers`).
`34 = 5² + 3²`, and `34pp − 1` is never a square, by descent (`thirty_four`). For `n = 17`, `x = 8`
and `y = 1` give `9²` and `33²` (`seventeen`).

**Already known.** The fifth powers are due to L. J. Lander and T. R. Parkin (1966), the
fourth powers to R. Frye (1988), after N. Elkies. That `xx + 7 = 2ᵐ` has five solutions only was
proved by T. Nagell.
-/

namespace Euler.E806

/-- **p. 160**: with `n = 11`, `45 = 15·3`, and `3` is not `xx + 11yy`. -/
@[euler "E806, 160"]
theorem quotient : 1 ^ 2 + 11 * 2 ^ 2 = (2 ^ 2 + 11 * 1 ^ 2) * 3 ∧
    ∀ x y : ℕ, x ^ 2 + 11 * y ^ 2 ≠ 3 := by
  refine ⟨by norm_num, fun x y h => ?_⟩
  have hy : y < 1 := by nlinarith
  have hx : x < 2 := by nlinarith
  interval_cases y
  interval_cases x <;> omega

/-- **p. 189**: for `N = 333`, `2N = 666 = 25² + 41` and `n = 5`. The numbers are `41`, `441` and
`641`, of which `441` alone is a square; it does not divide `333`, which is not prime. -/
@[euler "E806, 189"]
theorem test_333 : 2 * 333 = (5 * 5) ^ 2 + 41 ∧ 666 < 35 ^ 2 ∧
    [41, 41 + 100 * (5 - 1), 41 + 200 * (5 - 2)] = [41, 441, 641] ∧
    ¬ IsSquare 41 ∧ IsSquare 441 ∧ ¬ IsSquare 641 ∧ ¬ 441 ∣ 333 ∧ ¬ (333 : ℕ).Prime := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide +kernel, ⟨21, by norm_num⟩,
    by decide +kernel, by norm_num, by norm_num⟩

/-- **p. 203**: the five cases. -/
@[euler "E806, 203"]
theorem five_cases : 2 ^ (1 + 2) = 1 ^ 2 + 7 ∧ 2 ^ (2 + 2) = 3 ^ 2 + 7 ∧ 2 ^ (3 + 2) = 5 ^ 2 + 7 ∧
    2 ^ (5 + 2) = 11 ^ 2 + 7 ∧ 2 ^ (13 + 2) = 181 ^ 2 + 7 := by
  norm_num

/-- **p. 203**: `n = 213` is not a case, since `2²¹⁵ − 7` is not a square modulo `19`. -/
@[euler "E806, 203"]
theorem not_213 (x : ℕ) : 2 ^ (213 + 2) ≠ x ^ 2 + 7 := by
  intro h
  have h1 : (x ^ 2 + 7) % 19 = 2 ^ 215 % 19 := by rw [← h]
  have h2 := Nat.pow_mod x 2 19
  have h3 : ∀ r < 19, (r ^ 2 % 19 + 7) % 19 ≠ 2 ^ 215 % 19 := by decide +kernel
  have := h3 (x % 19) (Nat.mod_lt _ (by norm_num))
  omega

/-- **p. 213**: with `a = 8`, `b = 1`, `q = 0`, `p = 1`, the formula `ayy + 2py + q` gives even
numbers only, and misses the triangular numbers `1`, `3` and `15`. -/
@[euler "E806, 213"]
theorem triangular : (∀ y : ℤ, 2 ∣ 8 * y ^ 2 + 2 * y ∧ 2 ∣ 8 * y ^ 2 - 2 * y) ∧
    8 * 1 + 1 = 3 ^ 2 ∧ 8 * 3 + 1 = 5 ^ 2 ∧ 8 * 15 + 1 = 11 ^ 2 ∧
    ∀ x ∈ ({1, 3, 15} : Finset ℤ), ¬ 2 ∣ x := by
  refine ⟨fun y => ⟨by omega, by omega⟩, by norm_num, by norm_num, by norm_num, by decide⟩

/-- **p. 236**: theorems II and III are false. -/
@[euler "E806, 236", euler "E716, 46"]
theorem sums_of_powers : 95800 ^ 4 + 217519 ^ 4 + 414560 ^ 4 = 422481 ^ 4 ∧
    27 ^ 5 + 84 ^ 5 + 110 ^ 5 + 133 ^ 5 = 144 ^ 5 := by
  norm_num

/-- **p. 246**: with `m = 34 = 5² + 3²` and `n = 1 = 1² + 0²`, `mnpp − 1` is never a square. From a
solution `p`, `q` the numbers `35p − 6q`, `35q − 204p` are a smaller one. -/
@[euler "E806, 246"]
theorem thirty_four : 34 = 5 ^ 2 + 3 ^ 2 ∧ ∀ p q : ℤ, 34 * p ^ 2 - 1 ≠ q ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  have key : ∀ k : ℕ, ∀ p q : ℤ, p.natAbs = k → 0 ≤ q → 0 ≤ p → 34 * p ^ 2 - 1 ≠ q ^ 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p q hk hq hp h
      have hp1 : 1 ≤ p := by
        by_contra h0
        obtain rfl : p = 0 := by omega
        nlinarith
      have h1 : q < 6 * p := by nlinarith
      have h2 : 34 * p < 6 * q := by nlinarith
      have e : 34 * (35 * p - 6 * q) ^ 2 - 1 = (35 * q - 204 * p) ^ 2 := by
        linear_combination h
      have e1 : 34 * |35 * p - 6 * q| ^ 2 - 1 = |35 * q - 204 * p| ^ 2 := by
        rw [sq_abs, sq_abs, e]
      refine ih (|35 * p - 6 * q|).natAbs ?_ _ _ rfl (abs_nonneg _) (abs_nonneg _) e1
      have h3 : |35 * p - 6 * q| < p := abs_lt.2 ⟨by linarith, by linarith⟩
      have h4 := abs_nonneg (35 * p - 6 * q)
      omega
  intro p q h
  refine key _ |p| |q| rfl (abs_nonneg _) (abs_nonneg _) ?_
  rw [sq_abs, sq_abs, h]

/-- **p. 257**: `n = 17` does make both formulas squares. -/
@[euler "E806, 257"]
theorem seventeen : 8 ^ 2 + 17 * 1 ^ 2 = 9 ^ 2 ∧ 1 ^ 2 + 17 * 8 ^ 2 = 33 ^ 2 := by
  norm_num

end Euler.E806
