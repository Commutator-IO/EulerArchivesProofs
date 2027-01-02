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
# Euler, E352: two slips in the trial of the functional equation (§ 15, p. 99)

Leonhard Euler, « Remarques sur un beau rapport entre les séries des puissances tant directes que
réciproques », Mémoires de l'académie des sciences de Berlin 17 (1768), pp. 83–106.

**What the page states.** For `n = 3/2` the ratio of the two series comes out as
`0,380129 : 0,765158`, while the conjecture asks for `0,4967738`. The upper series needs
`0,48750774577·√10`, said to be about `1,541610`; the lower one the sum of its first nine terms,
said to be `0,7821470744`.

**What this file proves.** The product is `1,541635` (`product`) and the sum is `0,782136`
(`nine_terms`). With them the ratio agrees with the conjecture to six places (`page_99`). The
other numbers of the page are right: the nine terms of the upper series, `1,9217396662`
(`nine_terms_upper`); the coefficient `0,48750774577` of the rest of the upper series, which needs
the term in `E` as well (`rest_upper_coefficient`); and the rest of the lower series by the
formula printed, `0,0169888` (`rest_lower`).

**Limits.** The formulas of § 7 for the rests of the two series are taken from the page; how near
their first terms come to the true rests is not proved.
-/

open Real

namespace Euler.E352

/-- **§ 15, p. 99**: the product, printed as `1,541610`. -/
@[euler "E352, 99"]
theorem product : 1.541634 < 0.48750774577 * √10 ∧ 0.48750774577 * √10 < 1.541635 := by
  have h1 : 3.1622776 < √10 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √10 < 3.1622777 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- **§ 15, p. 99**: the nine terms of the lower series, printed as `0,7821470744`. -/
@[euler "E352, 99"]
theorem nine_terms : |(1 - 1 / (2 * √2) + 1 / (3 * √3) - 1 / (4 * √4) + 1 / (5 * √5) -
    1 / (6 * √6) + 1 / (7 * √7) - 1 / (8 * √8) + 1 / (9 * √9)) - 0.7821358| < 0.0000002 := by
  have q : ∀ x : ℝ, 0 < x → 1 / (x * √x) = √x / x ^ 2 := fun x hx ↦ by
    have h := sq_sqrt hx.le
    have h0 := (sqrt_pos.2 hx).ne'
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-x) * h
  rw [q 2 (by norm_num), q 3 (by norm_num), q 4 (by norm_num), q 5 (by norm_num),
    q 6 (by norm_num), q 7 (by norm_num), q 8 (by norm_num), q 9 (by norm_num)]
  have b : ∀ x l u : ℝ, 0 ≤ l → 0 < u → l ^ 2 < x → x < u ^ 2 → l < √x ∧ √x < u :=
    fun x l u hl hu h1 h2 ↦ ⟨lt_sqrt_of_sq_lt h1, (sqrt_lt' hu).2 h2⟩
  have h2 := b 2 1.4142135 1.4142136 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := b 3 1.7320508 1.7320509 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := b 4 1.9999999 2.0000001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := b 5 2.2360679 2.2360680 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := b 6 2.4494897 2.4494898 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := b 7 2.6457513 2.6457514 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := b 8 2.8284271 2.8284272 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := b 9 2.9999999 3.0000001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_lt]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2,
    h8.1, h8.2, h9.1, h9.2]

/-- **§ 15, p. 99**: the printed ratio misses the conjecture by about two hundred-thousandths, the
ratio with the right numbers by less than a millionth. -/
@[euler "E352, 99"]
theorem page_99 : 0.00001 < 0.380129 / 0.765158 - (0.4967738 : ℝ) ∧
    |(1.9217397 - 1.5416348) / (0.7821358 - 0.0169888) - (0.4967738 : ℝ)| < 0.000001 := by
  constructor
  · norm_num
  · rw [abs_lt]
    constructor <;> norm_num

/-- **§ 15, p. 99**: the first nine terms of the upper series, printed as `1,9217396662`. -/
@[euler "E352, 99"]
theorem nine_terms_upper : |(1 - √2 + √3 - √4 + √5 - √6 + √7 - √8 + √9) - 1.9217396662| <
    0.0000000001 := by
  have b : ∀ x l u : ℝ, 0 ≤ l → 0 < u → l ^ 2 < x → x < u ^ 2 → l < √x ∧ √x < u :=
    fun x l u hl hu h1 h2 ↦ ⟨lt_sqrt_of_sq_lt h1, (sqrt_lt' hu).2 h2⟩
  have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h9 : √9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h2 := b 2 1.414213562373 1.414213562374 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := b 3 1.732050807568 1.732050807569 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h5 := b 5 2.236067977499 2.236067977500 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h6 := b 6 2.449489742783 2.449489742784 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h7 := b 7 2.645751311064 2.645751311065 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h8 := b 8 2.828427124746 2.828427124747 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [h4, h9, abs_lt]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **§ 15, p. 99**: the rest of the upper series by § 7, with the terms in `A`, `B`, `C`, `D`
and the next one, in `E`, is `0,48750774577 · √10`, as printed (to the last figure). -/
@[euler "E352, 99"]
theorem rest_upper_coefficient :
    let A : ℚ := 1 / 6; let B : ℚ := 1 / 90; let C : ℚ := 1 / 945; let D : ℚ := 1 / 9450
    let E : ℚ := 1 / 93555
    let c : ℚ := (1 - 1 * 3 / 2 * (A / 10) + 1 * 1 * 3 * 15 / 2 ^ 5 * (B / 10 ^ 3)
      - 1 * 1 * 3 * 5 * 7 * 63 / 2 ^ 9 * (C / 10 ^ 5)
      + 1 * 1 * 3 * 5 * 7 * 9 * 11 * 255 / 2 ^ 13 * (D / 10 ^ 7)
      - 1 * 1 * 3 * 5 * 7 * 9 * 11 * 13 * 15 * 1023 / 2 ^ 17 * (E / 10 ^ 9)) / 2
    |c - 0.48750774577| < 0.000000000005 := by
  norm_num [abs_lt]

/-- **§ 15, p. 100**: the rest of the lower series, by the four terms of the formula printed on
the page, begins `0,0169888`, as the printed `0,01698880` does. -/
@[euler "E352, 100"]
theorem rest_lower :
    let A : ℝ := 1 / 6; let B : ℝ := 1 / 90; let C : ℝ := 1 / 945
    let r : ℝ := 1 / (20 * √10) * (1 + 3 * 3 / 2 * (A / 10) - 3 * 5 * 7 * 15 / 2 ^ 5 * (B / 10 ^ 3)
      + 3 * 5 * 7 * 9 * 11 * 63 / 2 ^ 9 * (C / 10 ^ 5))
    0.0169888 < r ∧ r < 0.0169889 := by
  intro A B C r
  have h1 : 3.1622776 < √10 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √10 < 3.1622777 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hr : r = (1 + 3 * 3 / 2 * (A / 10) - 3 * 5 * 7 * 15 / 2 ^ 5 * (B / 10 ^ 3)
      + 3 * 5 * 7 * 9 * 11 * 63 / 2 ^ 9 * (C / 10 ^ 5)) / (20 * √10) := by
    simp only [r]; ring
  rw [hr, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  norm_num [A, B, C]
  constructor <;> nlinarith

end Euler.E352
