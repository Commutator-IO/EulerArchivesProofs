/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
import Euler.NumberTheory.E774

@[expose] public section

/-!
# Euler, E405: two numbers whose product, increased or lessened by their sum or difference, is a
square (§§ 1–34, pp. 29–49)

Leonhard Euler, « Solutio problematis, quo duo quaeruntur numeri, quorum productum tam summa, quam
differentia eorum, sive auctum sive minutum fiat quadratum », Novi commentarii academiae
scientiarum Petropolitanae 15 (1770, publ. 1771), pp. 29–50.

**What the pages state.** P. 29: the numbers `A = 13·29²/(8·9²)`, `B = 5·29²/(32·11²)`. P. 32: if
`(pp + ss)(qq + rr)/(2pqrs(pp − ss)(qq − rr))` is a square, then
`A = (pp + ss)(qq + rr)/(4pqrs)` and `B = (pp + ss)(qq + rr)/((pp − ss)(qq − rr))` satisfy the
problem. P. 43: a second solution. P. 49: `A = (pp + qq)²/(2pq(pp − qq))` for equal numbers.

**What this file proves.** The rule of p. 32 (`page_32`), the first solution (`page_29`), the second
one with `169` where the page prints `160` (`page_43`; with `160` it fails, `misprint_43`), and the
equal numbers (`page_49`).

That infinitely many solutions exist (§ 16) follows from E774, where the chain of values of `t`
found by Euler's later method never ends (`infinitely_many`, from `Euler.E774.infinite_good`).

**Limits.** The infinity of the solutions is proved through E774, with the group law on an elliptic
curve, not by Euler's argument of § 16.
-/

namespace Euler.E405

/-- **§ 3, p. 30**: the four conditions. -/
def Good (A B : ℚ) : Prop :=
  IsSquare (A * B + A + B) ∧ IsSquare (A * B + A - B) ∧ IsSquare (A * B - A + B) ∧
    IsSquare (A * B - A - B)

/-- **§ 6, p. 32**: the rule. -/
@[euler "E405, 32"]
theorem page_32 {p q r s M : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (h1 : p ^ 2 - s ^ 2 ≠ 0) (h2 : q ^ 2 - r ^ 2 ≠ 0)
    (h : (p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) /
      (2 * p * q * r * s * (p ^ 2 - s ^ 2) * (q ^ 2 - r ^ 2)) = M ^ 2) :
    Good ((p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) / (4 * p * q * r * s))
      ((p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) / ((p ^ 2 - s ^ 2) * (q ^ 2 - r ^ 2))) := by
  have h' : (p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) =
      M ^ 2 * (2 * p * q * r * s * (p ^ 2 - s ^ 2) * (q ^ 2 - r ^ 2)) := by
    rw [← h]; field_simp
  have hA : (p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) / (4 * p * q * r * s) =
      M ^ 2 * ((p ^ 2 - s ^ 2) * (q ^ 2 - r ^ 2)) / 2 := by
    rw [h']; field_simp; ring
  have hB : (p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) / ((p ^ 2 - s ^ 2) * (q ^ 2 - r ^ 2)) =
      M ^ 2 * (2 * p * q * r * s) := by
    rw [h']; field_simp
  rw [hA, hB]
  refine ⟨⟨M * (p * q + r * s), ?_⟩, ⟨M * (p * q - r * s), ?_⟩, ⟨M * (p * r + q * s), ?_⟩,
    ⟨M * (p * r - q * s), ?_⟩⟩
  · linear_combination (-(M ^ 2) / 2) * h'
  · linear_combination (-(M ^ 2) / 2) * h'
  · linear_combination (-(M ^ 2) / 2) * h'
  · linear_combination (-(M ^ 2) / 2) * h'

/-- **§ 1, p. 29**: the first solution. -/
@[euler "E405, 29"]
theorem page_29 : Good (13 * 29 ^ 2 / (8 * 9 ^ 2)) (5 * 29 ^ 2 / (32 * 11 ^ 2)) ∧
    (13 * 29 ^ 2 / (8 * 9 ^ 2) : ℚ) = 10933 / 648 ∧
    (5 * 29 ^ 2 / (32 * 11 ^ 2) : ℚ) = 4205 / 3872 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold Good
  norm_num [Rat.isSquare_iff]

/-- **§ 23, p. 43**: the second solution, with `169` for the `160` of the page. -/
@[euler "E405, 43"]
theorem page_43 : Good (169 * 53 ^ 2 / (4 * 21 * 59 ^ 2))
    (169 * 37 * 53 ^ 2 / (16 * 3 * 5 ^ 2 * 7 * 19 ^ 2)) := by
  unfold Good
  norm_num [Rat.isSquare_iff]

/-- **§ 23, p. 43**: with `160`, as printed, not even the first condition holds. -/
@[euler "E405, 43"]
theorem misprint_43 : ¬ Good (160 * 53 ^ 2 / (4 * 21 * 59 ^ 2))
    (169 * 37 * 53 ^ 2 / (16 * 3 * 5 ^ 2 * 7 * 19 ^ 2)) := by
  rintro ⟨h, -⟩
  norm_num [Rat.isSquare_iff] at h

/-- **§ 34, p. 49**: equal numbers. -/
@[euler "E405, 49"]
theorem page_49 {p q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p ^ 2 - q ^ 2 ≠ 0) :
    IsSquare (((p ^ 2 + q ^ 2) ^ 2 / (2 * p * q * (p ^ 2 - q ^ 2))) ^ 2 +
      2 * ((p ^ 2 + q ^ 2) ^ 2 / (2 * p * q * (p ^ 2 - q ^ 2)))) ∧
    IsSquare (((p ^ 2 + q ^ 2) ^ 2 / (2 * p * q * (p ^ 2 - q ^ 2))) ^ 2 -
      2 * ((p ^ 2 + q ^ 2) ^ 2 / (2 * p * q * (p ^ 2 - q ^ 2)))) := by
  refine ⟨⟨(p ^ 2 + q ^ 2) * (p ^ 2 - q ^ 2 + 2 * p * q) / (2 * p * q * (p ^ 2 - q ^ 2)), ?_⟩,
    ⟨(p ^ 2 + q ^ 2) * (p ^ 2 - q ^ 2 - 2 * p * q) / (2 * p * q * (p ^ 2 - q ^ 2)), ?_⟩⟩
  · field_simp; ring
  · field_simp; ring

/-- **§ 16**: there are infinitely many solutions, from the chain of E774 (`E774.infinite_good`).
-/
@[euler "E405, 38"]
theorem infinitely_many : Set.Infinite {AB : ℚ × ℚ | Good AB.1 AB.2} := by
  refine Euler.E774.infinite_good.mono fun ⟨A, B⟩ h ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [add_assoc] using h1
  · simpa [add_sub_assoc] using h3
  · convert h4 using 1; ring
  · convert h2 using 1; ring

end Euler.E405
