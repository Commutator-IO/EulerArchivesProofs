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
# Euler, E55: the coefficient of the seventeenth differential (p. 149)

Leonhard Euler, « Methodus universalis series summandi ulterius promota », Commentarii academiae
scientiarum Petropolitanae 8 (1741), pp. 147–158.

**What the page states.** In the formula for the sum of a series, the term with the seventeenth
differential has the coefficient `2423279/(1·2·3···19·1890)`.

**What this file proves.** The coefficient is `B₁₈/18!` with `B₁₈ = 43867/798` (`bernoulli_18`), and
so the numerator is `1974015` (`page_149`).
-/

namespace Euler.E055

/-- The eighteenth number of Bernoulli. -/
theorem bernoulli_18 : bernoulli 18 = 43867 / 798 := by
  have h : ∀ k, k ≠ 1 → bernoulli' k = bernoulli k := fun k hk ↦
    (bernoulli_eq_bernoulli'_of_ne_one hk).symm
  have o : ∀ k, bernoulli' (2 * k + 3) = 0 := fun k ↦
    bernoulli'_eq_zero_of_odd ⟨k + 1, by ring⟩ (by omega)
  have b0 : bernoulli' 0 = 1 := bernoulli'_zero
  have b1 : bernoulli' 1 = 1 / 2 := by simp
  have b3 : bernoulli' 3 = 0 := o 0
  have b5 : bernoulli' 5 = 0 := o 1
  have b7 : bernoulli' 7 = 0 := o 2
  have b9 : bernoulli' 9 = 0 := o 3
  have b11 : bernoulli' 11 = 0 := o 4
  have b13 : bernoulli' 13 = 0 := o 5
  have b15 : bernoulli' 15 = 0 := o 6
  have b17 : bernoulli' 17 = 0 := o 7
  have b2 : bernoulli' 2 = 1 / 6 := by simp
  have b4 : bernoulli' 4 = -1 / 30 := by
    rw [bernoulli'_four]; norm_num
  have b6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b2, b3, b4, b5]
  have b8 : bernoulli' 8 = -1 / 30 := by
    rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, b2, b3, b4, b5, b6, b7]
  have b10 : bernoulli' 10 = 5 / 66 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b2, b3, b4, b5, b6, b7, b8, b9]
  have b12 : bernoulli' 12 = -691 / 2730 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  have b14 : bernoulli' 14 = 7 / 6 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
      b13]
  have b16 : bernoulli' 16 = -3617 / 510 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
      b13, b14, b15]
  rw [← h 18 (by norm_num), bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13, b14, b15, b16, b17]

/-- **p. 149**: the coefficient with the right numerator; the printed one is another. -/
@[euler "E55, 149"]
theorem page_149 : bernoulli 18 / Nat.factorial 18 = 1974015 / (Nat.factorial 19 * 1890) ∧
    bernoulli 18 / Nat.factorial 18 ≠ 2423279 / (Nat.factorial 19 * 1890) := by
  rw [bernoulli_18]
  norm_num [Nat.factorial]

end Euler.E055
