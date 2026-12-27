/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E152
public import Euler.NumberTheory.E798
import Euler.Attr

@[expose] public section

/-!
# Euler, E100: the table of thirty pairs of amicable numbers (pp. 268–269)

Leonhard Euler, « De numeris amicabilibus », Nova acta eruditorum 1747, pp. 267–269.

**What the pages state.** Thirty pairs of amicable numbers, each number given by its prime factors.

**What this file proves.** Twenty-eight pairs are amicable as printed, and all their factors are
prime (`twenty_eight`). Pair XIII, `2⁴·19·8563` and `2⁴·83·2039`, is not (`thirteen`, from
`E152.page_68`, where Euler gives it again). Pair XXIV has `3³` in both numbers, and is not
amicable; with `3²` it is (`twenty_four`).

**Limits.** That there are infinitely many amicable numbers, which p. 267 takes as beyond doubt, is
not treated.
-/

namespace Euler.E100

open E798 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The check, by the kernel, that two factorisations give amicable numbers. -/
def check (l₁ l₂ : List (ℕ × ℕ)) : Bool :=
  coprimeChain l₁ && coprimeChain l₂ &&
    sigmaValue l₁ == factorValue l₁ + factorValue l₂ &&
    sigmaValue l₂ == factorValue l₁ + factorValue l₂

theorem amicable_of_check {l₁ l₂ : List (ℕ × ℕ)} (h₁ : AllPrime l₁) (h₂ : AllPrime l₂)
    (h : check l₁ l₂ = true) : Amicable (factorValue l₁) (factorValue l₂) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  exact amicable_iff.2 ⟨sigma_of_factors l₁ h₁ ⟨rfl, ha, hc⟩, sigma_of_factors l₂ h₂ ⟨rfl, hb, hd⟩⟩

/-- **pp. 268–269**: the table as printed, pair I first. -/
def table : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [
    ([(2, 2), (5, 1), (11, 1)],
      [(2, 2), (71, 1)]),
    ([(2, 4), (23, 1), (47, 1)],
      [(2, 4), (1151, 1)]),
    ([(2, 7), (191, 1), (383, 1)],
      [(2, 7), (73727, 1)]),
    ([(2, 2), (23, 1), (5, 1), (137, 1)],
      [(2, 2), (23, 1), (827, 1)]),
    ([(3, 2), (5, 1), (13, 1), (11, 1), (19, 1)],
      [(3, 2), (5, 1), (13, 1), (239, 1)]),
    ([(3, 2), (7, 1), (13, 1), (5, 1), (17, 1)],
      [(3, 2), (7, 1), (13, 1), (107, 1)]),
    ([(3, 2), (7, 2), (13, 1), (5, 1), (41, 1)],
      [(3, 2), (7, 2), (13, 1), (251, 1)]),
    ([(2, 2), (5, 1), (131, 1)],
      [(2, 2), (17, 1), (43, 1)]),
    ([(2, 2), (5, 1), (251, 1)],
      [(2, 2), (13, 1), (107, 1)]),
    ([(2, 3), (17, 1), (79, 1)],
      [(2, 3), (23, 1), (59, 1)]),
    ([(2, 4), (23, 1), (1367, 1)],
      [(2, 4), (53, 1), (607, 1)]),
    ([(2, 4), (17, 1), (10303, 1)],
      [(2, 4), (167, 1), (1103, 1)]),
    ([(2, 4), (19, 1), (8563, 1)],
      [(2, 4), (83, 1), (2039, 1)]),
    ([(2, 4), (17, 1), (5119, 1)],
      [(2, 4), (239, 1), (383, 1)]),
    ([(2, 5), (59, 1), (1103, 1)],
      [(2, 5), (79, 1), (827, 1)]),
    ([(2, 5), (37, 1), (12671, 1)],
      [(2, 5), (227, 1), (2111, 1)]),
    ([(2, 5), (53, 1), (10559, 1)],
      [(2, 5), (79, 1), (7127, 1)]),
    ([(2, 6), (79, 1), (11087, 1)],
      [(2, 6), (383, 1), (2309, 1)]),
    ([(2, 2), (11, 1), (17, 1), (263, 1)],
      [(2, 2), (11, 1), (43, 1), (107, 1)]),
    ([(3, 3), (5, 1), (7, 1), (71, 1)],
      [(3, 3), (5, 1), (17, 1), (31, 1)]),
    ([(3, 2), (5, 1), (13, 1), (29, 1), (79, 1)],
      [(3, 2), (5, 1), (13, 1), (11, 1), (199, 1)]),
    ([(3, 2), (5, 1), (13, 1), (19, 1), (47, 1)],
      [(3, 2), (5, 1), (13, 1), (29, 1), (31, 1)]),
    ([(3, 2), (5, 1), (13, 1), (19, 1), (37, 1), (1583, 1)],
      [(3, 2), (5, 1), (13, 1), (19, 1), (227, 1), (263, 1)]),
    ([(3, 3), (5, 1), (31, 1), (89, 1)],
      [(3, 3), (5, 1), (7, 1), (11, 1), (29, 1)]),
    ([(2, 1), (5, 1), (7, 1), (60659, 1)],
      [(2, 1), (5, 1), (23, 1), (29, 1), (673, 1)]),
    ([(2, 3), (31, 1), (11807, 1)],
      [(2, 3), (11, 1), (163, 1), (191, 1)]),
    ([(3, 2), (7, 1), (13, 1), (23, 1), (79, 1), (1103, 1)],
      [(3, 2), (7, 1), (13, 1), (23, 1), (11, 1), (19, 1), (367, 1)]),
    ([(2, 3), (47, 1), (2609, 1)],
      [(2, 3), (11, 1), (59, 1), (173, 1)]),
    ([(3, 3), (5, 1), (23, 1), (79, 1), (1103, 1)],
      [(3, 3), (5, 1), (23, 1), (11, 1), (19, 1), (367, 1)]),
    ([(3, 2), (5, 2), (11, 1), (59, 1), (179, 1)],
      [(3, 2), (5, 2), (17, 1), (19, 1), (359, 1)])]

theorem length_table : table.length = 30 := rfl

/-- **pp. 268–269**: all the pairs but XIII and XXIV are amicable, with prime factors. -/
@[euler "E100, 268-269"]
theorem twenty_eight : ∀ i < 30, i ≠ 12 → i ≠ 23 →
    AllPrime (table.getD i ([], [])).1 ∧ AllPrime (table.getD i ([], [])).2 ∧
      Amicable (factorValue (table.getD i ([], [])).1) (factorValue (table.getD i ([], [])).2) := by
  intro i h h13 h24
  interval_cases i
  all_goals first
    | exact absurd rfl h13
    | exact absurd rfl h24
    | exact ⟨by norm_num [table, AllPrime], by norm_num [table, AllPrime],
        amicable_of_check (by norm_num [table, AllPrime]) (by norm_num [table, AllPrime])
          (by decide +kernel)⟩

/-- **p. 268, XIII**: not amicable (see `E152.page_68`). -/
@[euler "E100, 268"]
theorem thirteen : ¬ Amicable (factorValue table[12].1) (factorValue table[12].2) := by
  have := (E152.page_68).1
  simpa [table, factorValue] using this

/-- **p. 269, XXIV**: with `3³` the pair is not amicable; with `3²` it is. -/
@[euler "E100, 269"]
theorem twenty_four : table[23] = ([(3, 3), (5, 1), (31, 1), (89, 1)],
      [(3, 3), (5, 1), (7, 1), (11, 1), (29, 1)]) ∧
    ¬ Amicable (3 ^ 3 * 5 * 31 * 89) (3 ^ 3 * 5 * 7 * 11 * 29) ∧
    Amicable (3 ^ 2 * 5 * 31 * 89) (3 ^ 2 * 5 * 7 * 11 * 29) := by
  refine ⟨rfl, fun h ↦ ?_, ?_⟩
  · have h1 := (amicable_iff.1 h).1
    rw [sigma_of_factors [(3, 3), (5, 1), (31, 1), (89, 1)] (s := 40 * 6 * 32 * 90)
      (by norm_num [AllPrime]) (by decide +kernel)] at h1
    norm_num at h1
  · exact amicable_of_check (l₁ := [(3, 2), (5, 1), (31, 1), (89, 1)])
      (l₂ := [(3, 2), (5, 1), (7, 1), (11, 1), (29, 1)]) (by norm_num [AllPrime])
      (by norm_num [AllPrime]) (by decide +kernel)

end Euler.E100
