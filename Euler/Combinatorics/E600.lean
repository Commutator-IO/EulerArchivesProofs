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
# Euler, E600: the numbers of the lottery that have come out (§§ 4–9, pp. 333–336)

Leonhard Euler, « Solutio quarundam quaestionum difficiliorum in calculo probabilium », Opuscula
analytica 2 (1785), pp. 331–346.

**What the pages state.** Of `m` tickets `i` are drawn at a time, and this `n` times. The number of
cases in which all the letters have come out is `[m,i]ⁿ − [m,1][m−1,i]ⁿ + [m,2][m−2,i]ⁿ − …`, where
`[p,q]` is the binomial coefficient. It is zero when `in < m`. For the lottery of `90` numbers, `5`
at a time, § 8 takes `0,0250107` for the logarithm of `89/84`, and § 9 finds the probability
`0,7419` that all the numbers have come out after `100` drawings.

**What this file proves.** The formula, for all `m`, `i`, `n` (`section_4`); the case `in < m`
(`section_5`). The logarithm is `0,0251107` (`log_eighty_nine`), so that the figure `1` was left
out, and the probability is `0,7410` (`section_9`).

**Limits.** The questions on `m − 1`, `m − 2`, … numbers, §§ 11 and following, are not treated.
-/

namespace Euler.E600

open Finset

/-- The cases in which every letter has come out: `n` drawings, each of `i` letters out of `m`. -/
def allOut (m i n : ℕ) : Finset (Fin n → Finset (Fin m)) :=
  (Fintype.piFinset fun _ ↦ powersetCard i univ).filter fun d ↦ ∀ a, ∃ t, a ∈ d t

/-- § 4. The number of these cases. -/
@[euler "E600, 333–334"]
theorem section_4 (m i n : ℕ) : (#(allOut m i n) : ℤ) =
    ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (m.choose j * (m - j).choose i ^ n : ℕ) := by
  classical
  let miss : Fin m → Finset (Fin n → Finset (Fin m)) := fun a ↦ {d | ∀ t, a ∉ d t}
  let T : Finset (Fin n → Finset (Fin m)) := Fintype.piFinset fun _ ↦ powersetCard i univ
  have h1 : (#(allOut m i n) : ℤ) =
      ∑ d ∈ univ.inf fun a ↦ (miss a)ᶜ, if d ∈ T then (1 : ℤ) else 0 := by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext d
    simp only [allOut, mem_filter, mem_inter, mem_inf, mem_univ, true_implies, mem_compl, miss,
      true_and, not_forall, not_not, T]
    exact and_comm
  have h2 : ∀ s : Finset (Fin m), (∑ d ∈ s.inf miss, if d ∈ T then (1 : ℤ) else 0) =
      ((m - #s).choose i ^ n : ℕ) := by
    intro s
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    have h3 : s.inf miss ∩ T = Fintype.piFinset fun _ : Fin n ↦ powersetCard i sᶜ := by
      ext d
      simp only [mem_inter, mem_inf, miss, mem_filter, mem_univ, true_and, T,
        Fintype.mem_piFinset, mem_powersetCard, subset_univ]
      constructor
      · rintro ⟨h, h'⟩ t
        exact ⟨fun a ha ↦ mem_compl.2 fun hs ↦ h a hs t ha, h' t⟩
      · exact fun h ↦ ⟨fun a hs t ha ↦ mem_compl.1 ((h t).1 ha) hs, fun t ↦ (h t).2⟩
    rw [h3, Fintype.card_piFinset]
    simp [card_powersetCard, card_compl]
  rw [h1, inclusion_exclusion_sum_inf_compl]
  simp only [h2, smul_eq_mul]
  rw [sum_powerset_apply_card (fun j ↦ (-1 : ℤ) ^ j * ((m - j).choose i ^ n : ℕ))]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- § 5. When fewer than `m` tickets are drawn in all, the number is zero. -/
@[euler "E600, 334"]
theorem section_5 {m i n : ℕ} (h : i * n < m) :
    ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (m.choose j * (m - j).choose i ^ n : ℕ) = 0 := by
  classical
  rw [← section_4, Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro d hd
  simp only [allOut, mem_filter, Fintype.mem_piFinset, mem_powersetCard, subset_univ,
    true_and] at hd
  have h1 : (univ : Finset (Fin m)) ⊆ univ.biUnion d := fun a _ ↦ by
    obtain ⟨t, ht⟩ := hd.2 a
    exact mem_biUnion.2 ⟨t, mem_univ _, ht⟩
  have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul univ d i fun t _ ↦ (hd.1 t).le)
  simp only [card_univ, Fintype.card_fin] at h2
  linarith

/-- § 8. The common logarithm of `89/84` is `0,0251107`, not `0,0250107`. -/
@[euler "E600, 336"]
theorem log_eighty_nine : |Real.logb 10 (89 / 84) - 0.0251107| < 1 / 10 ^ 7 := by
  have hx := Real.sum_range_le_log_div (x := 5 / 173) (by norm_num) (by norm_num) 3
  have hx' := Real.log_div_le_sum_range_add (x := 5 / 173) (by norm_num) (by norm_num) 3
  have hy := Real.sum_range_le_log_div (x := 1 / 9) (by norm_num) (by norm_num) 5
  have hy' := Real.log_div_le_sum_range_add (x := 1 / 9) (by norm_num) (by norm_num) 5
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow, ← Real.log_mul] <;> norm_num
  norm_num [sum_range_succ] at hx hx' hy hy'
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [Real.logb, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hp, div_lt_iff₀ hp, h10]
  constructor <;> linarith

/-- § 9. After `100` drawings the probability that all the `90` numbers have come out is `0,7410`,
to four figures, and not `0,7419`. -/
@[euler "E600, 336"]
theorem section_9 : (0.7410 : ℚ) < #(allOut 90 5 100) / (Nat.choose 90 5 : ℚ) ^ 100 ∧
    (#(allOut 90 5 100) : ℚ) / (Nat.choose 90 5 : ℚ) ^ 100 < 0.7411 := by
  have h := section_4 90 5 100
  have a : 7410 * (Nat.choose 90 5 : ℤ) ^ 100 < 10000 * ∑ j ∈ range (90 + 1),
      (-1 : ℤ) ^ j * (Nat.choose 90 j * (90 - j).choose 5 ^ 100 : ℕ) := by decide +kernel
  have b : 10000 * ∑ j ∈ range (90 + 1),
      (-1 : ℤ) ^ j * (Nat.choose 90 j * (90 - j).choose 5 ^ 100 : ℕ) <
        7411 * (Nat.choose 90 5 : ℤ) ^ 100 := by decide +kernel
  rw [← h] at a b
  have a' : (7410 : ℚ) * (Nat.choose 90 5 : ℚ) ^ 100 < 10000 * #(allOut 90 5 100) := by
    exact_mod_cast a
  have b' : (10000 : ℚ) * #(allOut 90 5 100) < 7411 * (Nat.choose 90 5 : ℚ) ^ 100 := by
    exact_mod_cast b
  have hp : (0 : ℚ) < (Nat.choose 90 5 : ℚ) ^ 100 :=
    pow_pos (Nat.cast_pos.2 (Nat.choose_pos (by norm_num))) _
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  generalize (Nat.choose 90 5 : ℚ) ^ 100 = P at *
  constructor <;> linarith

end Euler.E600
