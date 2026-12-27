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

The general problem of p. 338, that at least `m − λ` letters have come out, has the answer that
Euler gives (`general`). The formula printed in § 13 for `λ = 2` is false (`section_13`).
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

/-- The letters that have not come out. -/
def missing {m n : ℕ} (d : Fin n → Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun a ↦ ∀ t, a ∉ d t

/-- The cases in which at most `l` letters have not come out. -/
def atMost (m i n l : ℕ) : Finset (Fin n → Finset (Fin m)) :=
  (Fintype.piFinset fun _ ↦ powersetCard i univ).filter fun d ↦ #(missing d) ≤ l

/-- §§ 16–18: how often the systems with `j` letters less are met with. -/
theorem sum_choose_missing (m i n j : ℕ) :
    ∑ d ∈ (Fintype.piFinset fun _ : Fin n ↦ powersetCard i (univ : Finset (Fin m))),
      (#(missing d)).choose j = m.choose j * (m - j).choose i ^ n := by
  classical
  have h1 : ∀ d : Fin n → Finset (Fin m), (#(missing d)).choose j =
      ∑ s ∈ powersetCard j (univ : Finset (Fin m)), if s ⊆ missing d then 1 else 0 := by
    intro d
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext s
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    exact and_comm
  rw [sum_congr rfl fun d _ ↦ h1 d, sum_comm, sum_congr rfl (g := fun _ ↦ (m - j).choose i ^ n)]
  · simp [card_powersetCard]
  · intro s hs
    rw [← card_filter]
    have h3 : (Fintype.piFinset fun _ : Fin n ↦ powersetCard i (univ : Finset (Fin m))).filter
        (fun d ↦ s ⊆ missing d) = Fintype.piFinset fun _ : Fin n ↦ powersetCard i sᶜ := by
      ext d
      simp only [mem_filter, Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨h', h⟩ t
        exact ⟨fun a ha ↦ mem_compl.2 fun hs ↦ (mem_filter.1 (h hs)).2 t ha, h' t⟩
      · exact fun h ↦ ⟨fun t ↦ (h t).2,
          fun a hs ↦ mem_filter.2 ⟨mem_univ _, fun t ha ↦ mem_compl.1 ((h t).1 ha) hs⟩⟩
    rw [h3, Fintype.card_piFinset]
    simp [card_powersetCard, card_compl, (mem_powersetCard.1 hs).2]

theorem alternating (l k N : ℕ) (h : k + 1 ≤ N) :
    ∑ j ∈ range N, (-1 : ℤ) ^ j * ((l + j).choose l * k.choose (l + j) : ℕ) =
      if k = l then 1 else 0 := by
  rcases lt_or_ge k l with hk | hk
  · rw [ite_eq_right hk.ne]
    exact sum_eq_zero fun j _ ↦ by rw [Nat.choose_eq_zero_of_lt (by omega : k < l + j)]; simp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : ∀ j ∈ range N, (-1 : ℤ) ^ j * ((l + j).choose l * (l + r).choose (l + j) : ℕ) =
      (l + r).choose l * ((-1 : ℤ) ^ j * r.choose j) := by
    intro j _
    rcases le_or_gt j r with hj | hj
    · have := Nat.choose_mul (n := l + r) (k := l + j) (s := l) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
      rw [mul_comm ((l + j).choose l), this]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by omega : l + r < l + j)]
      simp
  rw [sum_congr rfl h1, ← mul_sum, ← sum_subset (range_subset_range.2 (by omega : r + 1 ≤ N)) ?_,
    Int.alternating_sum_range_choose]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [ite_eq_right hr.ne', ite_eq_right (by omega), mul_zero]
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem indicator (l N : ℕ) : ∀ k ≤ N, (if k ≤ l then (1 : ℤ) else 0) =
    1 - ∑ j ∈ range N, (-1 : ℤ) ^ j * ((l + j).choose l * k.choose (l + 1 + j) : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [ite_eq_left (Nat.zero_le _), sum_eq_zero, sub_zero]
    exact fun j _ ↦ by rw [Nat.choose_eq_zero_of_lt (by omega : 0 < l + 1 + j)]; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := alternating l k N hk
    have h3 : ∑ j ∈ range N, (-1 : ℤ) ^ j * ((l + j).choose l * (k + 1).choose (l + 1 + j) : ℕ) =
        ∑ j ∈ range N, (-1 : ℤ) ^ j * ((l + j).choose l * k.choose (l + j) : ℕ) +
        ∑ j ∈ range N, (-1 : ℤ) ^ j * ((l + j).choose l * k.choose (l + 1 + j) : ℕ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show l + 1 + j = l + j + 1 by ring, Nat.choose_succ_succ]
      push_cast
      ring
    rw [h3, h2, sub_add_eq_sub_sub_swap, ← h1]
    split_ifs <;> first | rfl | omega

/-- **p. 338**, the general problem: at least `m − l` letters have come out after `n` drawings. -/
@[euler "E600, 338, 339"]
theorem general (m i n l : ℕ) : (#(atMost m i n l) : ℤ) = m.choose i ^ n -
    ∑ j ∈ range m, (-1 : ℤ) ^ j *
      ((l + j).choose l * (m.choose (l + 1 + j) * (m - (l + 1 + j)).choose i ^ n) : ℕ) := by
  have h0 : (#(atMost m i n l) : ℤ) =
      ∑ d ∈ (Fintype.piFinset fun _ : Fin n ↦ powersetCard i (univ : Finset (Fin m))),
        if #(missing d) ≤ l then (1 : ℤ) else 0 := by
    rw [atMost, card_filter]
    push_cast
    rfl
  have h1 : ∀ d : Fin n → Finset (Fin m), #(missing d) ≤ m := fun d ↦
    (card_le_univ _).trans (Fintype.card_fin m).le
  rw [h0, sum_congr rfl fun d _ ↦ indicator l m _ (h1 d), sum_sub_distrib, sum_comm]
  congr 1
  · simp [Fintype.card_piFinset]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_choose_missing]
    push_cast
    simp only [mul_sum]

/-- **p. 338, § 13**: with `m = 3`, `i = 1`, `n = 3` at least one letter comes out in all the `27`
cases, and the formula as printed gives `24`. -/
@[euler "E600, 338"]
theorem section_13 : #(atMost 3 1 3 2) = 27 ∧
    ((3 : ℕ).choose 1 ^ 3 - (3 : ℕ).choose 2 * (3 - 2 : ℕ).choose 1 ^ 3 +
      2 * ((3 : ℕ).choose 3 * (3 - 3 : ℕ).choose 1 ^ 3) : ℤ) = 24 := by
  constructor
  · have h := general 3 1 3 2
    have : (3 : ℕ).choose 1 ^ 3 - ∑ j ∈ range 3, (-1 : ℤ) ^ j *
        ((2 + j).choose 2 * ((3 : ℕ).choose (2 + 1 + j) * (3 - (2 + 1 + j)).choose 1 ^ 3) : ℕ) =
          27 := by decide
    exact_mod_cast h.trans this
  · decide

end Euler.E600
