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
# Euler, E338: the odds on a sequence of two (§§ 1–4, pp. 192–194)

Leonhard Euler, « Sur la probabilité des séquences dans la lotterie génoise », Mémoires de
l'académie des sciences de Berlin 21 (1767), pp. 191–230.

**What the pages state.** Two tickets are drawn out of `n`. In `n − 1` cases the two numbers follow
each other, in `(n − 1)(n − 2)/2` they do not. For `n = 90` the probability of a sequence is
`1/45`, and one could bet « `1` contre `44` » that there will be none.

**What this file proves.** The two numbers for every `n` (`sequences`, `none`). For `n = 90` there
are `44` cases without a sequence for each case with one (`odds`): the bet is `44` against `1`, the
other way round.

**Three tickets and more.** Of `k + 1` tickets out of `n`, the cases in which they fall into `r + 1`
sequences, a number alone being counted for one, are `[k, r][n − k, r + 1]`, where `[p, q]` is the
binomial coefficient (`runs_general`). With three tickets this gives the numbers of § 7, `n − 2`,
`(n − 2)(n − 3)` and `(n − 2)(n − 3)(n − 4)/6` (`three_tickets`).
-/

namespace Euler.E338

open Finset

/-- The pairs of tickets `a < b` out of `1, …, n`, and those that make a sequence. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter fun p ↦ p.1 < p.2

/-- § 1. The number of pairs that make a sequence. -/
@[euler "E338, 193"]
theorem sequences (n : ℕ) : #((pairs n).filter fun p ↦ p.2 = p.1 + 1) = n - 1 := by
  have h : (pairs n).filter (fun p ↦ p.2 = p.1 + 1) =
      (Icc 1 (n - 1)).image fun a ↦ (a, a + 1) := by
    ext ⟨a, b⟩
    simp only [pairs, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨a, by omega, rfl, h4.symm⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      omega
  rw [h, card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Nat.card_Icc]
  omega

/-- The number of all the pairs. -/
theorem card_pairs (n : ℕ) : 2 * #(pairs n) = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : pairs (n + 1) = pairs n ∪ (Icc 1 n).image fun a ↦ (a, n + 1) := by
      ext ⟨a, b⟩
      simp only [pairs, mem_filter, mem_product, mem_Icc, mem_union, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hb : b = n + 1
        · exact Or.inr ⟨a, by omega, rfl, hb.symm⟩
        · exact Or.inl (by omega)
      · rintro (h | ⟨c, hc, rfl, rfl⟩) <;> omega
    have hd : Disjoint (pairs n) ((Icc 1 n).image fun a ↦ (a, n + 1)) := by
      rw [disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [pairs, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq] at h1 h2
      omega
    rw [h, card_union_of_disjoint hd, mul_add, ih,
      card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Nat.card_Icc]
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.add_sub_cancel]; ring

/-- § 2. The number of pairs without a sequence, twice taken. -/
@[euler "E338, 193"]
theorem none (n : ℕ) : 2 * #((pairs n).filter fun p ↦ ¬ p.2 = p.1 + 1) = (n - 1) * (n - 2) := by
  have h1 := card_filter_add_card_filter_not (s := pairs n) fun p ↦ p.2 = p.1 + 1
  have h2 := card_pairs n
  rw [sequences] at h1
  rcases n with _ | _ | n
  · decide
  · decide
  · simp only [show n + 1 + 1 - 1 = n + 1 by omega,
      show n + 1 + 1 - 2 = n by omega] at *
    nlinarith

/-- § 4. For `90` tickets the odds are `44` to `1` that there is no sequence. -/
@[euler "E338, 193–194"]
theorem odds : #((pairs 90).filter fun p ↦ ¬ p.2 = p.1 + 1) =
    44 * #((pairs 90).filter fun p ↦ p.2 = p.1 + 1) := by
  have h1 := none 90
  rw [sequences]
  norm_num at h1 ⊢
  omega

/-- The number of sequences in a set of tickets, a number alone being counted for one: each
sequence has one last number. -/
def runs (s : Finset ℕ) : ℕ := #(s.filter fun a ↦ a + 1 ∉ s)

/-- The cases with `k` tickets out of `1, …, n` that fall into `r` sequences. -/
def cases (n k r : ℕ) : Finset (Finset ℕ) := (powersetCard k (Icc 1 n)).filter fun s ↦ runs s = r

theorem runs_insert {n : ℕ} {t : Finset ℕ} (ht : t ⊆ Icc 1 n) :
    runs (insert (n + 1) t) = if n ∈ t then runs t else runs t + 1 := by
  have h0 : ∀ a ∈ t, a ≤ n := fun a ha ↦ (mem_Icc.1 (ht ha)).2
  have h1 : n + 1 ∉ t := fun h ↦ by have := h0 _ h; omega
  have h2 : n + 1 + 1 ∉ insert (n + 1) t := by
    rw [mem_insert, not_or]
    exact ⟨by omega, fun h ↦ by have := h0 _ h; omega⟩
  have h3 : t.filter (fun a ↦ a + 1 ∉ insert (n + 1) t) =
      (t.filter fun a ↦ a + 1 ∉ t).erase n := by
    ext a
    simp only [mem_filter, mem_insert, mem_erase, not_or]
    constructor
    · exact fun h ↦ ⟨by omega, h.1, h.2.2⟩
    · exact fun h ↦ ⟨h.2.1, by omega, h.2.2⟩
  rw [runs, filter_insert, ite_eq_left h2, card_insert_of_notMem fun h ↦ h1 (mem_filter.1 h).1, h3,
    runs]
  split_ifs with h
  · have h4 : n ∈ t.filter fun a ↦ a + 1 ∉ t := mem_filter.2 ⟨h, h1⟩
    rw [card_erase_of_mem h4]
    have := card_pos.2 ⟨n, h4⟩
    omega
  · rw [erase_eq_of_notMem fun h' ↦ h (mem_filter.1 h').1]

/-- The cases with `n + 2` tickets, from those with one and two tickets less. -/
theorem recursion (n k r : ℕ) : #(cases (n + 2) (k + 1) (r + 1)) + #(cases n k (r + 1)) =
    #(cases (n + 1) (k + 1) (r + 1)) + #(cases (n + 1) k (r + 1)) + #(cases n k r) := by
  have hi : ∀ m, Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := fun m ↦ by
    ext a
    simp only [mem_Icc, mem_insert]
    omega
  have hn : ∀ m, m + 1 ∉ Icc 1 m := fun m h ↦ by
    rw [mem_Icc] at h
    omega
  have hinj : Set.InjOn (insert (n + 2)) (powersetCard k (Icc 1 (n + 1)) : Set (Finset ℕ)) := by
    intro s hs t ht h
    have hs := fun h' ↦ hn (n + 1) ((mem_powersetCard.1 (mem_coe.1 hs)).1 h')
    have ht := fun h' ↦ hn (n + 1) ((mem_powersetCard.1 (mem_coe.1 ht)).1 h')
    rw [← erase_insert hs, ← erase_insert ht, h]
  have e1 : #(cases (n + 2) (k + 1) (r + 1)) = #(cases (n + 1) (k + 1) (r + 1)) +
      #((powersetCard k (Icc 1 (n + 1))).filter fun t ↦ runs (insert (n + 2) t) = r + 1) := by
    rw [cases, hi (n + 1), powersetCard_succ_insert (hn _), filter_union, card_union_of_disjoint,
      filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _)), cases]
    refine disjoint_left.2 fun s h1 h2 ↦ ?_
    obtain ⟨t, _, rfl⟩ := mem_image.1 (mem_filter.1 h2).1
    exact hn _ ((mem_powersetCard.1 (mem_filter.1 h1).1).1 (mem_insert_self _ _))
  have e0 : (powersetCard k (Icc 1 (n + 1))).filter (fun t ↦ n + 1 ∉ t) =
      powersetCard k (Icc 1 n) := by
    ext t
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun a ha ↦ ?_, h2⟩
      rcases mem_insert.1 (hi n ▸ h1 ha) with rfl | h
      · exact (h3 ha).elim
      · exact h
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (Icc_subset_Icc_right (by omega)), h2⟩, fun h ↦ hn n (h1 h)⟩
  have e2 : #((powersetCard k (Icc 1 (n + 1))).filter fun t ↦ runs (insert (n + 2) t) = r + 1) =
      #((cases (n + 1) k (r + 1)).filter fun t ↦ n + 1 ∈ t) + #(cases n k r) := by
    rw [← card_filter_add_card_filter_not (fun t ↦ n + 1 ∈ t), cases, cases, ← e0]
    simp only [filter_filter]
    congr 2
    · refine filter_congr fun t ht ↦ ?_
      rw [runs_insert (mem_powersetCard.1 ht).1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [ite_eq_left h2] at h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [ite_eq_left h2], h2⟩
    · refine filter_congr fun t ht ↦ ?_
      rw [runs_insert (mem_powersetCard.1 ht).1]
      constructor
      · rintro ⟨h1, h2⟩
        rw [ite_eq_right h2] at h1
        exact ⟨h2, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [ite_eq_right h1]; omega, h1⟩
  have e3 : #(cases (n + 1) k (r + 1)) = #((cases (n + 1) k (r + 1)).filter fun t ↦ n + 1 ∈ t) +
      #(cases n k (r + 1)) := by
    rw [← card_filter_add_card_filter_not (s := cases (n + 1) k (r + 1)) (fun t ↦ n + 1 ∈ t)]
    congr 2
    rw [cases, cases, ← e0, filter_filter, filter_filter]
    exact filter_congr fun t _ ↦ and_comm
  omega

theorem cases_zero (n r : ℕ) : #(cases n 0 r) = if r = 0 then 1 else 0 := by
  rw [cases, powersetCard_zero, filter_singleton, show runs ∅ = 0 from rfl]
  by_cases h : r = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem cases_none (n k : ℕ) : #(cases n (k + 1) 0) = 0 := by
  rw [card_eq_zero, cases, filter_eq_empty_iff]
  intro s hs h
  obtain ⟨-, h2⟩ := mem_powersetCard.1 hs
  have hne : s.Nonempty := card_pos.1 (by omega)
  have : s.max' hne ∈ s.filter fun a ↦ a + 1 ∉ s :=
    mem_filter.2 ⟨max'_mem _ _, fun h' ↦ by have := le_max' _ _ h'; omega⟩
  rw [runs, card_eq_zero] at h
  exact notMem_empty _ (h ▸ this)

/-- The number of the cases in which `k + 1` tickets out of `n` fall into `r + 1` sequences. -/
theorem runs_general (n : ℕ) : ∀ k r : ℕ,
    #(cases n (k + 1) (r + 1)) = k.choose r * (n - k).choose (r + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => intro k r; simp [cases]
  | one =>
    intro k r
    rcases k with _ | k
    · have e : cases 1 1 (r + 1) = if r = 0 then {{1}} else ∅ := by
        rw [cases, show Icc 1 1 = {1} from rfl, show powersetCard 1 ({1} : Finset ℕ) = {{1}} from
          rfl, filter_singleton, show runs {1} = 1 from rfl]
        rcases r with _ | r <;> simp
      rw [zero_add, e]
      rcases r with _ | r <;> simp
    · rw [Nat.sub_eq_zero_of_le (by omega), cases, powersetCard_eq_empty.2 (by simp)]
      simp
  | more n h0 h1 =>
    intro k r
    have h := recursion n k r
    rw [h1] at h
    rcases k with _ | k
    · rw [cases_zero, cases_zero, cases_zero] at h
      rcases r with _ | r
      · simp at h ⊢
        omega
      · simp at h ⊢
        exact h
    · rw [h0, h1] at h
      have hr : #(cases n (k + 1) r) =
          if r = 0 then 0 else k.choose (r - 1) * (n - k).choose r := by
        rcases r with _ | r
        · simp [cases_none]
        · simp [h0]
      rw [hr] at h
      rcases le_or_gt n k with hk | hk
      · have a1 : n - k = 0 := by omega
        have a2 : n + 1 - (k + 1) = 0 := by omega
        have a4 : (n + 1 - k).choose (r + 1) * k.choose r =
            if r = 0 then n + 1 - k else 0 := by
          rcases r with _ | r
          · simp
          · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - k < r + 1 + 1)]
            simp
        have a5 : n + 2 - (k + 1) = n + 1 - k := by omega
        rw [a1, a2] at h
        rw [a5]
        rcases Nat.lt_or_ge n k with h2 | h2
        · rw [show n + 1 - k = 0 by omega] at h ⊢
          rcases r with _ | r <;> simp at h ⊢ <;> exact h
        · obtain rfl : n = k := by omega
          rw [show n + 1 - n = 1 by omega] at h ⊢
          rcases r with _ | r <;> simp at h ⊢ <;> exact h
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
        rw [show k + m + 1 - k = m + 1 by omega, show k + m + 1 + 1 - (k + 1) = m + 1 by omega,
          show k + m + 1 + 1 - k = m + 2 by omega] at h
        rw [show k + m + 1 + 2 - (k + 1) = m + 2 by omega]
        have p1 : (m + 2).choose (r + 1) = (m + 1).choose r + (m + 1).choose (r + 1) :=
          Nat.choose_succ_succ _ _
        rw [p1] at h ⊢
        rcases r with _ | r
        · simp at h ⊢
          linarith
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel] at h
          rw [Nat.choose_succ_succ k r] at h ⊢
          linarith

/-- **pp. 195–198, §§ 6 and 7**: with three tickets, one sequence of three, a sequence of two with a
number alone, or no sequence at all. -/
@[euler "E338, 195–198"]
theorem three_tickets (n : ℕ) : #(cases n 3 1) = n - 2 ∧ #(cases n 3 2) = (n - 2) * (n - 3) ∧
    6 * #(cases n 3 3) = (n - 2) * (n - 3) * (n - 4) := by
  refine ⟨by rw [runs_general n 2 0]; simp, ?_, ?_⟩
  · rw [runs_general n 2 1, show n - 3 = n - 2 - 1 by omega]
    have := Nat.descFactorial_eq_factorial_mul_choose (n - 2) 2
    norm_num [Nat.descFactorial, Nat.factorial] at this
    simp only [Nat.choose_one_right]
    linarith
  · rw [runs_general n 2 2, show n - 3 = n - 2 - 1 by omega, show n - 4 = n - 2 - 2 by omega]
    have := Nat.descFactorial_eq_factorial_mul_choose (n - 2) 3
    norm_num [Nat.descFactorial, Nat.factorial] at this
    simp only [Nat.choose_self, one_mul]
    linarith

end Euler.E338
