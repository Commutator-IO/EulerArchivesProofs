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

**Limits.** The problems with three tickets and more are not treated.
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

end Euler.E338
