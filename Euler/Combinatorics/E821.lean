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
# Euler, E821: fair stakes for four numbers (letter to Frederick II, p. 552)

Leonhard Euler, « Duae litterae ad Fredericum II, Regem Borussorum, datae annis 1749 et 1763 »,
Opera postuma 1 (1862), pp. 550–554.

**What the page states.** In a lottery ten numbers are drawn out of a hundred. A player who has
chosen four numbers and wants to gain `1000` écus must pay, for equal advantage: if just three of
them are to be drawn, `2 Rthlr. 21 gr.`; if just two, `47 Rthlr. 10 gr.`; if just one,
`312 Rthlr. 17 gr.` (`24` groschen to the thaler).

**What this file proves.** The number of draws in which just `j` of the chosen numbers appear
(`count`), and from it the fair stakes: `2 Rthlr. 18 gr.`, `45 Rthlr. 23 gr.` and
`299 Rthlr. 14 gr.`, to the nearest groschen (`three`, `two`, `one`). The printed ones are too high
by three to five in the hundred.

**Limits.** The letter is known from a printing of 1862; whether the slip is Euler's or a copyist's
is not known. -/

namespace Euler.E821

open Finset

/-- The number of the sets of `k` things out of `n` that have just `j` in common with a given
set `A`. -/
@[euler "E821, 552"]
theorem count {n : ℕ} (A : Finset (Fin n)) (k j : ℕ) (hj : j ≤ k) :
    #{T ∈ powersetCard k univ | #(T ∩ A) = j} = (#A).choose j * (n - #A).choose (k - j) := by
  have e : (#A).choose j * (n - #A).choose (k - j) =
      #(powersetCard j A ×ˢ powersetCard (k - j) Aᶜ) := by
    rw [card_product, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin]
  rw [e]
  refine card_nbij' (fun T ↦ (T ∩ A, T \ A)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hT
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hT.2⟩, ?_, ?_⟩
    · intro x hx
      exact mem_compl.2 (mem_sdiff.1 hx).2
    · have := card_sdiff_add_card_inter T A
      omega
  · rintro ⟨B, C⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hd : Disjoint C A := by
      rw [disjoint_left]
      exact fun x hx ↦ mem_compl.1 (h3 hx)
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq]
    rw [card_union_of_disjoint (hd.symm.mono_left h1), union_inter_distrib_right,
      inter_eq_left.2 h1, disjoint_iff_inter_eq_empty.1 hd, union_empty]
    omega
  · intro T _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨B, C⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨h1, -⟩, h3, -⟩ := h
    ext x <;> have a1 := @h1 x <;> have a2 := @h3 x <;> simp at * <;> tauto

/-- The fair stake, in thalers, for a gain of `1000` if just `j` of the four numbers `A` are among
the ten drawn. -/
def stake (A : Finset (Fin 100)) (j : ℕ) : ℚ :=
  1000 * #{T ∈ powersetCard 10 (univ : Finset (Fin 100)) | #(T ∩ A) = j} /
    #(powersetCard 10 (univ : Finset (Fin 100)))

theorem stake_eq (A : Finset (Fin 100)) (hA : #A = 4) (j : ℕ) (hj : j ≤ 10) :
    stake A j = 1000 * ((4).choose j * (96).choose (10 - j) : ℕ) / (100).choose 10 := by
  rw [stake, count A 10 j hj, hA, card_powersetCard, card_univ, Fintype.card_fin]

/-- Just three: `2 Rthlr. 18 gr.`; the letter has `2 Rthlr. 21 gr.` -/
@[euler "E821, 552"]
theorem three (A : Finset (Fin 100)) (hA : #A = 4) :
    |stake A 3 - (2 + 18 / 24)| < 1 / 48 ∧ stake A 3 < 2 + 21 / 24 := by
  rw [stake_eq A hA 3 (by norm_num)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, abs_lt]

/-- Just two: `45 Rthlr. 23 gr.`; the letter has `47 Rthlr. 10 gr.` -/
@[euler "E821, 552"]
theorem two (A : Finset (Fin 100)) (hA : #A = 4) :
    |stake A 2 - (45 + 23 / 24)| < 1 / 48 ∧ stake A 2 < 47 + 10 / 24 := by
  rw [stake_eq A hA 2 (by norm_num)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, abs_lt]

/-- Just one: `299 Rthlr. 14 gr.`; the letter has `312 Rthlr. 17 gr.` -/
@[euler "E821, 552"]
theorem one (A : Finset (Fin 100)) (hA : #A = 4) :
    |stake A 1 - (299 + 14 / 24)| < 1 / 48 ∧ stake A 1 < 312 + 17 / 24 := by
  rw [stake_eq A hA 1 (by norm_num)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, abs_lt]

end Euler.E821
