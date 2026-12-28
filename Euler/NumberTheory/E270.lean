/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Root
import Euler.Attr

@[expose] public section

/-!
# Euler, E270: three numbers whose sum, sum of products and product are squares (§§ 3–16, pp. 65–73)

Leonhard Euler, « Solutio problematis de investigatione trium numerorum, quorum tam summa, quam
productum, nec non summa productorum ex binis, sint numeri quadrati », Novi commentarii academiae
scientiarum Petropolitanae 8 (1760/61, publ. 1763), pp. 64–73.

**What the pages state.** P. 65: three numbers are sought whose sum, sum of products two by two
and product are squares. P. 70: a first solution. P. 73, § 16: « it seems that one may conclude
safely enough that the smallest numbers which satisfy the problem are those of § 13 »,
`1633780814400`, `252782198228` and `3474741058973`.

**What this file proves.** Both solutions are right (`page_70`, `page_73`). The conclusion of § 16
is false: `45, 64, 180` have the sum `17²`, the sum of products `150²` and the product `720²`
(`smaller`). They are the smallest: no three positive whole numbers with a smaller sum satisfy the
problem, and no others have the sum `289` (`least`, `least_unique`).

**Limits.** The small solutions are not new: Ajai Choudhry, « Three integers whose sum, product and
the sum of the products of the integers, taken two at a time, are perfect squares »,
arXiv:2505.19088 (2025), whose abstract announces them; only the abstract was read here.
-/

namespace Euler.E270

/-- **§ 3, p. 65**: the three conditions. -/
def Good (a b c : ℕ) : Prop :=
  IsSquare (a + b + c) ∧ IsSquare (a * b + a * c + b * c) ∧ IsSquare (a * b * c)

instance (a b c : ℕ) : Decidable (Good a b c) := by unfold Good; infer_instance

/-- **§ 10, p. 70**: the first solution. -/
@[euler "E270, 70"]
theorem page_70 : Good (490356736 * 59463641) (934533025 * 59463641) (61701264 * 59463641) :=
  ⟨⟨5 * 59463641, by norm_num⟩, ⟨173 * 59463641 * 4271876, by norm_num⟩,
    ⟨5 * 36 * 128 * 173 ^ 2 * 1249 ^ 2 * 47609 ^ 2, by norm_num⟩⟩

/-- **§§ 13, 16, pp. 71–73**: the second solution, with the three roots. -/
@[euler "E270, 73"]
theorem page_73 : Good 1633780814400 252782198228 3474741058973 :=
  ⟨⟨2315449, by norm_num⟩, ⟨14 * 2315449 * 81433, by norm_num⟩,
    ⟨14 ^ 2 * 19 * 60 * 557 ^ 2 * 4157 ^ 2, by norm_num⟩⟩

/-- **§ 16, p. 73, put right**: much smaller numbers satisfy the problem. -/
@[euler "E270, 73"]
theorem smaller : Good 45 64 180 ∧ Good 72 136 153 ∧ Good 65 104 360 :=
  ⟨⟨⟨17, by norm_num⟩, ⟨150, by norm_num⟩, ⟨720, by norm_num⟩⟩,
    ⟨⟨19, by norm_num⟩, ⟨204, by norm_num⟩, ⟨1224, by norm_num⟩⟩,
    ⟨⟨23, by norm_num⟩, ⟨260, by norm_num⟩, ⟨1560, by norm_num⟩⟩⟩

/-- The search: the sum is `s²`, the numbers `a ≤ b ≤ c`. -/
def test (s a b : ℕ) : Bool :=
  Nat.beq a 0 || Nat.blt b a || Nat.blt (s * s) (a + 2 * b) ||
    force (a * b + a * (s * s - a - b) + b * (s * s - a - b)) (fun n ↦ !isSq n) ||
    force (a * b * (s * s - a - b)) (fun n ↦ !isSq n) ||
    (Nat.beq s 17 && Nat.beq a 45 && Nat.beq b 64)

theorem search : (below 18 fun s ↦ below 97 fun a ↦ below 145 fun b ↦ test s a b) = true := by
  decide +kernel

/-- **§ 16, p. 73, put right**: the smallest numbers that satisfy the problem. -/
@[euler "E270, 73"]
theorem least_unique {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (h : Good a b c)
    (hs : a + b + c ≤ 289) : a = 45 ∧ b = 64 ∧ c = 180 := by
  obtain ⟨⟨s, h1⟩, ⟨t, h2⟩, ⟨u, h3⟩⟩ := h
  have hs' : s < 18 := by nlinarith
  have hc : c = s * s - a - b := by omega
  have key := of_below (of_below (of_below search s hs') a (by omega)) b (by omega)
  have ht : t < 1024 := by
    have : a * b + a * c + b * c ≤ 289 * 289 := by nlinarith
    nlinarith
  have hu : u < 0 + 2 ^ 11 := by
    have h4 : a * b ≤ 96 * 144 := Nat.mul_le_mul (by omega) (by omega)
    have h5 : a * b * c ≤ 96 * 144 * 289 := Nat.mul_le_mul h4 (by omega)
    nlinarith
  rw [test, ← hc, h2, h3, force_eq, force_eq, isSq_sq (by omega), isSq_sq (by omega)] at key
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Bool.not_true,
    Bool.false_eq_true, or_false] at key
  obtain ⟨rfl, rfl, rfl⟩ : s = 17 ∧ a = 45 ∧ b = 64 := by omega
  exact ⟨rfl, rfl, by omega⟩

/-- **§ 16, p. 73, put right**: no solution has a sum below `289`. -/
@[euler "E270, 73"]
theorem least {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (h : Good a b c) :
    289 ≤ a + b + c := by
  by_contra hs
  obtain ⟨rfl, rfl, rfl⟩ := least_unique ha hab hbc h (by omega)
  omega

end Euler.E270
