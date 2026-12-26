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
# Euler, E754: triangles with three rational medians (§§ 1, 10, pp. 3, 8)

Leonhard Euler, « Problème de géométrie résolu par l'analyse de Diophante », Mémoires de l'Académie
impériale des sciences de St. Pétersbourg 7 (1820), pp. 3–9.

**What the pages state.** With `C = 16aabb`, `D = (9aa + bb)(aa + bb)`, `F = 2(9a⁴ − b⁴)` the sides
are `x = a(D − F)`, `y + z = a(C + D)`, `y − z = b(C − D)`. This solution joins the greatest
generality to much elegance.

**What this file proves.** For all these triangles `40xx − 28x(y + z) + 13(y + z)²` is a square
(`square`). The triangle `226, 486, 580` has the medians `523, 367, 244` and is not among them, in
any order of the sides and for any common multiplier (`page_3`).
-/

namespace Euler.E754

/-- **§ 10, p. 8**: the sides, multiplied by any number `l`. -/
def Family (a b l x y z : ℚ) : Prop :=
  x = l * (a * ((9 * a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) - 2 * (9 * a ^ 4 - b ^ 4))) ∧
  y + z = l * (a * (16 * a ^ 2 * b ^ 2 + (9 * a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2))) ∧
  y - z = l * (b * (16 * a ^ 2 * b ^ 2 - (9 * a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2)))

/-- **§ 10, p. 8**: a square made of the sides. -/
@[euler "E754, 8"]
theorem square {a b l x y z : ℚ} (h : Family a b l x y z) :
    IsSquare (40 * x ^ 2 - 28 * x * (y + z) + 13 * (y + z) ^ 2) := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨l * a * (81 * a ^ 4 + 18 * a ^ 2 * b ^ 2 + 17 * b ^ 4), ?_⟩
  rw [h1, h2]
  ring

/-- Two numbers whose ratio is not that of two squares. -/
theorem ratio {m n : ℕ} {a b : ℚ} (h : m * a ^ 2 = n * b ^ 2) (hm : m ≠ 0)
    (hmn : ¬ IsSquare (m * n)) : a = 0 := by
  by_contra ha
  apply hmn
  have hb : b ≠ 0 := by
    rintro rfl
    simp [hm, ha] at h
  have h1 : IsSquare (((m * n : ℕ)) : ℚ) := by
    refine ⟨m * a / b, ?_⟩
    push_cast
    field_simp
    linear_combination -h
  exact Rat.isSquare_natCast_iff.1 h1

/-- The three sides in every order. -/
def sides : List (ℚ × ℚ × ℚ) := [(226, 486, 580), (226, 580, 486), (486, 226, 580),
  (486, 580, 226), (580, 226, 486), (580, 486, 226)]

/-- **§ 1, p. 3**: the triangle `226, 486, 580`; the square root of `2xx + 2yy − zz` is twice a
median. -/
@[euler "E754, 3"]
theorem page_3 : (2 * 226 ^ 2 + 2 * 486 ^ 2 - 580 ^ 2 = (2 * 244) ^ 2 ∧
    2 * 486 ^ 2 + 2 * 580 ^ 2 - 226 ^ 2 = (2 * 523) ^ 2 ∧
    2 * 580 ^ 2 + 2 * 226 ^ 2 - 486 ^ 2 = (2 * 367) ^ 2) ∧
    ∀ a b l x y z : ℚ, Family a b l x y z → (|x|, |y|, |z|) ∉ sides := by
  refine ⟨by norm_num, fun a b l x y z h hp ↦ ?_⟩
  have hs := square h
  obtain ⟨h1, h2, -⟩ := h
  have key : ∀ X S : ℚ, x = X → y + z = S → X ≠ 0 → a ≠ 0 ∧ 9 * (X + S) * a ^ 4 +
      (26 * X - 10 * S) * (a ^ 2 * b ^ 2) + (X - 3 * S) * b ^ 4 = 0 := by
    intro X S hX hS h0
    rw [h1] at hX
    rw [h2] at hS
    have hl : l ≠ 0 := by rintro rfl; simp at hX; exact h0 hX.symm
    have ha : a ≠ 0 := by rintro rfl; simp at hX; exact h0 hX.symm
    refine ⟨ha, ?_⟩
    have : (l * a) * ((9 * (X + S)) * a ^ 4 + (26 * X - 10 * S) * (a ^ 2 * b ^ 2) +
        (X - 3 * S) * b ^ 4) = 0 := by
      rw [← hX, ← hS]; ring
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hl ha)
  have bad1 : 9 * (226 + -1066) * a ^ 4 + (26 * 226 - 10 * -1066) * (a ^ 2 * b ^ 2) +
      (226 - 3 * -1066) * b ^ 4 = 0 → a = 0 := fun h ↦ by
    have h3 : (45 * a ^ 2 - 107 * b ^ 2) * (21 * a ^ 2 + 4 * b ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact ratio (m := 45) (n := 107) (b := b) (by push_cast; linarith) (by norm_num) (by norm_num)
    · nlinarith [sq_nonneg a, sq_nonneg b]
  have bad2 : 9 * (580 + 260) * a ^ 4 + (26 * 580 - 10 * 260) * (a ^ 2 * b ^ 2) +
      (580 - 3 * 260) * b ^ 4 = 0 → a = 0 := fun h ↦ by
    have h3 : (63 * a ^ 2 - b ^ 2) * (3 * a ^ 2 + 5 * b ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact ratio (m := 63) (n := 1) (b := b) (by push_cast; linarith) (by norm_num) (by norm_num)
    · nlinarith [sq_nonneg a, sq_nonneg b]
  simp only [sides, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
    ⟨hx, hy, hz⟩ <;>
  rcases eq_or_eq_neg_of_abs_eq hx with hx | hx <;>
  rcases eq_or_eq_neg_of_abs_eq hy with hy | hy <;>
  rcases eq_or_eq_neg_of_abs_eq hz with hz | hz <;>
  first
  | (rw [hx, hy, hz] at hs; norm_num at hs; done)
  | (obtain ⟨ha, h⟩ := key _ _ hx (by rw [hy, hz]) (by norm_num)
     first
     | exact ha (bad1 (by linarith))
     | exact ha (bad2 (by linarith)))

end Euler.E754
