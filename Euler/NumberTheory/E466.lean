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
# Euler, E466: two numbers whose product, plus or minus either, is a square (§§ 15–26)

Leonhard Euler, « Problema Diophanteum singulare », Novi Commentarii academiae scientiarum
Petropolitanae 19 (1775), pp. 112–131.

**What the pages state.** The problem is to find two numbers `A`, `B` such that `AB ± A` and
`AB ± B` are all four squares. In § 15 the number `z = (pp + qq)² / (4pq(pp − qq))` makes
`zz ± z` squares, with six values. In § 16 `A = 841/840`, `B = 1369/840` solve the problem. §§ 18–19
take `A = (pp + qq)²/(4pq(pp − qq))`, `B = (rr + ss)²/(4rs(rr − ss))`, which solve it when
`pq(pp − qq) · rs(rr − ss)` is a square, and § 20 adds `C = 113²/3360`, § 21 `61²/1320` and
`33²/5280`. § 22 gives a family with `pq(pp − qq) = rs(rr − ss)`. § 25 gives eight rows of `p, q,
r, s` with `pq(pp − qq) : rs(rr − ss) = α : β`, and § 26 the eight values for `α = 9`, `β = 4`.

**What this file proves.** All of these, with the slips of the page. The six values of § 15
(`section_15`), the two numbers of § 16 (`section_16`), the rule of §§ 18–19 (`section_19`), the
pairs of § 20 (`section_20`). In § 21 the printed `33` does not solve the problem and `73`, from
`r = 8`, `s = 3`, does (`section_21`, `section_21_printed`). The family of § 22 (`section_22`).
In the table of § 25, six rows hold and row VI with the opposite sign; rows IV and V as printed do
not, and hold with `q = 3α` in IV and `r = 2β − 4α` in V (`section_25`, `row_IV_printed`,
`row_V_printed`). In § 26 six lines hold; III and IV as printed do not, and `q = 5` in III and
`p = 27`, `q = 17` in IV do (`section_26`, `section_26_printed`).

**Limits.** That `A` and `B` are positive, as Euler's numbers are, is not part of `Solves`; it
holds for the numbers given. Nothing is said of the other ways of §§ 1–14.
-/

namespace Euler.E466

/-- **The problem**: `AB + A`, `AB − A`, `AB + B` and `AB − B` are squares. -/
def Solves (A B : ℚ) : Prop :=
  IsSquare (A * B + A) ∧ IsSquare (A * B - A) ∧ IsSquare (A * B + B) ∧ IsSquare (A * B - B)

/-- Twice the area of the right triangle made from `p` and `q`, `pq(pp − qq)`. -/
def area (p q : ℚ) : ℚ := p * q * (p ^ 2 - q ^ 2)

/-- Euler's number made from `p` and `q`, `(pp + qq)² / (4pq(pp − qq))`. -/
def num (p q : ℚ) : ℚ := (p ^ 2 + q ^ 2) ^ 2 / (4 * area p q)

/-- `num p q ± 1` is a square divided by `4pq(pp − qq)`. -/
theorem num_add_one {p q : ℚ} (h : area p q ≠ 0) :
    num p q + 1 = (p ^ 2 + 2 * p * q - q ^ 2) ^ 2 / (4 * area p q) := by
  unfold num
  rw [eq_div_iff (by simpa using h), div_add_one (by simpa using h), div_mul_cancel₀ _
    (by simpa using h)]
  unfold area
  ring

theorem num_sub_one {p q : ℚ} (h : area p q ≠ 0) :
    num p q - 1 = (p ^ 2 - 2 * p * q - q ^ 2) ^ 2 / (4 * area p q) := by
  unfold num
  rw [eq_div_iff (by simpa using h), div_sub_one (by simpa using h), div_mul_cancel₀ _
    (by simpa using h)]
  unfold area
  ring

/-- **§ 15, p. 122**: the square `zz` of `z = num p q` stays a square when `z` is added or taken
away. -/
@[euler "E466, 122"]
theorem num_sq {p q : ℚ} (h : area p q ≠ 0) :
    IsSquare (num p q ^ 2 + num p q) ∧ IsSquare (num p q ^ 2 - num p q) := by
  have e : num p q = (p ^ 2 + q ^ 2) ^ 2 / (4 * area p q) := rfl
  refine ⟨⟨(p ^ 2 + q ^ 2) * (p ^ 2 + 2 * p * q - q ^ 2) / (4 * area p q), ?_⟩,
    ⟨(p ^ 2 + q ^ 2) * (p ^ 2 - 2 * p * q - q ^ 2) / (4 * area p q), ?_⟩⟩
  · rw [show num p q ^ 2 + num p q = num p q * (num p q + 1) by ring, num_add_one h, e]
    field_simp
  · rw [show num p q ^ 2 - num p q = num p q * (num p q - 1) by ring, num_sub_one h, e]
    field_simp

/-- **§ 15, p. 122**: the six values, from `(p, q) = (2, 1), (3, 2), (4, 1), (4, 3), (5, 2),
(5, 4)`. -/
@[euler "E466, 122"]
theorem section_15 :
    num 2 1 = 25 / 24 ∧ num 3 2 = 169 / 120 ∧ num 4 1 = 289 / 240 ∧ num 4 3 = 625 / 336 ∧
      num 5 2 = 841 / 840 ∧ num 5 4 = 1681 / 720 := by
  norm_num [num, area]

/-- **§§ 18–19, pp. 123–124**: with `A = num p q` and `B = num r s`, the problem is solved as soon
as `pq(pp − qq) · rs(rr − ss)` is a square. -/
@[euler "E466, 124"]
theorem section_19 {p q r s t : ℚ} (h1 : area p q ≠ 0) (h2 : area r s ≠ 0)
    (ht : area p q * area r s = t ^ 2) : Solves (num p q) (num r s) := by
  have hA : num p q = (p ^ 2 + q ^ 2) ^ 2 / (4 * area p q) := rfl
  have hB : num r s = (r ^ 2 + s ^ 2) ^ 2 / (4 * area r s) := rfl
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h1 h2 (by simpa using ht)
  have key (x y u v : ℚ) (hx : x = u ^ 2 / (4 * area p q)) (hy : y = v ^ 2 / (4 * area r s)) :
      x * y = (u * v / (4 * t)) ^ 2 := by
    rw [hx, hy, div_pow, mul_pow, mul_pow, ← ht]
    field_simp
  have sq' (x y u v : ℚ) (hx : x = u ^ 2 / (4 * area p q)) (hy : y = v ^ 2 / (4 * area r s)) :
      IsSquare (x * y) :=
    ⟨u * v / (4 * t), by rw [key x y u v hx hy, sq]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show num p q * num r s + num p q = num p q * (num r s + 1) by ring]
    exact sq' _ _ _ _ hA (num_add_one h2)
  · rw [show num p q * num r s - num p q = num p q * (num r s - 1) by ring]
    exact sq' _ _ _ _ hA (num_sub_one h2)
  · rw [show num p q * num r s + num r s = (num p q + 1) * num r s by ring]
    exact sq' _ _ _ _ (num_add_one h1) hB
  · rw [show num p q * num r s - num r s = (num p q - 1) * num r s by ring]
    exact sq' _ _ _ _ (num_sub_one h1) hB

/-- Solved by two numbers of Euler's form, with the square root `t` of the product of the two
areas given. -/
theorem solves_of (p q r s t : ℚ) (h1 : area p q ≠ 0) (h2 : area r s ≠ 0)
    (ht : area p q * area r s = t ^ 2) {A B : ℚ} (hA : num p q = A) (hB : num r s = B) :
    Solves A B :=
  hA ▸ hB ▸ section_19 h1 h2 ht

/-- **§ 16, p. 122**, and **§ 20, p. 126**: `A = 29²/840` and `B = 37²/840`, from `p = 5`,
`q = 2`, `r = 6`, `s = 1`. -/
@[euler "E466, 122"]
theorem section_16 : Solves (841 / 840) (1369 / 840) :=
  solves_of 5 2 6 1 210 (by norm_num [area]) (by norm_num [area]) (by norm_num [area])
    (by norm_num [num, area]) (by norm_num [num, area])

/-- **§ 20, p. 126**: `C = 113²/3360`, from `x = 8`, `y = 7`, solves the problem with `A` and
with `B`. -/
@[euler "E466, 126"]
theorem section_20 : Solves (841 / 840) (12769 / 3360) ∧ Solves (1369 / 840) (12769 / 3360) :=
  ⟨solves_of 5 2 8 7 420 (by norm_num [area]) (by norm_num [area]) (by norm_num [area])
      (by norm_num [num, area]) (by norm_num [num, area]),
    solves_of 6 1 8 7 420 (by norm_num [area]) (by norm_num [area]) (by norm_num [area])
      (by norm_num [num, area]) (by norm_num [num, area])⟩

/-- **§ 21, p. 126**: `A = 61²/1320` and `B = 73²/5280`, from `p = 6`, `q = 5`, `r = 8`,
`s = 3`. -/
@[euler "E466, 126"]
theorem section_21 : Solves (3721 / 1320) (5329 / 5280) :=
  solves_of 6 5 8 3 660 (by norm_num [area]) (by norm_num [area]) (by norm_num [area])
    (by norm_num [num, area]) (by norm_num [num, area])

/-- **§ 21, p. 126**: the printed `33²/5280` does not solve the problem with `61²/1320`:
`AB + A` is not a square. -/
@[euler "E466, 126"]
theorem section_21_printed : ¬ Solves (3721 / 1320) (1089 / 5280) := by
  rintro ⟨h, -⟩
  have e : (3721 / 1320 : ℚ) * (1089 / 5280) + 3721 / 1320 = 718153 / 211200 := by norm_num
  rw [e, Rat.isSquare_iff] at h
  have hn : (718153 / 211200 : ℚ).num = ((718153 : ℕ) : ℤ) := by decide +kernel
  rw [hn, Int.isSquare_natCast_iff] at h
  exact absurd h.1 (by decide +kernel)

/-- **§ 22, pp. 126–127**: with `p = r = mm + mn + nn`, `q = mm − nn` and `s = nn + 2mn` the
two areas are equal. -/
@[euler "E466, 127"]
theorem section_22 (m n : ℚ) :
    area (m ^ 2 + m * n + n ^ 2) (m ^ 2 - n ^ 2) =
      area (m ^ 2 + m * n + n ^ 2) (n ^ 2 + 2 * m * n) := by
  unfold area
  ring

/-- The condition of § 25: the areas are as `α` to `β`. -/
def Ratio (α β p q r s : ℚ) : Prop := β * area p q = α * area r s

/-- **§ 25, p. 130**: the rows that hold, IV with `q = 3α` and V with `r = 2β − 4α`; row VI holds
with the opposite sign. -/
@[euler "E466, 130"]
theorem section_25 (α β : ℚ) :
    Ratio α β (α + β) (2 * α - β) (α + β) (2 * β - α) ∧
      Ratio α β (3 * α) (2 * β - α) (3 * β) (2 * α - β) ∧
      Ratio α β (2 * α + β) (β - α) (α + 2 * β) (β - α) ∧
      Ratio α β (α + 2 * β) (3 * α) (3 * β) (β + 2 * α) ∧
      Ratio α β (β - 2 * α) (6 * α) (2 * β - 4 * α) (β + 4 * α) ∧
      Ratio α (-β) (β + 4 * α) (β - 8 * α) (3 * β) (8 * α - β) ∧
      Ratio α β (β + 2 * α) (6 * α) (2 * β + 4 * α) (β - 4 * α) ∧
      Ratio α β (β + 8 * α) (β - 4 * α) (3 * β) (8 * α + β) := by
  unfold Ratio area
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **§ 25, p. 130**: row IV as printed, `q = 3β`, fails, up to sign, for `α = 9`, `β = 4`. -/
@[euler "E466, 130"]
theorem row_IV_printed :
    ¬ Ratio 9 4 (9 + 2 * 4) (3 * 4) (3 * 4) (4 + 2 * 9) ∧
      ¬ Ratio 9 (-4) (9 + 2 * 4) (3 * 4) (3 * 4) (4 + 2 * 9) := by
  norm_num [Ratio, area]

/-- **§ 25, p. 130**: row V as printed, `r = 2β + 4α`, fails, up to sign, for `α = 9`, `β = 4`. -/
@[euler "E466, 130"]
theorem row_V_printed :
    ¬ Ratio 9 4 (4 - 2 * 9) (6 * 9) (2 * 4 + 4 * 9) (4 + 4 * 9) ∧
      ¬ Ratio 9 (-4) (4 - 2 * 9) (6 * 9) (2 * 4 + 4 * 9) (4 + 4 * 9) := by
  norm_num [Ratio, area]

/-- **§ 26, pp. 130–131**: for `α = 9`, `β = 4`, the lines I, II, V–VIII, their reductions, and
III with `q = 5`, IV with `p = 27`, `q = 17`. -/
@[euler "E466, 130"]
theorem section_26 :
    Ratio 9 4 14 13 13 1 ∧ Ratio 9 4 27 1 14 12 ∧ Ratio 9 4 22 5 17 5 ∧ Ratio 9 4 27 17 22 12 ∧
      Ratio 9 4 54 14 40 28 ∧ Ratio 9 4 68 40 68 12 ∧ Ratio 9 4 54 22 44 32 ∧
      Ratio 9 4 76 32 76 12 ∧ Ratio 9 4 27 7 20 14 ∧ Ratio 9 4 17 10 17 3 ∧
      Ratio 9 4 27 11 22 16 ∧ Ratio 9 4 19 8 19 3 := by
  norm_num [Ratio, area]

/-- **§ 26, pp. 130–131**: lines III (`q = 1`) and IV (`p = 23`, `q = 21`) as printed fail. -/
@[euler "E466, 130"]
theorem section_26_printed : ¬ Ratio 9 4 22 1 17 5 ∧ ¬ Ratio 9 4 23 21 22 12 := by
  norm_num [Ratio, area]

end Euler.E466
