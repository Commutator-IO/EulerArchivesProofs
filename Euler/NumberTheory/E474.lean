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
# Euler, E474: pairs of squares `xx, yy` and `tt, uu` that make products square

Leonhard Euler, « Solutio quorundam problematum Diophantaeorum », Novi Commentarii academiae
scientiarum Petropolitanae 20 (1776), pp. 48–58.

**What the pages state.** Problem 1 asks for `x, y, t, u` such that `(xx + yy)(ttxx + uuyy)`
and `(xx + yy)(uuxx + ttyy)` are both squares. §§ 5–6 give the family `x = 2(pp − qq)`,
`y = 3pq`, `t = 3(p⁴ + ppqq + q⁴)`, `u = (pp − qq)²`, §§ 8–10 the family `x = p(p + 2q)`,
`y = q(q + 2p)` and its twin, § 11 a third one. Solutio I lists ten solutions; Solutio II takes
`x`, `y` with `xx − xy + yy = zz`, `t = xx + yy + (x − y)z`, `u = xx + yy − (x − y)z`, and lists
twenty. Problem 2 asks only that `(ttxx + uuyy)(uuxx + ttyy)` be a square: `3, 5, 11, 45`; the
example `937, 263, 937, 1841`, which solves neither condition of Problem 1; and the family
`t = mx`, `u = ny`. Problem 3 asks that `ttxx + uuyy` and `ttyy + uuxx` be squares: `m = 4`,
`n = 3` give `851, 1551, 3404, 4653`, and `8, 15, 99, 190` makes `xx + yy` and `xx − xy + yy`
squares too. Last, Schooten's triangle: base `33`, height `28`, sides as `28 : 17`.

**What this file proves.** All of it, with the slips of the page.
- Problem 1: the families of § 6 (`section_6`, with the forms of `t`, `u` and of the two
  products, `section_6_forms`) and of §§ 9–10 (`section_9`, `section_10`), the ten rows of
  Solutio I (`solutio_1`), the rule of Solutio II (`solutio_2`, `solutio_2_product`) and its
  twenty rows (`solutio_2_table`, where `u` changes sign when `y` is negative). Two middle
  expressions of § 6 are those of the values before reduction and are wrong for the reduced ones
  (`section_6_printed`). The values of § 11, with `t, u` from § 2, do not solve the problem for
  `p = 2`, `q = 1`, with either sign (`section_11`).
- Problem 2: `3, 5, 11, 45`, where the page prints `2` for `3` (`problem_2`); `937, 263, 937,
  1841`, where it prints `973` (`problem_2_example`); the family (`problem_2_family`).
- Problem 3: `851, 1551, 3404, 4653`, where it prints `3653` (`problem_3`), and `8, 15, 99, 190`
  (`problem_3_square`).
- Schooten's two triangles (`schooten`).

**Limits.** That the families give all solutions, which Euler does not claim, is not touched.
-/

namespace Euler.E474

/-- **Problem 1**: `(xx + yy)(ttxx + uuyy)` and `(xx + yy)(uuxx + ttyy)` are squares. -/
def Prob1 (x y t u : ℤ) : Prop :=
  IsSquare ((x ^ 2 + y ^ 2) * (t ^ 2 * x ^ 2 + u ^ 2 * y ^ 2)) ∧
    IsSquare ((x ^ 2 + y ^ 2) * (u ^ 2 * x ^ 2 + t ^ 2 * y ^ 2))

/-- **Problem 2**: `(ttxx + uuyy)(uuxx + ttyy)` is a square. -/
def Prob2 (x y t u : ℤ) : Prop :=
  IsSquare ((t ^ 2 * x ^ 2 + u ^ 2 * y ^ 2) * (u ^ 2 * x ^ 2 + t ^ 2 * y ^ 2))

/-- **Problem 3**: `ttxx + uuyy` and `ttyy + uuxx` are squares. -/
def Prob3 (x y t u : ℤ) : Prop :=
  IsSquare (t ^ 2 * x ^ 2 + u ^ 2 * y ^ 2) ∧ IsSquare (t ^ 2 * y ^ 2 + u ^ 2 * x ^ 2)

/-- An integer equal to a natural number that is not a square is not a square. -/
theorem not_isSquare_of_eq {a : ℤ} (N : ℕ) (h : a = N) (hN : ¬ IsSquare N) : ¬ IsSquare a := by
  rw [h, Int.isSquare_natCast_iff]
  exact hN

/-- **§§ 5–6, pp. 49–50**: the first family, reduced. -/
@[euler "E474, 50"]
theorem section_6 (p q : ℤ) :
    Prob1 (2 * (p ^ 2 - q ^ 2)) (3 * p * q) (3 * (p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4))
      ((p ^ 2 - q ^ 2) ^ 2) :=
  ⟨⟨3 * (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2) * (4 * p ^ 4 + p ^ 2 * q ^ 2 + 4 * q ^ 4), by ring⟩,
    ⟨(p ^ 4 + 7 * p ^ 2 * q ^ 2 + q ^ 4) * (4 * p ^ 4 + p ^ 2 * q ^ 2 + 4 * q ^ 4), by ring⟩⟩

/-- **§ 6, p. 50**: `t = ¾xx + yy`, `u = ¼xx`, `xx + yy = 4p⁴ + ppqq + 4q⁴`, and the two products
`xx(xx + yy)(9/16 xx + yy)` and `(xx + yy)(¼xx + yy)²`. -/
@[euler "E474, 50"]
theorem section_6_forms (p q : ℚ) :
    let x := 2 * (p ^ 2 - q ^ 2)
    let y := 3 * p * q
    let t := 3 * (p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4)
    let u := (p ^ 2 - q ^ 2) ^ 2
    t = 3 / 4 * x ^ 2 + y ^ 2 ∧ u = 1 / 4 * x ^ 2 ∧
      x ^ 2 + y ^ 2 = 4 * p ^ 4 + p ^ 2 * q ^ 2 + 4 * q ^ 4 ∧
      t ^ 2 * x ^ 2 + u ^ 2 * y ^ 2 = x ^ 2 * (x ^ 2 + y ^ 2) * (9 / 16 * x ^ 2 + y ^ 2) ∧
      u ^ 2 * x ^ 2 + t ^ 2 * y ^ 2 = (x ^ 2 + y ^ 2) * (1 / 4 * x ^ 2 + y ^ 2) ^ 2 := by
  intro x y t u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **§ 6, p. 50**: the middle expressions `xxyy(xx + yy)(pp + qq)²` and
`4ppqq(xx + yy)(p⁴ + 7ppqq + q⁴)²` are wrong for the reduced values, at `p = 2`, `q = 1`. -/
@[euler "E474, 50"]
theorem section_6_printed :
    let x : ℤ := 6
    let y : ℤ := 6
    let t : ℤ := 63
    let u : ℤ := 9
    t ^ 2 * x ^ 2 + u ^ 2 * y ^ 2 ≠ x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2) * 5 ^ 2 ∧
      u ^ 2 * x ^ 2 + t ^ 2 * y ^ 2 ≠ 4 * 4 * (x ^ 2 + y ^ 2) * 45 ^ 2 := by
  norm_num

/-- **§ 9, p. 51**: the second family. -/
@[euler "E474, 51"]
theorem section_9 (p q : ℤ) :
    Prob1 (p * (p + 2 * q)) (q * (q + 2 * p)) (p * (q + 2 * p) * (p ^ 2 + 2 * p * q + 3 * q ^ 2))
      (q * (p + 2 * q) * (q ^ 2 + 2 * p * q + 3 * p ^ 2)) :=
  ⟨⟨(p + 2 * q) * (q + 2 * p) * (p ^ 2 + q ^ 2) *
      (p ^ 4 + 4 * p ^ 3 * q + 8 * p ^ 2 * q ^ 2 + 4 * p * q ^ 3 + q ^ 4), by ring⟩,
    ⟨p * q * (5 * p ^ 2 + 8 * p * q + 5 * q ^ 2) *
      (p ^ 4 + 4 * p ^ 3 * q + 8 * p ^ 2 * q ^ 2 + 4 * p * q ^ 3 + q ^ 4), by ring⟩⟩

/-- **§ 10, p. 51**: its twin, with `3pp` for the printed `3qq` in `u`. -/
@[euler "E474, 51"]
theorem section_10 (p q : ℤ) :
    Prob1 (p * (p - 2 * q)) (q * (2 * p - q)) (p * (2 * p - q) * (p ^ 2 - 2 * p * q + 3 * q ^ 2))
      (q * (p - 2 * q) * (q ^ 2 - 2 * p * q + 3 * p ^ 2)) :=
  ⟨⟨(p - 2 * q) * (2 * p - q) * (p ^ 2 + q ^ 2) *
      (p ^ 4 - 4 * p ^ 3 * q + 8 * p ^ 2 * q ^ 2 - 4 * p * q ^ 3 + q ^ 4), by ring⟩,
    ⟨p * q * (5 * p ^ 2 - 8 * p * q + 5 * q ^ 2) *
      (p ^ 4 - 4 * p ^ 3 * q + 8 * p ^ 2 * q ^ 2 - 4 * p * q ^ 3 + q ^ 4), by ring⟩⟩

/-- **§ 11, p. 52**: for `p = 2`, `q = 1` the printed `x = 33`, `y = 115` or `y = −15`, with
`t = xy(pp − qq) + 2pqyy` and `u = xy(pp − qq) − 2pqxx` of § 2, do not solve the problem. -/
@[euler "E474, 52"]
theorem section_11 : ¬ Prob1 33 115 64285 7029 ∧ ¬ Prob1 33 (-15) (-585) (-5841) :=
  ⟨fun h => not_isSquare_of_eq 783074942349284836 (by norm_num) (by decide +kernel) h.2,
    fun h => not_isSquare_of_eq 48921165599076 (by norm_num) (by decide +kernel) h.2⟩

/-- **Solutio I, p. 52**: the ten simplest numbers. -/
@[euler "E474, 52"]
theorem solutio_1 :
    Prob1 5 2 91 25 ∧
      Prob1 7 5 247 49 ∧
      Prob1 5 9 399 25 ∧
      Prob1 3 10 427 9 ∧
      Prob1 11 14 1147 121 ∧
      Prob1 15 7 871 225 ∧
      Prob1 16 5 217 64 ∧
      Prob1 16 9 273 64 ∧
      Prob1 7 18 1443 49 ∧
      Prob1 13 20 2107 169 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨2465, by norm_num⟩, ⟨1189, by norm_num⟩⟩
  · exact ⟨⟨15022, by norm_num⟩, ⟨11026, by norm_num⟩⟩
  · exact ⟨⟨20670, by norm_num⟩, ⟨36994, by norm_num⟩⟩
  · exact ⟨⟨13407, by norm_num⟩, ⟨44581, by norm_num⟩⟩
  · exact ⟨⟨226655, by norm_num⟩, ⟨286885, by norm_num⟩⟩
  · exact ⟨⟨217830, by norm_num⟩, ⟨115354, by norm_num⟩⟩
  · exact ⟨⟨58448, by norm_num⟩, ⟨25009, by norm_num⟩⟩
  · exact ⟨⟨80880, by norm_num⟩, ⟨48865, by norm_num⟩⟩
  · exact ⟨⟨195825, by norm_num⟩, ⟨501685, by norm_num⟩⟩
  · exact ⟨⟨658333, by norm_num⟩, ⟨1006561, by norm_num⟩⟩

/-- A line of the table of Solutio II: `xx − xy + yy = zz`, and `x, y, t, u` solve Problem 1. -/
def Row (x y z t u : ℤ) : Prop := x ^ 2 - x * y + y ^ 2 = z ^ 2 ∧ Prob1 x y t u

/-- **Solutio II, p. 54**: the twenty lines of the table; where `y` is negative, `u` changes
sign, which does not matter. -/
@[euler "E474, 54"]
theorem solutio_2_table :
    Row 3 (-5) 7 45 11 ∧
      Row 3 8 7 19 54 ∧
      Row 5 8 7 34 55 ∧
      Row 5 (-16) 19 340 59 ∧
      Row 5 21 19 81 385 ∧
      Row 7 (-8) 13 154 41 ∧
      Row 7 15 13 85 189 ∧
      Row 7 (-33) 37 1309 171 ∧
      Row 7 40 37 214 1435 ∧
      Row 8 15 13 99 190 ∧
      Row 9 (-56) 61 3591 374 ∧
      Row 9 65 61 445 3861 ∧
      Row 11 (-24) 31 891 194 ∧
      Row 11 35 31 301 1045 ∧
      Row 11 (-85) 91 8041 695 ∧
      Row 11 96 91 801 8536 ∧
      Row 13 (-35) 43 1729 335 ∧
      Row 13 48 43 484 1989 ∧
      Row 13 (-120) 127 15730 1161 ∧
      Row 13 133 127 1309 16549 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, ⟨850, by norm_num⟩, ⟨1326, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨3723, by norm_num⟩, ⟨1898, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨4450, by norm_num⟩, ⟨3649, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨32596, by norm_num⟩, ⟨91325, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨174750, by norm_num⟩, ⟨55454, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨11978, by norm_num⟩, ⟨13447, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨47950, by norm_num⟩, ⟨30414, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨363022, by norm_num⟩, ⟨1457778, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨2331686, by norm_num⟩, ⟨535925, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨50286, by norm_num⟩, ⟨36125, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨2184343, by norm_num⟩, ⟨11407482, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨16470450, by norm_num⟩, ⟨2966834, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨286467, by norm_num⟩, ⟨567358, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨1347346, by norm_num⟩, ⟨572050, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨9116386, by norm_num⟩, ⟨58584350, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨79187097, by norm_num⟩, ⟨11727272, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨946526, by norm_num⟩, ⟨2265250, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨4758052, by norm_num⟩, ⟨1728627, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨29866450, by norm_num⟩, ⟨227844591, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨294139118, by norm_num⟩, ⟨36983918, by norm_num⟩⟩
/-- **Solutio II, p. 53**: if `zz = xx − xy + yy`, then `t = xx + yy + (x − y)z` and
`u = xx + yy − (x − y)z` solve Problem 1. -/
@[euler "E474, 53"]
theorem solutio_2 {x y z : ℤ} (hz : z ^ 2 = x ^ 2 - x * y + y ^ 2) :
    Prob1 x y (x ^ 2 + y ^ 2 + (x - y) * z) (x ^ 2 + y ^ 2 - (x - y) * z) :=
  ⟨⟨(x ^ 2 + y ^ 2) * (x ^ 2 - 2 * x * y + y ^ 2 + (x + y) * z),
      by linear_combination (-4 * x ^ 5 * y - 8 * x ^ 3 * y ^ 3 - 4 * x * y ^ 5) * hz⟩,
    ⟨(x ^ 2 + y ^ 2) * (x ^ 2 - 2 * x * y + y ^ 2 - (x + y) * z),
      by linear_combination (-4 * x ^ 5 * y - 8 * x ^ 3 * y ^ 3 - 4 * x * y ^ 5) * hz⟩⟩

/-- **Solutio II, p. 53**: `t` and `u` as products, `(z + x − y)(2z − x + y)` and
`(z + y − x)(2z − y + x)`. -/
@[euler "E474, 53"]
theorem solutio_2_product {x y z : ℤ} (hz : z ^ 2 = x ^ 2 - x * y + y ^ 2) :
    (z + x - y) * (2 * z - x + y) = x ^ 2 + y ^ 2 + (x - y) * z ∧
      (z + y - x) * (2 * z - y + x) = x ^ 2 + y ^ 2 - (x - y) * z :=
  ⟨by linear_combination 2 * hz, by linear_combination 2 * hz⟩

/-- **Problem 2, p. 55**: `3, 5, 11, 45`; the printed `x = 2` does not solve it. -/
@[euler "E474, 55"]
theorem problem_2 : Prob2 3 5 11 45 ∧ ¬ Prob2 2 5 11 45 :=
  ⟨⟨33150, by norm_num⟩, not_isSquare_of_eq 568587625 (by norm_num) (by decide +kernel)⟩

/-- **Problem 2, p. 55**: `937, 263, 937, 1841` solve Problem 2 and neither condition of
Problem 1, with Euler's two values; the printed `973` does not solve Problem 2. -/
@[euler "E474, 55"]
theorem problem_2_example :
    Prob2 937 263 937 1841 ∧
      ¬ IsSquare (((937 : ℤ) ^ 2 + 263 ^ 2) * (937 ^ 2 * 937 ^ 2 + 1841 ^ 2 * 263 ^ 2)) ∧
      ¬ IsSquare (((937 : ℤ) ^ 2 + 263 ^ 2) * (1841 ^ 2 * 937 ^ 2 + 937 ^ 2 * 263 ^ 2)) ∧
      (1841 : ℤ) ^ 2 * 937 ^ 2 + 937 ^ 2 * 263 ^ 2 = 2 * 25 * 263 ^ 2 * 937 ^ 2 ∧
      (937 : ℤ) ^ 2 * 937 ^ 2 + 1841 ^ 2 * 263 ^ 2 = 2 * 25 * 141793 ^ 2 ∧
      ¬ Prob2 973 263 973 1841 :=
  ⟨⟨1747109539150, by norm_num⟩,
    not_isSquare_of_eq 952122543358608100 (by norm_num) (by decide +kernel),
    not_isSquare_of_eq 2875901082823900900 (by norm_num) (by decide +kernel),
    by norm_num, by norm_num,
    not_isSquare_of_eq 3702249675489788475146500 (by norm_num) (by decide +kernel)⟩

/-- **Problem 2, p. 56**: `x = 3n⁴ + 6mmnn − m⁴`, `y = 3m⁴ + 6mmnn − n⁴`, `t = mx`, `u = ny`. -/
@[euler "E474, 56"]
theorem problem_2_family (m n : ℤ) :
    let x := 3 * n ^ 4 + 6 * m ^ 2 * n ^ 2 - m ^ 4
    let y := 3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 - n ^ 4
    Prob2 x y (m * x) (n * y) := by
  intro x y
  exact ⟨x * y * (m ^ 2 + n ^ 2) *
    (m ^ 8 + 28 * m ^ 6 * n ^ 2 + 6 * m ^ 4 * n ^ 4 + 28 * m ^ 2 * n ^ 6 + n ^ 8), by ring⟩

/-- **Problem 3, p. 56**: `m = 4`, `n = 3` give `851, 1551, 3404, 4653`; the printed `3653` does
not solve it. -/
@[euler "E474, 56"]
theorem problem_3 : Prob3 851 1551 3404 4653 ∧ ¬ Prob3 851 1551 3404 3653 :=
  ⟨⟨⟨7776485, by norm_num⟩, ⟨6599505, by norm_num⟩⟩,
    fun h => not_isSquare_of_eq 40492797049225 (by norm_num) (by decide +kernel) h.1⟩

/-- **Problem 3, pp. 56–57**: `8, 15, 99, 190`, with `xx + yy = 17²`, the two products
`2²·3²·17²·29²` and `5²·5²·5²·17²`, and `xx − xy + yy = 13²`. -/
@[euler "E474, 57"]
theorem problem_3_square :
    (8 : ℤ) ^ 2 + 15 ^ 2 = 17 ^ 2 ∧
      (99 : ℤ) ^ 2 * 8 ^ 2 + 190 ^ 2 * 15 ^ 2 = 2 ^ 2 * 3 ^ 2 * 17 ^ 2 * 29 ^ 2 ∧
      (99 : ℤ) ^ 2 * 15 ^ 2 + 190 ^ 2 * 8 ^ 2 = 5 ^ 2 * 5 ^ 2 * 5 ^ 2 * 17 ^ 2 ∧
      (8 : ℤ) ^ 2 - 8 * 15 + 15 ^ 2 = 13 ^ 2 := by
  norm_num

/-- **pp. 57–58**: Schooten's triangle. With base `33`, height `28` and sides as `28 : 17`, the
sides `140/3, 85/3` and `364/5, 221/5`: each side is the hypotenuse over the height, and the feet
differ by the base. In integers, base `495`, height `420`: `700, 425` and `1092, 663`. -/
@[euler "E474, 58"]
theorem schooten :
    (17 * (140 / 3) = 28 * (85 / 3 : ℚ) ∧ (140 / 3 : ℚ) ^ 2 = 28 ^ 2 + (112 / 3) ^ 2 ∧
      (85 / 3 : ℚ) ^ 2 = 28 ^ 2 + (13 / 3) ^ 2 ∧ (112 / 3 : ℚ) - 13 / 3 = 33) ∧
    (17 * (364 / 5) = 28 * (221 / 5 : ℚ) ∧ (364 / 5 : ℚ) ^ 2 = 28 ^ 2 + (336 / 5) ^ 2 ∧
      (221 / 5 : ℚ) ^ 2 = 28 ^ 2 + (171 / 5) ^ 2 ∧ (336 / 5 : ℚ) - 171 / 5 = 33) ∧
    (15 * 33 = 495 ∧ 15 * 28 = 420 ∧ (15 : ℚ) * (140 / 3) = 700 ∧ (15 : ℚ) * (85 / 3) = 425 ∧
      (15 : ℚ) * (364 / 5) = 1092 ∧ (15 : ℚ) * (221 / 5) = 663) := by
  norm_num

end Euler.E474
