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
# Euler, E696 and E755: values of k missing from the tables of x⁴ + kx²y² + y⁴ = □

Leonhard Euler, « De casibus quibus hanc formulam `x⁴ + kxxyy + y⁴` ad quadratum reducere licet »,
Nova Acta Academiae Scientiarum Imperialis Petropolitanae 10 (1797), pp. 27–40, and « De casibus,
quibus formulam `x⁴ + mxxyy + y⁴` ad quadratum reducere licet », Mémoires de l'académie des sciences
de St.-Pétersbourg 7 (1820), pp. 10–22.

**What the pages state.** E696 gives two tables of the values of `k` up to `100`, positive (p. 37)
and negative (p. 38), for which the formula can be made a square. E755 adds a few, and gives a table
of negative values up to `200` which it calls complete (§ 22, p. 19).

**What this file proves.** `60`, `85` and `99` are missing from the positive table of E696, and
`−15` and `−80` from the negative one (`missing_positive`, `missing_negative`). E755 supplies `60`,
`99` and `−15`; `−80` and `−143` are missing from its negative table too. For `m = 145`, E755 prints
a pair that does not give a square (`printed_145`).

**Already known.** E. Brown gave `85` in 1989, and A. Bremner and J. W. Jones (1995) gave `−80`.

Every value of the two tables of E696 is right (`table_positive`, `table_negative`), with a ratio
of its row but for `14` and `48`. Up to `100` the negative table also lacks `−39`, `−51`, `−72`,
`−77` and `−79` (`missing_negative_more`).

**Limits.** That no other value up to `100` is missing is not proved here.
-/

namespace Euler.E696

/-- `x⁴ + kx²y² + y⁴` is a square for some `x`, `y` that are not zero. -/
def Suitable (k : ℤ) : Prop :=
  ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ IsSquare (x ^ 4 + k * x ^ 2 * y ^ 2 + y ^ 4)

/-- **E696, p. 37**: three values missing from the table of positive values. -/
@[euler "E696, 37"]
theorem missing_positive : Suitable 60 ∧ Suitable 85 ∧ Suitable 99 :=
  ⟨⟨273, 10, by norm_num, by norm_num, ⟨77471, by norm_num⟩⟩,
    ⟨4340, 1287, by norm_num, by norm_num, ⟨54858119, by norm_num⟩⟩,
    ⟨312, 215, by norm_num, by norm_num, ⟨676081, by norm_num⟩⟩⟩

/-- **E696, p. 38; E755, p. 19**: values missing from the tables of negative values. -/
@[euler "E696, 38"]
theorem missing_negative : Suitable (-15) ∧ Suitable (-80) ∧ Suitable (-143) :=
  ⟨⟨95, 24, by norm_num, by norm_num, ⟨1951, by norm_num⟩⟩,
    ⟨4560, 469, by norm_num, by norm_num, ⟨8155961, by norm_num⟩⟩,
    ⟨86785, 5544, by norm_num, by norm_num, ⟨4860365089, by norm_num⟩⟩⟩

/-- **E755, p. 19, § 22**: the table of negative values up to `200`, called complete, lacks `−80` and
`−143`. -/
@[euler "E755, 19"]
theorem e755_incomplete : Suitable (-80) ∧ Suitable (-143) :=
  ⟨missing_negative.2.1, missing_negative.2.2⟩

/-- **E755, p. 17, § 19**: `x = 159`, `y = 40` does not give a square for `m = 145`. -/
@[euler "E755, 17"]
theorem printed_145 : ¬ IsSquare (159 ^ 4 + 145 * 159 ^ 2 * 40 ^ 2 + 40 ^ 4 : ℕ) := by
  norm_num

/-- A value of `k` with its witness: `x⁴ + k x²y² + y⁴ = r²`. -/
theorem w (k x y r : ℤ) (h : x ≠ 0 ∧ y ≠ 0 ∧ x ^ 4 + k * x ^ 2 * y ^ 2 + y ^ 4 = r ^ 2 := by
    norm_num) : Suitable k :=
  ⟨x, y, h.1, h.2.1, ⟨r, by rw [h.2.2]; ring⟩⟩

/-- The values of the table of positive `k`, p. 37. -/
def positiveTable : List ℤ :=
  [2, 7, 8, 12, 13, 14, 16, 17, 23, 24, 26, 27, 31, 33, 34, 36, 38, 41, 42, 44, 47, 48, 49, 52, 55,
    56, 57, 61, 62, 63, 64, 66, 67, 68, 71, 73, 77, 78, 79, 83, 84, 86, 87, 89, 90, 92, 94, 95, 96,
    98, 100]

/-- The values of the table of negative `k`, p. 38. -/
def negativeTable : List ℤ :=
  [-1, -2, -4, -9, -11, -13, -16, -25, -26, -27, -28, -32, -36, -40, -42, -43, -44, -47, -49, -64,
    -67, -70, -74, -76, -78, -81, -86, -89, -92, -100]

/-- **E696, p. 37**: no value of the table of positive `k` is too many. For `14` and `48` the first
ratio printed does not serve, as the transcription notes; `1 : 1` and `6 : 1` are taken. -/
@[euler "E696, 37"]
theorem table_positive : ∀ k ∈ positiveTable, Suitable k := by
  simp only [positiveTable, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨w 2 1 1 2, w 7 1 1 3, w 8 2 1 7, w 12 3 2 23, w 13 3 4 47, w 14 1 1 4, w 16 2 1 9,
    w 17 1 4 23, w 23 1 1 5, w 24 3 2 31, w 26 2 1 11, w 27 3 4 65, w 31 3 1 19, w 33 8 21 1063,
    w 34 1 1 6, w 36 1 12 161, w 38 2 1 13, w 41 3 4 79, w 42 1 6 53, w 44 4 1 31, w 47 1 1 7,
    w 48 6 1 55, w 49 9 56 4721, w 52 2 1 15, w 55 1 15 251, w 56 5 2 79, w 57 12 55 5831,
    w 61 5 4 159, w 62 1 1 8, w 63 3 4 97, w 64 3 2 49, w 66 3 1 26, w 67 4 21 817, w 68 2 1 17,
    w 71 5 1 49, w 73 3 8 215, w 77 1 8 95, w 78 3 1 28, w 79 1 1 9, w 83 1 8 97, w 84 5 12 569,
    w 86 2 1 19, w 87 3 8 233, w 89 5 4 191, w 90 6 35 2339, w 92 7 2 143, w 94 3 2 59,
    w 95 7 15 1049, w 96 4 3 119, w 98 1 1 10, w 100 4 15 641⟩

/-- **E696, p. 38**: no value of the table of negative `k` is too many; for `−28` the second
ratio, `1 : 6`, is taken. -/
@[euler "E696, 38"]
theorem table_negative : ∀ k ∈ negativeTable, Suitable k := by
  simp only [negativeTable, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨w (-1) 1 1 1, w (-2) 1 1 0, w (-4) 2 1 1, w (-9) 3 1 1, w (-11) 1 4 9, w (-13) 1 4 7,
    w (-16) 1 4 1, w (-25) 1 5 1, w (-26) 1 6 19, w (-27) 4 21 65, w (-28) 1 6 17, w (-32) 1 12 127,
    w (-36) 1 6 1, w (-40) 2 15 121, w (-42) 2 21 347, w (-43) 8 55 911, w (-44) 3 20 41,
    w (-47) 1 8 33, w (-49) 1 7 1, w (-64) 1 8 1, w (-67) 4 33 137, w (-70) 4 35 359,
    w (-74) 1 10 51, w (-76) 1 10 49, w (-78) 6 55 811, w (-81) 1 9 1, w (-86) 3 28 89,
    w (-89) 1 12 89, w (-92) 1 20 351, w (-100) 1 10 1⟩

/-- **E696, p. 38**: five more values missing from the table of negative `k`, as the
transcription notes. -/
@[euler "E696, 38"]
theorem missing_negative_more :
    Suitable (-39) ∧ Suitable (-51) ∧ Suitable (-72) ∧ Suitable (-77) ∧ Suitable (-79) :=
  ⟨w (-39) 155 24 6151, w (-51) 88 3 7511, w (-72) 104 3 10487, w (-77) 72 7 2705,
    w (-79) 48 5 871⟩

end Euler.E696
