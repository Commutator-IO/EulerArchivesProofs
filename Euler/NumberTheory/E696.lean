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

**Limits.** That the tables have no value too many, and which other values are missing, is not
proved here.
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

end Euler.E696
