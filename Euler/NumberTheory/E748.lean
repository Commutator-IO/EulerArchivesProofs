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
# Euler, E748: a quadrilateral whose sines are in a given ratio (§§ 1–41, pp. 73–95)

Leonhard Euler, « Investigatio quadrilateri in quo singulorum angulorum sinus datam inter se teneant
rationem », Mémoires de l'académie des sciences de St.-Pétersbourg 5 (1815), pp. 73–95.

**What the pages state.** (§§ 1–17, pp. 73–83) The angles of a quadrilateral have their sines as
`a : b : c : d`. Put `sin p = ax`, …; the cosines are found as `α : β : γ : δ`, with
`α = a³ − a(bb + cc + dd) + 2bcd`, …, and
`xx = (a + b + c + d)(a + b − c − d)(a + c − b − d)(b + c − a − d)/4(ab − cd)(ac − bd)(bc − ad)`,
`yy = 1/4(ab − cd)(ac − bd)(bc − ad)`, with examples; whence `z − aav`, … are squares. (§§ 18–19)
`P`, `Q`, `R` are the sums of the squares `aa, bb, cc, dd`, of their products two by two and three
by three, and `S = abcd`. To make `z⁴ − Pz³v + Qzzvv − Rzv³ + SSv⁴` a square, its root is put
`zz − ½Pzv + Svv`, whence `(Q − ¼PP)z = (R − PS)v`; and `4Q − PP` is said to have four simple
factors. Then (§§ 20–41, pp. 84–95) four numbers, `a` the greatest and `d` the least,
`b + c > a + d`, are sought with `ab − cd`, `ac − bd`, `bc − ad` squares: two solutions, by `v` and
by `u`, with the bounds on them, examples, and the proof that the solutions agree.

**What this file proves.** The solution of §§ 1–11 is right: `A : B = α : β` (`section_5`), the
factors of §§ 8–9, every sine and cosine making `1` and the three equations of § 3 holding
(`solution`), and no other values (`section_7`). In § 7 the right side is `αα − ββ` for the printed
`ββ − αα`; the `ad − bc` of § 9 puts the sign right again (`section_7_sign`). The values of the
examples of §§ 12–14 (`section_12`, `section_13`, `section_14`), the signs of § 15, the squares of
§ 16, and the factor `4` that § 17 leaves out (`section_16`, `section_17_printed`). In the square of
the root the product `2Szzvv` was left out: the condition is `(Q − ¼PP − 2S)z = (R − PS)v`
(`condition`). With this term the splitting into four factors of p. 84 is right (`factors`), and
without it it is not (`printed_false`). `R − PS` has the factors `ad − bc`, `ac − bd`, `ab − cd`
(`denominator`). Both solutions of §§ 21–32 (`first_solution`, `second_solution`, with
`section_30`), the bounds of § 25 (`section_25`), the numbers of all the examples (`examples`), and
their agreement by `v = 3(a + 1) − 2u` (`same`). In § 38 the numerator of `b` has `2vv` for the
printed `vv` (`section_38`).

**The tables.** The angles of the tables of §§ 12–14, to the hundredth of a second, as `arccos` of
the cosines `αy, …` (upper sign) in degrees (`section_12_angles`, `section_13_angles`,
`section_14_angles`, by Taylor bounds on `cos` and `π`). Of the twelve printed angles only `p` of
§ 12 and `q` of § 14 are right to the second; the others are off by `0.51"` to `2.42"`
(`section_12_printed`, `section_13_printed`, `section_14_printed`): in each table the angles,
rounded right, make `359°59'59"`, and the printed ones `360°`. The decimals `x = 0,1230880`,
`y = 0,0018939` of § 13 are right (`section_13_decimals`).

**Limits.** That the four true angles make four right angles is not proved exactly (the bounds only
put their sum within a few hundredths of a second of `360°`); the logarithms of the sines in § 13
are not checked. From `v : z` nothing follows but that the product is a square, as Euler says
himself at the end of § 19.
-/

namespace Euler.E748

/-- **p. 83, § 18**, corrected, after division by `zzv²`-terms that agree. -/
@[euler "E748, 83"]
theorem condition {P Q R S v z : ℚ} (hv : v ≠ 0) (hz : z ≠ 0) :
    z ^ 4 - P * z ^ 3 * v + Q * z ^ 2 * v ^ 2 - R * z * v ^ 3 + S ^ 2 * v ^ 4 =
      (z ^ 2 - 1 / 2 * P * z * v + S * v ^ 2) ^ 2 ↔
    (Q - 1 / 4 * P ^ 2 - 2 * S) * z = (R - P * S) * v := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (Q - 1 / 4 * P ^ 2 - 2 * S) * z)]
  rw [show z ^ 4 - P * z ^ 3 * v + Q * z ^ 2 * v ^ 2 - R * z * v ^ 3 + S ^ 2 * v ^ 4 -
      (z ^ 2 - 1 / 2 * P * z * v + S * v ^ 2) ^ 2 =
      z * v ^ 2 * ((Q - 1 / 4 * P ^ 2 - 2 * S) * z - (R - P * S) * v) by ring]
  simp [hv, hz]

/-- **p. 84, § 19**: the four factors, with the term that was left out. -/
@[euler "E748, 83"]
theorem factors (a b c d : ℚ) :
    4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 +
      c ^ 2 * d ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 8 * (a * b * c * d) =
    (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) := by
  ring

/-- **p. 84, § 19**: `a = b = c = d = 1`, where the factors are `0` and `4Q − PP` is `8`. -/
@[euler "E748, 83"]
theorem printed_false : (4 * (1 + 1 + 1 + 1 + 1 + 1) - (1 + 1 + 1 + 1) ^ 2 : ℚ) = 8 ∧
    ((1 + 1 + 1 + 1) * (1 + 1 - 1 - 1) * (1 + 1 - 1 - 1) * (1 + 1 - 1 - 1) : ℚ) = 0 := by
  norm_num

/-- **p. 84, § 19**: the factors of `R − PS`. -/
@[euler "E748, 83"]
theorem denominator (a b c d : ℚ) :
    a ^ 2 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 2 * d ^ 2 + a ^ 2 * c ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2 -
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a * b * c * d) =
    -((a * b - c * d) * (a * c - b * d) * (a * d - b * c)) := by
  ring

/-! ### §§ 1–12: the sines and cosines of the angles -/

/-- `α` of § 6. -/
def α (a b c d : ℚ) : ℚ := a ^ 3 - a * (b ^ 2 + c ^ 2 + d ^ 2) + 2 * b * c * d

/-- **pp. 75–76, §§ 4–5**: the equations I, II, III, taken with the factors `aa − bb`, `bd − ac`,
`bc − ad`, leave `αB − βA`; so `A : B = α : β`. -/
@[euler "E748, 75"]
theorem section_5 (a b c d A B C D : ℚ) :
    (a ^ 2 - b ^ 2) * (a * B + b * A + c * D + d * C) +
        (b * d - a * c) * (b * C + c * B + d * A + a * D) +
        (b * c - a * d) * (d * B + b * D + c * A + a * C) =
      α a b c d * B - α b a c d * A := by
  unfold α
  ring

/-- **p. 77, § 8**: `αb + βa = 2(ac − bd)(ad − bc)` and `αb − βa = 2(ab − cd)(aa − bb)`; the
print has `+` in the second. -/
@[euler "E748, 77"]
theorem section_8 (a b c d : ℚ) :
    α a b c d * b + α b a c d * a = 2 * (a * c - b * d) * (a * d - b * c) ∧
    α a b c d * b - α b a c d * a = 2 * (a * b - c * d) * (a ^ 2 - b ^ 2) := by
  unfold α
  constructor <;> ring

/-- **pp. 77–78, § 9**: the factors of `β + α` and `β − α`. -/
@[euler "E748, 77"]
theorem section_9 (a b c d : ℚ) :
    α b a c d + α a b c d = (b + a) * (b - a + c - d) * (b - a - c + d) ∧
    α b a c d - α a b c d = (b - a) * (b + a + c + d) * (b + a - c - d) := by
  unfold α
  constructor <;> ring

/-- The denominator `4(ab − cd)(ac − bd)(bc − ad)` of § 10. -/
def den (a b c d : ℚ) : ℚ := 4 * (a * b - c * d) * (a * c - b * d) * (b * c - a * d)

/-- **pp. 78–79, §§ 10–11**: with `xx` and `yy` of the solution and the cosines `αy, βy, γy, δy`,
every sine and cosine make `1`, and the three equations of § 3 hold. -/
@[euler "E748, 78"]
theorem solution {a b c d x y : ℚ} (h : den a b c d ≠ 0)
    (hx : x ^ 2 = (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) /
      den a b c d)
    (hy : y ^ 2 = 1 / den a b c d) :
    (a * x) ^ 2 + (α a b c d * y) ^ 2 = 1 ∧ (b * x) ^ 2 + (α b a c d * y) ^ 2 = 1 ∧
    (c * x) ^ 2 + (α c a b d * y) ^ 2 = 1 ∧ (d * x) ^ 2 + (α d a b c * y) ^ 2 = 1 ∧
    a * (α b a c d * y) + b * (α a b c d * y) + c * (α d a b c * y) + d * (α c a b d * y) = 0 ∧
    b * (α c a b d * y) + c * (α b a c d * y) + d * (α a b c d * y) + a * (α d a b c * y) = 0 ∧
    d * (α b a c d * y) + b * (α d a b c * y) + c * (α a b c d * y) + a * (α c a b d * y) = 0 := by
  have e : ∀ k K : ℚ, k ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) *
      (b + c - a - d)) + K ^ 2 = den a b c d → (k * x) ^ 2 + (K * y) ^ 2 = 1 := by
    intro k K hk
    rw [mul_pow, mul_pow, hx, hy, ← mul_div_assoc, mul_one_div, ← add_div, hk,
      div_self h]
  refine ⟨e _ _ ?_, e _ _ ?_, e _ _ ?_, e _ _ ?_, ?_, ?_, ?_⟩ <;> unfold α <;> try unfold den
  all_goals ring

/-- **p. 77, § 7**: and these are the only values, when `αα bb − ββ aa`, that is
`4(bb − aa)(bc − ad)(ac − bd)(ab − cd)`, is not zero. -/
@[euler "E748, 77"]
theorem section_7 {a b c d x y : ℚ} (h : den a b c d ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (h1 : (a * x) ^ 2 + (α a b c d * y) ^ 2 = 1) (h2 : (b * x) ^ 2 + (α b a c d * y) ^ 2 = 1) :
    x ^ 2 = (a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d) /
      den a b c d ∧ y ^ 2 = 1 / den a b c d := by
  have hk : α a b c d ^ 2 * b ^ 2 - α b a c d ^ 2 * a ^ 2 = (b ^ 2 - a ^ 2) * den a b c d := by
    unfold α den
    ring
  have hk0 : (b ^ 2 - a ^ 2) * den a b c d ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hab)) h
  have ex : (α a b c d ^ 2 * b ^ 2 - α b a c d ^ 2 * a ^ 2) * x ^ 2 =
      α a b c d ^ 2 - α b a c d ^ 2 := by
    linear_combination α a b c d ^ 2 * h2 - α b a c d ^ 2 * h1
  have ey : (α a b c d ^ 2 * b ^ 2 - α b a c d ^ 2 * a ^ 2) * y ^ 2 = b ^ 2 - a ^ 2 := by
    linear_combination b ^ 2 * h1 - a ^ 2 * h2
  have hN : α a b c d ^ 2 - α b a c d ^ 2 = (b ^ 2 - a ^ 2) *
      ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) := by
    unfold α
    ring
  rw [hk] at ex ey
  constructor
  · rw [eq_div_iff h]
    refine mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hab)) ?_
    linear_combination ex + hN
  · rw [eq_div_iff h]
    refine mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hab)) ?_
    linear_combination ey

/-- **p. 77, § 7**: the right side of the equation for `xx` is `αα − ββ`, not the printed
`ββ − αα`; for `4, 3, 3, 1` the left side is `−693`. In § 9 the factor `ad − bc` of the
denominator, for the `bc − ad` that the calculation gives, puts the sign right again. -/
@[euler "E748, 77"]
theorem section_7_sign :
    (α 4 3 3 1 ^ 2 * 3 ^ 2 - α 3 4 3 1 ^ 2 * 4 ^ 2) * (11 / 180) = α 4 3 3 1 ^ 2 - α 3 4 3 1 ^ 2 ∧
    α 4 3 3 1 ^ 2 - α 3 4 3 1 ^ 2 = -693 := by
  norm_num [α]

/-- **p. 79, § 12**: for `4, 3, 3, 1`, `α, β, γ, δ = 6, −27, −27, 39`, `xx = 11/180` and
`yy = 1/1620`, that is `x = √11/6√5` and `y = ±1/18√5`. -/
@[euler "E748, 79"]
theorem section_12 : α 4 3 3 1 = 6 ∧ α 3 4 3 1 = -27 ∧ α 3 4 3 1 = -27 ∧ α 1 4 3 3 = 39 ∧
    (4 + 3 + 3 + 1) * (4 + 3 - 3 - 1) * (4 + 3 - 3 - 1) * (3 + 3 - 4 - 1) / den 4 3 3 1 = 11 / 180 ∧
    1 / den 4 3 3 1 = 1 / 1620 := by
  norm_num [α, den]

/-- **p. 80, § 13**: for `8, 7, 6, 1`, `α, β, γ, δ = −92, −268, −356, 524`,
`xx = 12·22/25·41·17` and `yy = 1/4·50·41·34`. -/
@[euler "E748, 80"]
theorem section_13 : α 8 7 6 1 = -92 ∧ α 7 8 6 1 = -268 ∧ α 6 8 7 1 = -356 ∧ α 1 8 7 6 = 524 ∧
    (8 + 7 + 6 + 1) * (8 + 7 - 6 - 1) * (8 + 6 - 7 - 1) * (7 + 6 - 8 - 1) / den 8 7 6 1 =
      12 * 22 / (25 * 41 * 17) ∧ 1 / den 8 7 6 1 = 1 / (4 * 50 * 41 * 34) := by
  norm_num [α, den]

/-- **pp. 80–81, § 14**: for `15, 14, 11, 6`, `α, β, γ, δ = −72, −624, −1176, 1584`,
`xx = 23/72²`, `yy = 1/1728²`, and the cosines `−1/24`, `−13/36`, `−49/72`, `11/12` are rational. -/
@[euler "E748, 80"]
theorem section_14 : α 15 14 11 6 = -72 ∧ α 14 15 11 6 = -624 ∧ α 11 15 14 6 = -1176 ∧
    α 6 15 14 11 = 1584 ∧
    (15 + 14 + 11 + 6) * (15 + 14 - 11 - 6) * (15 + 11 - 14 - 6) * (14 + 11 - 15 - 6) /
      den 15 14 11 6 = 23 / 72 ^ 2 ∧ 1 / den 15 14 11 6 = 1 / 1728 ^ 2 ∧
    α 15 14 11 6 / 1728 = -1 / 24 ∧ α 14 15 11 6 / 1728 = -13 / 36 ∧
    α 11 15 14 6 / 1728 = -49 / 72 ∧ α 6 15 14 11 / 1728 = 11 / 12 := by
  norm_num [α, den]

/-- **p. 82, § 15**: if `a` is the greatest, `d` the least, and `b + c > a + d`, the factors
`ab − cd`, `ac − bd`, `bc − ad` are positive, and so `yy`. -/
@[euler "E748, 81"]
theorem section_15 {a b c d : ℚ} (hb : b ≤ a) (hc : c ≤ a) (hdb : d ≤ b) (hdc : d ≤ c)
    (hd : 0 < d) (h : a + d < b + c) :
    0 < a * b - c * d ∧ 0 < a * c - b * d ∧ 0 < b * c - a * d := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **pp. 82–83, §§ 16–17**: `z − aav = αα`, and likewise for `b`, `c`, `d`; so the four
`z − aav`, … are squares. Without the factor `4` of § 16, which § 17 leaves out, they are not:
for `4, 3, 3, 1`, `z/4 − 16v = −1179`. -/
@[euler "E748, 82"]
theorem section_16 (a b c d : ℚ) :
    den a b c d - a ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α a b c d ^ 2 ∧
    den a b c d - b ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α b a c d ^ 2 ∧
    den a b c d - c ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α c a b d ^ 2 ∧
    den a b c d - d ^ 2 * ((a + b + c + d) * (a + b - c - d) * (a + c - b - d) * (b + c - a - d)) =
      α d a b c ^ 2 := by
  unfold α den
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **p. 82, § 17**: the printed `z` lacks the factor `4`. -/
@[euler "E748, 82"]
theorem section_17_printed :
    den 4 3 3 1 / 4 -
      4 ^ 2 * ((4 + 3 + 3 + 1) * (4 + 3 - 3 - 1) * (4 + 3 - 3 - 1) * (3 + 3 - 4 - 1)) = -1179 := by
  norm_num [den]

/-! ### §§ 20–41: `ab − cd`, `ac − bd`, `bc − ad` made squares -/

/-- `b` of the first solution (§ 23). -/
def b₁ (a d v : ℚ) : ℚ := ((a + d) ^ 2 + 2 * (a - d) * v + v ^ 2) / (4 * (a - d))
/-- `c` of the first solution (§ 23). -/
def c₁ (a d v : ℚ) : ℚ := ((a + d) ^ 2 - 2 * (a - d) * v + v ^ 2) / (4 * (a - d))

/-- **pp. 84–86, §§ 21–24**: with `b`, `c` from `v`, the three formulas are the squares of
`x = (a + d + v)/2`, `y = (a + d − v)/2` and `(aa − 6ad + dd − vv)/4(a − d)`. -/
@[euler "E748, 85"]
theorem first_solution {a d : ℚ} (h : a ≠ d) (v : ℚ) :
    a * b₁ a d v - c₁ a d v * d = ((a + d + v) / 2) ^ 2 ∧
    a * c₁ a d v - b₁ a d v * d = ((a + d - v) / 2) ^ 2 ∧
    b₁ a d v * c₁ a d v - a * d = ((a ^ 2 - 6 * a * d + d ^ 2 - v ^ 2) / (4 * (a - d))) ^ 2 := by
  have h' : a - d ≠ 0 := sub_ne_zero.2 h
  unfold b₁ c₁
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **p. 86, § 25**: the conditions `b + c > a + d` and `b < a`, `c < a`, for `a > d`. -/
@[euler "E748, 86"]
theorem section_25 {a d : ℚ} (h : d < a) (v : ℚ) :
    (a + d < b₁ a d v + c₁ a d v ↔ a ^ 2 - 2 * a * d - 3 * d ^ 2 < v ^ 2) ∧
    (b₁ a d v < a ↔ (a - d + v) ^ 2 < 4 * a * (a - 2 * d)) ∧
    (c₁ a d v < a ↔ (a - d - v) ^ 2 < 4 * a * (a - 2 * d)) := by
  have h' : 0 < 4 * (a - d) := by linarith
  unfold b₁ c₁
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_div, lt_div_iff₀ h']
    constructor <;> intro k <;> nlinarith
  · rw [div_lt_iff₀ h']
    constructor <;> intro k <;> nlinarith
  · rw [div_lt_iff₀ h']
    constructor <;> intro k <;> nlinarith

/-- The three formulas are squares and the order of the page holds: `a` greatest, `d` least,
`b + c > a + d`. -/
def Good (a b c d : ℕ) : Prop :=
  IsSquare (a * b - c * d) ∧ IsSquare (a * c - b * d) ∧ IsSquare (b * c - a * d) ∧
    b < a ∧ c < a ∧ d < b ∧ d < c ∧ a + d < b + c

instance (a b c d : ℕ) : Decidable (Good a b c d) := by unfold Good; infer_instance

/-- **pp. 87–88, §§ 26–28, and pp. 93–94, §§ 37–39**: the numbers of the examples. -/
@[euler "E748, 87"]
theorem examples : Good 24 21 13 8 ∧ Good 96 73 57 32 ∧ Good 15 14 11 6 ∧ Good 240 209 185 96 ∧
    Good 192 185 65 48 ∧ Good 24 13 21 8 := by
  decide +kernel

/-- **p. 89, § 30**: `(a + 1)⁴(4aa + 17a + 4) − a(aa − 1)²` is the square of
`2(a + 1)(aa + 3a + 1)`. -/
@[euler "E748, 89"]
theorem section_30 (a : ℚ) :
    (a + 1) ^ 4 * (4 * a ^ 2 + 17 * a + 4) - a * (a ^ 2 - 1) ^ 2 =
      (2 * (a + 1) * (a ^ 2 + 3 * a + 1)) ^ 2 := by
  ring

/-- `b` of the second solution (§ 32), `d = 1`. -/
def b₂ (a u : ℚ) : ℚ := ((4 * a + 1) * (a + 1) - (4 * a + 2) * u + u ^ 2) / (a - 1)
/-- `c` of the second solution (§ 32), `d = 1`. -/
def c₂ (a u : ℚ) : ℚ := ((a + 4) * (a + 1) - (2 * a + 4) * u + u ^ 2) / (a - 1)

/-- **pp. 89–90, §§ 31–32**: with `x = 2(a + 1) − u`, `y = a + 1 − u`, the formula `bc − a` is of
itself the square of `(2(aa + 3a + 1) − 3(a + 1)u + uu)/(a − 1)`. -/
@[euler "E748, 90"]
theorem second_solution {a : ℚ} (h : a ≠ 1) (u : ℚ) :
    a * b₂ a u - c₂ a u = (2 * (a + 1) - u) ^ 2 ∧ a * c₂ a u - b₂ a u = (a + 1 - u) ^ 2 ∧
    b₂ a u * c₂ a u - a = ((2 * (a ^ 2 + 3 * a + 1) - 3 * (a + 1) * u + u ^ 2) / (a - 1)) ^ 2 := by
  have h' : a - 1 ≠ 0 := sub_ne_zero.2 h
  unfold b₂ c₂
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **pp. 94–95, §§ 40–41**: the two solutions are one, by `v = 3(a + 1) − 2u`. -/
@[euler "E748, 95"]
theorem same {a : ℚ} (h : a ≠ 1) (u : ℚ) :
    b₁ a 1 (3 * (a + 1) - 2 * u) = b₂ a u ∧ c₁ a 1 (3 * (a + 1) - 2 * u) = c₂ a u := by
  have h' : a - 1 ≠ 0 := sub_ne_zero.2 h
  unfold b₁ c₁ b₂ c₂
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- **p. 93, § 38**: for `a = 5/2` the numerator of `b` has `2vv`, not the printed `vv`; with `vv`
the value `v = 5` would give `b = −6`, not the `7/3` of the page. -/
@[euler "E748, 93"]
theorem section_38 (u : ℚ) :
    b₂ (5 / 2) u = (77 - 24 * u + 2 * u ^ 2) / 3 ∧ b₂ (5 / 2) 5 = 7 / 3 ∧
      (77 - 24 * 5 + 5 ^ 2 : ℚ) / 3 = -6 := by
  unfold b₂
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp
  ring

/-! ### §§ 12–14: the angles in degrees -/

/-- The angle, in degrees, between `0°` and `180°` whose cosine is `c`. -/
noncomputable def angle (c : ℝ) : ℝ := Real.arccos c * 180 / Real.pi

/-- `d` degrees, `m` minutes, `s` seconds, in degrees. -/
noncomputable def dms (d m s : ℝ) : ℝ := d + m / 60 + s / 3600

/-- A lower bound for `angle c`, from a Taylor sum of `cos` at a point `r` above
`L°`. -/
theorem lt_angle {c L r : ℝ} (hL : 0 < L) (hLr : L * 3.14159265358979323847 / 180 ≤ r)
    (hr : r ≤ 3.14159265358979323846) (hc : -1 ≤ c)
    (h : c < ∑ i ∈ Finset.range 12, (-1) ^ i * r ^ (2 * i) / ((2 * i).factorial : ℝ)) :
    L < angle c := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hθ : L * Real.pi / 180 ≤ r := le_trans (by nlinarith) hLr
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by positivity) hLr).ne'
  have hcos : Real.cos r ≤ Real.cos (L * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hθ
  have hlt := Real.sum_lt_cos hr0 (n := 12) (by decide) (by norm_num)
  have key : L * Real.pi / 180 < Real.arccos c := by
    rw [← Real.arccos_cos (x := L * Real.pi / 180) (by positivity) (by linarith)]
    exact Real.arccos_lt_arccos hc (by linarith) (Real.cos_le_one _)
  rw [angle, lt_div_iff₀ Real.pi_pos]
  linarith

/-- An upper bound for `angle c`, from a Taylor sum of `cos` at a point `r` below
`U°`. -/
theorem angle_lt {c U r : ℝ} (hr0 : 0 < r) (hrU : r ≤ U * 3.14159265358979323846 / 180)
    (hU : U ≤ 180) (hc : c ≤ 1)
    (h : ∑ i ∈ Finset.range 13, (-1) ^ i * r ^ (2 * i) / ((2 * i).factorial : ℝ) < c) :
    angle c < U := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hU0 : 0 ≤ U := by
    by_contra k
    nlinarith
  have hθ : r ≤ U * Real.pi / 180 := le_trans hrU (by nlinarith)
  have hπ : U * Real.pi / 180 ≤ Real.pi := by nlinarith
  have hcos : Real.cos (U * Real.pi / 180) ≤ Real.cos r :=
    Real.cos_le_cos_of_nonneg_of_le_pi hr0.le hπ hθ
  have hlt := Real.cos_lt_sum hr0.ne' (n := 13) (by decide) (by norm_num)
  have key : Real.arccos c < U * Real.pi / 180 := by
    rw [← Real.arccos_cos (x := U * Real.pi / 180) (by positivity) hπ]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) hc
  rw [angle, div_lt_iff₀ Real.pi_pos]
  linarith

/-- **p. 80, § 12**: for `4, 3, 3, 1`, with the upper sign, the cosines `αy, βy, γy, δy`,
`y = 1/√(4(ab − cd)(ac − bd)(bc − ad))`, that is `1/3√5`, `−3/2√5`, `−3/2√5`, `13/6√5`, give
`p = 81°25'36.82…"`, `q = r = 132°7'49.49…"` and `s = 14°18'44.19…"`, to the hundredth of a
second. -/
@[euler "E748, 80"]
theorem section_12_angles :
    dms 81 25 36.82 < angle (α 4 3 3 1 / √(den 4 3 3 1)) ∧
      angle (α 4 3 3 1 / √(den 4 3 3 1)) < dms 81 25 36.83 ∧
    dms 132 7 49.49 < angle (α 3 4 3 1 / √(den 4 3 3 1)) ∧
      angle (α 3 4 3 1 / √(den 4 3 3 1)) < dms 132 7 49.50 ∧
    dms 132 7 49.49 < angle (α 3 4 3 1 / √(den 4 3 3 1)) ∧
      angle (α 3 4 3 1 / √(den 4 3 3 1)) < dms 132 7 49.50 ∧
    dms 14 18 44.19 < angle (α 1 4 3 3 / √(den 4 3 3 1)) ∧
      angle (α 1 4 3 3 / √(den 4 3 3 1)) < dms 14 18 44.20 := by
  rw [show ((α 4 3 3 1 : ℚ) : ℝ) = 6 by norm_num [α],
    show ((α 3 4 3 1 : ℚ) : ℝ) = -27 by norm_num [α],
    show ((α 1 4 3 3 : ℚ) : ℝ) = 39 by norm_num [α],
    show ((den 4 3 3 1 : ℚ) : ℝ) = 1620 by norm_num [den]]
  have s1 : (40.249223594996214535365126 : ℝ) < √1620 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s2 : √(1620 : ℝ) < 40.249223594996214535365127 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s0 : (0 : ℝ) < √1620 := by positivity
  have hp1 : (0.14907119849998597976 : ℝ) < 6 / √1620 := by
    rw [lt_div_iff₀ s0]; linarith
  have hp2 : (6 : ℝ) / √1620 < 0.14907119849998597977 := by
    rw [div_lt_iff₀ s0]; linarith
  have hq1 : (-0.67082039324993690893 : ℝ) < -27 / √1620 := by
    rw [lt_div_iff₀ s0]; linarith
  have hq2 : (-27 : ℝ) / √1620 < -0.67082039324993690892 := by
    rw [div_lt_iff₀ s0]; linarith
  have hs1 : (0.96896279024990886844 : ℝ) < 39 / √1620 := by
    rw [lt_div_iff₀ s0]; linarith
  have hs2 : (39 : ℝ) / √1620 < 0.96896279024990886845 := by
    rw [div_lt_iff₀ s0]; linarith
  exact ⟨lt_angle (r := 1.421167407730) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hp2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 1.421167456210) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hp1),
    lt_angle (r := 2.306110764384) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hq2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 2.306110812865) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hq1),
    lt_angle (r := 2.306110764384) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hq2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 2.306110812865) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hq1),
    lt_angle (r := 0.249796322201) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hs2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 0.249796370682) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hs1)⟩

/-- **p. 80, § 13**: for `8, 7, 6, 1`, with the upper sign, the cosines `αy, βy, γy, δy`,
`y = 1/√(4·50·41·34)`, give `p = 100°2'3.42…"`, `q = 120°30'5.46…"`, `r = 132°23'37.84…"` and
`s = 7°4'13.26…"`, to the hundredth of a second. -/
@[euler "E748, 80"]
theorem section_13_angles :
    dms 100 2 3.42 < angle (α 8 7 6 1 / √(den 8 7 6 1)) ∧
      angle (α 8 7 6 1 / √(den 8 7 6 1)) < dms 100 2 3.43 ∧
    dms 120 30 5.46 < angle (α 7 8 6 1 / √(den 8 7 6 1)) ∧
      angle (α 7 8 6 1 / √(den 8 7 6 1)) < dms 120 30 5.47 ∧
    dms 132 23 37.84 < angle (α 6 8 7 1 / √(den 8 7 6 1)) ∧
      angle (α 6 8 7 1 / √(den 8 7 6 1)) < dms 132 23 37.85 ∧
    dms 7 4 13.26 < angle (α 1 8 7 6 / √(den 8 7 6 1)) ∧
      angle (α 1 8 7 6 / √(den 8 7 6 1)) < dms 7 4 13.27 := by
  rw [show ((α 8 7 6 1 : ℚ) : ℝ) = -92 by norm_num [α],
    show ((α 7 8 6 1 : ℚ) : ℝ) = -268 by norm_num [α],
    show ((α 6 8 7 1 : ℚ) : ℝ) = -356 by norm_num [α],
    show ((α 1 8 7 6 : ℚ) : ℝ) = 524 by norm_num [α],
    show ((den 8 7 6 1 : ℚ) : ℝ) = 278800 by norm_num [den]]
  have s1 : (528.015151297763424322020016 : ℝ) < √278800 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s2 : √(278800 : ℝ) < 528.015151297763424322020017 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s0 : (0 : ℝ) < √278800 := by positivity
  have hp1 : (-0.17423742438807114433 : ℝ) < -92 / √278800 := by
    rw [lt_div_iff₀ s0]; linarith
  have hp2 : (-92 : ℝ) / √278800 < -0.17423742438807114432 := by
    rw [div_lt_iff₀ s0]; linarith
  have hq1 : (-0.50756119278264202912 : ℝ) < -268 / √278800 := by
    rw [lt_div_iff₀ s0]; linarith
  have hq2 : (-268 : ℝ) / √278800 < -0.50756119278264202911 := by
    rw [div_lt_iff₀ s0]; linarith
  have hr1 : (-0.67422307697992747152 : ℝ) < -356 / √278800 := by
    rw [lt_div_iff₀ s0]; linarith
  have hr2 : (-356 : ℝ) / √278800 < -0.67422307697992747151 := by
    rw [div_lt_iff₀ s0]; linarith
  have hs1 : (0.99239576499292695245 : ℝ) < 524 / √278800 := by
    rw [lt_div_iff₀ s0]; linarith
  have hs2 : (524 : ℝ) / √278800 < 0.99239576499292695246 := by
    rw [div_lt_iff₀ s0]; linarith
  exact ⟨lt_angle (r := 1.745927609040) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hp2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 1.745927657520) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hp1),
    lt_angle (r := 2.103148219481) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hq2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 2.103148267961) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hq1),
    lt_angle (r := 2.310708494929) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hr2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 2.310708543410) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hr1),
    lt_angle (r := 0.123400886769) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by linarith)
      (hs2.trans_le (by norm_num [Finset.sum_range_succ, Nat.factorial])),
    angle_lt (r := 0.123400935249) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by linarith)
      (lt_of_le_of_lt (by norm_num [Finset.sum_range_succ, Nat.factorial]) hs1)⟩

/-- **p. 81, § 14**: for `15, 14, 11, 6`, the rational cosines `−1/24`, `−13/36`, `−49/72`,
`11/12` give `p = 92°23'16.85…"`, `q = 111°10'6.41…"`, `r = 132°53'13.45…"` and
`s = 23°33'23.27…"`, to the hundredth of a second. -/
@[euler "E748, 81"]
theorem section_14_angles :
    dms 92 23 16.85 < angle (-1 / 24) ∧
      angle (-1 / 24) < dms 92 23 16.86 ∧
    dms 111 10 6.41 < angle (-13 / 36) ∧
      angle (-13 / 36) < dms 111 10 6.42 ∧
    dms 132 53 13.45 < angle (-49 / 72) ∧
      angle (-49 / 72) < dms 132 53 13.46 ∧
    dms 23 33 23.27 < angle (11 / 12) ∧
      angle (11 / 12) < dms 23 33 23.28 := by
  exact ⟨lt_angle (r := 1.612475031740) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    angle_lt (r := 1.612475080220) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    lt_angle (r := 1.940255428358) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    angle_lt (r := 1.940255476838) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    lt_angle (r := 2.319316895132) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    angle_lt (r := 2.319316943613) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    lt_angle (r := 0.411137854989) (by norm_num [dms]) (by norm_num [dms])
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    angle_lt (r := 0.411137903469) (by norm_num) (by norm_num [dms])
      (by norm_num [dms]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])⟩

/-- **p. 80, § 12**: of the printed `p = 81°25'37"`, `q = r = 132°7'50"`, `s = 14°18'43"`, only
`p` is right to the second; `q` and `r` are `132°7'49"` (by `0.51"`), `s` is `14°18'44"` (by
`1.19"`). Rounded right, the four angles make `359°59'59"`; the printed ones make `360°`. -/
@[euler "E748, 80"]
theorem section_12_printed :
    |angle (α 4 3 3 1 / √(den 4 3 3 1)) - dms 81 25 37| < 1 / 7200 ∧
    1 / 7200 < |angle (α 3 4 3 1 / √(den 4 3 3 1)) - dms 132 7 50| ∧
    |angle (α 3 4 3 1 / √(den 4 3 3 1)) - dms 132 7 49| < 1 / 7200 ∧
    1 / 7200 < |angle (α 1 4 3 3 / √(den 4 3 3 1)) - dms 14 18 43| ∧
    |angle (α 1 4 3 3 / √(den 4 3 3 1)) - dms 14 18 44| < 1 / 7200 ∧
    dms 81 25 37 + 2 * dms 132 7 50 + dms 14 18 43 = 360 ∧
    dms 81 25 37 + 2 * dms 132 7 49 + dms 14 18 44 = dms 359 59 59 := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := section_12_angles
  unfold dms at *
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (Or.inr (by linarith)),
    abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (Or.inl (by linarith)),
    abs_lt.2 ⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩

/-- **p. 80, § 13**: none of the printed `p = 100°2'1"`, `q = 120°30'6"`, `r = 132°23'39"`,
`s = 7°4'14"` is right to the second: they are `100°2'3"` (by `2.42"`), `120°30'5"` (by `0.53"`),
`132°23'38"` (by `1.15"`) and `7°4'13"` (by `0.74"`). Rounded right, the four angles make
`359°59'59"`; the printed ones make `360°`. -/
@[euler "E748, 80"]
theorem section_13_printed :
    1 / 7200 < |angle (α 8 7 6 1 / √(den 8 7 6 1)) - dms 100 2 1| ∧
    |angle (α 8 7 6 1 / √(den 8 7 6 1)) - dms 100 2 3| < 1 / 7200 ∧
    1 / 7200 < |angle (α 7 8 6 1 / √(den 8 7 6 1)) - dms 120 30 6| ∧
    |angle (α 7 8 6 1 / √(den 8 7 6 1)) - dms 120 30 5| < 1 / 7200 ∧
    1 / 7200 < |angle (α 6 8 7 1 / √(den 8 7 6 1)) - dms 132 23 39| ∧
    |angle (α 6 8 7 1 / √(den 8 7 6 1)) - dms 132 23 38| < 1 / 7200 ∧
    1 / 7200 < |angle (α 1 8 7 6 / √(den 8 7 6 1)) - dms 7 4 14| ∧
    |angle (α 1 8 7 6 / √(den 8 7 6 1)) - dms 7 4 13| < 1 / 7200 ∧
    dms 100 2 1 + dms 120 30 6 + dms 132 23 39 + dms 7 4 14 = 360 ∧
    dms 100 2 3 + dms 120 30 5 + dms 132 23 38 + dms 7 4 13 = dms 359 59 59 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := section_13_angles
  unfold dms at *
  refine ⟨lt_abs.2 (Or.inl (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩,
    lt_abs.2 (Or.inr (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩,
    lt_abs.2 (Or.inr (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩,
    lt_abs.2 (Or.inr (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩, by norm_num,
    by norm_num⟩

/-- **p. 81, § 14**: of the printed `p = 92°23'16"`, `q = 111°10'6"`, `r = 132°53'14"`,
`s = 23°33'24"`, only `q` is right to the second; `p` is `92°23'17"` (by `0.86"`), `r` is
`132°53'13"` (by `0.54"`), `s` is `23°33'23"` (by `0.73"`). Rounded right, the four angles make
`359°59'59"`; the printed ones make `360°`. -/
@[euler "E748, 81"]
theorem section_14_printed :
    1 / 7200 < |angle (-1 / 24) - dms 92 23 16| ∧ |angle (-1 / 24) - dms 92 23 17| < 1 / 7200 ∧
    |angle (-13 / 36) - dms 111 10 6| < 1 / 7200 ∧
    1 / 7200 < |angle (-49 / 72) - dms 132 53 14| ∧
    |angle (-49 / 72) - dms 132 53 13| < 1 / 7200 ∧
    1 / 7200 < |angle (11 / 12) - dms 23 33 24| ∧ |angle (11 / 12) - dms 23 33 23| < 1 / 7200 ∧
    dms 92 23 16 + dms 111 10 6 + dms 132 53 14 + dms 23 33 24 = 360 ∧
    dms 92 23 17 + dms 111 10 6 + dms 132 53 13 + dms 23 33 23 = dms 359 59 59 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := section_14_angles
  unfold dms at *
  refine ⟨lt_abs.2 (Or.inl (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩,
    abs_lt.2 ⟨by linarith, by linarith⟩,
    lt_abs.2 (Or.inr (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩,
    lt_abs.2 (Or.inr (by linarith)), abs_lt.2 ⟨by linarith, by linarith⟩, by norm_num,
    by norm_num⟩

/-- **p. 80, § 13**: `x = 0,1230880` and `y = 0,0018939` are right to seven places. -/
@[euler "E748, 80"]
theorem section_13_decimals :
    |√(12 * 22 / (25 * 41 * 17)) - 0.1230880| < 0.00000005 ∧
    |1 / √(4 * 50 * 41 * 34) - 0.0018939| < 0.00000005 := by
  have x1 : (0.12308795 : ℝ) < √(12 * 22 / (25 * 41 * 17)) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have x2 : √(12 * 22 / (25 * 41 * 17) : ℝ) < 0.12308797 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have y1 : (528.0151512 : ℝ) < √(4 * 50 * 41 * 34) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have y2 : √(4 * 50 * 41 * 34 : ℝ) < 528.0151516 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have y0 : (0 : ℝ) < √(4 * 50 * 41 * 34) := by positivity
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨?_, ?_⟩⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ y0]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ y0]
    nlinarith

end Euler.E748
