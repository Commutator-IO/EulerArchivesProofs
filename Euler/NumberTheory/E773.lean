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
# Euler, E773: `a²x² + b²y²` and `a²y² + b²x²` both squares (§§ 2–35)

Leonhard Euler, « Solutio problematis difficillimi, quo hae duae formulae: aaxx + bbyy &
aayy + bbxx quadrata reddi debent », Mémoires de l'académie des sciences de St.-Pétersbourg 11
(1830; presented 3 July 1780), pp. 12–30.

**What the pages state.** `a = 5`, `b = 3`, `x = 7`, `y = 4` is a solution (p. 13). On p. 22, for a
square `n`, `v = -4(n + 1)/(n - 8)` and `z = -3n/(n - 2)` give, by `p/r = v` and
`q/r = s/r = v - z`, a solution with `a/b = 2rs√n/(p² - q²)` and `x/y = rs√n/(pq)`. For `n = 9/4`
Euler finds `v = 52/23`, then takes `p = 53`, and ends with `a = 23·673`, `b = 242·620`,
`x = 3·23`, `y = 2·53`.

**What this file proves.** The rule is right for every square `n` (`solution`). The four numbers
printed are not a solution (`printed_false`): the second form is a square, the first is not. With
`p = 52` they become `a = 15479`, `b = 150075`, `x = 69`, `y = 104`, a solution (`corrected`),
which is the one the rule gives (`corrected_eq_rule`).

The reduction of § 4: a fraction `pq(pp − qq)/(rs(rr − ss))` equal to `tt/uu` gives a solution
(`section_4`). The three solutions drawn from the table (§§ 5–7), with `58` for the printed `38`
(`sections_5_to_7`). The first two particular solutions, for every `t` and `u` (`section_9`,
`section_11`), with `+ 5t⁴` in `z` where § 9 prints `− 5t⁴` (`section_9_printed`), and their two
tables, all of whose columns are right (`table_10`, `table_12`).

The third particular solution (`section_13`) and its table, with `2969`, `386` and `5426` for the
printed `2919`, `368` and `6426` (`table_13`). The general method: the equation between `v` and `z`
(`section_16`), the two steps that give new values (`rel_nextZ`, `rel_nextV`), the five primitive
cases (`section_17`) and the chains of Cases I–V (`section_18`, `section_19`, `section_21`,
`section_22`, `section_23`). The numbers `p`, `q`, `r` of Cases III–V (`sections_21_to_23_pqr`;
those of Case IV satisfy the equation with `n` negative) and their solutions, for every `t` and
`u` (`sections_21_to_23`); the table of § 23, all right (`table_23`).

The examples for given squares: the table for `n = 4`, all right (`section_25`); the solution
drawn from it, with the squares of `7226` and `1913` and `v − z` for the printed `z − v`
(`section_26`); the five columns for `n = 1/4`, with `187` for the printed `87` and the sign of
the last value of column III (`section_27`); and the factor `v − 1` for `n = 1` (`section_28`).

The harder problem of §§ 29–35, four numbers with `aabb + ccdd`, `aacc + bbdd`, `aadd + bbcc`
all squares: the general formulas of § 30 (`section_30`), the table of § 31, all right
(`section_31`), the shorter solution of § 32 with its three roots (`section_32`,
`section_32_fg`), the direct solution of § 33, where two of the three products are squares only
up to the sign (`section_33`), and its two examples (`section_34`, `section_35`).

**Limits.** None for these sections. Euler leaves open how to find `P`, `R`, `T` in general.
-/

namespace Euler.E773

/-- Both forms are squares. -/
def Solves {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  IsSquare (a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2) ∧ IsSquare (a ^ 2 * y ^ 2 + b ^ 2 * x ^ 2)

/-- The solution of p. 13. -/
@[euler "E773, 13"]
theorem first_solution : Solves (5 : ℤ) 3 7 4 :=
  ⟨⟨37, by norm_num⟩, ⟨29, by norm_num⟩⟩

section Rule

variable {R : Type*} [CommRing R] (m : R)

/-- The number `p` of § 20, cleared of denominators, for `n = m²`. -/
def p : R := -4 * (m ^ 2 + 1) * (m ^ 2 - 2)

/-- The number `r` of § 20, cleared of denominators, for `n = m²`. -/
def r : R := (m ^ 2 - 8) * (m ^ 2 - 2)

/-- The number `q = s` of § 20, cleared of denominators, for `n = m²`. -/
def q : R := 8 - 20 * m ^ 2 - m ^ 4

/-- **Euler's rule** (§ 20) gives a solution for every square `n = m²`. -/
@[euler "E773, 22"]
theorem solution : Solves (2 * r m * q m * m) (p m ^ 2 - q m ^ 2) (r m * m) (p m) := by
  constructor
  · refine ⟨2 * m ^ 2 * (m ^ 2 - 8) * (m ^ 2 - 2) *
      (m ^ 8 + 10 * m ^ 6 + 258 * m ^ 4 - 320 * m ^ 2 + 160), ?_⟩
    unfold p q r
    ring
  · refine ⟨r m * m * (p m ^ 2 + q m ^ 2), ?_⟩
    ring

end Rule

/-- **The printed numbers are not a solution**, though the second form is a square. -/
@[euler "E773, 22"]
theorem printed_false :
    ¬ Solves (23 * 673 : ℤ) (242 * 620) (3 * 23) (2 * 53) ∧
      IsSquare ((23 * 673 : ℤ) ^ 2 * (2 * 53) ^ 2 + (242 * 620) ^ 2 * (3 * 23) ^ 2) := by
  refine ⟨fun h ↦ ?_, ⟨10481974, by norm_num⟩⟩
  obtain ⟨t, ht⟩ := h.1
  have h1 : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  rw [h1] at ht
  have h2 : 15940062 < |t| := by nlinarith [abs_nonneg t]
  have h3 : |t| < 15940063 := by nlinarith [abs_nonneg t]
  omega

/-- The numbers put right, with `p = 52`. -/
@[euler "E773, 22"]
theorem corrected : Solves (15479 : ℤ) 150075 69 104 :=
  ⟨⟨15644301, by norm_num⟩, ⟨10479559, by norm_num⟩⟩

/-- They are those of the rule for `n = 9/4`: the same ratios `a/b` and `x/y`. -/
@[euler "E773, 22"]
theorem corrected_eq_rule :
    (2 * r (3 / 2) * q (3 / 2) * (3 / 2)) / (p (3 / 2) ^ 2 - q (3 / 2) ^ 2) =
        (-15479 / 150075 : ℚ) ∧
      r (3 / 2) * (3 / 2) / p (3 / 2) = (69 / 104 : ℚ) := by
  unfold p q r
  norm_num

/-! ### The reduction and the particular solutions (§§ 3–12) -/

/-- **§ 4, p. 13**: if `pq(pp − qq)/(rs(rr − ss)) = tt/uu`, then `a = u(pp − qq)`, `b = 2rst`,
`x = rst`, `y = pqu` make both forms squares, of `rstu(pp + qq)` and `rst²(rr + ss)`. -/
@[euler "E773, 13"]
theorem section_4 {R : Type*} [CommRing R] {p q r s t u : R}
    (h : p * q * (p ^ 2 - q ^ 2) * u ^ 2 = r * s * (r ^ 2 - s ^ 2) * t ^ 2) :
    (u * (p ^ 2 - q ^ 2)) ^ 2 * (r * s * t) ^ 2 + (2 * r * s * t) ^ 2 * (p * q * u) ^ 2 =
      (r * s * t * u * (p ^ 2 + q ^ 2)) ^ 2 ∧
    (u * (p ^ 2 - q ^ 2)) ^ 2 * (p * q * u) ^ 2 + (2 * r * s * t) ^ 2 * (r * s * t) ^ 2 =
      (r * s * t ^ 2 * (r ^ 2 + s ^ 2)) ^ 2 := by
  refine ⟨by ring, ?_⟩
  have e : u * (p ^ 2 - q ^ 2) * (p * q * u) = r * s * (r ^ 2 - s ^ 2) * t ^ 2 := by
    linear_combination h
  calc (u * (p ^ 2 - q ^ 2)) ^ 2 * (p * q * u) ^ 2 + (2 * r * s * t) ^ 2 * (r * s * t) ^ 2
      = (u * (p ^ 2 - q ^ 2) * (p * q * u)) ^ 2 + (2 * r * s * t) ^ 2 * (r * s * t) ^ 2 := by ring
    _ = _ := by rw [e]; ring

/-- **§§ 5–7, pp. 14–15**: the solutions drawn from the table, `7, 4, 5, 3`; `8, 3, 14, 5`, with
the squares of `113` and `58`, printed `38`; and `24, 11, 5, 2`, with those of `122` and `73`. -/
@[euler "E773, 14"]
theorem sections_5_to_7 :
    7 ^ 2 * 5 ^ 2 + 4 ^ 2 * 3 ^ 2 = (37 : ℤ) ^ 2 ∧ 7 ^ 2 * 3 ^ 2 + 4 ^ 2 * 5 ^ 2 = (29 : ℤ) ^ 2 ∧
    8 ^ 2 * 14 ^ 2 + 3 ^ 2 * 5 ^ 2 = (113 : ℤ) ^ 2 ∧ 8 ^ 2 * 5 ^ 2 + 3 ^ 2 * 14 ^ 2 = (58 : ℤ) ^ 2 ∧
    8 ^ 2 * 5 ^ 2 + 3 ^ 2 * 14 ^ 2 ≠ (38 : ℤ) ^ 2 ∧
    24 ^ 2 * 5 ^ 2 + 11 ^ 2 * 2 ^ 2 = (122 : ℤ) ^ 2 ∧
    24 ^ 2 * 2 ^ 2 + 11 ^ 2 * 5 ^ 2 = (73 : ℤ) ^ 2 := by
  norm_num

/-- **§ 9, p. 15**, the first particular solution: `a = 3tu`, `b = 2(uu − tt)`, `x = t(2uu + tt)`,
`y = u(uu + 2tt)`, with `z = u(2u⁴ + 2ttuu + 5t⁴)`, where the page prints `− 5t⁴`, and
`v = t(2t⁴ + 2ttuu + 5u⁴)`. -/
@[euler "E773, 15"]
theorem section_9 {R : Type*} [CommRing R] (t u : R) :
    (3 * t * u) ^ 2 * (t * (2 * u ^ 2 + t ^ 2)) ^ 2 +
        (2 * (u ^ 2 - t ^ 2)) ^ 2 * (u * (u ^ 2 + 2 * t ^ 2)) ^ 2 =
      (u * (2 * u ^ 4 + 2 * t ^ 2 * u ^ 2 + 5 * t ^ 4)) ^ 2 ∧
    (3 * t * u) ^ 2 * (u * (u ^ 2 + 2 * t ^ 2)) ^ 2 +
        (2 * (u ^ 2 - t ^ 2)) ^ 2 * (t * (2 * u ^ 2 + t ^ 2)) ^ 2 =
      (t * (2 * t ^ 4 + 2 * t ^ 2 * u ^ 2 + 5 * u ^ 4)) ^ 2 :=
  ⟨by ring, by ring⟩

/-- **§ 9**: with `− 5t⁴`, as printed, `z` is wrong, for `u = 2` and `t = 1`. -/
@[euler "E773, 15"]
theorem section_9_printed :
    (3 * 1 * 2) ^ 2 * (1 * (2 * 2 ^ 2 + 1 ^ 2)) ^ 2 + (2 * (2 ^ 2 - 1 ^ 2)) ^ 2 *
      (2 * (2 ^ 2 + 2 * 1 ^ 2)) ^ 2 ≠
      ((2 : ℤ) * (2 * 2 ^ 4 + 2 * 1 ^ 2 * 2 ^ 2 - 5 * 1 ^ 4)) ^ 2 := by
  norm_num

/-- **§ 11, p. 16**, the second particular solution, with `−tt` for `tt`. -/
@[euler "E773, 16"]
theorem section_11 {R : Type*} [CommRing R] (t u : R) :
    (3 * t * u) ^ 2 * (t * (2 * u ^ 2 - t ^ 2)) ^ 2 +
        (2 * (u ^ 2 + t ^ 2)) ^ 2 * (u * (u ^ 2 - 2 * t ^ 2)) ^ 2 =
      (u * (2 * u ^ 4 - 2 * t ^ 2 * u ^ 2 + 5 * t ^ 4)) ^ 2 ∧
    (3 * t * u) ^ 2 * (u * (u ^ 2 - 2 * t ^ 2)) ^ 2 +
        (2 * (u ^ 2 + t ^ 2)) ^ 2 * (t * (2 * u ^ 2 - t ^ 2)) ^ 2 =
      (t * (2 * t ^ 4 - 2 * t ^ 2 * u ^ 2 + 5 * u ^ 4)) ^ 2 :=
  ⟨by ring, by ring⟩

/-- A column of the tables: `u, t, a, b, x, y, z, v`. `a : b` and `x : y` are those of the
formulas, up to the sign, and both forms are the squares of `z` and `v`. -/
def Column (sg : ℤ) (c : List ℤ) : Bool :=
  match c with
  | [u, t, a, b, x, y, z, v] =>
    (a * (2 * (u ^ 2 - sg * t ^ 2))) ^ 2 == (b * (3 * t * u)) ^ 2 &&
    (x * (u * (u ^ 2 + 2 * sg * t ^ 2))) ^ 2 == (y * (t * (2 * u ^ 2 + sg * t ^ 2))) ^ 2 &&
    a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 == z ^ 2 && a ^ 2 * y ^ 2 + b ^ 2 * x ^ 2 == v ^ 2
  | _ => false

/-- **§ 10, p. 16**: the eleven columns of the first table are right. -/
@[euler "E773, 16"]
theorem table_10 : [[2, 1, 1, 1, 3, 4, 5, 5], [3, 1, 9, 16, 19, 33, 555, 425],
    [3, 2, 9, 5, 44, 51, 471, 509], [4, 1, 2, 5, 11, 24, 122, 73],
    [4, 3, 18, 7, 123, 136, 2410, 2595], [5, 1, 5, 16, 17, 45, 725, 353],
    [5, 2, 5, 7, 36, 55, 425, 373], [5, 3, 45, 32, 177, 215, 10525, 11211],
    [5, 4, 10, 3, 88, 95, 925, 986], [6, 1, 9, 35, 73, 228, 8007, 3277],
    [6, 5, 45, 11, 485, 516, 22551, 23825]].all (Column 1) = true := by
  decide +kernel

/-- **§ 12, p. 17**: the ten columns of the second table are right. -/
@[euler "E773, 17"]
theorem table_12 : [[1, 1, 3, 4, 1, 1, 5, 5], [2, 1, 3, 5, 7, 4, 29, 37],
    [3, 1, 9, 20, 17, 21, 447, 389], [3, 2, 9, 13, 28, 3, 255, 365],
    [4, 1, 6, 17, 31, 56, 970, 625], [4, 3, 18, 25, 69, 8, 1258, 1731],
    [5, 1, 15, 52, 49, 115, 6025, 3077], [5, 3, 45, 68, 123, 35, 6025, 8511],
    [5, 4, 30, 41, 136, 35, 4325, 5674], [6, 1, 9, 37, 71, 204, 7575, 3205]].all
      (Column (-1)) = true := by
  decide +kernel

/-- **§ 13, p. 18**, the third particular solution: `a = (t − u)(t + 3u)`, `b = 2(tt + 3uu)`,
`x = (t + u)(t − 3u)`, `y = 4tu`, with `z = (tt + 3uu)² + 16ttuu` and
`v = 2tt(t − u)² + 2uu(t + 3u)²`. -/
@[euler "E773, 18"]
theorem section_13 {R : Type*} [CommRing R] (t u : R) :
    ((t - u) * (t + 3 * u)) ^ 2 * ((t + u) * (t - 3 * u)) ^ 2 +
        (2 * (t ^ 2 + 3 * u ^ 2)) ^ 2 * (4 * t * u) ^ 2 =
      ((t ^ 2 + 3 * u ^ 2) ^ 2 + 16 * t ^ 2 * u ^ 2) ^ 2 ∧
    ((t - u) * (t + 3 * u)) ^ 2 * (4 * t * u) ^ 2 +
        (2 * (t ^ 2 + 3 * u ^ 2)) ^ 2 * ((t + u) * (t - 3 * u)) ^ 2 =
      (2 * t ^ 2 * (t - u) ^ 2 + 2 * u ^ 2 * (t + 3 * u) ^ 2) ^ 2 :=
  ⟨by ring, by ring⟩

/-- A column of the third table: `t, u, a, b, x, y, z, v`, the numbers of the formulas up to the
sign, and both forms the squares of `z` and `v`. -/
def Column13 (c : List ℤ) : Bool :=
  match c with
  | [t, u, a, b, x, y, z, v] =>
    a ^ 2 == ((t - u) * (t + 3 * u)) ^ 2 && b == 2 * (t ^ 2 + 3 * u ^ 2) &&
    x ^ 2 == ((t + u) * (t - 3 * u)) ^ 2 && y == 4 * t * u &&
    a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 == z ^ 2 && a ^ 2 * y ^ 2 + b ^ 2 * x ^ 2 == v ^ 2
  | _ => false

/-- **§ 13, p. 18**: the table of the third solution, with `2969`, `386` and `5426` for the
printed `2919`, `368` and `6426`, which are not the roots. -/
@[euler "E773, 18"]
theorem table_13 : [[2, 1, 5, 14, 3, 8, 113, 58], [1, 2, 7, 26, 15, 8, 233, 394],
    [4, 1, 21, 38, 5, 16, 617, 386], [1, 4, 39, 98, 55, 16, 2657, 5426],
    [4, 3, 13, 86, 35, 48, 4153, 3074], [5, 2, 33, 74, 7, 40, 2969, 1418],
    [2, 5, 51, 158, 91, 40, 7841, 14522], [5, 4, 17, 146, 63, 80, 11729, 9298],
    [4, 5, 19, 182, 99, 80, 14681, 18082]].all Column13 = true ∧
    33 ^ 2 * 7 ^ 2 + 74 ^ 2 * 40 ^ 2 ≠ (2919 : ℤ) ^ 2 ∧
    21 ^ 2 * 16 ^ 2 + 38 ^ 2 * 5 ^ 2 ≠ (368 : ℤ) ^ 2 ∧
    39 ^ 2 * 16 ^ 2 + 98 ^ 2 * 55 ^ 2 ≠ (6426 : ℤ) ^ 2 := by
  refine ⟨by decide +kernel, by norm_num, by norm_num, by norm_num⟩

/-! ### The general solution (§§ 15–19) -/

section General

variable {K : Type*} [Field K]

/-- **§ 16, p. 19**: the equation between `v` and `z`. -/
def Rel (n v z : K) : Prop := (n + 2 * z) * v ^ 2 - z * (2 * n + z) * v + n * (z ^ 2 - 1) = 0

/-- **§§ 15–16**: `(v³ − n)/(v − n) = (v − z)²` is the equation of § 16; the terms ordered by `z`
give `(n − v)zz − 2v(n − v)z − n(1 − vv) = 0`. -/
@[euler "E773, 19"]
theorem section_16 {n v z : K} (hv : v - n ≠ 0) :
    ((v ^ 3 - n) / (v - n) = (v - z) ^ 2 ↔ Rel n v z) ∧
    (Rel n v z ↔ (n - v) * z ^ 2 - 2 * v * (n - v) * z - n * (1 - v ^ 2) = 0) := by
  constructor
  · rw [div_eq_iff hv, Rel]
    constructor <;> intro h <;> linear_combination h
  · rw [Rel]
    constructor <;> intro h <;> linear_combination h

/-- **§ 16**: `z′ = 2v − z`. -/
@[euler "E773, 20"]
theorem rel_nextZ {n v z : K} (h : Rel n v z) : Rel n v (2 * v - z) := by
  unfold Rel at *
  linear_combination h

/-- **§ 16**: `v′ = z(z + 2n)/(2z + n) − v`. -/
@[euler "E773, 20"]
theorem rel_nextV {n v z : K} (h : Rel n v z) (hz : 2 * z + n ≠ 0) :
    Rel n (z * (z + 2 * n) / (2 * z + n) - v) z := by
  unfold Rel at *
  set s := z * (z + 2 * n) / (2 * z + n)
  have hs : s * (2 * z + n) = z * (z + 2 * n) := div_mul_cancel₀ _ hz
  linear_combination h + (s - 2 * v) * hs

/-- **§ 17, p. 20**: the five primitive cases. -/
@[euler "E773, 20"]
theorem section_17 [CharZero K] {n : K} (hn : n ≠ 0) :
    Rel n 0 1 ∧ Rel n 0 (-1) ∧ Rel n 1 0 ∧ Rel n (-1) 0 ∧
      Rel n ((4 - n ^ 2) / (3 * n)) (-(n / 2)) := by
  unfold Rel
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  field_simp
  ring

/-- **§ 18, p. 21**, Case I, from `v = 0`, `z = 1`: `v = (1 + 2n)/(2 + n)`, `z = 3n/(2 + n)`,
`v = 4(nn + n − 2)/(nn + 10n + 16) = 4(n − 1)/(n + 8)`, `z = (5nn − 16n − 16)/(nn + 10n + 16)`. -/
@[euler "E773, 21"]
theorem section_18 [CharZero K] {n : K} (hn : n ≠ 0) (h2 : n + 2 ≠ 0) (h8 : n + 8 ≠ 0) :
    1 * (1 + 2 * n) / (2 * 1 + n) - 0 = (1 + 2 * n) / (2 + n) ∧
    2 * ((1 + 2 * n) / (2 + n)) - 1 = 3 * n / (2 + n) ∧
    3 * n / (2 + n) * (3 * n / (2 + n) + 2 * n) / (2 * (3 * n / (2 + n)) + n) -
        (1 + 2 * n) / (2 + n) = 4 * (n ^ 2 + n - 2) / (n ^ 2 + 10 * n + 16) ∧
    4 * (n ^ 2 + n - 2) / (n ^ 2 + 10 * n + 16) = 4 * (n - 1) / (n + 8) ∧
    2 * (4 * (n - 1) / (n + 8)) - 3 * n / (2 + n) =
      (5 * n ^ 2 - 16 * n - 16) / (n ^ 2 + 10 * n + 16) := by
  have h2' : 2 + n ≠ 0 := by rwa [add_comm]
  have h16 : n ^ 2 + 10 * n + 16 ≠ 0 := by
    rw [show n ^ 2 + 10 * n + 16 = (n + 2) * (n + 8) by ring]; exact mul_ne_zero h2 h8
  have e3 : 2 * (3 * n / (2 + n)) + n = n * (n + 8) / (2 + n) := by field_simp; ring
  refine ⟨by field_simp; ring, by field_simp; ring, ?_, ?_, ?_⟩
  · rw [e3, show n ^ 2 + 10 * n + 16 = (n + 2) * (n + 8) by ring]
    field_simp
    ring
  · rw [div_eq_div_iff h16 h8]; ring
  · rw [show n ^ 2 + 10 * n + 16 = (n + 2) * (n + 8) by ring]
    field_simp
    ring

/-- **§ 19, pp. 21–22**, Case II, from `v = 0`, `z = −1`: `v = (1 − 2n)/(n − 2)`,
`z = −3n/(n − 2)`, `v = −4(n + 1)/(n − 8)`. -/
@[euler "E773, 21"]
theorem section_19 [CharZero K] {n : K} (hn : n ≠ 0) (h2 : n - 2 ≠ 0) (h8 : n - 8 ≠ 0) :
    -1 * (-1 + 2 * n) / (2 * -1 + n) - 0 = (1 - 2 * n) / (n - 2) ∧
    2 * ((1 - 2 * n) / (n - 2)) - -1 = -(3 * n) / (n - 2) ∧
    -(3 * n) / (n - 2) * (-(3 * n) / (n - 2) + 2 * n) / (2 * (-(3 * n) / (n - 2)) + n) -
        (1 - 2 * n) / (n - 2) = -(4 * (n + 1)) / (n - 8) := by
  have e3 : 2 * (-(3 * n) / (n - 2)) + n = n * (n - 8) / (n - 2) := by field_simp; ring
  refine ⟨?_, by field_simp; ring, ?_⟩
  · rw [show (2 : K) * -1 + n = n - 2 by ring]
    field_simp
    ring
  rw [e3]
  field_simp
  ring

/-- **§ 21, p. 22**, Case III, from `z = 0`, `v = 1`: `z = 2`, `v = 3n/(n + 4)`,
`z = 4(n − 2)/(n + 4)`, `v = (5nn − 24n + 16)/(nn + 12n − 16)`. -/
@[euler "E773, 22"]
theorem section_21 [CharZero K] {n : K} (h4 : n + 4 ≠ 0) (h16 : n ^ 2 + 12 * n - 16 ≠ 0) :
    2 * 1 - 0 = (2 : K) ∧
    2 * (2 + 2 * n) / (2 * 2 + n) - 1 = 3 * n / (n + 4) ∧
    2 * (3 * n / (n + 4)) - 2 = 4 * (n - 2) / (n + 4) ∧
    4 * (n - 2) / (n + 4) * (4 * (n - 2) / (n + 4) + 2 * n) / (2 * (4 * (n - 2) / (n + 4)) + n) -
        3 * n / (n + 4) = (5 * n ^ 2 - 24 * n + 16) / (n ^ 2 + 12 * n - 16) := by
  have h4' : 2 * 2 + n ≠ 0 := by rwa [show (2 : K) * 2 + n = n + 4 by ring]
  have e : 2 * (4 * (n - 2) / (n + 4)) + n = (n ^ 2 + 12 * n - 16) / (n + 4) := by
    field_simp; ring
  refine ⟨by ring, ?_, by field_simp; ring, ?_⟩
  · rw [show (2 : K) * 2 + n = n + 4 by ring]; field_simp; ring
  · rw [e, eq_div_iff h16]
    generalize hw : n ^ 2 + 12 * n - 16 = w at h16 ⊢
    field_simp
    rw [← hw]
    ring

/-- **§ 22, p. 23**, Case IV, from `z = 0`, `v = −1`: `z = −2`, `v = −3n/(n − 4)`,
`z = −4(n + 2)/(n − 4)`, `v = −(5nn + 24n + 16)/(nn − 12n − 16)`. -/
@[euler "E773, 23"]
theorem section_22 [CharZero K] {n : K} (h4 : n - 4 ≠ 0) (h16 : n ^ 2 - 12 * n - 16 ≠ 0) :
    2 * -1 - 0 = (-2 : K) ∧
    -2 * (-2 + 2 * n) / (2 * -2 + n) - -1 = -(3 * n) / (n - 4) ∧
    2 * (-(3 * n) / (n - 4)) - -2 = -(4 * (n + 2)) / (n - 4) ∧
    -(4 * (n + 2)) / (n - 4) * (-(4 * (n + 2)) / (n - 4) + 2 * n) /
        (2 * (-(4 * (n + 2)) / (n - 4)) + n) - -(3 * n) / (n - 4) =
      -(5 * n ^ 2 + 24 * n + 16) / (n ^ 2 - 12 * n - 16) := by
  have e : 2 * (-(4 * (n + 2)) / (n - 4)) + n = (n ^ 2 - 12 * n - 16) / (n - 4) := by
    field_simp; ring
  refine ⟨by ring, ?_, by field_simp; ring, ?_⟩
  · rw [show (2 : K) * -2 + n = n - 4 by ring]; field_simp; ring
  · rw [e, eq_div_iff h16]
    generalize hw : n ^ 2 - 12 * n - 16 = w at h16 ⊢
    field_simp
    rw [← hw]
    ring

/-- **§ 23, p. 23**, Case V, from `v = ∞`, `z = −n/2`: `v = (4 − nn)/(3n)`, `z = (16 − nn)/(6n)`,
`v = n(64 − nn)/(8(nn + 8))`. -/
@[euler "E773, 23"]
theorem section_23 [CharZero K] {n : K} (hn : n ≠ 0) (h8 : n ^ 2 + 8 ≠ 0) :
    2 * ((4 - n ^ 2) / (3 * n)) - -(n / 2) = (16 - n ^ 2) / (6 * n) ∧
    (16 - n ^ 2) / (6 * n) * ((16 - n ^ 2) / (6 * n) + 2 * n) / (2 * ((16 - n ^ 2) / (6 * n)) + n) -
        (4 - n ^ 2) / (3 * n) = n * (64 - n ^ 2) / (8 * (n ^ 2 + 8)) := by
  have e : 2 * ((16 - n ^ 2) / (6 * n)) + n = 2 * (n ^ 2 + 8) / (3 * n) := by
    field_simp; ring
  refine ⟨by field_simp; ring, ?_⟩
  rw [e]
  field_simp
  ring

/-- **§§ 21–23**: the numbers `p`, `q = s`, `r` of Cases III and V satisfy the equation of § 4,
`pq(pp − qq)uu = rs(rr − ss)tt`; those of Case IV, `p = 3tt`, `q = s = tt + 8uu`, `r = tt − 4uu`,
satisfy it with `−tt` for `tt`, as Case IV is Case III with `n` negative. -/
@[euler "E773, 22"]
theorem sections_21_to_23_pqr {R : Type*} [CommRing R] (t u : R) :
    3 * t ^ 2 * (t ^ 2 - 8 * u ^ 2) * ((3 * t ^ 2) ^ 2 - (t ^ 2 - 8 * u ^ 2) ^ 2) * u ^ 2 =
      (t ^ 2 + 4 * u ^ 2) * (t ^ 2 - 8 * u ^ 2) *
        ((t ^ 2 + 4 * u ^ 2) ^ 2 - (t ^ 2 - 8 * u ^ 2) ^ 2) * t ^ 2 ∧
    3 * t ^ 2 * (t ^ 2 + 8 * u ^ 2) * ((3 * t ^ 2) ^ 2 - (t ^ 2 + 8 * u ^ 2) ^ 2) * u ^ 2 =
      -(t ^ 2 - 4 * u ^ 2) * (t ^ 2 + 8 * u ^ 2) *
        ((t ^ 2 - 4 * u ^ 2) ^ 2 - (t ^ 2 + 8 * u ^ 2) ^ 2) * t ^ 2 ∧
    (8 * u ^ 4 - 2 * t ^ 4) * (8 * u ^ 4 + t ^ 4) *
        ((8 * u ^ 4 - 2 * t ^ 4) ^ 2 - (8 * u ^ 4 + t ^ 4) ^ 2) * u ^ 2 =
      6 * t ^ 2 * u ^ 2 * (8 * u ^ 4 + t ^ 4) *
        ((6 * t ^ 2 * u ^ 2) ^ 2 - (8 * u ^ 4 + t ^ 4) ^ 2) * t ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **§§ 21–23**: the solutions of Cases III, IV and V, for every `t` and `u`:
`a = t(tt − 2uu)`, `b = u(2tt − uu)`, `x = 2(tt + uu)`, `y = 3tu`; the same with `−uu` for `uu`;
and `a = 4u(8u⁴ + t⁴)`, `b = t(16u⁴ − t⁴)`, `x = 6t³u`, `y = 8u⁴ − 2t⁴`. -/
@[euler "E773, 23"]
theorem sections_21_to_23 {R : Type*} [CommRing R] (t u : R) :
    Solves (t * (t ^ 2 - 2 * u ^ 2)) (u * (2 * t ^ 2 - u ^ 2)) (2 * (t ^ 2 + u ^ 2)) (3 * t * u) ∧
    Solves (t * (t ^ 2 + 2 * u ^ 2)) (u * (2 * t ^ 2 + u ^ 2)) (2 * (t ^ 2 - u ^ 2)) (3 * t * u) ∧
    Solves (4 * u * (8 * u ^ 4 + t ^ 4)) (t * (16 * u ^ 4 - t ^ 4)) (6 * t ^ 3 * u)
      (8 * u ^ 4 - 2 * t ^ 4) := by
  refine ⟨⟨⟨t * (2 * t ^ 4 - 2 * t ^ 2 * u ^ 2 + 5 * u ^ 4), by ring⟩,
      ⟨u * (5 * t ^ 4 - 2 * t ^ 2 * u ^ 2 + 2 * u ^ 4), by ring⟩⟩,
    ⟨⟨t * (2 * t ^ 4 + 2 * t ^ 2 * u ^ 2 + 5 * u ^ 4), by ring⟩,
      ⟨u * (5 * t ^ 4 + 2 * t ^ 2 * u ^ 2 + 2 * u ^ 4), by ring⟩⟩,
    ⟨⟨2 * t * (t ^ 8 + 52 * t ^ 4 * u ^ 4 + 64 * u ^ 8), by ring⟩,
      ⟨2 * u * (5 * t ^ 8 - 16 * t ^ 4 * u ^ 4 + 128 * u ^ 8), by ring⟩⟩⟩

/-- A column `t, u, a, b, x, y` of the table of § 23 agrees with Case V up to a factor and a sign:
`a : b` and `x : y` are those of the formulas. -/
def Column23 (c : List ℤ) : Bool :=
  match c with
  | [t, u, a, b, x, y] =>
    (4 * u * (8 * u ^ 4 + t ^ 4) * b) ^ 2 == (t * (16 * u ^ 4 - t ^ 4) * a) ^ 2 &&
      (6 * t ^ 3 * u * y) ^ 2 == ((8 * u ^ 4 - 2 * t ^ 4) * x) ^ 2
  | _ => false

/-- **§ 23, p. 24**: the seven columns of the table are right. -/
@[euler "E773, 24"]
theorem table_23 : [[1, 1, 12, 5, 1, 1], [2, 1, 1, 0, 2, 1], [3, 1, 4 * 89, 3 * 5 * 13, 81, 7 * 11],
    [3, 2, 8 * 11 * 19, 3 * 7 * 25, 2 * 81, 17], [1, 3, 11 * 12 * 59, 5 * 7 * 37, 9, 17 * 19],
    [1, 2, 8 * 43, 5 * 17, 2, 21], [2, 3, 3 * 83, 2 * 5 * 8, 3 * 6, 7 * 11]].all Column23 := by
  decide +kernel

/-! ### Examples for given squares `n` (§§ 24–28) -/

/-- The chain of § 16 from `(v, z)`: `z′ = 2v − z`, then `v′ = z′(z′ + 2n)/(2z′ + n) − v`, and
so on, `k` times. -/
def steps (n : ℚ) : ℕ → ℚ → ℚ → List ℚ
  | 0, _, _ => []
  | k + 1, v, z =>
    let z' := 2 * v - z
    let v' := z' * (z' + 2 * n) / (2 * z' + n) - v
    z' :: v' :: steps n k v' z'

/-- The same, beginning with `v′`. -/
def stepsV (n : ℚ) : ℕ → ℚ → ℚ → List ℚ
  | 0, _, _ => []
  | k + 1, v, z =>
    let v' := z * (z + 2 * n) / (2 * z + n) - v
    let z' := 2 * v' - z
    v' :: z' :: stepsV n k v' z'

/-- **§ 25, pp. 24–25**: for `n = 4`, from `v = ∞`, `z = −2` and `v = −1`, the table of values,
all right. -/
@[euler "E773, 25"]
theorem section_25 : steps 4 12 (-1) (-2) = [0, 1, 2, 3 / 2, 1, 0, -1, -7 / 2, -6, 5, 16, 17 / 3,
    -14 / 3, -11 / 4, -5 / 6, 4 / 21, 17 / 14, 31 / 20, 66 / 35, 101 / 119, -16 / 85, -69 / 55,
    -434 / 187, 741 / 34] := by
  decide +kernel

/-- **§ 26, pp. 25–26**: from `v = 4/21`, `z = −5/6`, `v − z = 43/42` (printed `z − v`), so
`p = 8`, `q = s = 43`, `r = 42`; then `a : b = 4rs : (pp − qq)` is `8·43 : 5·17` up to the sign,
`x : y = 2rs : pq = 21 : 2`, and the two forms are the squares of `7226` and `1913`. -/
@[euler "E773, 25"]
theorem section_26 :
    (4 / 21 : ℚ) - -5 / 6 = 43 / 42 ∧ (-5 / 6 : ℚ) - 4 / 21 ≠ 43 / 42 ∧
    (4 * 42 * 43 : ℚ) / (8 ^ 2 - 43 ^ 2) = -(8 * 43) / (5 * 17) ∧
    (2 * 42 * 43 : ℚ) / (8 * 43) = 21 / 2 ∧
    (8 * 43 : ℤ) ^ 2 * 21 ^ 2 + (5 * 17) ^ 2 * 2 ^ 2 = 7226 ^ 2 ∧
    (8 * 43 : ℤ) ^ 2 * 2 ^ 2 + (5 * 17) ^ 2 * 21 ^ 2 = 1913 ^ 2 ∧
    (7226 : ℤ) = 2 * (43 ^ 2 + 42 ^ 2) := by
  norm_num

/-- **§ 27, p. 26**: for `n = 1/4`, the five columns. Column II ends with `187/(7·31)`, printed
`87/(7·31)`; column III with `−6969/(16·43)`, printed without the sign. -/
@[euler "E773, 26"]
theorem section_27 :
    stepsV (1 / 4) 2 0 1 = [2 / 3, 1 / 3, -4 / 11, -35 / 33] ∧
    stepsV (1 / 4) 2 0 (-1) = [-2 / 7, 3 / 7, 20 / 31, 187 / (7 * 31)] ∧
    (steps (1 / 4) 2 (21 / 4) (-1 / 8)).take 3 = [85 / 8, 341 / (32 * 43), -6969 / (16 * 43)] ∧
    steps (1 / 4) 2 1 0 = [2, 3 / 17, -28 / 17, -55 / 69] ∧
    steps (1 / 4) 2 (-1) 0 = [-2, 1 / 5, 12 / 5, 119 / 101] ∧
    (4 - (1 / 4 : ℚ) ^ 2) / (3 * (1 / 4)) = 21 / 4 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by norm_num⟩

/-- **§ 28, pp. 26–27**: for `n = 1` the equation has the factor `v − 1`, so with `v = 1` any `z`
will do. -/
@[euler "E773, 27"]
theorem section_28 (v z : K) :
    (1 + 2 * z) * v ^ 2 - z * (2 + z) * v + z ^ 2 - 1 = (v - 1) * ((1 + 2 * z) * v - z ^ 2 + 1) ∧
      Rel 1 1 z := by
  refine ⟨by ring, ?_⟩
  unfold Rel
  ring

/-! ### The problem of the four squares (§§ 29–35) -/

/-- **§ 29, p. 27**: the problem: `aabb + ccdd`, `aacc + bbdd` and `aadd + bbcc` all squares. -/
def Solves4 {R : Type*} [CommRing R] (a b c d : R) : Prop :=
  IsSquare (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) ∧ IsSquare (a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2) ∧
    IsSquare (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2)

/-- **§ 30, pp. 27–28**: `a = 4tu`, `b = 2(tt + 3uu)`, `c = (t − u)(t + 3u)`, `d = (t + u)(t − 3u)`
solve the problem for every `t` and `u`. -/
@[euler "E773, 28"]
theorem section_30 {R : Type*} [CommRing R] (t u : R) :
    Solves4 (4 * t * u) (2 * (t ^ 2 + 3 * u ^ 2)) ((t - u) * (t + 3 * u))
      ((t + u) * (t - 3 * u)) :=
  ⟨⟨t ^ 4 + 22 * t ^ 2 * u ^ 2 + 9 * u ^ 4, by ring⟩,
    ⟨2 * (t ^ 4 - 2 * t ^ 3 * u + 2 * t ^ 2 * u ^ 2 + 6 * t * u ^ 3 + 9 * u ^ 4), by ring⟩,
    ⟨2 * (t ^ 4 + 2 * t ^ 3 * u + 2 * t ^ 2 * u ^ 2 - 6 * t * u ^ 3 + 9 * u ^ 4), by ring⟩⟩

/-- A column `t, u, a, b, c, d` of the table of § 31 agrees with § 30, up to the signs of `c`
and `d`. -/
def Column31 (col : List ℤ) : Bool :=
  match col with
  | [t, u, a, b, c, d] =>
    a == 4 * t * u && b == 2 * (t ^ 2 + 3 * u ^ 2) && c ^ 2 == ((t - u) * (t + 3 * u)) ^ 2 &&
      d ^ 2 == ((t + u) * (t - 3 * u)) ^ 2
  | _ => false

/-- **§ 31, p. 28**: the simplest case `t = 2`, `u = 1` gives `8, 14, 5, 3`, and the nine columns
of the table are right. -/
@[euler "E773, 28"]
theorem section_31 : [[2, 1, 8, 14, 5, 3], [1, 2, 8, 26, 7, 15], [4, 1, 16, 38, 21, 5],
    [1, 4, 16, 98, 39, 55], [4, 3, 48, 86, 13, 35], [5, 2, 40, 74, 33, 7],
    [2, 5, 40, 158, 51, 91], [5, 4, 80, 146, 17, 63], [4, 5, 80, 182, 19, 99]].all Column31 := by
  decide +kernel

/-- **§ 32, p. 28**: if `ff + 3gg = hh`, as for `f = tt − 3uu`, `g = 2tu`, `h = tt + 3uu`, then
`a = 2g`, `b = 2h`, `c = f + g`, `d = f − g` solve the problem, with the roots `ff + 7gg`,
`2(ff − fg + 2gg)` and `2(ff + fg + 2gg)`; and `c − d = a`. -/
@[euler "E773, 28"]
theorem section_32 {R : Type*} [CommRing R] {f g h : R} (hh : f ^ 2 + 3 * g ^ 2 = h ^ 2) :
    (2 * g) ^ 2 * (2 * h) ^ 2 + (f + g) ^ 2 * (f - g) ^ 2 = (f ^ 2 + 7 * g ^ 2) ^ 2 ∧
    (2 * g) ^ 2 * (f + g) ^ 2 + (2 * h) ^ 2 * (f - g) ^ 2 =
      (2 * (f ^ 2 - f * g + 2 * g ^ 2)) ^ 2 ∧
    (2 * g) ^ 2 * (f - g) ^ 2 + (2 * h) ^ 2 * (f + g) ^ 2 =
      (2 * (f ^ 2 + f * g + 2 * g ^ 2)) ^ 2 ∧
    (f + g) - (f - g) = 2 * g := by
  refine ⟨by linear_combination -(16 * g ^ 2) * hh, by linear_combination -(4 * (f - g) ^ 2) * hh,
    by linear_combination -(4 * (f + g) ^ 2) * hh, by ring⟩

/-- **§ 32**: `f = tt − 3uu`, `g = 2tu` give `ff + 3gg = (tt + 3uu)²`. -/
theorem section_32_fg {R : Type*} [CommRing R] (t u : R) :
    (t ^ 2 - 3 * u ^ 2) ^ 2 + 3 * (2 * t * u) ^ 2 = (t ^ 2 + 3 * u ^ 2) ^ 2 := by ring

/-- `(pp − qq)/(2pq)`, the form of `P`, `R` and `T` in § 33. -/
def tangentForm {K : Type*} [Field K] (p q : K) : K := (p ^ 2 - q ^ 2) / (2 * p * q)

/-- **§ 33, p. 29**: with `p = 4fg`, `q = s = u = ff + 3gg`, `r = ff + 2fg − 3gg`,
`t = ff − 2fg − 3gg`, the products of `P`, `R`, `T` two by two are squares, those of `PR` and `RT`
up to the sign, which does not matter since only `PP`, `RR`, `TT` enter the problem. -/
@[euler "E773, 29"]
theorem section_33 [CharZero K] {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) (hq : f ^ 2 + 3 * g ^ 2 ≠ 0)
    (hr : f ^ 2 + 2 * f * g - 3 * g ^ 2 ≠ 0) (ht : f ^ 2 - 2 * f * g - 3 * g ^ 2 ≠ 0) :
    let q := f ^ 2 + 3 * g ^ 2
    let P := tangentForm (4 * f * g) q
    let R := tangentForm (f ^ 2 + 2 * f * g - 3 * g ^ 2) q
    let T := tangentForm (f ^ 2 - 2 * f * g - 3 * g ^ 2) q
    P * R = -((f - 3 * g) * (f + g) / (2 * q)) ^ 2 ∧
      P * T = ((f - g) * (f + 3 * g) / (2 * q)) ^ 2 ∧ R * T = -(2 * f * g / q) ^ 2 := by
  intro q P R T
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hp : 2 * (4 * f * g) * q ≠ 0 := by simp [hf, hg, hq, q]
  have hr' : 2 * (f ^ 2 + 2 * f * g - 3 * g ^ 2) * q ≠ 0 := by simp [hr, hq, q]
  have ht' : 2 * (f ^ 2 - 2 * f * g - 3 * g ^ 2) * q ≠ 0 := by simp [ht, hq, q]
  simp only [P, R, T, tangentForm]
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_mul_div_comm, div_pow] <;> (try rw [← neg_div]) <;>
    first
    | rw [div_eq_div_iff (mul_ne_zero hp hr') (pow_ne_zero 2 (mul_ne_zero h2 hq))]
    | rw [div_eq_div_iff (mul_ne_zero hp ht') (pow_ne_zero 2 (mul_ne_zero h2 hq))]
    | rw [div_eq_div_iff (mul_ne_zero hr' ht') (pow_ne_zero 2 hq)]
  all_goals simp only [q]; ring

/-- **§ 34, p. 29**, Example 1: `p, q = 6, 1`, `r, s = 5, 2`, `t, u = 8, 7` give `P = 35/12`,
`R = 21/20`, `T = 15/112`, `√PR = 7/4`, `√PT = 5/8`, `√RT = 3/8`, so `8, 3, 5, 14`, a solution. -/
@[euler "E773, 29"]
theorem section_34 :
    tangentForm (6 : ℚ) 1 = 35 / 12 ∧ tangentForm (5 : ℚ) 2 = 21 / 20 ∧
    tangentForm (8 : ℚ) 7 = 15 / 112 ∧
    (35 / 12 : ℚ) * (21 / 20) = (7 / 4) ^ 2 ∧ (35 / 12 : ℚ) * (15 / 112) = (5 / 8) ^ 2 ∧
    (21 / 20 : ℚ) * (15 / 112) = (3 / 8) ^ 2 ∧ Solves4 (8 : ℤ) 3 5 14 := by
  refine ⟨by norm_num [tangentForm], by norm_num [tangentForm], by norm_num [tangentForm],
    by norm_num, by norm_num, by norm_num, ⟨74, by norm_num⟩, ⟨58, by norm_num⟩,
    ⟨113, by norm_num⟩⟩

/-- **§ 35, pp. 29–30**, Example 2: `p, q = 6, 5`, `r, s = 8, 3`, `t, u = 27, 22` give
`P = 11/60`, `R = 55/48`, `T = 245/1188`, `√PR = 11/24`, `√PT = 7/36`, `√RT = 35/72`, so
`72, 35, 14, 33`, a solution not of the form of § 30. -/
@[euler "E773, 29"]
theorem section_35 :
    tangentForm (6 : ℚ) 5 = 11 / 60 ∧ tangentForm (8 : ℚ) 3 = 55 / 48 ∧
    tangentForm (27 : ℚ) 22 = 245 / 1188 ∧
    (11 / 60 : ℚ) * (55 / 48) = (11 / 24) ^ 2 ∧ (11 / 60 : ℚ) * (245 / 1188) = (7 / 36) ^ 2 ∧
    (55 / 48 : ℚ) * (245 / 1188) = (35 / 72) ^ 2 ∧ Solves4 (72 : ℤ) 35 14 33 := by
  refine ⟨by norm_num [tangentForm], by norm_num [tangentForm], by norm_num [tangentForm],
    by norm_num, by norm_num, by norm_num, ⟨2562, by norm_num⟩, ⟨1533, by norm_num⟩,
    ⟨2426, by norm_num⟩⟩

end General

end Euler.E773
