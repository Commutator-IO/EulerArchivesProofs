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
# Euler, E773: `a²x² + b²y²` and `a²y² + b²x²` both squares (§§ 2, 19, 20)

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
cases (`section_17`) and the chains of Cases I and II (`section_18`, `section_19`).

**Limits.** The chains of Cases III–V (§§ 21–23), the examples for given squares `n`
(§§ 24–28) and the harder problem of §§ 29–35 are left out.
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

end General

end Euler.E773
