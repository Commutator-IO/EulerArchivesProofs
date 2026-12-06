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
# Euler, E776: on two equal sums of two fourth powers (pp. 49–57)

Leonhard Euler, « Dilucidationes circa binas summas duorum biquadratorum inter se aequales »,
Mémoires de l'académie des sciences de St.-Pétersbourg 11 (presented 28 August 1780, published
1830), pp. 49–57.

**What the pages state.** Page 49 (§ 1): `A³ ± B³ ± C³ = 0` is impossible; the smallest numbers
of the 1772 memoir with `A⁴ + B⁴ = C⁴ + D⁴` were `A = 477069`, `B = 8497`, `C = 310319`,
`D = 428397`. Pages 49–50 (§ 2): `A = 542`, `B = 514`, `C = 359`, `D = 103` satisfy
`A⁴ − B⁴ = C⁴ − D⁴`, checked through `A ± B`, `C ± D`, `AA − BB : CC − DD = 1 : 4`,
`AA + BB = 4CC + 4DD`, `AA − 4DD = 4CC − BB` and their factorisations. Pages 50–51 (§ 4): from
`(aa + bb)p = (cc ± dd)q`, `(aa − bb)q = (cc ∓ dd)p`, `2pqcc = aa(pp + qq) + bb(pp − qq)` and
`2pqdd = aa(qq − pp) − bb(qq + pp)`; with `qq − pp = ss` the first is solved by
`a = 2pxx + q`, `c = 2pxx + 2(q − p)x − q`, `bs = q(q − p) + 4pqx − 2p(q − p)xx`. Page 51 (§ 5):
the second then gives `ddss` as a quartic in `x`. Pages 51–52 (§ 6): for `p = 3`, `q = 5`, `s = 4`,
`a = 6xx + 5`, `c = 6xx + 4x − 5`, `2b = 5 + 30x − 6xx`,
`dd = 25/4 − 85x − 206xx + 102x³ + 9x⁴`. Pages 52–53 (§§ 7–10): the four usual trials
`d = 5/2 − 17x + 3xx`, `d = 3xx + 17x + 5/2`, `d = 5/2 − 17x − 99xx`, `d = 3xx + 17x − 165/2`
give only `x = 5/2` or `x = −1/3`, where `a⁴ = c⁴` and `b⁴ = d⁴`. Pages 53–54 (§§ 12–13): when
`γ = ββ + δδ − ζζ`, the quartic `αα + 2αβx + γxx + 2δεx³ + εεx⁴` is
`(α + βx)² + xx(εx + δ + ζ)(εx + δ − ζ)` and also `xx(εx + δ)² + ((β − ζ)x + α)((β + ζ)x + α)`,
whence four values of `x` making it a square. Page 54 (§ 14): here `ζ = 28` and
`x = −15, 11/3, 1/18, 5/22`. Pages 54–55 (§§ 15–18): each value gives `542, 359, 514, 103` up
to order. Page 55 (§ 19): `dd − (5/2 + 3xx)²` vanishes at `x = 5/2` and `x = −1/3`. Page 56
(§§ 20–21): with `a = m(f + g)`, `b = m(f − g)`, `c = n(h + k)`, `d = n(h − k)`,
`a⁴ − b⁴ = 8m⁴fg(ff + gg)`; take `ff + gg = hh + kk` from the two-square identity and
`α = βx`, `γ = δy`, so that `n⁴/m⁴ = (xy + 1)(x − y)/((xy − 1)(x + y))`. Pages 56–57
(§§ 22–23): `y = x/(xx − 2)` makes this `xx − 3`, a square for `x = (pp + 3qq)/2pq`; `p = 2`,
`q = 1` give `n/m = 1/2`, `x = 7/4`, `y = 28/17`, `f, g, h, k = 264, 7, 231, 128` and again
`542, 514, 359, 103`. Page 57 (§ 24): the 1772 numbers were miscalculated; corrected, they are
`12231, 10203, 10381, 2903`. § 25: no sum of three fourth powers seems to be a fourth power;
five fourth powers can sum to a fourth power.

**What this file proves.** Every identity and value above, in page order: the numbers by
`norm_num`, the identities by `ring` and `linear_combination` (over a commutative ring, or `ℚ`
where Euler divides). Euler's two analyses are followed step by step: the parametrisation of § 4
and the quartic of § 5 in general `p`, `q`, `x`; § 6 as `fourth_powers_of_sq` (whenever
`dd` equals the quartic, `a⁴ − b⁴ = c⁴ − d⁴`); the trials of §§ 7–10 and 19 as factorisations
of the remainder; § 13 in general; §§ 20–23 as identities and the final numbers. `A³ + B³ = C³`
(§ 1) is Mathlib's `fermatLastTheoremThree`.

**Where they differ.**
* § 1 (p. 49): the 1772 numbers are wrong, as Euler finds in § 24: `477069, 8497, 310319, 428397`
  satisfy no equality of two sums of two fourth powers, in any pairing (`numbers_1772_false`).
  The corrected numbers of § 24 satisfy `12231⁴ + 2903⁴ = 10203⁴ + 10381⁴`
  (`numbers_1780`); in the letters of § 1 this is `A⁴ + D⁴ = B⁴ + C⁴`, not `A⁴ + B⁴ = C⁴ + D⁴`
  (`numbers_1780_letters`).
* § 4 (p. 50): the printed pair `(aa + bb)p = (cc + dd)q`, `(aa − bb)q = (cc − dd)p` has
  `cc + dd` and `cc − dd` interchanged; the corrected pair gives both of Euler's results
  (`sum_eq`, `diff_eq`), and the final numbers with `p = 3`, `q = 5` satisfy it but not the
  printed one (`pair_corrected_numbers`, `pair_printed_false`).
* § 7 (p. 52): the coefficient of `xx` in `dd` is `+(289 ± 15)`, under either sign
  (`trial_one`).
* § 13 (p. 54): the last expression is printed as a juxtaposition of `xx(εx + δ)²` and the two
  linear factors; it is their sum (`quartic_split`).
* § 14 (p. 54): the fourth value is `x = −5/22`, not `+5/22`: at `5/22` the quartic is negative
  (`quartic_five_twentysecond`).
* § 15, § 17 (pp. 54–55): Euler drops signs (`b = −1795/2`, `c = −257/54` here). In § 17 the
  printed `a = 171/54` is `271/54` (`a_one_eighteenth_printed`).
* § 22 (p. 56): the printed `xx − 3 = (pp − 3qq)²` lacks the denominator `4ppqq`
  (`sq_sub_three`, `sq_sub_three_printed_false`).
* § 25 (p. 57): Euler's guess on three fourth powers is false:
  `95800⁴ + 217519⁴ + 414560⁴ = 422481⁴` (found in 1988), and four fourth powers can sum to a
  fourth power, `30⁴ + 120⁴ + 272⁴ + 315⁴ = 353⁴` (`three_fourth_powers`, `four_fourth_powers`).

Left out: the claim of § 24 that the corrected numbers are the smallest after `542, 514, 359,
103` (a search beyond `decide`), and the trials of § 11 with `x = 5/2 + y`, `x = −1/3 + y`,
which Euler only sketches.
-/

namespace Euler.E776

/-! ### Page 49: § 1 -/

/-- **p. 49**: `A³ + B³ = C³` has no solution in positive integers (Mathlib's
`fermatLastTheoremThree`). -/
@[euler "E776, 49"]
theorem no_three_cubes : FermatLastTheoremFor 3 :=
  fermatLastTheoremThree

/-- **p. 49**: the numbers of the 1772 memoir, `A = 477069`, `B = 8497`, `C = 310319`,
`D = 428397`, do not satisfy `A⁴ + B⁴ = C⁴ + D⁴`, nor the equality in another pairing. -/
@[euler "E776, 49"]
theorem numbers_1772_false :
    (477069 : ℕ) ^ 4 + 8497 ^ 4 ≠ 310319 ^ 4 + 428397 ^ 4 ∧
      (477069 : ℕ) ^ 4 + 310319 ^ 4 ≠ 8497 ^ 4 + 428397 ^ 4 ∧
      (477069 : ℕ) ^ 4 + 428397 ^ 4 ≠ 8497 ^ 4 + 310319 ^ 4 := by
  norm_num

/-! ### Pages 49–50: § 2 -/

/-- **pp. 49–50**: `542⁴ − 514⁴ = 359⁴ − 103⁴`, that is `542⁴ + 103⁴ = 514⁴ + 359⁴`. -/
@[euler "E776, 49–50"]
theorem numbers_1780_small :
    (542 : ℤ) ^ 4 - 514 ^ 4 = 359 ^ 4 - 103 ^ 4 ∧ (542 : ℕ) ^ 4 + 103 ^ 4 = 514 ^ 4 + 359 ^ 4 := by
  norm_num

/-- **p. 50**: the factorisations of `A ± B`, `C ± D`, `AA − BB`, `CC − DD` for
`A = 542`, `B = 514`, `C = 359`, `D = 103`, and `AA − BB : CC − DD = 1 : 4`. -/
@[euler "E776, 50"]
theorem factorisations_sum_diff :
    (542 + 514 : ℤ) = 32 * 3 * 11 ∧ (359 + 103 : ℤ) = 2 * 3 * 7 * 11 ∧
      (542 - 514 : ℤ) = 4 * 7 ∧ (359 - 103 : ℤ) = 2 ^ 8 ∧
      (542 ^ 2 - 514 ^ 2 : ℤ) = 2 ^ 7 * 3 * 7 * 11 ∧ (359 ^ 2 - 103 ^ 2 : ℤ) = 2 ^ 9 * 3 * 7 * 11 ∧
      4 * (542 ^ 2 - 514 ^ 2 : ℤ) = 359 ^ 2 - 103 ^ 2 := by
  norm_num

/-- **p. 50**: `AA + BB = 4CC + 4DD`, `AA − 4DD = 4CC − BB`, and the factorisations of
`A ± 2D`, `2C ± B` and of the common value `2⁶·3·7·11·17`. -/
@[euler "E776, 50"]
theorem factorisations_cross :
    (542 ^ 2 + 514 ^ 2 : ℤ) = 4 * 359 ^ 2 + 4 * 103 ^ 2 ∧
      (542 + 2 * 103 : ℤ) = 4 * 11 * 17 ∧ (542 - 2 * 103 : ℤ) = 2 ^ 4 * 3 * 7 ∧
      (2 * 359 + 514 : ℤ) = 2 ^ 4 * 7 * 11 ∧ (2 * 359 - 514 : ℤ) = 2 ^ 2 * 3 * 17 ∧
      (542 ^ 2 - 4 * 103 ^ 2 : ℤ) = 2 ^ 6 * 3 * 7 * 11 * 17 ∧
      (4 * 359 ^ 2 - 514 ^ 2 : ℤ) = 2 ^ 6 * 3 * 7 * 11 * 17 := by
  norm_num

/-- **p. 50**: Euler's check in general: if `AA − BB : CC − DD = 1 : 4` and
`AA + BB = 4(CC + DD)`, then `A⁴ − B⁴ = C⁴ − D⁴`. -/
@[euler "E776, 50"]
theorem fourth_powers_of_ratios {R : Type*} [CommRing R] {A B C D : R}
    (h₁ : A ^ 2 + B ^ 2 = 4 * (C ^ 2 + D ^ 2)) (h₂ : 4 * (A ^ 2 - B ^ 2) = C ^ 2 - D ^ 2) :
    A ^ 4 - B ^ 4 = C ^ 4 - D ^ 4 := by
  linear_combination (A ^ 2 - B ^ 2) * h₁ + (C ^ 2 + D ^ 2) * h₂

/-! ### Pages 50–51: § 4 -/

/-- **p. 50**: from the pair `(aa + bb)p = (cc − dd)q`, `(aa − bb)q = (cc + dd)p` (the printed
pair has `cc ± dd` interchanged), the sum gives `2pqcc = aa(pp + qq) + bb(pp − qq)`. -/
@[euler "E776, 50"]
theorem sum_eq {R : Type*} [CommRing R] {a b c d p q : R}
    (h₁ : (a ^ 2 + b ^ 2) * p = (c ^ 2 - d ^ 2) * q)
    (h₂ : (a ^ 2 - b ^ 2) * q = (c ^ 2 + d ^ 2) * p) :
    2 * p * q * c ^ 2 = a ^ 2 * (p ^ 2 + q ^ 2) + b ^ 2 * (p ^ 2 - q ^ 2) := by
  linear_combination (-p) * h₁ + (-q) * h₂

/-- **p. 50**: and the difference gives `2pqdd = aa(qq − pp) − bb(qq + pp)`. -/
@[euler "E776, 50"]
theorem diff_eq {R : Type*} [CommRing R] {a b c d p q : R}
    (h₁ : (a ^ 2 + b ^ 2) * p = (c ^ 2 - d ^ 2) * q)
    (h₂ : (a ^ 2 - b ^ 2) * q = (c ^ 2 + d ^ 2) * p) :
    2 * p * q * d ^ 2 = a ^ 2 * (q ^ 2 - p ^ 2) - b ^ 2 * (q ^ 2 + p ^ 2) := by
  linear_combination p * h₁ - q * h₂

/-- **p. 50**: the final numbers `a = 542`, `b = 359`, `c = 514`, `d = 103` with `p = 3`, `q = 5`
satisfy the corrected pair. -/
@[euler "E776, 50"]
theorem pair_corrected_numbers :
    (542 ^ 2 + 359 ^ 2 : ℤ) * 3 = (514 ^ 2 - 103 ^ 2) * 5 ∧
      (542 ^ 2 - 359 ^ 2 : ℤ) * 5 = (514 ^ 2 + 103 ^ 2) * 3 := by
  norm_num

/-- **p. 50**: they do not satisfy the pair as printed, `(aa + bb)p = (cc + dd)q`,
`(aa − bb)q = (cc − dd)p`. -/
@[euler "E776, 50"]
theorem pair_printed_false :
    (542 ^ 2 + 359 ^ 2 : ℤ) * 3 ≠ (514 ^ 2 + 103 ^ 2) * 5 ∧
      (542 ^ 2 - 359 ^ 2 : ℤ) * 5 ≠ (514 ^ 2 - 103 ^ 2) * 3 := by
  norm_num

/-- **pp. 50–51**: the first equation rewritten, `aa(pp + qq) − 2ccpq = aa(q − p)² + 2pq(aa − cc)`
(the right side is `bbss`). -/
@[euler "E776, 50–51"]
theorem first_eq_rewritten {R : Type*} [CommRing R] (a c p q : R) :
    a ^ 2 * (p ^ 2 + q ^ 2) - 2 * c ^ 2 * p * q =
      a ^ 2 * (q - p) ^ 2 + 2 * p * q * (a ^ 2 - c ^ 2) := by
  ring

/-- **p. 51**: `a = 2pxx + q`, `c = 2pxx + 2(q − p)x − q` and
`bs = q(q − p) + 4pqx − 2p(q − p)xx` solve `bbss = aa(pp + qq) − 2ccpq` for every `p`, `q`,
`x`. -/
@[euler "E776, 51"]
theorem first_eq_solution {R : Type*} [CommRing R] (p q x : R) :
    (q * (q - p) + 4 * p * q * x - 2 * p * (q - p) * x ^ 2) ^ 2 =
      (2 * p * x ^ 2 + q) ^ 2 * (p ^ 2 + q ^ 2) -
        2 * (2 * p * x ^ 2 + 2 * (q - p) * x - q) ^ 2 * p * q := by
  ring

/-! ### Page 51: § 5 -/

/-- **p. 51**: the second equation, `2ddpqss = aas⁴ − bbss(pp + qq)` with `ss = qq − pp`: once
`a` and `bs` are substituted, its right side is `2pq` times Euler's quartic for `ddss`. -/
@[euler "E776, 51"]
theorem second_eq_quartic {R : Type*} [CommRing R] (p q x : R) :
    (2 * p * x ^ 2 + q) ^ 2 * (q ^ 2 - p ^ 2) ^ 2 -
        (q * (q - p) + 4 * p * q * x - 2 * p * (q - p) * x ^ 2) ^ 2 * (p ^ 2 + q ^ 2) =
      2 * p * q * (q ^ 2 * (q - p) ^ 2 - 4 * q * (q - p) * (q ^ 2 + p ^ 2) * x +
        2 * (q ^ 2 - p ^ 2) ^ 2 * x ^ 2 +
        2 * (q ^ 2 - 6 * p * q + p ^ 2) * (p ^ 2 + q ^ 2) * x ^ 2 +
        8 * p * (q - p) * (p ^ 2 + q ^ 2) * x ^ 3 + 4 * p ^ 2 * (q - p) ^ 2 * x ^ 4) := by
  ring

/-! ### Pages 51–52: § 6 -/

/-- `a = 6xx + 5`, the case `p = 3`, `q = 5`. -/
def aOf (x : ℚ) : ℚ := 6 * x ^ 2 + 5

/-- `b = (5 + 30x − 6xx)/2`. -/
def bOf (x : ℚ) : ℚ := (5 + 30 * x - 6 * x ^ 2) / 2

/-- `c = 6xx + 4x − 5`. -/
def cOf (x : ℚ) : ℚ := 6 * x ^ 2 + 4 * x - 5

/-- The quartic that `dd` must equal, `25/4 − 85x − 206xx + 102x³ + 9x⁴`. -/
def quartic (x : ℚ) : ℚ := 25 / 4 - 85 * x - 206 * x ^ 2 + 102 * x ^ 3 + 9 * x ^ 4

/-- **pp. 51–52**: for `p = 3`, `q = 5`, `s = 4`, the quartic of § 5 is
`100 − 1360x − 3296xx + 1632x³ + 144x⁴ = 16 · quartic x`, and `4b = bs = 10 + 60x − 12xx`. -/
@[euler "E776, 51–52"]
theorem case_three_five (x : ℚ) :
    (5 : ℚ) ^ 2 * (5 - 3) ^ 2 - 4 * 5 * (5 - 3) * (5 ^ 2 + 3 ^ 2) * x +
        2 * (5 ^ 2 - 3 ^ 2) ^ 2 * x ^ 2 +
        2 * (5 ^ 2 - 6 * 3 * 5 + 3 ^ 2) * (3 ^ 2 + 5 ^ 2) * x ^ 2 +
        8 * 3 * (5 - 3) * (3 ^ 2 + 5 ^ 2) * x ^ 3 + 4 * 3 ^ 2 * (5 - 3) ^ 2 * x ^ 4 =
      16 * quartic x ∧
    16 * quartic x = 100 - 1360 * x - 3296 * x ^ 2 + 1632 * x ^ 3 + 144 * x ^ 4 ∧
    4 * bOf x = 5 * (5 - 3) + 4 * 3 * 5 * x - 2 * 3 * (5 - 3) * x ^ 2 ∧
    aOf x = 2 * 3 * x ^ 2 + 5 ∧ cOf x = 2 * 3 * x ^ 2 + 2 * (5 - 3) * x - 5 := by
  unfold quartic bOf aOf cOf
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **pp. 51–52**: for every `x`, `a⁴ − b⁴ = c⁴ − quartic(x)²`. -/
theorem fourth_powers_quartic (x : ℚ) :
    aOf x ^ 4 - bOf x ^ 4 = cOf x ^ 4 - quartic x ^ 2 := by
  unfold aOf bOf cOf quartic
  ring

/-- **pp. 51–52**: hence whenever `dd = quartic x`, the numbers `a, b, c, d` satisfy
`a⁴ − b⁴ = c⁴ − d⁴`. -/
@[euler "E776, 51–52"]
theorem fourth_powers_of_sq {x d : ℚ} (h : d ^ 2 = quartic x) :
    aOf x ^ 4 - bOf x ^ 4 = cOf x ^ 4 - d ^ 4 := by
  linear_combination fourth_powers_quartic x + (d ^ 2 + quartic x) * h

/-! ### Pages 52–53: §§ 7–10 -/

/-- **p. 52, § 7**: `d = 5/2 − 17x + 3xx` has square `25/4 − 85x + (289 + 15)xx − 102x³ + 9x⁴`
and leaves `quartic x − dd = 102xx(2x − 5)`, whence `x = 5/2`. -/
@[euler "E776, 52"]
theorem trial_one (x : ℚ) :
    (5 / 2 - 17 * x + 3 * x ^ 2) ^ 2 =
        25 / 4 - 85 * x + (289 + 15) * x ^ 2 - 102 * x ^ 3 + 9 * x ^ 4 ∧
      quartic x - (5 / 2 - 17 * x + 3 * x ^ 2) ^ 2 = 102 * x ^ 2 * (2 * x - 5) := by
  unfold quartic
  constructor <;> ring

/-- **p. 52, § 7**: at `x = 5/2`, `a = c = 85/2`, `b = 85/4`, `dd = (85/4)²`: the obvious
solution `a⁴ = c⁴`, `b⁴ = d⁴`. -/
@[euler "E776, 52"]
theorem values_five_halves :
    aOf (5 / 2) = 85 / 2 ∧ cOf (5 / 2) = 85 / 2 ∧ bOf (5 / 2) = 85 / 4 ∧
      quartic (5 / 2) = (85 / 4) ^ 2 := by
  norm_num [aOf, bOf, cOf, quartic]

/-- **p. 52, § 8**: `d = 3xx + 17x + 5/2` leaves `quartic x − dd = −170x(1 + 3x)`, whence
`x = −1/3`. -/
@[euler "E776, 52"]
theorem trial_two (x : ℚ) :
    quartic x - (3 * x ^ 2 + 17 * x + 5 / 2) ^ 2 = -170 * x * (1 + 3 * x) := by
  unfold quartic
  ring

/-- **p. 52, § 8**: at `x = −1/3`, `a = 17/3`, `c = −17/3`, and `b = −17/6`, `dd = (17/6)²`. -/
@[euler "E776, 52"]
theorem values_neg_one_third :
    aOf (-1 / 3) = 17 / 3 ∧ cOf (-1 / 3) = -17 / 3 ∧ bOf (-1 / 3) = -17 / 6 ∧
      quartic (-1 / 3) = (17 / 6) ^ 2 := by
  norm_num [aOf, bOf, cOf, quartic]

/-- **p. 52, § 9**: `d = 5/2 − 17x − 99xx` (`5α + 289 = −206`) leaves
`quartic x − dd = −3264x³(1 + 3x)`, whence again `x = −1/3`. -/
@[euler "E776, 52"]
theorem trial_three (x : ℚ) :
    quartic x - (5 / 2 - 17 * x - 99 * x ^ 2) ^ 2 = -3264 * x ^ 3 * (1 + 3 * x) := by
  unfold quartic
  ring

/-- **p. 53, § 10**: `d = 3xx + 17x − 165/2` (`289 + 6α = −206`) leaves
`quartic x − dd = 2720(x − 5/2)`, whence again `x = 5/2`. -/
@[euler "E776, 53"]
theorem trial_four (x : ℚ) :
    quartic x - (3 * x ^ 2 + 17 * x - 165 / 2) ^ 2 = 2720 * (x - 5 / 2) := by
  unfold quartic
  ring

/-! ### Pages 53–54: §§ 12–14 -/

/-- **pp. 53–54, § 13**: when `γ = ββ + δδ − ζζ`, the quartic
`αα + 2αβx + γxx + 2δεx³ + εεx⁴` is `(α + βx)² + xx(εx + δ + ζ)(εx + δ − ζ)` and
`xx(εx + δ)² + ((β − ζ)x + α)((β + ζ)x + α)`. -/
@[euler "E776, 53–54"]
theorem quartic_split {R : Type*} [CommRing R] (α β δ ε ζ x : R) :
    α ^ 2 + 2 * α * β * x + (β ^ 2 + δ ^ 2 - ζ ^ 2) * x ^ 2 + 2 * δ * ε * x ^ 3 +
          ε ^ 2 * x ^ 4 =
        (α + β * x) ^ 2 + x ^ 2 * (ε * x + δ + ζ) * (ε * x + δ - ζ) ∧
      α ^ 2 + 2 * α * β * x + (β ^ 2 + δ ^ 2 - ζ ^ 2) * x ^ 2 + 2 * δ * ε * x ^ 3 +
          ε ^ 2 * x ^ 4 =
        x ^ 2 * (ε * x + δ) ^ 2 + ((β - ζ) * x + α) * ((β + ζ) * x + α) := by
  constructor <;> ring

/-- **p. 54, § 14**: Euler's quartic is of this form with `α = 5/2`, `β = −17`, `γ = −206`,
`δ = 17`, `ε = 3`; `ββ + δδ − γ = 28²`. -/
@[euler "E776, 54"]
theorem quartic_form (x : ℚ) :
    quartic x = (5 / 2) ^ 2 + 2 * (5 / 2) * (-17) * x + ((-17) ^ 2 + 17 ^ 2 - 28 ^ 2) * x ^ 2 +
      2 * 17 * 3 * x ^ 3 + 3 ^ 2 * x ^ 4 ∧ (-17 : ℚ) ^ 2 + 17 ^ 2 - (-206) = 28 ^ 2 := by
  unfold quartic
  constructor <;> ring

/-- **p. 54, § 14**: the four values `x = −15`, `11/3`, `1/18`, `−5/22` make the quartic a
square: `(α + βx)²` for the first two, `(x(εx + δ))²` for the last two. -/
@[euler "E776, 54"]
theorem four_values :
    quartic (-15) = (5 / 2 - 17 * (-15)) ^ 2 ∧ quartic (11 / 3) = (5 / 2 - 17 * (11 / 3)) ^ 2 ∧
      quartic (1 / 18) = (1 / 18 * (3 * (1 / 18) + 17)) ^ 2 ∧
      quartic (-5 / 22) = (-5 / 22 * (3 * (-5 / 22) + 17)) ^ 2 := by
  norm_num [quartic]

/-- **p. 54, § 14**: the printed fourth value `x = +5/22` is wrong: the quartic is negative
there, so no `d` has `dd = quartic (5/22)`. -/
@[euler "E776, 54"]
theorem quartic_five_twentysecond (d : ℚ) : d ^ 2 ≠ quartic (5 / 22) := by
  intro h
  have h0 := sq_nonneg d
  rw [h] at h0
  norm_num [quartic] at h0

/-! ### Pages 54–55: §§ 15–19 -/

/-- **pp. 54–55, § 15**: `x = −15` gives `d = 515/2`, `a = 1355`, `b = −1795/2`, `c = 1285`;
times `2/5`: `542, −359, 514, 103`. -/
@[euler "E776, 54–55"]
theorem values_neg_fifteen :
    quartic (-15) = (515 / 2) ^ 2 ∧ aOf (-15) = 1355 ∧ bOf (-15) = -1795 / 2 ∧
      cOf (-15) = 1285 ∧ (2 / 5 : ℚ) * 1355 = 542 ∧ (2 / 5 : ℚ) * (1795 / 2) = 359 ∧
      (2 / 5 : ℚ) * 1285 = 514 ∧ (2 / 5 : ℚ) * (515 / 2) = 103 := by
  norm_num [aOf, bOf, cOf, quartic]

/-- **p. 55, § 16**: `x = 11/3` gives `d = −359/6`, `a = 257/3`, `b = 103/6`, `c = 271/3`;
times `6`: `514, 103, 542, 359`. -/
@[euler "E776, 55"]
theorem values_eleven_thirds :
    quartic (11 / 3) = (-359 / 6) ^ 2 ∧ aOf (11 / 3) = 257 / 3 ∧ bOf (11 / 3) = 103 / 6 ∧
      cOf (11 / 3) = 271 / 3 ∧ (6 : ℚ) * (257 / 3) = 514 ∧ (6 : ℚ) * (103 / 6) = 103 ∧
      (6 : ℚ) * (271 / 3) = 542 ∧ (6 : ℚ) * (359 / 6) = 359 := by
  norm_num [aOf, bOf, cOf, quartic]

/-- **p. 55, § 17**: `x = 1/18` gives `d = 103/108`, `a = 271/54`, `b = 359/108`,
`c = −257/54`; times `108`: `542, 359, 514, 103`. -/
@[euler "E776, 55"]
theorem values_one_eighteenth :
    quartic (1 / 18) = (103 / 108) ^ 2 ∧ aOf (1 / 18) = 271 / 54 ∧ bOf (1 / 18) = 359 / 108 ∧
      cOf (1 / 18) = -257 / 54 ∧ (108 : ℚ) * (271 / 54) = 542 ∧ (108 : ℚ) * (257 / 54) = 514 := by
  norm_num [aOf, bOf, cOf, quartic]

/-- **p. 55, § 17**: the printed `a = 171/54` is wrong. -/
@[euler "E776, 55"]
theorem a_one_eighteenth_printed : aOf (1 / 18) ≠ 171 / 54 := by
  norm_num [aOf]

/-- **p. 55, § 18**: `x = −5/22` gives `d = ∓1795/22²`, `a = 2570/22²`, `b = −515/22²`,
`c = −2710/22²`; divided by `5` and times `22²`: `514, 103, 542, 359`. -/
@[euler "E776, 55"]
theorem values_neg_five_twentysecond :
    quartic (-5 / 22) = (1795 / 22 ^ 2) ^ 2 ∧ aOf (-5 / 22) = 2570 / 22 ^ 2 ∧
      bOf (-5 / 22) = -515 / 22 ^ 2 ∧ cOf (-5 / 22) = -2710 / 22 ^ 2 := by
  norm_num [aOf, bOf, cOf, quartic]

/-- **p. 55, § 19**: subtracting `(5/2 + 3xx)²` leaves `17x(6xx − 13x − 5)`, and
`6xx − 13x − 5 = (2x − 5)(3x + 1)` has the roots `5/2` and `−1/3`. -/
@[euler "E776, 55"]
theorem extremes (x : ℚ) :
    quartic x - (5 / 2 + 3 * x ^ 2) ^ 2 = 17 * x * (6 * x ^ 2 - 13 * x - 5) ∧
      6 * x ^ 2 - 13 * x - 5 = (2 * x - 5) * (3 * x + 1) := by
  unfold quartic
  constructor <;> ring

/-- **pp. 51–55**: the solution: `542⁴ − 359⁴ = 514⁴ − 103⁴`, in Euler's letters `a, b, c, d`. -/
@[euler "E776, 55"]
theorem solution_from_x : (542 : ℚ) ^ 4 - 359 ^ 4 = 514 ^ 4 - 103 ^ 4 := by
  have h := fourth_powers_of_sq (x := -15) (d := 515 / 2) (by norm_num [quartic])
  have ha : aOf (-15) = 1355 := by norm_num [aOf]
  have hb : bOf (-15) = -1795 / 2 := by norm_num [bOf]
  have hc : cOf (-15) = 1285 := by norm_num [cOf]
  rw [ha, hb, hc] at h
  linear_combination (16 / 625 : ℚ) * h

/-! ### Page 56: §§ 20–21 -/

/-- **p. 56, § 20**: `(m(f + g))⁴ − (m(f − g))⁴ = 8m⁴fg(ff + gg)`. -/
@[euler "E776, 56"]
theorem fourth_power_diff {R : Type*} [CommRing R] (m f g : R) :
    (m * (f + g)) ^ 4 - (m * (f - g)) ^ 4 = 8 * m ^ 4 * f * g * (f ^ 2 + g ^ 2) := by
  ring

/-- **p. 56, § 20**: if `ff + gg = hh + kk` and `m⁴fg = n⁴hk`, then `a = m(f + g)`,
`b = m(f − g)`, `c = n(h + k)`, `d = n(h − k)` satisfy `a⁴ − b⁴ = c⁴ − d⁴`. -/
@[euler "E776, 56"]
theorem fourth_powers_of_fghk {R : Type*} [CommRing R] {m n f g h k : R}
    (h₁ : f ^ 2 + g ^ 2 = h ^ 2 + k ^ 2) (h₂ : m ^ 4 * f * g = n ^ 4 * h * k) :
    (m * (f + g)) ^ 4 - (m * (f - g)) ^ 4 = (n * (h + k)) ^ 4 - (n * (h - k)) ^ 4 := by
  linear_combination 8 * m ^ 4 * f * g * h₁ + 8 * (h ^ 2 + k ^ 2) * h₂

/-- **p. 56, § 21**: the two-square identity:
`(αγ + βδ)² + (αδ − βγ)² = (αδ + βγ)² + (αγ − βδ)² = (αα + ββ)(γγ + δδ)`. -/
@[euler "E776, 56"]
theorem two_squares {R : Type*} [CommRing R] (α β γ δ : R) :
    (α * γ + β * δ) ^ 2 + (α * δ - β * γ) ^ 2 = (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) ∧
      (α * δ + β * γ) ^ 2 + (α * γ - β * δ) ^ 2 = (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) := by
  constructor <;> ring

/-- **p. 56, § 21**: with `α = βx` and `γ = δy`,
`fg/hk = (xy + 1)(x − y)/((xy − 1)(x + y))`. -/
@[euler "E776, 56"]
theorem ratio_xy {β δ x y : ℚ} (hβ : β ≠ 0) (hδ : δ ≠ 0) :
    ((β * x) * (δ * y) + β * δ) * ((β * x) * δ - β * (δ * y)) /
        (((β * x) * δ + β * (δ * y)) * ((β * x) * (δ * y) - β * δ)) =
      (x * y + 1) * (x - y) / ((x * y - 1) * (x + y)) := by
  rw [show ((β * x) * (δ * y) + β * δ) * ((β * x) * δ - β * (δ * y)) =
      (β * δ) ^ 2 * ((x * y + 1) * (x - y)) by ring,
    show ((β * x) * δ + β * (δ * y)) * ((β * x) * (δ * y) - β * δ) =
      (β * δ) ^ 2 * ((x * y - 1) * (x + y)) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hβ hδ))

/-! ### Pages 56–57: §§ 22–23 -/

/-- `y = x/(xx − 2)` means `y(xx − 2) = x`. -/
theorem mul_eq {x y : ℚ} (h : x ^ 2 - 2 ≠ 0) (hy : y = x / (x ^ 2 - 2)) :
    y * (x ^ 2 - 2) = x := by
  rw [hy, div_mul_cancel₀ _ h]

/-- **p. 56, § 22**: with `y = x/(xx − 2)`: `xy + 1 = 2(xx − 1)/(xx − 2)`,
`x − y = x(xx − 3)/(xx − 2)`, `xy − 1 = 2/(xx − 2)`, `x + y = x(xx − 1)/(xx − 2)`. -/
@[euler "E776, 56"]
theorem four_factors {x y : ℚ} (h : x ^ 2 - 2 ≠ 0) (hy : y = x / (x ^ 2 - 2)) :
    x * y + 1 = 2 * (x ^ 2 - 1) / (x ^ 2 - 2) ∧ x - y = x * (x ^ 2 - 3) / (x ^ 2 - 2) ∧
      x * y - 1 = 2 / (x ^ 2 - 2) ∧ x + y = x * (x ^ 2 - 1) / (x ^ 2 - 2) := by
  have e := mul_eq h hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff h]
  · linear_combination x * e
  · linear_combination (-1 : ℚ) * e
  · linear_combination x * e
  · linear_combination e

/-- **p. 56, § 22**: hence `(xy + 1)(x − y)/((xy − 1)(x + y)) = xx − 3`, for `x ≠ 0`,
`xx ≠ 1`. -/
@[euler "E776, 56"]
theorem ratio_eq {x y : ℚ} (h : x ^ 2 - 2 ≠ 0) (hy : y = x / (x ^ 2 - 2)) (hx : x ≠ 0)
    (hx₁ : x ^ 2 - 1 ≠ 0) :
    (x * y + 1) * (x - y) / ((x * y - 1) * (x + y)) = x ^ 2 - 3 := by
  have e := mul_eq h hy
  have e₁ : (x * y - 1) * (x ^ 2 - 2) = 2 := by linear_combination x * e
  have e₂ : (x + y) * (x ^ 2 - 2) = x * (x ^ 2 - 1) := by linear_combination e
  have n₁ : x * y - 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at e₁
    norm_num at e₁
  have n₂ : x + y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at e₂
    exact mul_ne_zero hx hx₁ e₂.symm
  rw [div_eq_iff (mul_ne_zero n₁ n₂)]
  linear_combination (-x * y - x ^ 2 + 2) * e

/-- **p. 56, § 22**: `x = (pp + 3qq)/2pq` gives `xx − 3 = ((pp − 3qq)/2pq)²`. -/
@[euler "E776, 56"]
theorem sq_sub_three {p q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((p ^ 2 + 3 * q ^ 2) / (2 * p * q)) ^ 2 - 3 = ((p ^ 2 - 3 * q ^ 2) / (2 * p * q)) ^ 2 := by
  have hD : (2 * p * q) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hp) hq)
  rw [div_pow, div_pow, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  ring

/-- **p. 56, § 22**: the printed `xx − 3 = (pp − 3qq)²` is wrong: for `p = 2`, `q = 1`,
`x = 7/4` and `xx − 3 = 1/16`, not `1`. -/
@[euler "E776, 56"]
theorem sq_sub_three_printed_false :
    ((2 ^ 2 + 3 * 1 ^ 2) / (2 * 2 * 1) : ℚ) ^ 2 - 3 ≠ (2 ^ 2 - 3 * 1 ^ 2) ^ 2 := by
  norm_num

/-- **pp. 56–57, §§ 22–23**: `p = 2`, `q = 1`: `2pq(pp − 3qq) = 2²`, `(pp − 3qq)/2pq = (1/2)²`,
`x = 7/4`, `y = 28/17`, and `(xy + 1)(x − y)/((xy − 1)(x + y)) = (1/2)⁴`: `n = 1`, `m = 2`. -/
@[euler "E776, 56–57"]
theorem case_two_one :
    (2 * 2 * 1 * (2 ^ 2 - 3 * 1 ^ 2) : ℚ) = 2 ^ 2 ∧
      ((2 ^ 2 - 3 * 1 ^ 2) / (2 * 2 * 1) : ℚ) = (1 / 2) ^ 2 ∧
      ((2 ^ 2 + 3 * 1 ^ 2) / (2 * 2 * 1) : ℚ) = 7 / 4 ∧
      ((7 / 4) / ((7 / 4) ^ 2 - 2) : ℚ) = 28 / 17 ∧
      ((7 / 4 * (28 / 17) + 1) * (7 / 4 - 28 / 17) /
        ((7 / 4 * (28 / 17) - 1) * (7 / 4 + 28 / 17)) : ℚ) = (1 / 2) ^ 4 := by
  norm_num

/-- **p. 57, § 23**: `α = 7`, `β = 4`, `γ = 28`, `δ = 17` give `f = 264`, `g = 7`, `h = 231`,
`k = 128`, with `ff + gg = hh + kk` and `m⁴fg = n⁴hk` for `m = 2`, `n = 1`; then
`a = m(f + g) = 542`, `b = m(f − g) = 514`, `c = n(h + k) = 359`, `d = n(h − k) = 103`. -/
@[euler "E776, 57"]
theorem fghk_values :
    (7 * 28 + 4 * 17 : ℤ) = 264 ∧ (7 * 17 - 4 * 28 : ℤ) = 7 ∧ (7 * 17 + 4 * 28 : ℤ) = 231 ∧
      (7 * 28 - 4 * 17 : ℤ) = 128 ∧ (264 ^ 2 + 7 ^ 2 : ℤ) = 231 ^ 2 + 128 ^ 2 ∧
      (2 ^ 4 * 264 * 7 : ℤ) = 1 ^ 4 * 231 * 128 ∧
      (2 * (264 + 7) : ℤ) = 542 ∧ (2 * (264 - 7) : ℤ) = 514 ∧
      (1 * (231 + 128) : ℤ) = 359 ∧ (1 * (231 - 128) : ℤ) = 103 := by
  norm_num

/-- **p. 57, § 23**: and so, by § 20, `542⁴ − 514⁴ = 359⁴ − 103⁴`. -/
@[euler "E776, 57"]
theorem solution_from_fghk : (542 : ℤ) ^ 4 - 514 ^ 4 = 359 ^ 4 - 103 ^ 4 := by
  have := fourth_powers_of_fghk (m := (2 : ℤ)) (n := 1) (f := 264) (g := 7) (h := 231) (k := 128)
    (by norm_num) (by norm_num)
  linear_combination this

/-! ### Page 57: §§ 24–25 -/

/-- **p. 57, § 24**: the corrected numbers of 1772: `12231⁴ + 2903⁴ = 10203⁴ + 10381⁴`. -/
@[euler "E776, 57"]
theorem numbers_1780 : (12231 : ℕ) ^ 4 + 2903 ^ 4 = 10203 ^ 4 + 10381 ^ 4 := by
  norm_num

/-- **p. 57, § 24**: in the letters `A = 12231`, `B = 10203`, `C = 10381`, `D = 2903` as printed,
the equality is `A⁴ + D⁴ = B⁴ + C⁴`, not the `A⁴ + B⁴ = C⁴ + D⁴` of § 1. -/
@[euler "E776, 57"]
theorem numbers_1780_letters : (12231 : ℕ) ^ 4 + 10203 ^ 4 ≠ 10381 ^ 4 + 2903 ^ 4 := by
  norm_num

/-- **p. 57, § 25**: Euler doubts that three fourth powers can sum to a fourth power; they can:
`95800⁴ + 217519⁴ + 414560⁴ = 422481⁴`. -/
@[euler "E776, 57"]
theorem three_fourth_powers : (95800 : ℕ) ^ 4 + 217519 ^ 4 + 414560 ^ 4 = 422481 ^ 4 := by
  norm_num

/-- **p. 57, § 25**: four fourth powers can sum to a fourth power:
`30⁴ + 120⁴ + 272⁴ + 315⁴ = 353⁴`. -/
@[euler "E776, 57"]
theorem four_fourth_powers : (30 : ℕ) ^ 4 + 120 ^ 4 + 272 ^ 4 + 315 ^ 4 = 353 ^ 4 := by
  norm_num

/-- **p. 57, § 25**: five fourth powers can sum to a fourth power: `2⁴ + 2⁴ + 3⁴ + 4⁴ + 4⁴ = 5⁴`. -/
@[euler "E776, 57"]
theorem five_fourth_powers : (2 : ℕ) ^ 4 + 2 ^ 4 + 3 ^ 4 + 4 ^ 4 + 4 ^ 4 = 5 ^ 4 := by
  norm_num

end Euler.E776
