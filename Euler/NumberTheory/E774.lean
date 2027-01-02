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
# Euler, E774: two numbers of the form `xy(x⁴ − y⁴)` with a square quotient (§§ 11–32, pp. 35–45)

Leonhard Euler, « Investigatio binorum numerorum formae `xy(x⁴ − y⁴)`, quorum productum sive quotus
sit quadratum », Mémoires de l'Académie impériale des sciences de St. Pétersbourg 11 (1830),
pp. 31–45.

**What the pages state.** P. 36: with `p = (a + b)(a + 2b)`, `q = b(3b − a)`, `r = 4b(a + 2b)`,
`s = aa + 4ab − bb` the quotient of `pq(p⁴ − q⁴)` by `rs(r⁴ − s⁴)` is
`(aa + bb)/(4(a + 7b)(3b + a))`; so `(t + 3)(t + 7)(tt + 1)`, with `t = a/b`, must be a square.
P. 39: fifteen values of `t`. P. 44: `(pp + qq)(rr + ss)/(2pq(rr − ss))` and
`(pp + qq)(rr + ss)/(2rs(pp − qq))` solve the problem of E405; three solutions, and a fourth on
p. 45.

**What this file proves.** The quotient (`page_36`), the rule of p. 44 (`page_44`), fourteen of the
fifteen values and the fifteenth, `503/329`, with the other sign: `−503/329` (`page_39`,
`put_right_39`). The first, second and fourth solutions are right (`first_44`, `second_44`,
`page_45`). In the third one the second number is wrong: `221 = 13·17` was read as `21` on p. 42
and carried into the result. The right number is `37²·577²/(2·528·599²)` (`put_right_44`); with the
printed one the first condition fails (`third_44`).

The method of §§ 14–16: on the curve `−3tt + 10t + 21 = 2vtt + 10tv + vv` the quartic is the
square of `tt + 5t + v` (`section_14`), and the other root in `t`, or in `v`, is again on it
(`curve_nextT`, `curve_nextV`). The chains of §§ 16–19 are right (`section_16` to `section_19`),
except the last `v` of § 17, which is `−27537/5408`, and the `5 4` of § 19, which is `514/49`.

**Without end.** The operations of § 16 go on without end and give a new point each time. With
`X = −2v` and `Y = (4v + 6)t + 10v − 10` the curve of § 14 becomes the elliptic curve
`Y² = X³ + 22X² + 16X + 352` (`toPoint`). There the other root in `t` is the opposite point and the
other root in `v` is `(3, 25)` minus the point, so each step of the chain adds `(3, 25)`
(`toPoint_step`). Along the chain from `t = 2`, `v = 1` (`chain`), `t` stays twice a `2`-adic unit
and `v` stays `1` modulo `2`, so `2v + 3` never vanishes and the other root in `t` is always defined
(`chain_endless`). The point `(3, 25)` has infinite order: its double is `(−63/4, 325/8)`, and once
`‖X‖₂ ≥ 4` doubling multiplies `‖X‖₂` by `4`, which no point of finite order allows. So the chain
never comes back to a point it has passed (`chain_injective`). Hence infinitely many `t` make
`(t + 3)(t + 7)(tt + 1)` a square (`infinite_fit`), and the rule of p. 44 turns them into infinitely
many solutions of the problem of E405 (`infinite_good`).

**Limits.** Only the chain of § 16 from `t = 2`, `v = 1` is shown to go on without end; the chains
of §§ 17–19 are not treated (that of § 17 starts at `v = −3/2`, where the other root in `t` is at
infinity). The proof uses the group law on the elliptic curve, which is not Euler's argument.
-/

namespace Euler.E774

/-- **§ 3, p. 32**: the four conditions of the problem of E405. -/
def Good (x y : ℚ) : Prop :=
  IsSquare (x * y + (x + y)) ∧ IsSquare (x * y - (x + y)) ∧ IsSquare (x * y + (x - y)) ∧
    IsSquare (x * y - (x - y))

/-- **§ 12, p. 36**: the quotient, in the form of a product. -/
@[euler "E774, 36"]
theorem page_36 (a b p q r s : ℚ) (hp : p = (a + b) * (a + 2 * b)) (hq : q = b * (3 * b - a))
    (hr : r = 4 * b * (a + 2 * b)) (hs : s = a ^ 2 + 4 * a * b - b ^ 2) :
    p * q * (p ^ 4 - q ^ 4) * (4 * (a + 7 * b) * (3 * b + a)) =
      r * s * (r ^ 4 - s ^ 4) * (a ^ 2 + b ^ 2) := by
  subst hp hq hr hs
  ring

/-- **§ 30, p. 44**: the rule. -/
@[euler "E774, 44"]
theorem page_44 {p q r s : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (h1 : p ^ 2 - q ^ 2 ≠ 0) (h2 : r ^ 2 - s ^ 2 ≠ 0)
    (h : IsSquare (p * q * (p ^ 4 - q ^ 4) * (r * s * (r ^ 4 - s ^ 4)))) :
    Good ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) / (2 * p * q * (r ^ 2 - s ^ 2)))
      ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) / (2 * r * s * (p ^ 2 - q ^ 2))) := by
  obtain ⟨m, hm⟩ := h
  have h3 : p * q * r * s * (p ^ 2 - q ^ 2) * (r ^ 2 - s ^ 2) ≠ 0 := by positivity
  set K := p * q * r * s * (p ^ 2 - q ^ 2) * (r ^ 2 - s ^ 2) with hK
  have key (e : ℚ) (d : ℚ)
      (hd : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) + 2 * e = d ^ 2) :
      (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) * ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) + 2 * e) / (4 * K) =
        m * d / (2 * K) * (m * d / (2 * K)) := by
    rw [hd]
    field_simp
    linear_combination (4 * d ^ 2) * hm
  refine ⟨⟨_, Eq.trans ?_ (key (r * s * (p ^ 2 - q ^ 2) + p * q * (r ^ 2 - s ^ 2))
    ((p * r - q * s) + (p * s + q * r)) (by ring))⟩,
    ⟨_, Eq.trans ?_ (key (-(r * s * (p ^ 2 - q ^ 2) + p * q * (r ^ 2 - s ^ 2)))
    ((p * r - q * s) - (p * s + q * r)) (by ring))⟩,
    ⟨_, Eq.trans ?_ (key (r * s * (p ^ 2 - q ^ 2) - p * q * (r ^ 2 - s ^ 2))
    ((p * r + q * s) + (p * s - q * r)) (by ring))⟩,
    ⟨_, Eq.trans ?_ (key (-(r * s * (p ^ 2 - q ^ 2) - p * q * (r ^ 2 - s ^ 2)))
    ((p * r + q * s) - (p * s - q * r)) (by ring))⟩⟩ <;>
  · rw [hK]; field_simp; ring

/-- **§ 13, p. 36**: the condition on `t`. -/
def Fit (t : ℚ) : Prop := IsSquare ((t + 3) * (t + 7) * (t ^ 2 + 1))

/-- **§ 20, p. 39**: the values I to XIV. -/
@[euler "E774, 39"]
theorem page_39 : ∀ t ∈ [2, -2, -82 / 11, 262 / 649, -3 / 4, -35 / 12, 25 / 312, -3, -1 / 3,
    -41 / 3, 267 / 31, -7, 1, (-17 / 7 : ℚ)], Fit t := by
  unfold Fit
  decide +kernel

/-- **§ 20, p. 39, put right**: the value XV, printed `503/329`, has the wrong sign. -/
@[euler "E774, 39"]
theorem put_right_39 : Fit (-503 / 329) ∧ ¬ Fit (503 / 329) := by
  unfold Fit
  decide +kernel

/-- **§ 31, p. 44**: the first solution. -/
@[euler "E774, 44"]
theorem first_44 : Good (13 * 29 ^ 2 / (8 * 9 ^ 2)) (5 * 29 ^ 2 / (32 * 11 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 31, p. 44**: the second solution. -/
@[euler "E774, 44"]
theorem second_44 : Good (13 ^ 2 * 53 ^ 2 / (3 * 4 * 7 * 59 ^ 2))
    (37 * 13 ^ 2 * 53 ^ 2 / (3 * 7 * 4 ^ 2 * 5 ^ 2 * 19 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 31, p. 44, put right**: the third solution. -/
@[euler "E774, 44"]
theorem put_right_44 :
    Good (5 * 13 * 17 * 37 ^ 2 * 577 ^ 2 / (11 * 24 * 7 ^ 2 * 23 ^ 2 * 71 ^ 2))
      (37 ^ 2 * 577 ^ 2 / (2 * 528 * 599 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 31, p. 44**: the second number of the third solution as printed, `577` or `577²` in the
numerator, does not satisfy the first condition. -/
@[euler "E774, 44"]
theorem third_44 :
    ¬ Good (5 * 13 * 17 * 37 ^ 2 * 577 ^ 2 / (11 * 24 * 7 ^ 2 * 23 ^ 2 * 71 ^ 2))
      (13 * 17 * 37 ^ 2 * 577 / (6 * 7 * 528 * 599 ^ 2)) ∧
    ¬ Good (5 * 13 * 17 * 37 ^ 2 * 577 ^ 2 / (11 * 24 * 7 ^ 2 * 23 ^ 2 * 71 ^ 2))
      (13 * 17 * 37 ^ 2 * 577 ^ 2 / (6 * 7 * 528 * 599 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 32, p. 45**: the fourth solution. The second figure of `65519` is doubtful on the scan
(`65319`); the numbers of the same page give `65519`. -/
@[euler "E774, 45"]
theorem page_45 :
    Good (5 * 17 * 61 * 97 * 313 ^ 2 * 1312897 ^ 2 /
        (3 * 11 * 13 * 59 * 4 ^ 2 * 31 ^ 2 * 47 ^ 2 * 337 ^ 2 * 911 ^ 2))
      (313 ^ 2 * 1312897 ^ 2 / (3 * 11 * 13 * 8 ^ 2 * 59 * 65519 ^ 2)) := by
  unfold Good
  decide +kernel

/-! ### New values from known ones (§§ 14–19) -/

/-- **§ 14, p. 37**: the equation in `t` and `v`, `−3tt + 10t + 21 = 2vtt + 10tv + vv`. -/
def Curve (t v : ℚ) : Prop := -3 * t ^ 2 + 10 * t + 21 = 2 * v * t ^ 2 + 10 * t * v + v ^ 2

/-- **§ 14**: on it `(t + 3)(t + 7)(tt + 1)` is the square of `tt + 5t + v`. -/
@[euler "E774, 37"]
theorem section_14 {t v : ℚ} (h : Curve t v) :
    (t + 3) * (t + 7) * (t ^ 2 + 1) = (t ^ 2 + 5 * t + v) ^ 2 := by
  unfold Curve at h
  linear_combination h

/-- **§ 16**: the other value of `t` for the same `v`. -/
def nextT (t v : ℚ) : ℚ := 10 * (1 - v) / (2 * v + 3) - t

/-- **§ 16**: the other value of `v` for the same `t`. -/
def nextV (t v : ℚ) : ℚ := -2 * t * (t + 5) - v

/-- **§ 14**: `t + t′ = 10(1 − v)/(2v + 3)`: the new `t` is on the curve. -/
@[euler "E774, 37"]
theorem curve_nextT {t v : ℚ} (h : Curve t v) (hv : 2 * v + 3 ≠ 0) : Curve (nextT t v) v := by
  unfold Curve nextT at *
  set s := 10 * (1 - v) / (2 * v + 3)
  have hs : s * (2 * v + 3) = 10 * (1 - v) := div_mul_cancel₀ _ hv
  linear_combination h - (s - 2 * t) * hs

/-- **§ 14**: `v + v′ = −2t(t + 5)`: the new `v` is on the curve. -/
@[euler "E774, 37"]
theorem curve_nextV {t v : ℚ} (h : Curve t v) : Curve t (nextV t v) := by
  unfold Curve nextV at *
  linear_combination h

/-- **§ 15, pp. 37–38**: the known values, `t = 2, 1, −2, −3, −7` with their `v`, and
`v = −3/2`, `t = −3/4` for `t` infinite. -/
@[euler "E774, 37"]
theorem section_15 : Curve 2 1 ∧ Curve 2 (-29) ∧ Curve 1 2 ∧ Curve 1 (-14) ∧ Curve (-2) 1 ∧
    Curve (-2) 11 ∧ Curve (-3 / 4) (-3 / 2) ∧ Curve (-3) 6 ∧ Curve (-7) (-14) := by
  unfold Curve; norm_num

/-- **§ 16, p. 38**: from `t = 2`, `v = 1`: `t = −2, −2, 2, −82/11, 262/649` and
`v = 11, 1, −29, −919/121`. -/
@[euler "E774, 38"]
theorem section_16 : nextT 2 1 = -2 ∧ nextV (-2) 1 = 11 ∧ nextT (-2) 11 = -2 ∧
    nextV (-2) 11 = 1 ∧ nextT (-2) 1 = 2 ∧ nextV 2 1 = -29 ∧ nextT 2 (-29) = -82 / 11 ∧
    nextV (-82 / 11) (-29) = -919 / 121 ∧ nextT (-82 / 11) (-919 / 121) = 262 / 649 := by
  unfold nextT nextV; norm_num

/-- **§ 17, p. 38**: from `v = −3/2`, `t = −3/4`: `v = 63/8, 77/18` and `t = −35/12, 25/312`. The
last `v` is `−27537/5408`, not the printed `−164·27/(11·11)`. -/
@[euler "E774, 38"]
theorem section_17 : nextV (-3 / 4) (-3 / 2) = 63 / 8 ∧ nextT (-3 / 4) (63 / 8) = -35 / 12 ∧
    nextV (-35 / 12) (63 / 8) = 77 / 18 ∧ nextT (-35 / 12) (77 / 18) = 25 / 312 ∧
    nextV (25 / 312) (77 / 18) = -27537 / 5408 ∧ -27537 / 5408 ≠ (-(164 * 27) / (11 * 11) : ℚ) := by
  unfold nextT nextV; norm_num

/-- **§ 18, p. 38**: from `t = −3`, `v = 6`: `t = −1/3, −41/3, 267/31` and `v = −26/9, −9·26`. -/
@[euler "E774, 38"]
theorem section_18 : nextT (-3) 6 = -1 / 3 ∧ nextV (-1 / 3) 6 = -26 / 9 ∧
    nextT (-1 / 3) (-26 / 9) = -41 / 3 ∧ nextV (-41 / 3) (-26 / 9) = -9 * 26 ∧
    nextT (-41 / 3) (-9 * 26) = 267 / 31 := by
  unfold nextT nextV; norm_num

/-- **§ 19, p. 39**: from `t = −7`, `v = −14`: `t = 1, −17/7` and `v = 2, 514/49`, where the
print has `5 4`; the next `t` is `−503/329`, the value XV with its sign put right. -/
@[euler "E774, 39"]
theorem section_19 : nextT (-7) (-14) = 1 ∧ nextV 1 (-14) = 2 ∧ nextT 1 2 = -17 / 7 ∧
    nextV (-17 / 7) 2 = 514 / 49 ∧ nextT (-17 / 7) (514 / 49) = -503 / 329 := by
  unfold nextT nextV; norm_num

/-! ### The operations go on without end

With `X = −2v` and `Y = (4v + 6)t + 10v − 10`, a point `(t, v)` of the curve of § 14 gives a
point of the elliptic curve `Y² = X³ + 22X² + 16X + 352` (`toPoint`). The other root in `t` is the
opposite point (`toPoint_nextT`), the other root in `v` is `(3, 25)` minus the point
(`toPoint_nextV`), so one step of the chain of § 16 adds `(3, 25)` (`toPoint_step`). Along the
chain from `t = 2`, `v = 1`, `t` stays twice a `2`-adic unit and `v` stays `1` modulo `2` (`Kept`),
so `2v + 3` never vanishes. The point `(3, 25)` has infinite order: its double is `(−63/4, 325/8)`,
and once `‖X‖₂ ≥ 4`, doubling multiplies `‖X‖₂` by `4` (`deep_two`), which no torsion point allows
(`deep_nsmul_ne_zero`). -/

section Endless

open WeierstrassCurve Affine

/-- The Weierstrass curve `Y² = X³ + 22X² + 16X + 352`. With `X = −2v`, its right side is the
discriminant of the equation of § 14 read as `(2v + 3)tt + 10(v − 1)t + vv − 21 = 0`. -/
def weierstrass : WeierstrassCurve ℚ := ⟨0, 22, 0, 16, 352⟩

lemma weierstrass_Δ : weierstrass.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, weierstrass]
  norm_num

lemma weierstrass_nonsingular {x y : ℚ} (h : y ^ 2 = x ^ 3 + 22 * x ^ 2 + 16 * x + 352) :
    weierstrass.toAffine.Nonsingular x y := by
  rw [← equation_iff_nonsingular_of_Δ_ne_zero weierstrass_Δ, equation_iff]
  simp only [weierstrass]
  linear_combination h

lemma weierstrass_equation {x y : ℚ} (h : weierstrass.toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + 22 * x ^ 2 + 16 * x + 352 := by
  have h1 := h.1
  rw [equation_iff] at h1
  simp only [weierstrass] at h1
  linear_combination h1

lemma point_congr {x y x' y' : ℚ} {h : weierstrass.toAffine.Nonsingular x y}
    {h' : weierstrass.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

/-- The point `(−2v, (4v + 6)t + 10v − 10)` of the Weierstrass curve given by a point `(t, v)` of
the curve of § 14. -/
def toPoint (t v : ℚ) (h : Curve t v) : weierstrass.toAffine.Point :=
  .some (-2 * v) ((6 + 4 * v) * t + 10 * v - 10)
    (weierstrass_nonsingular (by unfold Curve at h; linear_combination (-(8 * v) - 12) * h))

/-- The point `(3, 25)`: the operation of § 16 adds it. -/
def rPoint : weierstrass.toAffine.Point :=
  .some 3 25 (weierstrass_nonsingular (by norm_num))

/-- The other root in `t` is the opposite point. -/
lemma toPoint_nextT {t v : ℚ} (h : Curve t v) (hv : 2 * v + 3 ≠ 0) :
    toPoint (nextT t v) v (curve_nextT h hv) = -toPoint t v h := by
  rw [toPoint, toPoint, Point.neg_some]
  refine point_congr rfl ?_
  have key : 10 * (1 - v) / (2 * v + 3) * (2 * v + 3) = 10 * (1 - v) := div_mul_cancel₀ _ hv
  simp only [negY, weierstrass, nextT]
  linear_combination 2 * key

/-- The other root in `v` is `(3, 25)` minus the point. -/
lemma toPoint_nextV {t v : ℚ} (h : Curve t v) :
    toPoint t (nextV t v) (curve_nextV h) = rPoint - toPoint t v h := by
  rw [sub_eq_add_neg, toPoint, toPoint, rPoint, Point.neg_some]
  by_cases hv : 2 * v + 3 = 0
  · have hv' : v = -3 / 2 := by linarith
    subst hv'
    have ht : t = -3 / 4 := by unfold Curve at h; linarith
    subst ht
    have hy : (25 : ℚ) ≠ weierstrass.toAffine.negY 3 25 := by
      simp only [negY, weierstrass]; norm_num
    rw [show Point.some (W' := weierstrass.toAffine) (-2 * (-3 / 2 : ℚ)) _ _ =
      Point.some 3 25 (weierstrass_nonsingular (by norm_num)) from point_congr (by norm_num)
        (by simp only [negY, weierstrass]; norm_num), Point.add_self_of_Y_ne hy]
    refine point_congr ?_ ?_
    · rw [slope_of_Y_ne rfl hy]; simp only [addX, negY, weierstrass, nextV]; norm_num
    · rw [slope_of_Y_ne rfl hy]; simp only [addY, addX, negAddY, negY, weierstrass, nextV]
      norm_num
  · have hx : (3 : ℚ) ≠ -2 * v := by intro hx; apply hv; linarith
    have hx' : (3 : ℚ) - -2 * v ≠ 0 := sub_ne_zero.mpr hx
    have hL : weierstrass.toAffine.slope 3 (-2 * v) 25
        (weierstrass.toAffine.negY (-2 * v) ((6 + 4 * v) * t + 10 * v - 10)) = 2 * t + 5 := by
      rw [slope_of_X_ne hx, div_eq_iff hx']
      simp only [negY, weierstrass]
      ring
    rw [Point.add_of_X_ne hx]
    refine point_congr ?_ ?_
    · rw [hL]; simp only [addX, weierstrass, nextV]; ring
    · rw [hL]; simp only [addY, addX, negAddY, negY, weierstrass, nextV]; ring


/-! The `2`-adic norm. -/

lemma pnorm_two : padicNorm 2 (2 : ℚ) = 1 / 2 := by
  have := padicNorm.padicNorm_p_of_prime (p := 2)
  rw [one_div]
  exact_mod_cast this

lemma pnorm_odd {m : ℕ} (hm : Odd m) : padicNorm 2 (m : ℚ) = 1 :=
  (padicNorm.nat_eq_one_iff m).mpr (by have := Nat.odd_iff.mp hm; omega)

lemma pnorm_int_le (z : ℤ) : padicNorm 2 (z : ℚ) ≤ 1 := padicNorm.of_int z

lemma pnorm_add_lt {a b M : ℚ} (ha : padicNorm 2 a < M) (hb : padicNorm 2 b < M) :
    padicNorm 2 (a + b) < M :=
  lt_of_le_of_lt padicNorm.nonarchimedean (max_lt ha hb)

lemma pnorm_add_le {a b M : ℚ} (ha : padicNorm 2 a ≤ M) (hb : padicNorm 2 b ≤ M) :
    padicNorm 2 (a + b) ≤ M :=
  le_trans padicNorm.nonarchimedean (max_le ha hb)

lemma pnorm_add_dom {a b : ℚ} (h : padicNorm 2 b < padicNorm 2 a) :
    padicNorm 2 (a + b) = padicNorm 2 a := by
  rw [padicNorm.add_eq_max_of_ne (ne_of_gt h), max_eq_left h.le]

lemma pnorm_int_mul_le (z : ℤ) (q : ℚ) : padicNorm 2 (z * q) ≤ padicNorm 2 q := by
  rw [padicNorm.mul]
  exact mul_le_of_le_one_left (padicNorm.nonneg _) (pnorm_int_le z)

lemma pnorm_five : padicNorm 2 (5 : ℚ) = 1 := by exact_mod_cast pnorm_odd (m := 5) (by decide)

lemma pnorm_mul_two (q : ℚ) : padicNorm 2 (2 * q) = padicNorm 2 q / 2 := by
  rw [padicNorm.mul, pnorm_two]; ring

/-- § 16: the chain of the operations, one step: the other root in `t`, then in `v`. -/
def step (p : ℚ × ℚ) : ℚ × ℚ := (nextT p.1 p.2, nextV (nextT p.1 p.2) p.2)

/-- § 16: the chain of the operations from `t = 2`, `v = 1`. -/
def chain (n : ℕ) : ℚ × ℚ := step^[n] (2, 1)

/-- What the chain keeps: the point is on the curve, `t` is twice a `2`-adic unit, and `v` is
`1` modulo `2`. -/
def Kept (p : ℚ × ℚ) : Prop :=
  Curve p.1 p.2 ∧ padicNorm 2 p.1 = 1 / 2 ∧ padicNorm 2 (p.2 - 1) ≤ 1 / 2

lemma pnorm_den {v : ℚ} (hv : padicNorm 2 (v - 1) ≤ 1 / 2) : padicNorm 2 (2 * v + 3) = 1 := by
  rw [show 2 * v + 3 = 5 + 2 * (v - 1) by ring, pnorm_add_dom, pnorm_five]
  rw [pnorm_five, pnorm_mul_two]
  linarith

lemma kept_step {p : ℚ × ℚ} (h : Kept p) : Kept (step p) := by
  obtain ⟨t, v⟩ := p
  obtain ⟨hc, ht, hv⟩ := h
  simp only at hc ht hv
  have hden := pnorm_den hv
  have hv0 : 2 * v + 3 ≠ 0 := fun e => by rw [e] at hden; simp at hden
  have ha : padicNorm 2 (10 * (1 - v) / (2 * v + 3)) ≤ 1 / 4 := by
    rw [padicNorm.div, hden, div_one, show 10 * (1 - v) = 2 * (5 * -(v - 1)) by ring,
      pnorm_mul_two, padicNorm.mul, pnorm_five, one_mul, padicNorm.neg]
    linarith
  have ht' : padicNorm 2 (nextT t v) = 1 / 2 := by
    rw [nextT, sub_eq_neg_add, pnorm_add_dom] <;> rw [padicNorm.neg, ht]
    linarith
  refine ⟨curve_nextV (curve_nextT hc hv0), ht', ?_⟩
  simp only [step]
  have h5 : padicNorm 2 (nextT t v + 5) ≤ 1 :=
    pnorm_add_le (by rw [ht']; norm_num) pnorm_five.le
  have h1 : padicNorm 2 (2 * (nextT t v * (nextT t v + 5))) ≤ 1 / 4 := by
    rw [pnorm_mul_two, padicNorm.mul, ht']
    nlinarith [padicNorm.nonneg (p := 2) (nextT t v + 5)]
  rw [nextV, show -2 * nextT t v * (nextT t v + 5) - v - 1 =
    -(2 * (nextT t v * (nextT t v + 5))) + (-(v - 1) + -2) by ring]
  refine pnorm_add_le (by rw [padicNorm.neg]; linarith) (pnorm_add_le ?_ ?_)
  · rwa [padicNorm.neg]
  · rw [padicNorm.neg, pnorm_two]

lemma kept_chain (n : ℕ) : Kept (chain n) := by
  induction n with
  | zero =>
    refine ⟨section_15.1, pnorm_two, ?_⟩
    simp [chain]
  | succ n ih =>
    rw [chain, Function.iterate_succ_apply']
    exact kept_step ih

lemma den_ne_zero {p : ℚ × ℚ} (h : Kept p) : 2 * p.2 + 3 ≠ 0 := fun e => by
  have := pnorm_den h.2.2
  rw [e] at this
  simp at this

lemma toPoint_congr {p q : ℚ × ℚ} (hp : Curve p.1 p.2) (hq : Curve q.1 q.2) (e : p = q) :
    toPoint p.1 p.2 hp = toPoint q.1 q.2 hq := by
  subst e
  rfl

/-- One step of the chain adds the point `(3, 25)`. -/
lemma toPoint_step {p : ℚ × ℚ} (h : Kept p) :
    toPoint (step p).1 (step p).2 (kept_step h).1 = toPoint p.1 p.2 h.1 + rPoint := by
  have e1 := toPoint_nextV (curve_nextT h.1 (den_ne_zero h))
  have e2 := toPoint_nextT h.1 (den_ne_zero h)
  exact e1.trans (by rw [e2, sub_neg_eq_add, add_comm])

lemma toPoint_chain (n : ℕ) :
    toPoint (chain n).1 (chain n).2 (kept_chain n).1 = toPoint 2 1 section_15.1 + n • rPoint := by
  induction n with
  | zero => simp [chain, toPoint]
  | succ n ih =>
    calc toPoint (chain (n + 1)).1 (chain (n + 1)).2 (kept_chain (n + 1)).1
        = toPoint (step (chain n)).1 (step (chain n)).2 (kept_step (kept_chain n)).1 :=
          toPoint_congr _ _ (by rw [chain, chain, Function.iterate_succ_apply'])
      _ = _ := by rw [toPoint_step (kept_chain n), ih, succ_nsmul, add_assoc]

/-! Doubling multiplies the `2`-adic norm of `X` by `4` once it is at least `4`. -/

lemma pnorm_pow (q : ℚ) (n : ℕ) : padicNorm 2 (q ^ n) = padicNorm 2 q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

lemma pnorm_four : padicNorm 2 (4 : ℚ) = 1 / 4 := by
  rw [show (4 : ℚ) = 2 * 2 by norm_num, pnorm_mul_two, pnorm_two]; norm_num

/-- A point `(x, y)` with `‖x‖₂ = 4 ^ k`. -/
def Deep (k : ℕ) (P : weierstrass.toAffine.Point) : Prop :=
  ∃ x y h, P = Point.some x y h ∧ padicNorm 2 x = 4 ^ k

lemma lt_pow_of_four {a : ℚ} (ha : 4 ≤ a) {i j : ℕ} (hij : i < j) : a ^ i < a ^ j :=
  pow_lt_pow_right₀ (by linarith) hij

lemma deep_two {k : ℕ} (hk : 1 ≤ k) {P : weierstrass.toAffine.Point} (hP : Deep k P) :
    Deep (k + 1) (2 • P) := by
  obtain ⟨x, y, h, rfl, hx⟩ := hP
  have hy2 := weierstrass_equation h
  have ha : 4 ≤ padicNorm 2 x := by
    rw [hx]; exact le_self_pow₀ (by norm_num) (by omega)
  have hc : padicNorm 2 (y ^ 2) = padicNorm 2 x ^ 3 := by
    rw [hy2, show x ^ 3 + 22 * x ^ 2 + 16 * x + 352 =
      x ^ 3 + (((22 : ℤ) : ℚ) * x ^ 2 + (((16 : ℤ) : ℚ) * x + ((352 : ℤ) : ℚ))) by push_cast; ring,
      pnorm_add_dom, pnorm_pow]
    rw [pnorm_pow]
    refine pnorm_add_lt (lt_of_le_of_lt (pnorm_int_mul_le _ _) ?_)
      (pnorm_add_lt (lt_of_le_of_lt (pnorm_int_mul_le _ _) ?_) (lt_of_le_of_lt (pnorm_int_le _) ?_))
    · rw [pnorm_pow]; exact lt_pow_of_four ha (by norm_num)
    · simpa using lt_pow_of_four ha (i := 1) (j := 3) (by norm_num)
    · simpa using lt_pow_of_four ha (i := 0) (j := 3) (by norm_num)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [show (0 : ℚ) ^ 2 = 0 by norm_num, padicNorm.zero] at hc
    have : 0 < padicNorm 2 x ^ 3 := by positivity
    linarith
  have hy : y ≠ weierstrass.toAffine.negY x y := by
    simp only [negY, weierstrass]
    intro e
    exact hy0 (by linarith)
  rw [two_nsmul, Point.add_self_of_Y_ne hy]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [slope_of_Y_ne rfl hy]
  have hL : (3 * x ^ 2 + 2 * weierstrass.a₂ * x + weierstrass.a₄ - weierstrass.a₁ * y) /
      (y - weierstrass.toAffine.negY x y) * (2 * y) = 3 * x ^ 2 + 44 * x + 16 := by
    rw [div_mul_eq_mul_div,
      div_eq_iff (by simp only [negY, weierstrass]; intro e; exact hy0 (by linarith))]
    simp only [negY, weierstrass]
    ring
  generalize (3 * x ^ 2 + 2 * weierstrass.a₂ * x + weierstrass.a₄ - weierstrass.a₁ * y) /
      (y - weierstrass.toAffine.negY x y) = L at hL ⊢
  have h1 : weierstrass.toAffine.addX x x L =
      ((3 * x ^ 2 + 44 * x + 16) ^ 2 - (22 + 2 * x) * (4 * y ^ 2)) / (4 * y ^ 2) := by
    simp only [addX, weierstrass]
    rw [eq_div_iff (by positivity)]
    linear_combination (L * (2 * y) + (3 * x ^ 2 + 44 * x + 16)) * hL
  have h2 : (3 * x ^ 2 + 44 * x + 16) ^ 2 - (22 + 2 * x) * (4 * y ^ 2) =
      x ^ 4 + (((-32 : ℤ) : ℚ) * x ^ 2 + (((-2816 : ℤ) : ℚ) * x + ((-30720 : ℤ) : ℚ))) := by
    rw [hy2]; push_cast; ring
  rw [h1, h2, padicNorm.div, padicNorm.mul, pnorm_four, hc, pnorm_add_dom, pnorm_pow]
  · rw [hx]; field_simp; ring
  rw [pnorm_pow]
  refine pnorm_add_lt (lt_of_le_of_lt (pnorm_int_mul_le _ _) ?_)
    (pnorm_add_lt (lt_of_le_of_lt (pnorm_int_mul_le _ _) ?_) (lt_of_le_of_lt (pnorm_int_le _) ?_))
  · rw [pnorm_pow]; exact lt_pow_of_four ha (by norm_num)
  · simpa using lt_pow_of_four ha (i := 1) (j := 4) (by norm_num)
  · simpa using lt_pow_of_four ha (i := 0) (j := 4) (by norm_num)

lemma deep_pow {k : ℕ} (hk : 1 ≤ k) {P : weierstrass.toAffine.Point} (hP : Deep k P) (j : ℕ) :
    Deep (k + j) (2 ^ j • P) := by
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    rw [pow_succ', mul_smul]
    exact deep_two (k := k + j) (by omega) ih

lemma deep_unique {k l : ℕ} {P : weierstrass.toAffine.Point} (hk : Deep k P) (hl : Deep l P) :
    k = l := by
  obtain ⟨x, y, h, rfl, hx⟩ := hk
  obtain ⟨x', y', h', e, hx'⟩ := hl
  simp only [Point.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact pow_right_injective₀ (by norm_num : (0 : ℚ) < 4) (by norm_num) (hx.symm.trans hx')

/-- A point with `‖x‖₂ ≥ 4` is of infinite order. -/
lemma deep_nsmul_ne_zero {k : ℕ} (hk : 1 ≤ k) {P : weierstrass.toAffine.Point} (hP : Deep k P)
    {m : ℕ} (hm : m ≠ 0) : m • P ≠ 0 := by
  obtain ⟨a, m', hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  intro h0
  have hP1 : Deep (k + a) (2 ^ a • P) := deep_pow hk hP a
  have h1 : m' • 2 ^ a • P = 0 := by rw [← mul_smul, mul_comm]; exact h0
  have hmod := Nat.ModEq.pow_totient (Nat.Coprime.symm (Odd.coprime_two_right hodd))
  have he : 0 < Nat.totient m' := Nat.totient_pos.mpr hodd.pos
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmod.symm
  have h2 : 2 ^ Nat.totient m' • 2 ^ a • P = 2 ^ a • P := by
    have : 2 ^ Nat.totient m' = c * m' + 1 := by
      have := Nat.one_le_two_pow (n := Nat.totient m'); rw [mul_comm]; omega
    rw [this, add_smul, one_smul, mul_smul, h1, nsmul_zero, zero_add]
  have := deep_unique (deep_pow (by omega) hP1 (Nat.totient m')) (h2 ▸ hP1)
  omega

lemma deep_rPoint : Deep 1 (2 • rPoint) := by
  have hy : (25 : ℚ) ≠ weierstrass.toAffine.negY 3 25 := by
    simp only [negY, weierstrass]; norm_num
  rw [two_nsmul, rPoint, Point.add_self_of_Y_ne hy]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [slope_of_Y_ne rfl hy]
  simp only [addX, negY, weierstrass]
  conv_lhs => arg 2; norm_num
  rw [padicNorm.neg, padicNorm.div, pnorm_four, show (63 : ℚ) = ((63 : ℕ) : ℚ) by norm_num,
    pnorm_odd (by decide)]
  norm_num

/-- The point `(3, 25)` is of infinite order. -/
lemma rPoint_nsmul_ne_zero {m : ℕ} (hm : m ≠ 0) : m • rPoint ≠ 0 := fun h =>
  deep_nsmul_ne_zero le_rfl deep_rPoint hm (by rw [smul_comm, h, nsmul_zero])

/-- **§§ 14–16, pp. 37–38**: the operations go on without end: along the chain from `t = 2`,
`v = 1` the point stays on the curve and `2v + 3` never vanishes, so the other root in `t` is
always defined. -/
@[euler "E774, 38"]
theorem chain_endless (n : ℕ) : Curve (chain n).1 (chain n).2 ∧ 2 * (chain n).2 + 3 ≠ 0 :=
  ⟨(kept_chain n).1, den_ne_zero (kept_chain n)⟩

/-- **§§ 14–16, pp. 37–38**: and they give new values each time: the chain from `t = 2`, `v = 1`
never comes back to a point it has passed. -/
@[euler "E774, 38"]
theorem chain_injective : Function.Injective chain := by
  intro n m e
  have h := toPoint_congr (kept_chain n).1 (kept_chain m).1 e
  rw [toPoint_chain, toPoint_chain] at h
  have hnm : n • rPoint = m • rPoint := add_left_cancel h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply rPoint_nsmul_ne_zero (m := m - n) (by omega)
    rw [show m = m - n + n by omega, add_smul] at hnm
    simpa using hnm.symm
  · apply rPoint_nsmul_ne_zero (m := n - m) (by omega)
    rw [show n = n - m + m by omega, add_smul] at hnm
    simpa using hnm

lemma fit_of_curve {t v : ℚ} (h : Curve t v) : Fit t :=
  ⟨t ^ 2 + 5 * t + v, by rw [section_14 h]; ring⟩

lemma finite_curve_v (t : ℚ) : {v : ℚ | Curve t v}.Finite := by
  by_cases hne : ∃ v₀, Curve t v₀
  · obtain ⟨v₀, h₀⟩ := hne
    refine (Set.toFinite {v₀, nextV t v₀}).subset fun w hw => ?_
    have hw' : Curve t w := hw
    unfold Curve at h₀ hw'
    have : (w - v₀) * (w - nextV t v₀) = 0 := by
      unfold nextV; linear_combination h₀ - hw'
    rcases mul_eq_zero.mp this with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr (sub_eq_zero.mp e)
  · exact Set.finite_empty.subset fun w hw => hne ⟨w, hw⟩

lemma infinite_fit_two : Set.Infinite {t : ℚ | Fit t ∧ padicNorm 2 t = 1 / 2} := by
  intro hfin
  have hcurve : {p : ℚ × ℚ | Curve p.1 p.2 ∧ padicNorm 2 p.1 = 1 / 2}.Finite := by
    refine (hfin.biUnion (t := fun t => ({t} : Set ℚ) ×ˢ {v | Curve t v})
      fun t _ => (Set.finite_singleton t).prod (finite_curve_v t)).subset ?_
    rintro ⟨t, v⟩ ⟨hp, ht⟩
    exact Set.mem_biUnion (x := t) ⟨fit_of_curve hp, ht⟩ ⟨rfl, hp⟩
  exact Set.infinite_range_of_injective chain_injective
    (hcurve.subset (by rintro _ ⟨n, rfl⟩; exact ⟨(kept_chain n).1, (kept_chain n).2.1⟩))

/-- **§§ 13–16**: there are infinitely many `t` with `(t + 3)(t + 7)(tt + 1)` a square. -/
@[euler "E774, 38"]
theorem infinite_fit : Set.Infinite {t : ℚ | Fit t} :=
  infinite_fit_two.mono fun _ => And.left

/-! ### Infinitely many solutions of the problem of E405 -/

/-- § 12 with `a = t`, `b = 1`: the numbers `p`, `q`, `r`, `s`. -/
def pOf (t : ℚ) : ℚ := (t + 1) * (t + 2)

/-- § 12 with `a = t`, `b = 1`. -/
def qOf (t : ℚ) : ℚ := 3 - t

/-- § 12 with `a = t`, `b = 1`. -/
def rOf (t : ℚ) : ℚ := 4 * (t + 2)

/-- § 12 with `a = t`, `b = 1`. -/
def sOf (t : ℚ) : ℚ := t ^ 2 + 4 * t - 1

/-- § 30: the first number of the rule of p. 44. -/
def xOf (t : ℚ) : ℚ :=
  (pOf t ^ 2 + qOf t ^ 2) * (rOf t ^ 2 + sOf t ^ 2) / (2 * pOf t * qOf t * (rOf t ^ 2 - sOf t ^ 2))

/-- § 30: the second number of the rule of p. 44. -/
def yOf (t : ℚ) : ℚ :=
  (pOf t ^ 2 + qOf t ^ 2) * (rOf t ^ 2 + sOf t ^ 2) / (2 * rOf t * sOf t * (pOf t ^ 2 - qOf t ^ 2))

lemma pnorm_one_of {t c : ℚ} (ht : padicNorm 2 t = 1 / 2) (hc : padicNorm 2 c = 1) (a b : ℤ) :
    padicNorm 2 (a * t ^ 2 + b * t + c) = 1 := by
  rw [add_comm, pnorm_add_dom, hc]
  rw [hc]
  refine lt_of_le_of_lt (pnorm_add_le (le_trans (pnorm_int_mul_le _ _) ?_)
    (le_trans (pnorm_int_mul_le _ _) ht.le)) (by norm_num)
  rw [pnorm_pow, ht]
  norm_num

lemma pnorm_odd_int {c : ℤ} (hc : Odd c) : padicNorm 2 (c : ℚ) = 1 :=
  (padicNorm.int_eq_one_iff c).mpr (by
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, ← even_iff_two_dvd]
    exact Int.not_even_iff_odd.mpr hc)

lemma pqrs_ne {t : ℚ} (ht : padicNorm 2 t = 1 / 2) (h2 : t ≠ -2) :
    pOf t ≠ 0 ∧ qOf t ≠ 0 ∧ rOf t ≠ 0 ∧ sOf t ≠ 0 ∧ pOf t ^ 2 - qOf t ^ 2 ≠ 0 ∧
      rOf t ^ 2 - sOf t ^ 2 ≠ 0 ∧ t + 3 ≠ 0 ∧ t + 7 ≠ 0 := by
  have hn : ∀ (a b c : ℤ), Odd c → ((a : ℚ) * t ^ 2 + b * t + (c : ℚ)) ≠ 0 := by
    intro a b c hc e
    have := pnorm_one_of ht (pnorm_odd_int hc) a b
    rw [e, padicNorm.zero] at this
    norm_num at this
  have h3 : t + 3 ≠ 0 := by simpa using hn 0 1 3 (by decide)
  have h7 : t + 7 ≠ 0 := by simpa using hn 0 1 7 (by decide)
  have h1 : t + 1 ≠ 0 := by simpa using hn 0 1 1 (by decide)
  have hq : qOf t ≠ 0 := fun e => hn 0 (-1) 3 (by decide)
    (by simp only [qOf] at e; push_cast; linear_combination e)
  have hs5 : t ^ 2 + 2 * t + 5 ≠ 0 := fun e => hn 1 2 5 (by decide)
    (by push_cast; linear_combination e)
  have h9 : 9 - t ^ 2 ≠ 0 := fun e => hn (-1) 0 9 (by decide)
    (by push_cast; linear_combination e)
  have hs : sOf t ≠ 0 := fun e => hn 1 4 (-1) (by decide)
    (by simp only [sOf] at e; push_cast; linear_combination e)
  have h2' : t + 2 ≠ 0 := fun e => h2 (by linarith)
  have hp : pOf t ≠ 0 := mul_ne_zero h1 h2'
  have hr : rOf t ≠ 0 := mul_ne_zero (by norm_num) h2'
  have hpq : pOf t ^ 2 - qOf t ^ 2 ≠ 0 := by
    rw [show pOf t ^ 2 - qOf t ^ 2 = sOf t * (t ^ 2 + 2 * t + 5) by
      simp only [pOf, qOf, sOf]; ring]
    exact mul_ne_zero hs hs5
  have hrs : rOf t ^ 2 - sOf t ^ 2 ≠ 0 := by
    rw [show rOf t ^ 2 - sOf t ^ 2 = (9 - t ^ 2) * ((t + 1) * (t + 7)) by
      simp only [rOf, sOf]; ring]
    exact mul_ne_zero h9 (mul_ne_zero h1 h7)
  exact ⟨hp, hq, hr, hs, hpq, hrs, h3, h7⟩

lemma good_of_fit {t : ℚ} (hf : Fit t) (ht : padicNorm 2 t = 1 / 2) (h2 : t ≠ -2) :
    Good (xOf t) (yOf t) := by
  obtain ⟨hp, hq, hr, hs, hpq, hrs, h3, h7⟩ := pqrs_ne ht h2
  obtain ⟨m, hm⟩ := hf
  have h36 := page_36 t 1 (pOf t) (qOf t) (rOf t) (sOf t) (by simp only [pOf]; ring)
    (by simp only [qOf]; ring) (by simp only [rOf]; ring) (by simp only [sOf]; ring)
  have h37 : (4 * (t + 7) * (3 + t)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) h7) ?_
    rwa [add_comm]
  have h36' : pOf t * qOf t * (pOf t ^ 4 - qOf t ^ 4) =
      rOf t * sOf t * (rOf t ^ 4 - sOf t ^ 4) * (t ^ 2 + 1) / (4 * (t + 7) * (3 + t)) := by
    rw [eq_div_iff h37]; linear_combination h36
  refine page_44 hp hq hr hs hpq hrs ⟨rOf t * sOf t * (rOf t ^ 4 - sOf t ^ 4) * m /
    (2 * (t + 7) * (t + 3)), ?_⟩
  rw [h36']
  have h3' : 3 + t ≠ 0 := by rwa [add_comm]
  field_simp
  linear_combination 4 * (rOf t ^ 4 - sOf t ^ 4) ^ 2 * (t + 3) * hm

open Polynomial in
lemma finite_fiber (x₀ : ℚ) :
    {t : ℚ | 2 * pOf t * qOf t * (rOf t ^ 2 - sOf t ^ 2) ≠ 0 ∧ xOf t = x₀}.Finite := by
  let pP : ℚ[X] := (X + 1) * (X + 2)
  let qP : ℚ[X] := 3 - X
  let rP : ℚ[X] := 4 * (X + 2)
  let sP : ℚ[X] := X ^ 2 + 4 * X - 1
  let Q : ℚ[X] := (pP ^ 2 + qP ^ 2) * (rP ^ 2 + sP ^ 2) - C x₀ * (2 * pP * qP * (rP ^ 2 - sP ^ 2))
  have hQ : Q ≠ 0 := fun e => by
    have := congrArg (eval 3) e
    simp [Q, pP, qP, rP, sP] at this
    norm_num at this
  refine (Q.roots.toFinset.finite_toSet).subset fun t ⟨hD, hx⟩ => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
  rw [xOf, div_eq_iff hD] at hx
  simp only [Q, pP, qP, rP, sP, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C,
    eval_ofNat, eval_one]
  simp only [pOf, qOf, rOf, sOf] at hx
  linear_combination hx

/-- **§ 30, p. 44, with § 16**: the problem of E405 has infinitely many solutions: the rule of
p. 44 applied to the values of `t` given by the chain from `t = 2`, `v = 1`. -/
@[euler "E774, 44"]
theorem infinite_good : Set.Infinite {xy : ℚ × ℚ | Good xy.1 xy.2} := by
  have hS := infinite_fit_two.sdiff (Set.finite_singleton (-2 : ℚ))
  intro hfin
  have himg : ((fun t => (xOf t, yOf t)) ''
      ({t : ℚ | Fit t ∧ padicNorm 2 t = 1 / 2} \ {-2})).Finite :=
    hfin.subset (by rintro _ ⟨t, ⟨⟨hf, ht⟩, h2⟩, rfl⟩; exact good_of_fit hf ht h2)
  refine hS ((himg.biUnion fun b _ => finite_fiber b.1).subset fun t htS => ?_)
  obtain ⟨⟨_, ht⟩, h2⟩ := htS
  obtain ⟨hp, hq, -, -, -, hrs, -, -⟩ := pqrs_ne ht h2
  exact Set.mem_biUnion (x := (xOf t, yOf t)) ⟨t, ⟨⟨‹_›, ht⟩, h2⟩, rfl⟩
    ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hq) hrs, rfl⟩

end Endless

end Euler.E774
