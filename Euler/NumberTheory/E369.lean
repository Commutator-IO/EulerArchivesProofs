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
# Euler, E369: how to test very large numbers for primality (pp. 67–88)

Leonhard Euler, « Quomodo numeri praemagni sint explorandi, utrum sint primi nec ne », Novi
Commentarii academiae scientiarum Petropolitanae 13 (1769), pp. 67–88.

**What the pages state.** Page 68 (§ 2): a prime `4n + 1` is a sum of two squares `aa + bb`, in
one way only; so a number `4n + 1` that is a sum of two squares in one way only is prime, one
that is not a sum of two squares, or is one in more than one way, is not, and from
`aa + bb = cc + dd` the fractions `p/q = (a ± c)/(b ± d)` give a common divisor of `N` and
`pp + qq`. Page 69 (§ 3): of `aa + bb = 4n + 1` one root is even, the other odd; the squares
above the half are about `(1 − 1/√2) √(4n+1) = 5/17 √(4n+1)` in number. Pages 69–70 (§ 4): `101`
less `100, 81, 64` leaves `1, 20, 37`, one square only, so `101` is prime; squares never have the
forms `3m + 2`, `5m + 2`, `5m + 3`, `8m + 5`. Pages 70–71 (§ 5): if `xx + yy` is `3m + 2`, then
`x, y = 3p ± 1`; if `5m + 2`, `5p ± 1`; if `5m + 3`, `5p ± 2`; if `8m + 5`, the even root is
`4p + 2`; hence for `3m + 2 = 5m + 2` the roots are `15p ± (1, 4)`, for `3m + 2 = 5m + 3`
`15p ± (2, 7)`. Pages 71–72 (§§ 6–7): these species of `4n + 1` are `60n + 17` and `60n + 53`.
Page 73 (§ 8): for `N = 16n + 1, 5, 9, 13`, `x` even and `y` odd, `x = 4m, 4m ± 2, 4m, 4m ± 2`
and `y = 8p ± 1, 8p ± 1, 8p ± 3, 8p ± 3`; (§ 9) the combined table modulo `240`. Page 74
(§ 10): for `N = 32n + 5, 13, 21, 29`, `x = 4m ± 2` and `y = 16p ± 1, 3, 7, 5`, and the table of
the eight species `480n + 77, 197, 317, 437, 53, 173, 293, 413`. Page 75 (§ 11): the squares
`(240λ ± a)²` have first differences `57600(2λ + 1) ± 480a` and second differences `115200`.
Page 75 (§ 12, *Problema*): for `N` of one of the eight species, the odd root `a` of
`N = aa + zz` is `±19, 29, 61, 109`, … modulo `240` (the table); pages 75–76: subtract the
squares `(240λ ± a)²` and count the square residues: one only means `N` prime, none or several
mean `N` composite. Pages 76–77 (§ 14, Coroll. 2): for `N` at most a million the squares stop
below `(1200 ± a)²`, « not up to `9` » of them for each `a`, fewer than `36` in all. Pages 78–79
(§ 17): `481037 = 1002·480 + 77`; two squares occur; `481037 = 434² + 541² = 586² + 371²`,
`p/q = 6/1` or `85/76`, the divisors `37` and `13001`. Pages 79–81 (§ 18): `829853 = 1728·480 +
413 = 482² + 773² = 382² + 827²`, factors `257` and `3229`. Pages 81–82 (§ 19):
`2400317 = 5000·480 + 317`, two squares, factors `53·45289`. Pages 82–85 (§ 20):
`3861317 = 8044·480 + 197`, one square only, so `3861317` is prime, `= 1714² + 961²`. Page 85
(§ 21): the common rule would divide by every prime up to `1965`; `3862997 = 8047·480 + 437` is
prime as well. Pages 86–87: Theorems 1–16: if `xx + yy = 9n + 1, 4, 7`, then `x = 3p` or
`x = 9p ± 1, 2, 4`; if `3n + 2`, `x = 3p ± 1`; if `5n + 2`, `5n + 3`, `x = 5p ± 1`, `5p ± 2`; if
`xx + yy = 25n + 1, 4, 6, 9, 11, 14, 16, 19, 21, 24`, then `x = 5p` or
`x = 25p ± 1, 2, 9, 3, 6, 8, 4, 12, 11, 7`. Pages 87–88 (*Conclusio*): if
`xx + yy = 14400n + 11401`, the odd root is `480m ± (75, 195)`, `1440m ± (85, 355, 445, 715)`,
`2400m ± (99, 501, 651, 1149)` or `7200m ± (149, 949, 1301, 1949, 2101, 2749, 3101, 3299)`;
with `n = 700`, `10091401 = 1251² + 2920²` in one way only, so it is prime.

**What this file proves.** Theorems 1–16 for every pair of integers, through `ZMod 9`, `ZMod 3`,
`ZMod 5` and `ZMod 25` (`sq_add_sq_zmod` brings an integer statement down to a finite check by
`decide`); the consequences of § 5 and the species of §§ 6–7; the tables of § 8 (modulo `16`), of
§ 10 (modulo `32`) and of § 12 (the odd root modulo `240` for the eight species modulo `480`, from
the tables modulo `32`, `3` and `5` and the Chinese remainder theorem); the differences of § 11;
the bound of § 14 (at most nine squares for each `a`); the *Conclusio*, for every odd root; and
the worked numbers: the forms modulo `480`, the square residues of the tableaux, the two
decompositions, the fractions `p/q`, the factorisations, and the primality of `101`,
`3861317`, `3862997` and `10091401` (`norm_num`). Page 68: a prime `4n + 1` is a sum of two
squares (Mathlib's `Nat.Prime.sq_add_sq`). Page 69: the root count `1 − 1/√2` is within `1/500`
of `5/17`.

**Where they differ.**
* The criterion of § 2 and of the *Problema* (§ 12) is wrong as stated: one decomposition only
  does not make `N` prime. `2597 = 7²·53` is of the species `480n + 197` and is `14² + 49²` in one
  way only, yet it is not prime (`unique_decomposition_not_prime`): Euler's procedure finds the
  single square residue `2597 − 49² = 14²` and would declare it prime. The decomposition must also
  be primitive (`gcd(14, 49) = 7` here); with that hypothesis the criterion is true, but its proof
  (that a composite `4n + 1` with a primitive decomposition has a second one) is not formalised.
  Euler's own examples are not affected: `3861317`, `3862997` and `10091401` are prime
  (`norm_num`), and the composite ones have the factors he gives.
* § 14: for each `a` the squares `(240λ ± a)²` that can be subtracted from `N ≤ 10⁶` are at most
  nine (`at_most_nine_squares`), not fewer than nine as « non ad 9 vsque ascendet » reads: for
  `a = 1` and `N = 960197 = 2000·480 + 197` all nine are below `N` (`nine_squares`). Euler's
  total « fewer than 36 » is not formalised.
* The tables of §§ 8, 10 and 12 are stated with the parity Euler assumes (`x` even, `y` odd)
  made a hypothesis; Theorems 1–16 hold for either root, as Euler states them. The four families
  of the *Conclusio* are the cases `15 ∣ x`, `5 ∣ x` only, `3 ∣ x` only, and neither.
* The transcription's notes are slips of the printer (a missing parenthesis on p. 69, *etit*
  on p. 70, dashes in the tableaux of § 19), not of Euler.

Left out: the combined table of § 9 and the even-root columns of §§ 9, 10 and 12 (they follow the
same pattern), the arithmetic progressions of §§ 6–7, every intermediate number of the eight
tableaux (only the square residues are checked), the uniqueness of the decompositions found
(that the listed squares are the only ones), the uniqueness part of § 2 for primes and the rule
of the common divisor of § 2 in general (Mathlib has neither), and Coroll. 3.
-/

namespace Euler.E369

open Real

/-! ### The reduction to `ZMod n` -/

/-- If every solution of `u² + v² = r` in `ZMod n` satisfies `P` (read on the representatives
`0, …, n − 1`), then every integer solution of `x² + y² ≡ r (mod n)` satisfies `P`, read on
`x % n` and `y % n`. -/
theorem sq_add_sq_zmod {n : ℕ} [NeZero n] {r : ℤ} (P : ℤ → ℤ → Prop)
    (hP : ∀ u v : ZMod n, u ^ 2 + v ^ 2 = (r : ZMod n) → P (u.val : ℤ) (v.val : ℤ))
    {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ r [ZMOD n]) : P (x % n) (y % n) := by
  have h' := (ZMod.intCast_eq_intCast_iff _ _ n).mpr h
  push_cast at h'
  have := hP _ _ h'
  rwa [ZMod.val_intCast, ZMod.val_intCast] at this

/-- The same for one square: if no `u² = r` in `ZMod n`, then no `x² ≡ r (mod n)`. -/
theorem sq_zmod {n : ℕ} [NeZero n] {r : ℤ} (hP : ∀ u : ZMod n, u ^ 2 ≠ (r : ZMod n)) (x : ℤ) :
    ¬x ^ 2 ≡ r [ZMOD n] := by
  intro h
  have h' := (ZMod.intCast_eq_intCast_iff _ _ n).mpr h
  push_cast at h'
  exact hP _ h'

/-! ### Page 68: primes `4n + 1` -/

/-- **p. 68**: a prime of the form `4n + 1` is a sum of two squares (Fermat, proved by Euler).
Mathlib's `Nat.Prime.sq_add_sq`. -/
@[euler "E369, 68"]
theorem prime_sq_add_sq {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  haveI := Fact.mk hp
  exact Nat.Prime.sq_add_sq (by omega)

/-! ### Pages 69–70: first remarks -/

/-- **p. 69**: if `xx + yy = 4n + 1`, one of `x`, `y` is even and the other odd. -/
@[euler "E369, 69"]
theorem parity {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 1 [ZMOD 4]) : (x + y) % 2 = 1 := by
  have d : ∀ u v : ZMod 4, u ^ 2 + v ^ 2 = ((1 : ℤ) : ZMod 4) →
      ((u.val : ℤ) + (v.val : ℤ)) % 2 = 1 := by
    decide +kernel
  have h' : (x % 4 + y % 4) % 2 = 1 :=
    sq_add_sq_zmod (n := 4) (fun u v ↦ (u + v) % 2 = 1) d h
  omega

/-- **p. 69**: the proportion of the squares to subtract that lie above the half,
`1 − 1/√2 = 0.2929…`, is `5/17 = 0.2941…` to within `1/500`. -/
@[euler "E369, 69"]
theorem one_sub_inv_sqrt_two_approx : |(1 - 1 / √2) - 5 / 17| < 1 / 500 := by
  rw [← Real.sqrt_div_self', abs_lt]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith [h2, h0]

/-- **pp. 69–70**: `101` less `100, 81, 64` leaves `1, 20, 37`; only `1` is a square, and `101` is
prime. -/
@[euler "E369, 69–70"]
theorem example_101 :
    (101 - 10 ^ 2 = 1 ^ 2 ∧ 101 - 9 ^ 2 = 20 ∧ 101 - 8 ^ 2 = 37) ∧
      (∀ k < 7, k ^ 2 ≠ 20 ∧ k ^ 2 ≠ 37) ∧ Nat.Prime 101 := by
  refine ⟨by norm_num, by decide, by norm_num⟩

/-- **p. 70**: no square has the form `3m + 2`, `5m + 2`, `5m + 3` or `8m + 5`. -/
@[euler "E369, 70"]
theorem sq_not_mod (x : ℤ) :
    ¬x ^ 2 ≡ 2 [ZMOD 3] ∧ ¬x ^ 2 ≡ 2 [ZMOD 5] ∧ ¬x ^ 2 ≡ 3 [ZMOD 5] ∧ ¬x ^ 2 ≡ 5 [ZMOD 8] :=
  ⟨sq_zmod (n := 3) (by decide) x, sq_zmod (n := 5) (by decide) x,
    sq_zmod (n := 5) (by decide) x, sq_zmod (n := 8) (by decide) x⟩

/-! ### Pages 86–87: Theorems 1–16 -/

/-- Theorems 1–3, the pattern: from the residues modulo `9`. -/
theorem roots_mod_nine {x y r : ℤ} (c : ℤ)
    (hP : ∀ u v : ZMod 9, u ^ 2 + v ^ 2 = (r : ZMod 9) →
      (u.val : ℤ) % 3 = 0 ∨ (u.val : ℤ) = c ∨ (u.val : ℤ) = 9 - c)
    (h : x ^ 2 + y ^ 2 ≡ r [ZMOD 9]) : 3 ∣ x ∨ x ≡ c [ZMOD 9] ∨ x ≡ -c [ZMOD 9] := by
  have h' : x % 9 % 3 = 0 ∨ x % 9 = c ∨ x % 9 = 9 - c :=
    sq_add_sq_zmod (n := 9) (fun u _ ↦ u % 3 = 0 ∨ u = c ∨ u = 9 - c) hP h
  unfold Int.ModEq
  omega

/-- Theorems 7–16, the pattern: from the residues modulo `25`. -/
theorem roots_mod_twenty_five {x y r : ℤ} (c : ℤ)
    (hP : ∀ u v : ZMod 25, u ^ 2 + v ^ 2 = (r : ZMod 25) →
      (u.val : ℤ) % 5 = 0 ∨ (u.val : ℤ) = c ∨ (u.val : ℤ) = 25 - c)
    (h : x ^ 2 + y ^ 2 ≡ r [ZMOD 25]) : 5 ∣ x ∨ x ≡ c [ZMOD 25] ∨ x ≡ -c [ZMOD 25] := by
  have h' : x % 25 % 5 = 0 ∨ x % 25 = c ∨ x % 25 = 25 - c :=
    sq_add_sq_zmod (n := 25) (fun u _ ↦ u % 5 = 0 ∨ u = c ∨ u = 25 - c) hP h
  unfold Int.ModEq
  omega

/-- **p. 86, Th. 1**: if `xx + yy = 9n + 1`, then `x = 3p` or `x = 9p ± 1`. -/
@[euler "E369, 86"]
theorem theorem_1 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 1 [ZMOD 9]) :
    3 ∣ x ∨ x ≡ 1 [ZMOD 9] ∨ x ≡ -1 [ZMOD 9] :=
  roots_mod_nine 1 (by decide +kernel) h

/-- **p. 86, Th. 2**: if `xx + yy = 9n + 4`, then `x = 3p` or `x = 9p ± 2`. -/
@[euler "E369, 86"]
theorem theorem_2 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 4 [ZMOD 9]) :
    3 ∣ x ∨ x ≡ 2 [ZMOD 9] ∨ x ≡ -2 [ZMOD 9] :=
  roots_mod_nine 2 (by decide +kernel) h

/-- **p. 86, Th. 3**: if `xx + yy = 9n + 7`, then `x = 3p` or `x = 9p ± 4`. -/
@[euler "E369, 86"]
theorem theorem_3 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 7 [ZMOD 9]) :
    3 ∣ x ∨ x ≡ 4 [ZMOD 9] ∨ x ≡ -4 [ZMOD 9] :=
  roots_mod_nine 4 (by decide +kernel) h

/-- **p. 86, Th. 4** (and p. 70, § 5): if `xx + yy = 3n + 2`, then `x = 3p ± 1`. -/
@[euler "E369, 86"]
theorem theorem_4 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 2 [ZMOD 3]) :
    x ≡ 1 [ZMOD 3] ∨ x ≡ -1 [ZMOD 3] := by
  have d : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = ((2 : ℤ) : ZMod 3) →
      (u.val : ℤ) = 1 ∨ (u.val : ℤ) = 2 := by
    decide +kernel
  have h' : x % 3 = 1 ∨ x % 3 = 2 := sq_add_sq_zmod (n := 3) (fun u _ ↦ u = 1 ∨ u = 2) d h
  unfold Int.ModEq
  omega

/-- **p. 86, Th. 5** (and p. 70, § 5): if `xx + yy = 5n + 2`, then `x = 5p ± 1`. -/
@[euler "E369, 86"]
theorem theorem_5 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 2 [ZMOD 5]) :
    x ≡ 1 [ZMOD 5] ∨ x ≡ -1 [ZMOD 5] := by
  have d : ∀ u v : ZMod 5, u ^ 2 + v ^ 2 = ((2 : ℤ) : ZMod 5) →
      (u.val : ℤ) = 1 ∨ (u.val : ℤ) = 4 := by
    decide +kernel
  have h' : x % 5 = 1 ∨ x % 5 = 4 := sq_add_sq_zmod (n := 5) (fun u _ ↦ u = 1 ∨ u = 4) d h
  unfold Int.ModEq
  omega

/-- **p. 86, Th. 6** (and p. 70, § 5): if `xx + yy = 5n + 3`, then `x = 5p ± 2`. -/
@[euler "E369, 86"]
theorem theorem_6 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 3 [ZMOD 5]) :
    x ≡ 2 [ZMOD 5] ∨ x ≡ -2 [ZMOD 5] := by
  have d : ∀ u v : ZMod 5, u ^ 2 + v ^ 2 = ((3 : ℤ) : ZMod 5) →
      (u.val : ℤ) = 2 ∨ (u.val : ℤ) = 3 := by
    decide +kernel
  have h' : x % 5 = 2 ∨ x % 5 = 3 := sq_add_sq_zmod (n := 5) (fun u _ ↦ u = 2 ∨ u = 3) d h
  unfold Int.ModEq
  omega

/-- **p. 86, Th. 7**: if `xx + yy = 25n + 1`, then `x = 5p` or `x = 25p ± 1`. -/
@[euler "E369, 86"]
theorem theorem_7 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 1 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 1 [ZMOD 25] ∨ x ≡ -1 [ZMOD 25] :=
  roots_mod_twenty_five 1 (by decide +kernel) h

/-- **p. 86, Th. 8**: if `xx + yy = 25n + 4`, then `x = 5p` or `x = 25p ± 2`. -/
@[euler "E369, 86"]
theorem theorem_8 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 4 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 2 [ZMOD 25] ∨ x ≡ -2 [ZMOD 25] :=
  roots_mod_twenty_five 2 (by decide +kernel) h

/-- **p. 86, Th. 9**: if `xx + yy = 25n + 6`, then `x = 5p` or `x = 25p ± 9`. -/
@[euler "E369, 86"]
theorem theorem_9 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 6 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 9 [ZMOD 25] ∨ x ≡ -9 [ZMOD 25] :=
  roots_mod_twenty_five 9 (by decide +kernel) h

/-- **p. 86, Th. 10**: if `xx + yy = 25n + 9`, then `x = 5p` or `x = 25p ± 3`. -/
@[euler "E369, 86"]
theorem theorem_10 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 9 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 3 [ZMOD 25] ∨ x ≡ -3 [ZMOD 25] :=
  roots_mod_twenty_five 3 (by decide +kernel) h

/-- **p. 86, Th. 11**: if `xx + yy = 25n + 11`, then `x = 5p` or `x = 25p ± 6`. -/
@[euler "E369, 86"]
theorem theorem_11 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 11 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 6 [ZMOD 25] ∨ x ≡ -6 [ZMOD 25] :=
  roots_mod_twenty_five 6 (by decide +kernel) h

/-- **p. 86, Th. 12**: if `xx + yy = 25n + 14`, then `x = 5p` or `x = 25p ± 8`. -/
@[euler "E369, 86"]
theorem theorem_12 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 14 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 8 [ZMOD 25] ∨ x ≡ -8 [ZMOD 25] :=
  roots_mod_twenty_five 8 (by decide +kernel) h

/-- **pp. 86–87, Th. 13**: if `xx + yy = 25n + 16`, then `x = 5p` or `x = 25p ± 4`. -/
@[euler "E369, 86–87"]
theorem theorem_13 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 16 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 4 [ZMOD 25] ∨ x ≡ -4 [ZMOD 25] :=
  roots_mod_twenty_five 4 (by decide +kernel) h

/-- **p. 87, Th. 14**: if `xx + yy = 25n + 19`, then `x = 5p` or `x = 25p ± 12`. -/
@[euler "E369, 87"]
theorem theorem_14 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 19 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 12 [ZMOD 25] ∨ x ≡ -12 [ZMOD 25] :=
  roots_mod_twenty_five 12 (by decide +kernel) h

/-- **p. 87, Th. 15**: if `xx + yy = 25n + 21`, then `x = 5p` or `x = 25p ± 11`. -/
@[euler "E369, 87"]
theorem theorem_15 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 21 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 11 [ZMOD 25] ∨ x ≡ -11 [ZMOD 25] :=
  roots_mod_twenty_five 11 (by decide +kernel) h

/-- **p. 87, Th. 16**: if `xx + yy = 25n + 24`, then `x = 5p` or `x = 25p ± 7`. -/
@[euler "E369, 87"]
theorem theorem_16 {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 24 [ZMOD 25]) :
    5 ∣ x ∨ x ≡ 7 [ZMOD 25] ∨ x ≡ -7 [ZMOD 25] :=
  roots_mod_twenty_five 7 (by decide +kernel) h

/-! ### Pages 70–72: the two species `60n + 17` and `60n + 53` -/

/-- **pp. 70–71, § 5**: if `xx + yy = 3m + 2 = 5m + 2`, then `x = 15p ± (1, 4)`. -/
@[euler "E369, 70–71"]
theorem roots_mod_fifteen_of_two {x y : ℤ} (h3 : x ^ 2 + y ^ 2 ≡ 2 [ZMOD 3])
    (h5 : x ^ 2 + y ^ 2 ≡ 2 [ZMOD 5]) :
    x ≡ 1 [ZMOD 15] ∨ x ≡ -1 [ZMOD 15] ∨ x ≡ 4 [ZMOD 15] ∨ x ≡ -4 [ZMOD 15] := by
  have a := theorem_4 h3
  have b := theorem_5 h5
  unfold Int.ModEq at *
  omega

/-- **p. 71, § 5**: if `xx + yy = 3m + 2 = 5m + 3`, then `x = 15p ± (2, 7)`. -/
@[euler "E369, 71"]
theorem roots_mod_fifteen_of_three {x y : ℤ} (h3 : x ^ 2 + y ^ 2 ≡ 2 [ZMOD 3])
    (h5 : x ^ 2 + y ^ 2 ≡ 3 [ZMOD 5]) :
    x ≡ 2 [ZMOD 15] ∨ x ≡ -2 [ZMOD 15] ∨ x ≡ 7 [ZMOD 15] ∨ x ≡ -7 [ZMOD 15] := by
  have a := theorem_4 h3
  have b := theorem_6 h5
  unfold Int.ModEq at *
  omega

/-- **p. 70, § 5**: if `xx + yy = 8m + 5`, the even root is of the form `4p + 2`. -/
@[euler "E369, 70"]
theorem even_root_of_eight_five {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 5 [ZMOD 8]) (hx : x % 2 = 0) :
    x % 4 = 2 := by
  have d : ∀ u v : ZMod 8, u ^ 2 + v ^ 2 = ((5 : ℤ) : ZMod 8) →
      (u.val : ℤ) % 2 = 0 → (u.val : ℤ) % 4 = 2 := by
    decide +kernel
  have h' : x % 8 % 2 = 0 → x % 8 % 4 = 2 :=
    sq_add_sq_zmod (n := 8) (fun u _ ↦ u % 2 = 0 → u % 4 = 2) d h
  have := h' (by omega)
  omega

/-- **p. 71, § 6**: the numbers `4n + 1` of the form `15m + 2` are the numbers `60n + 17`
(*species prima*). -/
@[euler "E369, 71"]
theorem species_prima (N : ℤ) : N % 4 = 1 ∧ N % 15 = 2 ↔ N % 60 = 17 := by
  omega

/-- **p. 72, § 7**: the numbers `4n + 1` of the form `15m + 8` are the numbers `60n + 53`
(*species secunda*). -/
@[euler "E369, 72"]
theorem species_secunda (N : ℤ) : N % 4 = 1 ∧ N % 15 = 8 ↔ N % 60 = 53 := by
  omega

/-! ### Pages 73–75: the tables -/

/-- The table of § 8, the pattern: from the residues modulo `16`. -/
theorem roots_mod_sixteen {x y r : ℤ} (s t : ℤ)
    (hP : ∀ u v : ZMod 16, u ^ 2 + v ^ 2 = (r : ZMod 16) → (u.val : ℤ) % 2 = 0 →
      (u.val : ℤ) % 4 = s ∧ ((v.val : ℤ) % 8 = t ∨ (v.val : ℤ) % 8 = 8 - t))
    (hx : x % 2 = 0) (h : x ^ 2 + y ^ 2 ≡ r [ZMOD 16]) :
    x % 4 = s ∧ (y ≡ t [ZMOD 8] ∨ y ≡ -t [ZMOD 8]) := by
  have h' : x % 16 % 2 = 0 → x % 16 % 4 = s ∧ (y % 16 % 8 = t ∨ y % 16 % 8 = 8 - t) :=
    sq_add_sq_zmod (n := 16) (fun u v ↦ u % 2 = 0 → u % 4 = s ∧ (v % 8 = t ∨ v % 8 = 8 - t))
      hP h
  have := h' (by omega)
  unfold Int.ModEq
  omega

/-- **p. 73, § 8**: for `N = xx + yy` with `x` even, if `N = 16n + 1` then `x = 4m`,
`y = 8p ± 1`; if `16n + 5`, `x = 4m ± 2`, `y = 8p ± 1`; if `16n + 9`, `x = 4m`, `y = 8p ± 3`;
if `16n + 13`, `x = 4m ± 2`, `y = 8p ± 3`. -/
@[euler "E369, 73"]
theorem table_sixteen {x y : ℤ} (hx : x % 2 = 0) :
    (x ^ 2 + y ^ 2 ≡ 1 [ZMOD 16] → x % 4 = 0 ∧ (y ≡ 1 [ZMOD 8] ∨ y ≡ -1 [ZMOD 8])) ∧
      (x ^ 2 + y ^ 2 ≡ 5 [ZMOD 16] → x % 4 = 2 ∧ (y ≡ 1 [ZMOD 8] ∨ y ≡ -1 [ZMOD 8])) ∧
      (x ^ 2 + y ^ 2 ≡ 9 [ZMOD 16] → x % 4 = 0 ∧ (y ≡ 3 [ZMOD 8] ∨ y ≡ -3 [ZMOD 8])) ∧
      (x ^ 2 + y ^ 2 ≡ 13 [ZMOD 16] → x % 4 = 2 ∧ (y ≡ 3 [ZMOD 8] ∨ y ≡ -3 [ZMOD 8])) :=
  ⟨roots_mod_sixteen 0 1 (by decide +kernel) hx, roots_mod_sixteen 2 1 (by decide +kernel) hx,
    roots_mod_sixteen 0 3 (by decide +kernel) hx, roots_mod_sixteen 2 3 (by decide +kernel) hx⟩

/-- The first table of § 10, the pattern: from the residues modulo `32`. -/
theorem roots_mod_thirty_two {x y r : ℤ} (t : ℤ)
    (hP : ∀ u v : ZMod 32, u ^ 2 + v ^ 2 = (r : ZMod 32) → (u.val : ℤ) % 2 = 0 →
      (u.val : ℤ) % 4 = 2 ∧ ((v.val : ℤ) % 16 = t ∨ (v.val : ℤ) % 16 = 16 - t))
    (hx : x % 2 = 0) (h : x ^ 2 + y ^ 2 ≡ r [ZMOD 32]) :
    x % 4 = 2 ∧ (y ≡ t [ZMOD 16] ∨ y ≡ -t [ZMOD 16]) := by
  have h' : x % 32 % 2 = 0 → x % 32 % 4 = 2 ∧ (y % 32 % 16 = t ∨ y % 32 % 16 = 16 - t) :=
    sq_add_sq_zmod (n := 32)
      (fun u v ↦ u % 2 = 0 → u % 4 = 2 ∧ (v % 16 = t ∨ v % 16 = 16 - t)) hP h
  have := h' (by omega)
  unfold Int.ModEq
  omega

/-- **p. 74, § 10**: for `N = xx + yy` with `x` even, if `N = 32n + 5, 13, 21, 29`, then
`x = 4m ± 2` and `y = 16p ± 1, 16p ± 3, 16p ± 7, 16p ± 5`. -/
@[euler "E369, 74"]
theorem table_thirty_two {x y : ℤ} (hx : x % 2 = 0) :
    (x ^ 2 + y ^ 2 ≡ 5 [ZMOD 32] → x % 4 = 2 ∧ (y ≡ 1 [ZMOD 16] ∨ y ≡ -1 [ZMOD 16])) ∧
      (x ^ 2 + y ^ 2 ≡ 13 [ZMOD 32] → x % 4 = 2 ∧ (y ≡ 3 [ZMOD 16] ∨ y ≡ -3 [ZMOD 16])) ∧
      (x ^ 2 + y ^ 2 ≡ 21 [ZMOD 32] → x % 4 = 2 ∧ (y ≡ 7 [ZMOD 16] ∨ y ≡ -7 [ZMOD 16])) ∧
      (x ^ 2 + y ^ 2 ≡ 29 [ZMOD 32] → x % 4 = 2 ∧ (y ≡ 5 [ZMOD 16] ∨ y ≡ -5 [ZMOD 16])) :=
  ⟨roots_mod_thirty_two 1 (by decide +kernel) hx, roots_mod_thirty_two 3 (by decide +kernel) hx,
    roots_mod_thirty_two 7 (by decide +kernel) hx, roots_mod_thirty_two 5 (by decide +kernel) hx⟩

/-- The table of § 12, the pattern: the odd root modulo `240` from its residues modulo `16`
(from the table modulo `32`), `3` and `5`, by the Chinese remainder theorem
(`225 ≡ 1 (mod 16)`, `160 ≡ 1 (mod 3)`, `96 ≡ 1 (mod 5)`, each `≡ 0` modulo the other two). -/
theorem root_mod_240 {a z r : ℤ} (L16 L3 L5 L : List ℤ)
    (h : a ^ 2 + z ^ 2 ≡ r [ZMOD 480]) (ha : a % 2 = 1)
    (h32 : ∀ u v : ZMod 32, u ^ 2 + v ^ 2 = (r : ZMod 32) → (u.val : ℤ) % 2 = 1 →
      (u.val : ℤ) % 16 ∈ L16)
    (h3 : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = (r : ZMod 3) → (u.val : ℤ) ∈ L3)
    (h5 : ∀ u v : ZMod 5, u ^ 2 + v ^ 2 = (r : ZMod 5) → (u.val : ℤ) ∈ L5)
    (hL : ∀ i ∈ L16, ∀ j ∈ L3, ∀ k ∈ L5, (225 * i + 160 * j + 96 * k) % 240 ∈ L) :
    a % 240 ∈ L := by
  have e32 : a % 32 % 2 = 1 → a % 32 % 16 ∈ L16 :=
    sq_add_sq_zmod (n := 32) (fun u _ ↦ u % 2 = 1 → u % 16 ∈ L16) h32 (h.of_dvd (by norm_num))
  have e3 : a % 3 ∈ L3 := sq_add_sq_zmod (n := 3) (fun u _ ↦ u ∈ L3) h3 (h.of_dvd (by norm_num))
  have e5 : a % 5 ∈ L5 := sq_add_sq_zmod (n := 5) (fun u _ ↦ u ∈ L5) h5 (h.of_dvd (by norm_num))
  have e16 : a % 16 ∈ L16 := by
    have h1 := e32 (by omega)
    rwa [show a % 32 % 16 = a % 16 by omega] at h1
  rw [show a % 240 = (225 * (a % 16) + 160 * (a % 3) + 96 * (a % 5)) % 240 by omega]
  exact hL _ e16 _ e3 _ e5

/-- **pp. 74–75, §§ 10 and 12**: for `N = aa + zz` with `a` odd, in the eight species modulo
`480` the odd root `a` is, modulo `240`: `±19, 29, 61, 109` for `480n + 77`; `±1, 31, 49, 79` for
`480n + 197`; `±11, 59, 91, 101` for `480n + 317`; `±41, 71, 89, 119` for `480n + 437`;
`±7, 23, 73, 103` for `480n + 53`; `±13, 67, 77, 83` for `480n + 173`; `±17, 47, 97, 113` for
`480n + 293`; `±37, 43, 53, 107` for `480n + 413`. -/
@[euler "E369, 74–75"]
theorem table_odd_root {a z : ℤ} (ha : a % 2 = 1) :
    (a ^ 2 + z ^ 2 ≡ 77 [ZMOD 480] →
      a % 240 ∈ ([19, 29, 61, 109, 131, 179, 211, 221] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 197 [ZMOD 480] →
      a % 240 ∈ ([1, 31, 49, 79, 161, 191, 209, 239] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 317 [ZMOD 480] →
      a % 240 ∈ ([11, 59, 91, 101, 139, 149, 181, 229] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 437 [ZMOD 480] →
      a % 240 ∈ ([41, 71, 89, 119, 121, 151, 169, 199] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 53 [ZMOD 480] →
      a % 240 ∈ ([7, 23, 73, 103, 137, 167, 217, 233] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 173 [ZMOD 480] →
      a % 240 ∈ ([13, 67, 77, 83, 157, 163, 173, 227] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 293 [ZMOD 480] →
      a % 240 ∈ ([17, 47, 97, 113, 127, 143, 193, 223] : List ℤ)) ∧
    (a ^ 2 + z ^ 2 ≡ 413 [ZMOD 480] →
      a % 240 ∈ ([37, 43, 53, 107, 133, 187, 197, 203] : List ℤ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · exact root_mod_240 [3, 13] [1, 2] [1, 4] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [1, 15] [1, 2] [1, 4] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [5, 11] [1, 2] [1, 4] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [7, 9] [1, 2] [1, 4] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [7, 9] [1, 2] [2, 3] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [3, 13] [1, 2] [2, 3] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [1, 15] [1, 2] [2, 3] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact root_mod_240 [5, 11] [1, 2] [2, 3] _ h ha (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **p. 75, § 11**: the squares `(240λ + a)²` have the first differences
`57600(2λ + 1) + 480a` (`57600 ± 480a`, `3·57600 ± 480a`, … with `a` of either sign). -/
@[euler "E369, 75–76"]
theorem first_difference (a k : ℤ) :
    (240 * (k + 1) + a) ^ 2 - (240 * k + a) ^ 2 = 57600 * (2 * k + 1) + 480 * a := by
  ring

/-- **p. 75, § 11**: and the second differences are constant, `115200`. -/
@[euler "E369, 75–76"]
theorem second_difference (a k : ℤ) :
    ((240 * (k + 2) + a) ^ 2 - (240 * (k + 1) + a) ^ 2) -
      ((240 * (k + 1) + a) ^ 2 - (240 * k + a) ^ 2) = 115200 := by
  ring

/-! ### Pages 76–77: Corollary 2 -/

/-- **pp. 76–77, § 14**: for `N` at most a million and `0 < a < 120`, the squares `(240k + a)²`
not above `N` have `−4 ≤ k ≤ 4`: for each `a` at most nine squares
`aa, (240 ± a)², …, (960 ± a)²` are subtracted, all below `(1200 ± a)²`. -/
@[euler "E369, 76–77"]
theorem at_most_nine_squares {a k N : ℤ} (ha : 0 < a) (ha' : a < 120) (hN : N ≤ 10 ^ 6)
    (h : (240 * k + a) ^ 2 ≤ N) : -4 ≤ k ∧ k ≤ 4 := by
  have h1 : (240 * k + a) ^ 2 ≤ 10 ^ 6 := h.trans hN
  constructor
  · by_contra hk
    have h2 : 240 * k + a ≤ -1081 := by omega
    nlinarith [h1, h2, mul_self_nonneg (240 * k + a + 1081)]
  · by_contra hk
    have h2 : 1201 ≤ 240 * k + a := by omega
    nlinarith [h1, h2, mul_self_nonneg (240 * k + a - 1201)]

/-- **pp. 76–77, § 14**: the nine can all occur: for `a = 1` and
`N = 960197 = 2000·480 + 197 ≤ 10⁶`, every `(240k + 1)²` with `−4 ≤ k ≤ 4` is below `N`. -/
@[euler "E369, 76–77"]
theorem nine_squares :
    960197 = 2000 * 480 + 197 ∧ 960197 ≤ 10 ^ 6 ∧
      ∀ k ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ), (240 * k + 1) ^ 2 ≤ 960197 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-! ### Pages 78–85: the examples -/

/-- **pp. 78–79, § 17**: `481037 = 1002·480 + 77`; the square residues of the tableaux are
`481037 − (2·240 + 61)² = 434²` and `481037 − (2·240 − 109)² = 586²`, whence
`481037 = 434² + 541² = 586² + 371²`. -/
@[euler "E369, 78–79"]
theorem example_1 :
    481037 = 1002 * 480 + 77 ∧
      481037 - (2 * 240 + 61) ^ 2 = 434 ^ 2 ∧ 481037 - (2 * 240 - 109) ^ 2 = 586 ^ 2 ∧
      481037 = 434 ^ 2 + 541 ^ 2 ∧ 481037 = 586 ^ 2 + 371 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **p. 79, § 17**: `p/q = (434 + 586)/(541 − 371) = 6/1` and
`(434 + 586)/(541 + 371) = 85/76`; the divisors are `6² + 1² = 37` and `85² + 76² = 13001`,
both prime, and `481037 = 37·13001`. -/
@[euler "E369, 79"]
theorem example_1_divisors :
    (434 + 586) * 1 = 6 * (541 - 371) ∧ (434 + 586) * 76 = 85 * (541 + 371) ∧
      6 ^ 2 + 1 ^ 2 = 37 ∧ 85 ^ 2 + 76 ^ 2 = 13001 ∧ 481037 = 37 * 13001 ∧
      Nat.Prime 37 ∧ Nat.Prime 13001 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **pp. 79–81, § 18**: `829853 = 1728·480 + 413`; the square residues are
`829853 − (3·240 + 53)² = 482²` and `829853 − (3·240 + 107)² = 382²`, whence
`829853 = 482² + 773² = 382² + 827²`, and `829853 = 257·3229`, both prime. -/
@[euler "E369, 79–81"]
theorem example_2 :
    829853 = 1728 * 480 + 413 ∧
      829853 - (3 * 240 + 53) ^ 2 = 482 ^ 2 ∧ 829853 - (3 * 240 + 107) ^ 2 = 382 ^ 2 ∧
      829853 = 482 ^ 2 + 773 ^ 2 ∧ 829853 = 382 ^ 2 + 827 ^ 2 ∧ 829853 = 257 * 3229 ∧
      Nat.Prime 257 ∧ Nat.Prime 3229 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **pp. 81–82, § 19**: `2400317 = 5000·480 + 317`; the two square residues are
`2400317 − (3·240 + 11)² = 1366²` and `2400317 − 101² = 1546²`, and
`2400317 = 53·45289`, both prime. -/
@[euler "E369, 81–82"]
theorem example_3 :
    2400317 = 5000 * 480 + 317 ∧
      2400317 - (3 * 240 + 11) ^ 2 = 1366 ^ 2 ∧ 2400317 - 101 ^ 2 = 1546 ^ 2 ∧
      2400317 = 53 * 45289 ∧ Nat.Prime 53 ∧ Nat.Prime 45289 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **pp. 82–85, § 20**: `3861317 = 8044·480 + 197`; the one square residue is
`3861317 − (4·240 + 1)² = 1714²`, so `3861317 = 1714² + 961²`; and `3861317` is prime. -/
@[euler "E369, 82–85"]
theorem example_4 :
    3861317 = 8044 * 480 + 197 ∧ 3861317 - (4 * 240 + 1) ^ 2 = 1714 ^ 2 ∧
      3861317 = 1714 ^ 2 + 961 ^ 2 ∧ Nat.Prime 3861317 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **p. 85, § 21**: trial division would run through the primes up to `1965`, the integer part
of `√3861317`; and `3862997 = 8047·480 + 437` is prime. -/
@[euler "E369, 85"]
theorem scholion_21 :
    1965 ^ 2 ≤ 3861317 ∧ 3861317 < 1966 ^ 2 ∧ 3862997 = 8047 * 480 + 437 ∧
      Nat.Prime 3862997 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### The criterion: one decomposition does not make a prime -/

/-- The decompositions of `2597` into two squares, `x ≤ y`, by a finite search. -/
theorem decompositions_2597 :
    ∀ x < 51, ∀ y < 51, x ^ 2 + y ^ 2 = 2597 → x ≤ y → x = 14 ∧ y = 49 := by
  decide +kernel

/-- **pp. 68 and 75–76, §§ 2 and 12**: Euler's criterion « one decomposition only, so prime » is
wrong: `2597 = 7²·53` is of the species `480n + 197`, it is `14² + 49²` and in no other way, and
it is not prime. The decomposition is not primitive (`gcd(14, 49) = 7`). -/
@[euler "E369, 68, 75–76"]
theorem unique_decomposition_not_prime :
    2597 = 5 * 480 + 197 ∧ 2597 = 14 ^ 2 + 49 ^ 2 ∧
      (∀ x y : ℕ, x ^ 2 + y ^ 2 = 2597 → x ≤ y → x = 14 ∧ y = 49) ∧
      2597 = 7 ^ 2 * 53 ∧ ¬Nat.Prime 2597 := by
  refine ⟨by norm_num, by norm_num, fun x y h hxy ↦ ?_, by norm_num, by norm_num⟩
  have hy2 : y ^ 2 ≤ 2597 := by
    rw [← h]
    exact Nat.le_add_left _ _
  have hy : y < 51 := by
    by_contra hc
    exact absurd ((Nat.pow_le_pow_left (not_lt.mp hc) 2).trans hy2) (by norm_num)
  exact decompositions_2597 x (by omega) y hy h hxy

/-! ### Pages 87–88: Conclusio -/

/-- **pp. 87–88, *Conclusio***: if `xx + yy = 14400n + 11401` with `x` odd, then
`x = 480m ± (75, 195)`, or `x = 1440m ± (85, 355, 445, 715)`, or
`x = 2400m ± (99, 501, 651, 1149)`, or
`x = 7200m ± (149, 949, 1301, 1949, 2101, 2749, 3101, 3299)`. From Theorems 3 and 7 and the
residues modulo `64`, by the Chinese remainder theorem modulo `7200 = 32·9·25`. -/
@[euler "E369, 87–88"]
theorem conclusio {x y : ℤ} (h : x ^ 2 + y ^ 2 ≡ 11401 [ZMOD 14400]) (hx : x % 2 = 1) :
    x % 480 ∈ ([75, 405, 195, 285] : List ℤ) ∨
      x % 1440 ∈ ([85, 1355, 355, 1085, 445, 995, 715, 725] : List ℤ) ∨
      x % 2400 ∈ ([99, 2301, 501, 1899, 651, 1749, 1149, 1251] : List ℤ) ∨
      x % 7200 ∈ ([149, 7051, 949, 6251, 1301, 5899, 1949, 5251, 2101, 5099, 2749, 4451, 3101,
        4099, 3299, 3901] : List ℤ) := by
  have d64 : ∀ u v : ZMod 64, u ^ 2 + v ^ 2 = ((11401 : ℤ) : ZMod 64) → (u.val : ℤ) % 2 = 1 →
      (u.val : ℤ) % 32 ∈ ([3, 11, 21, 29] : List ℤ) := by
    decide +kernel
  have d9 : ∀ u v : ZMod 9, u ^ 2 + v ^ 2 = ((11401 : ℤ) : ZMod 9) →
      (u.val : ℤ) ∈ ([0, 3, 4, 5, 6] : List ℤ) := by
    decide +kernel
  have d25 : ∀ u v : ZMod 25, u ^ 2 + v ^ 2 = ((11401 : ℤ) : ZMod 25) →
      (u.val : ℤ) ∈ ([0, 1, 5, 10, 15, 20, 24] : List ℤ) := by
    decide +kernel
  have e64 : x % 64 % 2 = 1 → x % 64 % 32 ∈ ([3, 11, 21, 29] : List ℤ) :=
    sq_add_sq_zmod (n := 64) (fun u _ ↦ u % 2 = 1 → u % 32 ∈ ([3, 11, 21, 29] : List ℤ)) d64
      (h.of_dvd (by norm_num))
  have e9 : x % 9 ∈ ([0, 3, 4, 5, 6] : List ℤ) :=
    sq_add_sq_zmod (n := 9) (fun u _ ↦ u ∈ ([0, 3, 4, 5, 6] : List ℤ)) d9
      (h.of_dvd (by norm_num))
  have e25 : x % 25 ∈ ([0, 1, 5, 10, 15, 20, 24] : List ℤ) :=
    sq_add_sq_zmod (n := 25) (fun u _ ↦ u ∈ ([0, 1, 5, 10, 15, 20, 24] : List ℤ)) d25
      (h.of_dvd (by norm_num))
  have e32 : x % 32 ∈ ([3, 11, 21, 29] : List ℤ) := by
    have h1 := e64 (by omega)
    rwa [show x % 64 % 32 = x % 32 by omega] at h1
  have key : ∀ i ∈ ([3, 11, 21, 29] : List ℤ), ∀ j ∈ ([0, 3, 4, 5, 6] : List ℤ),
      ∀ k ∈ ([0, 1, 5, 10, 15, 20, 24] : List ℤ),
      (225 * i + 6400 * j + 576 * k) % 7200 % 480 ∈ ([75, 405, 195, 285] : List ℤ) ∨
        (225 * i + 6400 * j + 576 * k) % 7200 % 1440 ∈
          ([85, 1355, 355, 1085, 445, 995, 715, 725] : List ℤ) ∨
        (225 * i + 6400 * j + 576 * k) % 7200 % 2400 ∈
          ([99, 2301, 501, 1899, 651, 1749, 1149, 1251] : List ℤ) ∨
        (225 * i + 6400 * j + 576 * k) % 7200 ∈ ([149, 7051, 949, 6251, 1301, 5899, 1949,
          5251, 2101, 5099, 2749, 4451, 3101, 4099, 3299, 3901] : List ℤ) := by
    decide +kernel
  rw [show x % 480 = x % 7200 % 480 by omega, show x % 1440 = x % 7200 % 1440 by omega,
    show x % 2400 = x % 7200 % 2400 by omega,
    show x % 7200 = (225 * (x % 32) + 6400 * (x % 9) + 576 * (x % 25)) % 7200 by omega]
  exact key _ e32 _ e9 _ e25

/-- **pp. 87–88**: with `n = 700`, `10091401 = 14400·700 + 11401 = 1251² + 2920²`, the root
`1251 = 2400 − 1149` of the third family, and `10091401` is prime. -/
@[euler "E369, 87–88"]
theorem conclusio_example :
    10091401 = 14400 * 700 + 11401 ∧ 10091401 = 1251 ^ 2 + 2920 ^ 2 ∧ 1251 = 2400 - 1149 ∧
      Nat.Prime 10091401 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Euler.E369
