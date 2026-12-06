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
# Euler, E683: a singular kind of Diophantine questions (pp. 3–18)

Leonhard Euler, « De singulari genere quaestionum Diophantearum et methodo maxime recondita eas
resolvendi », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 9 (1795), pp. 3–18
(presented 13 January 1777).

**What the pages state.** Pages 3–4 (§ 1): every power of `N = aa + nbb` has the form
`xx + nyy`; `N² = (aa − nbb)² + n(2ab)²`, `N³ = (a³ − 3nabb)² + n(3aab − nb³)²`,
`N⁴ = (a⁴ − 6naabb + nnb⁴)² + n(4a³b − 4nab³)²`, by the lemma
`(aa + nbb)(cc + ndd) = (ac − nbd)² + n(ad + bc)²`. Pages 4–5 (§§ 2–3): the question is which
powers have `x` or `y` least, that is `1`; for `2^λ = xx + 7yy`, `2 = (½)² + 7(½)²`,
`4 = (3/2)² + 7(½)²`, and `2³, …, 2¹⁰` with `(x, y) = (1, 1), (3, 1), (5, 1), (1, 3), (11, 1),
(9, 5), (13, 7), (31, 3)`; if `N^λ = xx + nyy` then `N^(λ+2) = (Nx)² + n(Ny)²`, so `x`, `y` are
taken coprime. Page 5 (§ 4): `xx + 7` is a power of `2` for `x = 3, 5, 11`, « then no other case
occurs up to `x = 181` », `181² + 7 = 2¹⁵`. Pages 5–7 (§§ 5–7): with
`(a + b√−n)^λ = A + B√−n`, also `(a − b√−n)^λ = A − B√−n` and `N^λ = A² + nB²`; with
`tang Φ = b√n / a`, `A = N^(λ/2) cos λΦ` and `B = N^(λ/2) sin λΦ / √n`. Pages 7–8 (§§ 8–9): `B` is
small when `λΦ` is near a multiple of `π`, so `λ/i` runs through the convergents of `π/Φ`.
Pages 8–11 (§§ 10–13), `N = 3`, `n = 2`: `3 = 1² + 2`, `3³ = 5² + 2`; the quotients
`3, 3, 2, 6, 1, 4, 8, 13, 1, [9], 3, 1, 2, 6` of `64800000/19704819`; the convergents
`1/0, 3/1, 10/3, 23/7, 148/45, 171/52, 832/253, 6827/2076, 89583/27241`;
`3¹⁰ = 241² + 2·22²` (and `243²`, rejected), `3²³ = 306773² + 2·4093²`. Pages 12–14
(§§ 14–17), `N = 2`, `n = 7`, `a = b = ½`: the quotients `2, 1, 1, 2, 16, 6, 1, 2, 7, 1, 6, 1,
9, 11, 2` of `64800000/24946267` and the convergents `1/0, 2/1, 3/1, 5/2, 13/5, 213/82,
1291/497, 1504/579`; `2⁵ = (5½)² + 7(½)²`, so `2⁷ = 11² + 7`; the « index [10] » after `13/5`
gives `2¹³ = (90½)² + 7(½)²`, so `2¹⁵ = 181² + 7`. Page 14 (§ 17): for larger powers of `2`
none is of the form `A² + 7`; for `λ = 213` (from `213/82`), § 18: `A` has `33` figures and `B`
`29`. Pages 15–18 (§§ 19–23): `A` least when `λΦ` is near an odd multiple of `π/2`;
`3⁵ = 1² + 2·11²`, `3 = 1 + 2`, `3² = 1 + 2·2²`; the secondary convergents, among them
[`85/38`]; `2³ = 1 + 7`, `2⁶ = 1 + 7·3²`, `2⁹ = (5/2)² + 7(17/2)²`, so `2¹¹ = 5² + 7·17²`.

**What this file proves.** The lemma of § 1 with either sign, the formulas for `N², N³, N⁴`,
and that every power of `aa + nbb` is of the form `xx + nyy` (in any commutative ring). Euler's
`A`, `B` as an explicit recursion `powPair n a b λ` on the integers, with
`(a + bζ)^λ = A + Bζ` for every `ζ` with `ζ² = −n` (so in `ℂ` for `ζ = ±√n·i`, Euler's
`±√−n`), `A² + nB² = N^λ`, and Euler's polar form `A = ‖z‖^λ cos λΦ`, `B √n = ‖z‖^λ sin λΦ`
with `z = a + b√−n`, `Φ = arg z` and `‖z‖² = N`. All worked numbers: the powers of § 3, the
Euclidean quotients and the convergents of §§ 11, 12, 15, 23 (by `decide`), the values of
`powPair` that give Euler's `A`, `B` for `λ = 1, 3, 5, 10, 23` (`N = 3`) and
`λ = 1, 4, 5, 9, 13` (`N = 2`), and every decomposition. For `2^λ = x² + 7` (§§ 4, 16, 17): the
five solutions `x = 1, 3, 5, 11, 181` (`λ = 3, 4, 5, 7, 15`); that they are the only ones with
`λ < 256` (`two_pow_eq_sq_add_seven_iff`, by a kernel-checked integer square root of
`2^λ − 7` for each `λ`), which covers Euler's `λ = 213`; and Euler's claim of § 4, that no `x`
strictly between `11` and `181` works. For `λ = 213` (§§ 17–18): the exact `A`, `B`, from
`powPair 7 1 1 213`, with `2²¹⁵ = (2A)² + 7(2B)²` and the `33` and `29` figures.

**Where they differ.**
* Euler's claim of § 17, that no power of `2` beyond `2¹⁵` is of the form `A² + 7`, is true:
  it is the Ramanujan–Nagell theorem (conjectured by Ramanujan in 1913, proved by Nagell in
  1948). Euler's ground is heuristic (the partial quotients after `13/5` are small). The theorem
  is not in Mathlib and is not proved here; this file proves it for `λ < 256` only.
* Misprints, proved in their corrected form: the quotient of `477` by `210` in the table of
  § 11 is `2`, not `9`; the index after `13/5` in § 16 is `16` (`213 = 16·13 + 5`), not `10`;
  the secondary convergent of § 22 is `125/38`, not `85/38` (its numerator is odd all the same).
* Euler does not print the `A`, `B` of `λ = 213`; he gives their numbers of figures, which hold
  for the integer parts of `|A|` and `|B|` (here `A`, `B` are halves of odd integers).
* Left out: the angles in degrees and the tabular logarithms (§§ 11–17, 21, 23), and that
  `π/Φ` has the continued fractions Euler expands (`64800000/19704819` and
  `64800000/24946267` are his decimal approximations of `π/Φ`); the heuristic link between
  large partial quotients and small `B` (§§ 8–9, 17), and its analogue for `A` (§§ 19–20).
-/

namespace Euler.E683

open Complex

/-! ### Pages 3–5: the powers of `aa + nbb` -/

/-- **pp. 3–4** (§ 1): Euler's lemma, `(aa + nbb)(cc + ndd) = (ac − nbd)² + n(ad + bc)²`, and the
same with the other signs, `(ac + nbd)² + n(ad − bc)²`. -/
@[euler "E683, 3–4"]
theorem mul_eq_sq_add_sq {R : Type*} [CommRing R] (n a b c d : R) :
    (a ^ 2 + n * b ^ 2) * (c ^ 2 + n * d ^ 2) = (a * c - n * b * d) ^ 2 + n * (a * d + b * c) ^ 2 ∧
      (a ^ 2 + n * b ^ 2) * (c ^ 2 + n * d ^ 2) =
        (a * c + n * b * d) ^ 2 + n * (a * d - b * c) ^ 2 :=
  ⟨by ring, by ring⟩

/-- **p. 3** (§ 1): `N² = (aa − nbb)² + n(2ab)²`, `N³ = (a³ − 3nabb)² + n(3aab − nb³)²` and
`N⁴ = (a⁴ − 6naabb + nnb⁴)² + n(4a³b − 4nab³)²` for `N = aa + nbb`. -/
@[euler "E683, 3"]
theorem pow_two_three_four {R : Type*} [CommRing R] (n a b : R) :
    (a ^ 2 + n * b ^ 2) ^ 2 = (a ^ 2 - n * b ^ 2) ^ 2 + n * (2 * a * b) ^ 2 ∧
      (a ^ 2 + n * b ^ 2) ^ 3 =
        (a ^ 3 - 3 * n * a * b ^ 2) ^ 2 + n * (3 * a ^ 2 * b - n * b ^ 3) ^ 2 ∧
      (a ^ 2 + n * b ^ 2) ^ 4 = (a ^ 4 - 6 * n * a ^ 2 * b ^ 2 + n ^ 2 * b ^ 4) ^ 2 +
        n * (4 * a ^ 3 * b - 4 * n * a * b ^ 3) ^ 2 :=
  ⟨by ring, by ring, by ring⟩

/-- **p. 3** (§ 1): every power `N^λ` of `N = aa + nbb` is of the form `xx + nyy`. -/
@[euler "E683, 3"]
theorem exists_pow_eq {R : Type*} [CommRing R] (n a b : R) (k : ℕ) :
    ∃ x y : R, (a ^ 2 + n * b ^ 2) ^ k = x ^ 2 + n * y ^ 2 := by
  induction k with
  | zero => exact ⟨1, 0, by ring⟩
  | succ k ih =>
    obtain ⟨x, y, h⟩ := ih
    exact ⟨x * a - n * y * b, x * b + y * a, by rw [pow_succ (a ^ 2 + n * b ^ 2) k, h]; ring⟩

/-- **p. 4** (§ 3): `2 = (½)² + 7(½)²` and `4 = (3/2)² + 7(½)²`. -/
@[euler "E683, 4"]
theorem two_four_fractions :
    (2 : ℚ) = (1 / 2) ^ 2 + 7 * (1 / 2) ^ 2 ∧ (4 : ℚ) = (3 / 2) ^ 2 + 7 * (1 / 2) ^ 2 := by
  norm_num

/-- **p. 4** (§ 3): `2³, …, 2¹⁰` as `xx + 7yy` with Euler's `(x, y)`: `(1, 1)`, `(3, 1)`,
`(5, 1)`, `(1, 3)`, `(11, 1)`, `(9, 5)`, `(13, 7)`, `(31, 3)`. -/
@[euler "E683, 4"]
theorem two_pow_examples :
    2 ^ 3 = 1 ^ 2 + 7 * 1 ^ 2 ∧ 2 ^ 4 = 3 ^ 2 + 7 * 1 ^ 2 ∧ 2 ^ 5 = 5 ^ 2 + 7 * 1 ^ 2 ∧
      2 ^ 6 = 1 ^ 2 + 7 * 3 ^ 2 ∧ 2 ^ 7 = 11 ^ 2 + 7 * 1 ^ 2 ∧ 2 ^ 8 = 9 ^ 2 + 7 * 5 ^ 2 ∧
      2 ^ 9 = 13 ^ 2 + 7 * 7 ^ 2 ∧ 2 ^ 10 = 31 ^ 2 + 7 * 3 ^ 2 := by
  norm_num

/-- **p. 5** (§ 3): if `N^λ = xx + nyy`, then `N^(λ+2) = (Nx)² + n(Ny)²`. -/
@[euler "E683, 5"]
theorem pow_add_two {R : Type*} [CommRing R] (N n x y : R) (k : ℕ)
    (h : N ^ k = x ^ 2 + n * y ^ 2) : N ^ (k + 2) = (N * x) ^ 2 + n * (N * y) ^ 2 := by
  rw [pow_add, h]
  ring

/-! ### Pages 5 and 13–14: `2^λ = x² + 7` -/

/-- The solutions `(λ, x)` of `x² + 7 = 2^λ` that Euler lists (§§ 3, 4, 16). -/
def solutions : List (ℕ × ℕ) := [(3, 1), (4, 3), (5, 5), (7, 11), (15, 181)]

/-- **pp. 4–5, 13** (§§ 3, 4, 16): `1² + 7 = 2³`, `3² + 7 = 2⁴`, `5² + 7 = 2⁵`, `11² + 7 = 2⁷`
and `181² + 7 = 2¹⁵`. -/
@[euler "E683, 4–5"]
theorem solutions_sound : ∀ p ∈ solutions, p.2 ^ 2 + 7 = 2 ^ p.1 := by
  decide +kernel

/-- Integer square root by bisection, with fuel: from `lo² ≤ m < hi²` it keeps that bracket. -/
def isqrtAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if (lo + hi) / 2 * ((lo + hi) / 2) ≤ m then isqrtAux m f ((lo + hi) / 2) hi
    else isqrtAux m f lo ((lo + hi) / 2)

/-- An integer square root of `m` that the kernel can compute (good for `m < 2²⁹⁹`); only its
values are used, each checked by `decide`. -/
def isqrt (m : ℕ) : ℕ := isqrtAux m 300 0 (m + 1)

/-- The check made for each exponent `l`: `s = isqrt (2^l − 7)` brackets `2^l − 7` between `s²`
and `(s + 1)²`, and if `2^l − 7 = s²` with `l ≥ 3`, then `(l, s)` is one of Euler's solutions. -/
abbrev SearchOK (l : ℕ) : Prop :=
  isqrt (2 ^ l - 7) * isqrt (2 ^ l - 7) ≤ 2 ^ l - 7 ∧
    2 ^ l - 7 < (isqrt (2 ^ l - 7) + 1) * (isqrt (2 ^ l - 7) + 1) ∧
    (isqrt (2 ^ l - 7) * isqrt (2 ^ l - 7) = 2 ^ l - 7 → 3 ≤ l →
      (l, isqrt (2 ^ l - 7)) ∈ solutions)

instance (l : ℕ) : Decidable (SearchOK l) :=
  inferInstanceAs (Decidable (isqrt (2 ^ l - 7) * isqrt (2 ^ l - 7) ≤ 2 ^ l - 7 ∧
    2 ^ l - 7 < (isqrt (2 ^ l - 7) + 1) * (isqrt (2 ^ l - 7) + 1) ∧
    (isqrt (2 ^ l - 7) * isqrt (2 ^ l - 7) = 2 ^ l - 7 → 3 ≤ l →
      (l, isqrt (2 ^ l - 7)) ∈ solutions)))

theorem searchOK_0 : ∀ k < 64, SearchOK k := by
  decide +kernel

theorem searchOK_1 : ∀ k < 64, SearchOK (k + 64) := by
  decide +kernel

theorem searchOK_2 : ∀ k < 64, SearchOK (k + 128) := by
  decide +kernel

theorem searchOK_3 : ∀ k < 64, SearchOK (k + 192) := by
  decide +kernel

theorem searchOK_of_lt {l : ℕ} (hl : l < 256) : SearchOK l := by
  by_cases h0 : l < 64
  · exact searchOK_0 l h0
  by_cases h1 : l < 128
  · have h := searchOK_1 (l - 64) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  by_cases h2 : l < 192
  · have h := searchOK_2 (l - 128) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have h := searchOK_3 (l - 192) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

theorem eq_of_mul_self_bracket {x s m : ℕ} (hx : x * x = m) (h1 : s * s ≤ m)
    (h2 : m < (s + 1) * (s + 1)) : x = s := by
  have a : s ≤ x := by
    by_contra hc
    have := Nat.mul_self_lt_mul_self (by omega : x < s)
    omega
  have b : x ≤ s := by
    by_contra hc
    have := Nat.mul_self_le_mul_self (by omega : s + 1 ≤ x)
    omega
  omega

/-- **p. 14** (§ 17), up to a bound: Euler's claim that `x = 1, 3, 5, 11, 181` are the only `x`
with `x² + 7` a power of `2`, for every exponent `λ < 256`. -/
@[euler "E683, 14"]
theorem two_pow_eq_sq_add_seven_iff {l x : ℕ} (hl : l < 256) :
    x ^ 2 + 7 = 2 ^ l ↔ (l, x) ∈ solutions := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := searchOK_of_lt hl
    have hx : x * x = 2 ^ l - 7 := by
      rw [← sq]
      exact Nat.eq_sub_of_add_eq h
    have h3l : 3 ≤ l := by
      by_contra hc
      have h4 : 2 ^ l ≤ 4 :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : l ≤ 2)).trans (by norm_num)
      omega
    have hxs := eq_of_mul_self_bracket hx h1 h2
    subst hxs
    exact h3 hx h3l
  · intro h
    exact solutions_sound (l, x) h

/-- **p. 5** (§ 4): « dehinc autem alius casus non occurrit, vsque ad `x = 181` »: no `x` strictly
between `11` and `181` makes `xx + 7` a power of `2`. -/
@[euler "E683, 5"]
theorem no_solution_between {x l : ℕ} (h11 : 11 < x) (h181 : x < 181) : x ^ 2 + 7 ≠ 2 ^ l := by
  intro h
  have hl : l < 16 := by
    by_contra hc
    have h1 : 2 ^ 16 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : x ^ 2 < 181 ^ 2 := Nat.pow_lt_pow_left h181 (by norm_num)
    rw [show (2 : ℕ) ^ 16 = 65536 by norm_num] at h1
    rw [show (181 : ℕ) ^ 2 = 32761 by norm_num] at h2
    omega
  have hm := (two_pow_eq_sq_add_seven_iff (by omega : l < 256)).1 h
  simp [solutions] at hm
  omega

/-! ### Pages 5–7: Euler's `A` and `B` -/

/-- Euler's `A`, `B` with `(a + b√−n)^λ = A + B√−n`, by the recursion
`A' + B'√−n = (A + B√−n)(a + b√−n)`. -/
def powPair (n a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((powPair n a b k).1 * a - n * (powPair n a b k).2 * b,
      (powPair n a b k).1 * b + (powPair n a b k).2 * a)

/-- **pp. 5–6** (§ 5): `(a + bζ)^λ = A + Bζ` for every `ζ` with `ζ² = −n`, in any commutative
ring. -/
@[euler "E683, 5–6"]
theorem pow_eq_powPair {R : Type*} [CommRing R] (n a b : ℤ) {ζ : R} (hζ : ζ ^ 2 = -(n : R))
    (k : ℕ) : ((a : R) + b * ζ) ^ k = (powPair n a b k).1 + (powPair n a b k).2 * ζ := by
  induction k with
  | zero => simp [powPair]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [powPair]
    push_cast
    linear_combination ((powPair n a b k).2 * b : R) * hζ

theorem sq_sqrt_mul_I (n : ℕ) : ((√(n : ℝ) : ℂ) * I) ^ 2 = -((n : ℤ) : ℂ) := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  push_cast
  ring

/-- **pp. 5–6** (§ 5): `(a + b√−n)^λ = A + B√−n` and `(a − b√−n)^λ = A − B√−n` in `ℂ`, with
`√−n = √n · i`. -/
@[euler "E683, 5–6"]
theorem complex_pow (n : ℕ) (a b : ℤ) (k : ℕ) :
    ((a : ℂ) + b * (√(n : ℝ) * I)) ^ k =
        (powPair n a b k).1 + (powPair n a b k).2 * (√(n : ℝ) * I) ∧
      ((a : ℂ) - b * (√(n : ℝ) * I)) ^ k =
        (powPair n a b k).1 - (powPair n a b k).2 * (√(n : ℝ) * I) := by
  refine ⟨pow_eq_powPair n a b (sq_sqrt_mul_I n) k, ?_⟩
  have h := pow_eq_powPair n a b (ζ := -((√(n : ℝ) : ℂ) * I))
    (by rw [neg_sq]; exact sq_sqrt_mul_I n) k
  calc ((a : ℂ) - b * (√(n : ℝ) * I)) ^ k = ((a : ℂ) + b * -(√(n : ℝ) * I)) ^ k := by ring
    _ = (powPair n a b k).1 + (powPair n a b k).2 * -(√(n : ℝ) * I) := h
    _ = (powPair n a b k).1 - (powPair n a b k).2 * (√(n : ℝ) * I) := by ring

/-- **p. 6** (§ 5): `N^λ = A² + nB²`. -/
@[euler "E683, 6"]
theorem powPair_norm (n a b : ℤ) (k : ℕ) :
    (powPair n a b k).1 ^ 2 + n * (powPair n a b k).2 ^ 2 = (a ^ 2 + n * b ^ 2) ^ k := by
  induction k with
  | zero => simp [powPair]
  | succ k ih =>
    rw [pow_succ (a ^ 2 + n * b ^ 2) k, ← ih]
    simp only [powPair]
    ring

theorem re_im_pow (z : ℂ) (k : ℕ) :
    (z ^ k).re = ‖z‖ ^ k * Real.cos (k * z.arg) ∧ (z ^ k).im = ‖z‖ ^ k * Real.sin (k * z.arg) := by
  have h : z ^ k = ((‖z‖ ^ k : ℝ) : ℂ) *
      ((Real.cos (k * z.arg) : ℂ) + (Real.sin (k * z.arg) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_cos_add_sin_mul_I z]
    rw [mul_pow, cos_add_sin_mul_I_pow]
    push_cast
    rfl
  rw [h]
  constructor <;> simp [-ofReal_cos, -ofReal_sin, -ofReal_pow]

/-- **p. 6** (§ 6): `‖a + b√−n‖² = aa + nbb`: Euler's `p = √N`. -/
@[euler "E683, 6"]
theorem norm_sq_eq (n : ℕ) (a b : ℤ) :
    ‖(a : ℂ) + b * (√(n : ℝ) * I)‖ ^ 2 = (a : ℝ) ^ 2 + n * (b : ℝ) ^ 2 := by
  have h : (a : ℂ) + b * (√(n : ℝ) * I) = ((a : ℝ) : ℂ) + ((b * √(n : ℝ) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.sq_norm, normSq_add_mul_I, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- **p. 7** (§ 7): `A = N^(λ/2) cos λΦ` and `B√n = N^(λ/2) sin λΦ`, with `z = a + b√−n`,
`Φ = arg z` and `N^(1/2) = ‖z‖` (`norm_sq_eq`). -/
@[euler "E683, 7"]
theorem powPair_polar (n : ℕ) (a b : ℤ) (k : ℕ) (z : ℂ) (hz : z = a + b * (√(n : ℝ) * I)) :
    ((powPair n a b k).1 : ℝ) = ‖z‖ ^ k * Real.cos (k * z.arg) ∧
      ((powPair n a b k).2 : ℝ) * √(n : ℝ) = ‖z‖ ^ k * Real.sin (k * z.arg) := by
  obtain ⟨hre, him⟩ := re_im_pow z k
  have h := (complex_pow n a b k).1
  rw [← hz] at h
  rw [h] at hre him
  constructor
  · simpa using hre
  · simpa using him

/-! ### Pages 8–11: `N = 3`, `n = 2` -/

/-- The quotients of Euclid's algorithm on `p/q`, with fuel. -/
def quotients : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, p, q => if q = 0 then [] else p / q :: quotients f q (p % q)

/-- The convergents `P/Q` of a list of quotients, from `1/0`, by `P' = qP + P''`,
`Q' = qQ + Q''`. -/
def convergentsAux : List ℕ → ℕ × ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | q :: qs, c, c' => (q * c.1 + c'.1, q * c.2 + c'.2) ::
      convergentsAux qs (q * c.1 + c'.1, q * c.2 + c'.2) c

/-- The convergents `1/0, q₁/1, …` of a list of quotients, as Euler writes them. -/
def convergents (qs : List ℕ) : List (ℕ × ℕ) := (1, 0) :: convergentsAux qs (1, 0) (0, 1)

/-- **p. 8** (§ 10): `3¹ = 1² + 2` and `3³ = 5² + 2`; Euler's `A`, `B` (`powPair 2 1 1`) for
`λ = 1, 3` are `(1, 1)` and `(−5, 1)`. -/
@[euler "E683, 8"]
theorem three_one_three :
    3 ^ 1 = 1 ^ 2 + 2 ∧ 3 ^ 3 = 5 ^ 2 + 2 ∧ powPair 2 1 1 1 = (1, 1) ∧
      powPair 2 1 1 3 = (-5, 1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> decide +kernel

/-- **p. 9** (§ 11): the quotients of `64800000/19704819` are `3, 3, 2, 6, 1, 4, 8, 13, 1, 2, 3,
1, 2, 6`. -/
@[euler "E683, 9"]
theorem quotients_three :
    quotients 30 64800000 19704819 = [3, 3, 2, 6, 1, 4, 8, 13, 1, 2, 3, 1, 2, 6] := by
  decide +kernel

/-- **p. 9** (§ 11): the misprint `9` in the table: `477 = 2·210 + 57`, and `9·210 > 477`. -/
@[euler "E683, 9"]
theorem quotient_misprint : 477 / 210 = 2 ∧ 477 % 210 = 57 ∧ 477 < 9 * 210 := by
  decide

/-- **p. 10** (§ 12): the convergents `1/0, 3/1, 10/3, 23/7, 148/45, 171/52, 832/253,
6827/2076, 89583/27241`. -/
@[euler "E683, 10"]
theorem convergents_three :
    convergents [3, 3, 2, 6, 1, 4, 8, 13] = [(1, 0), (3, 1), (10, 3), (23, 7), (148, 45),
      (171, 52), (832, 253), (6827, 2076), (89583, 27241)] := by
  decide +kernel

/-- **p. 10** (§ 12): `3¹⁰ = 59049 = 243² = 241² + 2·22²`, and Euler's `A`, `B` for `λ = 10` are
`241`, `22` up to sign. -/
@[euler "E683, 10"]
theorem three_pow_ten :
    3 ^ 10 = 59049 ∧ 59049 = 243 ^ 2 ∧ 59049 = 241 ^ 2 + 2 * 22 ^ 2 ∧
      powPair 2 1 1 10 = (-241, -22) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  decide +kernel

/-- **p. 11** (§ 13): `3²³ = 306773² + 2·4093²`, Euler's `A`, `B` for `λ = 23`. -/
@[euler "E683, 11"]
theorem three_pow_twenty_three :
    3 ^ 23 = 306773 ^ 2 + 2 * 4093 ^ 2 ∧ powPair 2 1 1 23 = (-306773, 4093) := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

/-! ### Pages 12–14: `N = 2`, `n = 7` -/

/-- **p. 12** (§ 15): the quotients of `64800000/24946267` are `2, 1, 1, 2, 16, 6, 1, 2, 7, 1,
6, 1, 9, 11, 2`, and the convergents `1/0, 2/1, 3/1, 5/2, 13/5, 213/82, 1291/497, 1504/579`. -/
@[euler "E683, 12"]
theorem quotients_two :
    quotients 30 64800000 24946267 = [2, 1, 1, 2, 16, 6, 1, 2, 7, 1, 6, 1, 9, 11, 2] ∧
      convergents [2, 1, 1, 2, 16, 6, 1] =
        [(1, 0), (2, 1), (3, 1), (5, 2), (13, 5), (213, 82), (1291, 497), (1504, 579)] := by
  decide +kernel

/-- **p. 13** (§ 15): `2⁵ = (5½)² + 7(½)²`, so `2⁷ = 11² + 7`; with `a = b = 1`,
`(1 + √−7)⁵ = 2⁴(11 − √−7)`, that is `A = 11/2`, `B = −1/2`. -/
@[euler "E683, 13"]
theorem two_pow_five :
    (2 : ℚ) ^ 5 = (11 / 2) ^ 2 + 7 * (1 / 2) ^ 2 ∧ 2 ^ 7 = 11 ^ 2 + 7 * 1 ^ 2 ∧
      powPair 7 1 1 5 = (2 ^ 4 * 11, -2 ^ 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  decide +kernel

/-- **p. 13** (§ 16): the index after `13/5` is `16`, not the printed `10`: `213 = 16·13 + 5`,
`82 = 16·5 + 2`. -/
@[euler "E683, 13"]
theorem index_sixteen : 213 = 16 * 13 + 5 ∧ 82 = 16 * 5 + 2 ∧ 10 * 13 + 5 ≠ 213 := by
  decide

/-- **p. 13** (§ 16): `2¹³ = (90½)² + 7(½)²`, so `2¹⁵ = 181² + 7`; `(1 + √−7)¹³ = −2¹²(181 + √−7)`,
that is `A = −181/2`, `B = −1/2`. -/
@[euler "E683, 13"]
theorem two_pow_thirteen :
    (2 : ℚ) ^ 13 = (181 / 2) ^ 2 + 7 * (1 / 2) ^ 2 ∧ 2 ^ 15 = 181 ^ 2 + 7 * 1 ^ 2 ∧
      powPair 7 1 1 13 = (-2 ^ 12 * 181, -2 ^ 12) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  decide +kernel

/-- Twice Euler's `A` for `λ = 213` (not printed by Euler). -/
def twiceA213 : ℤ := 229468725958319158219369801888235

/-- Twice Euler's `B` for `λ = 213`, up to sign (not printed by Euler). -/
def twiceB213 : ℤ := 188846628782145871836074906593

/-- **p. 14** (§ 17): Euler's `A`, `B` for `λ = 213`: `(1 + √−7)²¹³ = 2²¹²(2A − 2B√−7)`, and
`2²¹⁵ = (2A)² + 7(2B)²`, that is `2²¹³ = A² + 7B²`. -/
@[euler "E683, 14"]
theorem lambda_213 :
    powPair 7 1 1 213 = (2 ^ 212 * twiceA213, -(2 ^ 212 * twiceB213)) ∧
      (2 : ℤ) ^ 215 = twiceA213 ^ 2 + 7 * twiceB213 ^ 2 := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · norm_num [twiceA213, twiceB213]

/-- **p. 14** (§ 18): for `λ = 213`, `A` has `33` figures and `B` `29` (their integer parts). -/
@[euler "E683, 14"]
theorem lambda_213_figures :
    10 ^ 32 ≤ twiceA213 / 2 ∧ twiceA213 / 2 < 10 ^ 33 ∧
      10 ^ 28 ≤ twiceB213 / 2 ∧ twiceB213 / 2 < 10 ^ 29 := by
  norm_num [twiceA213, twiceB213]

/-! ### Pages 16–18: `A` least -/

/-- **p. 16** (§ 21): `3⁵ = 243 = 1² + 2·11²`, Euler's `A = 1`, `B = 11` up to sign. -/
@[euler "E683, 16"]
theorem three_pow_five : 3 ^ 5 = 1 ^ 2 + 2 * 11 ^ 2 ∧ powPair 2 1 1 5 = (1, -11) := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

/-- **p. 17** (§ 22): the secondary convergent after `23/7` with the quotient `6` lowered to `5`
is `125/38`, not the printed `85/38`; both numerators are odd. -/
@[euler "E683, 17"]
theorem secondary_misprint :
    5 * 23 + 10 = 125 ∧ 5 * 7 + 3 = 38 ∧ 125 ≠ 85 ∧ 125 % 2 = 1 ∧ 85 % 2 = 1 := by
  decide

/-- **p. 17** (§ 22): `3¹ = 1² + 2·1²` and `3² = 1² + 2·2²`. -/
@[euler "E683, 17"]
theorem three_one_two : 3 ^ 1 = 1 ^ 2 + 2 * 1 ^ 2 ∧ 3 ^ 2 = 1 ^ 2 + 2 * 2 ^ 2 := by
  norm_num

/-- **pp. 17–18** (§ 23): `2 = (½)² + 7(½)²` so `2³ = 1 + 7`; `2⁴ = (½)² + 7(3/2)²` so
`2⁶ = 1 + 7·3²`; `2⁹ = (5/2)² + 7(17/2)²` so `2¹¹ = 5² + 7·17²`; Euler's `A`, `B` for
`λ = 4, 9` from `(1 + √−7)⁴ = 2³(1 − 3√−7)` and `(1 + √−7)⁹ = −2⁸(5 + 17√−7)`. -/
@[euler "E683, 17–18"]
theorem two_pow_three_six_eleven :
    2 ^ 3 = 1 ^ 2 + 7 * 1 ^ 2 ∧ (2 : ℚ) ^ 4 = (1 / 2) ^ 2 + 7 * (3 / 2) ^ 2 ∧
      2 ^ 6 = 1 ^ 2 + 7 * 3 ^ 2 ∧ (2 : ℚ) ^ 9 = (5 / 2) ^ 2 + 7 * (17 / 2) ^ 2 ∧
      2 ^ 11 = 5 ^ 2 + 7 * 17 ^ 2 ∧ powPair 7 1 1 4 = (2 ^ 3, -(2 ^ 3 * 3)) ∧
      powPair 7 1 1 9 = (-(2 ^ 8 * 5), -(2 ^ 8 * 17)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
    decide +kernel

end Euler.E683
