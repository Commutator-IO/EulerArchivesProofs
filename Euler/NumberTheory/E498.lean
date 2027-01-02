/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
import Euler.NumberTheory.E256Theorems

@[expose] public section

/-!
# Euler, E498: numbers contained once only in xx + yy (p. 337)

Leonhard Euler, « Extrait d'une lettre de M. Euler à M. Beguelin, en Mai 1778 », Nouveaux Mémoires
de l'Académie royale des sciences et belles-lettres de Berlin 1776 (1779), pp. 337–339.

**What the page states.** All the numbers contained only once in the formula `xx + yy`, with `x` and
`y` prime to each other, are primes or doubles of primes. The formulas `nxx + yy` have the same
property for the suitable values of `n`, such as `2` and `3`.

**What this file proves.** With the condition taken as printed the statement is false:
`25 = 9 + 16` and `125 = 4 + 121` are each contained once only (`twenty_five`,
`one_twenty_five`), and for `n = 2` and `n = 3` so are `9 = 2·4 + 1` and `49 = 3·16 + 1`
(`nine`, `forty_nine`). None is a prime or the double of a prime.

**Put right.** Once `0` is allowed for `x`, and pairs with a common factor are counted too, `25` and
`125` have a second representation, `25 = 0 + 25` and `125 = 25 + 100`. The statement is then right
for `xx + yy`: a number greater than `1` which is the sum of two squares prime to each other, and of
two squares in no other way, is a prime or the double of a prime (`put_right`).

In the same sense it is right for `2xx + yy` (`put_right_two`), by Euler's own division: if the
prime `p = 2cc + dd` divides `2aa + bb`, the quotient is again `2ff + ee` (`second_two`), and the
two factors put together the other way give a second representation. For `3xx + yy` it is not:
`21 = 3·4 + 9` in this way only (`twenty_one`). Its exceptions are the numbers `3p`, `p` a prime: a
number `3aa + bb > 1`, with `a`, `b` prime to each other, and `3xx + yy` in no other way, is a prime
or three times a prime (`put_right_three`). The proof is Euler's division again: a prime
`p = 3cc + dd` (`three_form`) dividing `N` leaves the quotient `ee + 3ff`, and the second way of
putting the factors together gives another `x` unless the quotient is `1` or `3` (`second_three`);
an even `N` has `a`, `b` odd and the two further ways `3((a ± b)/2)² + ((3a ∓ b)/2)²`. No even
number, and no double of a prime, is an exception here.

For `4xx + yy` it is right again, `8 = 4·1 + 4` alone excepted (`put_right_four`), since `4xx + yy`
is `xx + yy` with an even `x`. For `n = 5, 6, 7, 8, 10, 11, 12` it fails at `30`, `15`, `8`, `12`,
`35`, `12` and `21` (`fails_small`). For `9xx + yy` it is right again, `18 = 9·1 + 9` alone excepted
(`put_right_nine`), since one of `u`, `v` in `uu + vv` is then divisible by `3`.

For `25xx + yy` it is right again, `50 = 25·1 + 25` alone excepted (`put_right_twenty_five`), by the
same argument modulo `5`. These are all: the statement in this second sense is right, with no
exception but possibly `2n`, exactly for `n = 1, 2, 4, 9, 25` (`right_iff`). For every other `n` it
fails at some `N > 1` other than `2n` (`fails_general`), with a witness given uniformly: for `n`
squarefree `n(n + 1) = n·1 + n·n`, or `n(n + 4) = n·4 + n·n` when `n + 1` is a square (`y` must then
be a multiple of `n`, `fails_mul`); for `n = pp·m` the number `n + pp`, or `n + 4pp` when `m + 1` is
a square (`fails_sq`); for `n = pp`, `p ≥ 7`, whichever of `n + 1`, `n + 4` is divisible by `5`. So
the values `13, 37, 58, …`, which pass Euler's test with `n + yy < 4n`, still fail in this sense, at
`182 = 13 + 13²`, `1406 = 37 + 37²`, `3422 = 58 + 58²`: these witnesses have a factor in common with
`n`, which Euler's rule (`y` prime to `n`) leaves aside.

**Limits.** In this second sense the question is settled for every `n`. Not treated: a sense closer
to Euler's, with `N` (or `y`) prime to `n`, which leads to his table of the values *convenables*
(the idoneal numbers), and his rule with `n + yy < 4n` that produces it.
-/

namespace Euler.E498

/-- `N` is contained once only in `n·xx + yy`, with `x` and `y` positive and prime to each
other; for `n = 1` the pairs `x, y` and `y, x` count as one, by `x ≤ y`. -/
def OnceOnly (n N : ℕ) : Prop :=
  ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧ (n = 1 → p.1 ≤ p.2) ∧
    n * p.1 ^ 2 + p.2 ^ 2 = N

/-- A search through the numbers up to `B` settles whether `N ≤ B²` is contained once only. -/
theorem onceOnly_of {n N x y : ℕ} (B : ℕ) (hn : 0 < n) (hB : N < B ^ 2)
    (h : 0 < x ∧ 0 < y ∧ x.Coprime y ∧ (n = 1 → x ≤ y) ∧ n * x ^ 2 + y ^ 2 = N)
    (h1 : ∀ a < B, ∀ b < B, (0 < a ∧ 0 < b ∧ Nat.gcd a b = 1 ∧ (n = 1 → a ≤ b) ∧
      n * a ^ 2 + b ^ 2 = N) → a = x ∧ b = y) : OnceOnly n N := by
  refine ⟨(x, y), h, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab, hle, e⟩
  dsimp only at ha hb hab hle e
  have ha' : a < B := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
  have hb' : b < B := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
  obtain ⟨rfl, rfl⟩ := h1 a ha' b hb' ⟨ha, hb, hab, hle, e⟩
  rfl

/-- **p. 337**: `25 = 9 + 16` in this way only, and it is neither a prime nor the double of
one. -/
@[euler "E498, 337"]
theorem twenty_five : OnceOnly 1 25 ∧ ¬ (25 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 25 = 2 * p :=
  ⟨onceOnly_of (x := 3) (y := 4) 6 (by decide) (by decide) (by decide) (by decide),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- **p. 337**: `125 = 4 + 121` in this way only. -/
@[euler "E498, 337"]
theorem one_twenty_five :
    OnceOnly 1 125 ∧ ¬ (125 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 125 = 2 * p :=
  ⟨onceOnly_of (x := 2) (y := 11) 12 (by decide) (by decide) (by decide) (by decide +kernel),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- **p. 337**: for `2xx + yy`, `9 = 2·4 + 1` in this way only. -/
@[euler "E498, 337"]
theorem nine : OnceOnly 2 9 ∧ ¬ (9 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 9 = 2 * p :=
  ⟨onceOnly_of (x := 2) (y := 1) 4 (by decide) (by decide) (by decide) (by decide),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- **p. 337**: for `3xx + yy`, `49 = 3·16 + 1` in this way only. -/
@[euler "E498, 337"]
theorem forty_nine : OnceOnly 3 49 ∧ ¬ (49 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 49 = 2 * p :=
  ⟨onceOnly_of (x := 4) (y := 1) 8 (by decide) (by decide) (by decide) (by decide +kernel),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- `n` is the sum of two squares, neither of them `0`, which are not equal. -/
def Proper (n : ℤ) : Prop := ∃ c d : ℤ, n = c ^ 2 + d ^ 2 ∧ c * d ≠ 0 ∧ c ^ 2 ≠ d ^ 2

/-- An odd prime that divides a sum of two squares prime to each other. -/
theorem proper_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h : IsSquare (-1 : ZMod p)) :
    Proper p := by
  obtain ⟨x, y, e⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one h
  have hsq : ∀ z : ℕ, p ≠ z ^ 2 := fun z hz ↦ by
    rw [hz] at hp
    exact Nat.Prime.not_prime_pow le_rfl hp
  refine ⟨x, y, by exact_mod_cast e, ?_, ?_⟩
  · intro h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hsq y (by simpa [Int.natCast_eq_zero.1 h0] using e)
    · exact hsq x (by simpa [Int.natCast_eq_zero.1 h0] using e)
  · intro h0
    have h0' : x ^ 2 = y ^ 2 := by exact_mod_cast h0
    have := hp.eq_two_or_odd
    omega

/-- The same for any number greater than `2`. -/
theorem proper_of {n : ℕ} (hn : 2 < n) (h : IsSquare (-1 : ZMod n)) : Proper n := by
  obtain ⟨x, y, e⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one h
  by_cases hg : (x : ℤ) * y ≠ 0 ∧ (x : ℤ) ^ 2 ≠ (y : ℤ) ^ 2
  · exact ⟨x, y, by exact_mod_cast e, hg⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, n = c ^ 2 ∨ n = 2 * c ^ 2 := by
    by_cases h0 : (x : ℤ) * y = 0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact ⟨y, .inl (by simpa [Int.natCast_eq_zero.1 h0] using e)⟩
      · exact ⟨x, .inl (by simpa [Int.natCast_eq_zero.1 h0] using e)⟩
    · have h1 : (x : ℤ) ^ 2 = (y : ℤ) ^ 2 := by
        by_contra h1
        exact hg ⟨h0, h1⟩
      have h1' : x ^ 2 = y ^ 2 := by exact_mod_cast h1
      exact ⟨x, .inr (by omega)⟩
  have hc1 : c ≠ 1 := by rintro rfl; omega
  obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd hc1
  have hqn : q ^ 2 ∣ n := by
    rcases hc with hc | hc <;> rw [hc, mul_pow]
    · exact dvd_mul_right _ _
    · exact (dvd_mul_right _ _).mul_left _
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact absurd (ZMod.isSquare_neg_one_of_dvd hqn h) (by decide)
  obtain ⟨a, b, e', hab, hne⟩ := proper_prime hq hq2
    (ZMod.isSquare_neg_one_of_dvd ((dvd_pow_self q two_ne_zero).trans hqn) h)
  have hk : (k : ℤ) ≠ 0 := by
    rintro hk
    rw [Int.natCast_eq_zero.1 hk] at hc
    simp at hc
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = k * (a ^ 2 - b ^ 2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = k * (2 * (a * b)) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := hu ▸ mul_ne_zero hk (sub_ne_zero.2 hne)
  have hv0 : v ≠ 0 := hv ▸ mul_ne_zero hk (mul_ne_zero two_ne_zero hab)
  have huv : u ^ 2 ≠ v ^ 2 := by
    intro h0
    have h1 : (a ^ 2 - b ^ 2) ^ 2 = (2 * (a * b)) ^ 2 := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hk) ?_
      rw [← mul_pow, ← mul_pow, ← hu, ← hv, h0]
    have ho : ((q : ℤ)) % 2 = 1 := by
      have := hq.eq_two_or_odd.resolve_left hq2
      omega
    have h3 : Odd ((a ^ 2 - b ^ 2) ^ 2) := by
      refine Odd.pow ?_
      rw [Int.odd_iff]
      omega
    rw [h1] at h3
    exact absurd h3 (by simp [Int.odd_pow, parity_simps])
  have hs : u ^ 2 + v ^ 2 = ((q * k : ℕ) : ℤ) ^ 2 := by
    push_cast
    rw [hu, hv, e']
    ring
  rcases hc with hc | hc
  · exact ⟨u, v, by rw [hs, hc]; push_cast; ring, mul_ne_zero hu0 hv0, huv⟩
  · refine ⟨u + v, u - v, ?_, ?_, ?_⟩
    · rw [show (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) by ring, hs, hc]
      push_cast
      ring
    · rw [show (u + v) * (u - v) = u ^ 2 - v ^ 2 by ring]
      exact sub_ne_zero.2 huv
    · intro h0
      have : 4 * (u * v) = 0 := by linear_combination h0
      exact mul_ne_zero hu0 hv0 (by omega)

/-- The product of two such numbers is a sum of two squares in two ways. -/
theorem two_ways {m n : ℤ} (hm : Proper m) (hn : Proper n) : ∃ x y z w : ℕ,
    (x ^ 2 + y ^ 2 : ℤ) = m * n ∧ (z ^ 2 + w ^ 2 : ℤ) = m * n ∧ x ≠ z ∧ x ≠ w := by
  obtain ⟨a, b, rfl, hab, h1⟩ := hm
  obtain ⟨c, d, rfl, hcd, h2⟩ := hn
  refine ⟨(a * c - b * d).natAbs, (a * d + b * c).natAbs, (a * c + b * d).natAbs,
    (a * d - b * c).natAbs, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Int.natCast_natAbs, sq_abs]
    ring
  · simp only [Int.natCast_natAbs, sq_abs]
    ring
  · have := Int.natAbs_eq_iff_sq_eq.1 h
    have h0 : 4 * ((a * b) * (c * d)) = 0 := by linear_combination -this
    exact mul_ne_zero hab hcd (by omega)
  · have := Int.natAbs_eq_iff_sq_eq.1 h
    exact mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2) (by linear_combination this)

/-- **p. 337**, put right: `N` is the sum of two squares prime to each other, and is contained once
only in `xx + yy` when `0` and the pairs with a common factor are counted too. -/
@[euler "E498, 337"]
theorem put_right {N a b : ℕ} (hN : 1 < N) (hab : a.Coprime b) (h : a ^ 2 + b ^ 2 = N)
    (hu : ∃! p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = N) :
    N.Prime ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p := by
  have hs : IsSquare (-1 : ZMod N) := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime h.symm hab
  have key : ∀ p n : ℕ, p.Prime → p ≠ 2 → 2 < n → N = p * n → False := by
    intro p n hp h2 hn e
    obtain ⟨x, y, z, w, e1, e2, n1, n2⟩ := two_ways
      (proper_prime hp h2 (ZMod.isSquare_neg_one_of_dvd ⟨n, e⟩ hs))
      (proper_of hn (ZMod.isSquare_neg_one_of_dvd ⟨p, by rw [e, mul_comm]⟩ hs))
    have e1' : x ^ 2 + y ^ 2 = N := by rw [e]; exact_mod_cast e1
    have e2' : z ^ 2 + w ^ 2 = N := by rw [e]; exact_mod_cast e2
    have hso : ∀ s t : ℕ, s ^ 2 + t ^ 2 = N → min s t ^ 2 + max s t ^ 2 = N := fun s t hst ↦ by
      rcases le_total s t with hle | hle
      · rwa [min_eq_left hle, max_eq_right hle]
      · rwa [min_eq_right hle, max_eq_left hle, add_comm]
    have := hu.unique (y₁ := (min x y, max x y)) (y₂ := (min z w, max z w))
      ⟨min_le_max, hso x y e1'⟩ ⟨min_le_max, hso z w e2'⟩
    rw [Prod.mk.injEq] at this
    omega
  by_cases h2 : 2 ∣ N
  · obtain ⟨k, rfl⟩ := h2
    have hk : ¬ 2 ∣ k := fun ⟨j, hj⟩ ↦ absurd
      (ZMod.isSquare_neg_one_of_dvd (m := 4) ⟨j, by rw [hj]; ring⟩ hs) (by decide)
    by_cases hk1 : k = 1
    · subst hk1
      exact .inl Nat.prime_two
    refine .inr ⟨k, ?_, rfl⟩
    by_contra hkp
    obtain ⟨n, hn⟩ := Nat.minFac_dvd k
    have hp := Nat.minFac_prime hk1
    refine key _ (2 * n) hp (fun h ↦ hk (h ▸ Nat.minFac_dvd k)) ?_
      ((congrArg (2 * ·) hn).trans (by ring))
    have h0 : n ≠ 0 := by rintro rfl; omega
    have h1 : n ≠ 1 := by
      rintro rfl
      rw [mul_one] at hn
      exact hkp (hn ▸ hp)
    omega
  · refine .inl ?_
    by_contra hNp
    obtain ⟨n, hn⟩ := Nat.minFac_dvd N
    have hp := Nat.minFac_prime hN.ne'
    refine key _ n hp (fun h ↦ h2 (h ▸ Nat.minFac_dvd N)) ?_ hn
    have h0 : n ≠ 0 := by rintro rfl; omega
    have h1 : n ≠ 1 := by
      rintro rfl
      rw [mul_one] at hn
      exact hNp (hn ▸ hp)
    have h3 : n ≠ 2 := by rintro rfl; exact h2 ⟨_, hn.trans (mul_comm _ _)⟩
    omega

/-! ### The formula `2xx + yy` -/

/-- Euler's division: if the odd prime `p = 2cc + dd` divides `N = 2aa + bb` through `ad − bc`, the
quotient `m` is `2ff + ee`, and `N` comes back as `2(df + ce)² + (de − 2cf)²`; the other way of
putting the two together gives `2(df − ce)² + (de + 2cf)²`. Unless `m` is `1` or `2`, or `a`, `b`
have a common factor, this second way has another `x`. -/
theorem second_two {p : ℕ} {N m a b c d : ℤ} (hp : p.Prime) (hc : c ≠ 0) (hd : d ≠ 0)
    (hpd : (p : ℤ) = 2 * c ^ 2 + d ^ 2) (hN : N = 2 * a ^ 2 + b ^ 2) (hab : IsCoprime a b)
    (hdiv : (p : ℤ) ∣ a * d - b * c) (hm : N = p * m) (hm1 : m ≠ 1) (hm2 : m ≠ 2) :
    ∃ x y : ℤ, N = 2 * x ^ 2 + y ^ 2 ∧ x.natAbs ≠ a.natAbs := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨f, hf⟩ := hdiv
  have hid : (2 * a * c + b * d) ^ 2 + 2 * (a * d - b * c) ^ 2 = N * p := by
    rw [hN, hpd]; ring
  obtain ⟨e, he⟩ : (p : ℤ) ∣ 2 * a * c + b * d := by
    refine hpp.dvd_of_dvd_pow (n := 2) ⟨N - 2 * p * f ^ 2, ?_⟩
    linear_combination hid - 2 * (a * d - b * c + p * f) * hf
  have hme : m = e ^ 2 + 2 * f ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hp0) ?_
    have : (p : ℤ) ^ 2 * (e ^ 2 + 2 * f ^ 2) = N * p := by rw [← hid, he, hf]; ring
    linear_combination -(p : ℤ) * hm - this
  have ha : a = d * f + c * e := by
    refine mul_left_cancel₀ hp0 ?_
    linear_combination a * hpd + d * hf + c * he
  have hb : b = d * e - 2 * c * f := by
    refine mul_left_cancel₀ hp0 ?_
    linear_combination b * hpd + d * he - 2 * c * hf
  refine ⟨d * f - c * e, d * e + 2 * c * f, ?_, fun hx ↦ ?_⟩
  · rw [hm, hme, hpd]; ring
  have h0 : c * e * (d * f) = 0 := by
    have := Int.natAbs_eq_iff_sq_eq.1 hx
    rw [ha] at this
    have h4 : 4 * (c * e * (d * f)) = 0 := by linear_combination -this
    linarith
  rcases mul_eq_zero.1 h0 with h0 | h0 <;> rcases mul_eq_zero.1 h0 with h0 | h0
  · exact hc h0
  · subst h0
    have hu : IsUnit f := hab.isUnit_of_dvd' ⟨d, by rw [ha]; ring⟩ ⟨-2 * c, by rw [hb]; ring⟩
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> exact hm2 (by rw [hme]; norm_num)
  · exact hd h0
  · subst h0
    have hu : IsUnit e := hab.isUnit_of_dvd' ⟨c, by rw [ha]; ring⟩ ⟨d, by rw [hb]; ring⟩
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> exact hm1 (by rw [hme]; norm_num)

/-- **p. 337**, put right for `2xx + yy`: `N` is `2aa + bb` with `a`, `b` prime to each other, and
is contained once only in `2xx + yy` when `0` and the pairs with a common factor are counted too;
then `N` is a prime or the double of a prime. -/
@[euler "E498, 337"]
theorem put_right_two {N a b : ℕ} (hN : 1 < N) (hab : a.Coprime b) (h : 2 * a ^ 2 + b ^ 2 = N)
    (hu : ∃! q : ℕ × ℕ, 2 * q.1 ^ 2 + q.2 ^ 2 = N) :
    N.Prime ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p := by
  have key : ∀ p m : ℕ, p.Prime → p ≠ 2 → N = p * m → m = 1 ∨ m = 2 := by
    intro p m hp h2 e
    by_contra hm
    simp only [not_or] at hm
    have := Fact.mk hp
    have hpa : ¬ p ∣ a := by
      intro ha
      have hb : p ∣ b ^ 2 := (Nat.dvd_add_right ((ha.pow two_ne_zero).mul_left 2)).1
        (h ▸ e ▸ dvd_mul_right p m)
      exact hp.one_lt.ne' (Nat.dvd_one.1 (Nat.Coprime.gcd_eq_one hab ▸
        Nat.dvd_gcd ha (hp.dvd_of_dvd_pow hb)))
    have hs : IsSquare (-2 : ZMod p) := by
      have hz : ((2 * a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by
        rw [h, e]; push_cast; simp
      have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      refine ⟨b * (a : ZMod p)⁻¹, ?_⟩
      push_cast at hz
      field_simp
      linear_combination -hz
    obtain ⟨c, d, hcd⟩ := E256.theorem_II hp ((ZMod.exists_sq_eq_neg_two_iff h2).1 hs)
    have hc : c ≠ 0 := by
      rintro rfl
      have : p = d.natAbs ^ 2 := by zify; simpa using hcd
      rw [this] at hp
      exact Nat.Prime.not_prime_pow le_rfl hp
    have hd : d ≠ 0 := by
      rintro rfl
      have : p = 2 * c.natAbs ^ 2 := by zify; simpa using hcd
      have := (hp.eq_one_or_self_of_dvd 2 ⟨_, this⟩).resolve_left (by norm_num)
      exact h2 this.symm
    have hN' : (N : ℤ) = 2 * a ^ 2 + b ^ 2 := by rw [← h]; push_cast; ring
    have hm' : (N : ℤ) = p * m := by rw [e]; push_cast; ring
    have hab' : IsCoprime (a : ℤ) b := Nat.isCoprime_iff_coprime.2 hab
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hdvd : (p : ℤ) ∣ 2 * ((a * d - b * c) * (a * d + b * c)) :=
      ⟨d ^ 2 * m - b ^ 2, by linear_combination d ^ 2 * hm' - d ^ 2 * hN' + b ^ 2 * hcd⟩
    have h2' : ¬ (p : ℤ) ∣ 2 := fun h2d ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (by exact_mod_cast h2d))
    have hm1 : (m : ℤ) ≠ 1 := by exact_mod_cast hm.1
    have hm2 : (m : ℤ) ≠ 2 := by exact_mod_cast hm.2
    obtain ⟨x, y, hxy, hx⟩ : ∃ x y : ℤ, (N : ℤ) = 2 * x ^ 2 + y ^ 2 ∧ x.natAbs ≠ a := by
      rcases (hpp.dvd_or_dvd hdvd).resolve_left h2' |> hpp.dvd_or_dvd with d1 | d1
      · simpa using second_two hp hc hd hcd hN' hab' d1 hm' hm1 hm2
      · simpa using second_two hp (neg_ne_zero.2 hc) hd (by rw [hcd]; ring) hN' hab'
          (by convert d1 using 1; ring) hm' hm1 hm2
    have h1 : 2 * x.natAbs ^ 2 + y.natAbs ^ 2 = N := by
      zify; simp only [sq_abs]; exact hxy.symm
    exact hx (congrArg Prod.fst (hu.unique (y₁ := (x.natAbs, y.natAbs)) (y₂ := (a, b)) h1 h))
  by_cases hodd : N % 2 = 1
  · have hp := Nat.minFac_prime (show N ≠ 1 by omega)
    have h2 : N.minFac ≠ 2 := fun h2 ↦ by
      have := Nat.minFac_dvd N
      rw [h2] at this
      omega
    rcases key _ _ hp h2 (Nat.mul_div_cancel' (Nat.minFac_dvd N)).symm with h1 | h1
    · left
      rw [← Nat.mul_div_cancel' (Nat.minFac_dvd N), h1, mul_one]
      exact hp
    · have := Nat.mul_div_cancel' (Nat.minFac_dvd N)
      rw [h1] at this
      omega
  obtain ⟨M, rfl⟩ : 2 ∣ N := by omega
  have hb : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow
    ((Nat.dvd_add_right (dvd_mul_right 2 _)).1 (h ▸ dvd_mul_right 2 M))
  have hM : M % 2 = 1 := by
    obtain ⟨b', rfl⟩ := hb
    have ha : ¬ 2 ∣ a := fun ha ↦ by
      have := Nat.dvd_one.1 (Nat.Coprime.gcd_eq_one hab ▸ Nat.dvd_gcd ha (dvd_mul_right 2 b'))
      omega
    have : a ^ 2 + 2 * b' ^ 2 = M := by linarith
    have ha2 : a ^ 2 % 2 = 1 := by
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · subst hk; ring_nf; omega
    omega
  by_cases hM1 : M = 1
  · subst hM1
    exact .inl Nat.prime_two
  have hp := Nat.minFac_prime hM1
  have h2 : M.minFac ≠ 2 := fun h2 ↦ by
    have := Nat.minFac_dvd M
    rw [h2] at this
    omega
  have e := Nat.mul_div_cancel' (Nat.minFac_dvd M)
  rcases key _ (2 * (M / M.minFac)) hp h2 (by rw [mul_left_comm, e]) with h1 | h1
  · omega
  · refine .inr ⟨M.minFac, hp, ?_⟩
    rw [show M / M.minFac = 1 by omega, mul_one] at e
    rw [e]

/-- **p. 337**: for `3xx + yy` the statement fails even in this second sense: `21 = 3·4 + 9`, with
`2` and `3` prime to each other, and in no other way, `0` and common factors counted. -/
@[euler "E498, 337"]
theorem twenty_one : Nat.Coprime 2 3 ∧ 3 * 2 ^ 2 + 3 ^ 2 = 21 ∧
    (∃! q : ℕ × ℕ, 3 * q.1 ^ 2 + q.2 ^ 2 = 21) ∧ ¬ (21 : ℕ).Prime ∧
    ¬ ∃ p : ℕ, p.Prime ∧ 21 = 2 * p := by
  refine ⟨by decide, by norm_num, ⟨(2, 3), by norm_num, fun ⟨x, y⟩ h ↦ ?_⟩, by norm_num,
    fun ⟨p, _, h⟩ ↦ by omega⟩
  dsimp only at h
  have hx : x < 3 := by nlinarith
  have hy : y < 5 := by nlinarith
  interval_cases x <;> interval_cases y <;> simp_all

/-! ### The formulas `nxx + yy` with `n > 3` -/

/-- **p. 337**, put right for `4xx + yy`: the statement holds again, `8 = 4·1 + 4` alone
excepted, which is `4xx + yy` in no other way. -/
@[euler "E498, 337"]
theorem put_right_four {N a b : ℕ} (hN : 1 < N) (hab : a.Coprime b) (h : 4 * a ^ 2 + b ^ 2 = N)
    (hu : ∃! q : ℕ × ℕ, 4 * q.1 ^ 2 + q.2 ^ 2 = N) (h8 : N ≠ 8) :
    N.Prime ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p := by
  rcases Nat.even_or_odd b with ⟨c, rfl⟩ | hb
  · exfalso
    have hc := hu.unique (y₁ := (a, c + c)) (y₂ := (c, 2 * a)) h (by rw [← h]; ring)
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have : a = 1 := by simpa [← two_mul, Nat.Coprime] using hab
    subst this
    exact h8 (by rw [← h]; norm_num)
  have hc : (2 * a).Coprime b := Nat.Coprime.mul_left (Nat.coprime_two_left.2 hb) hab
  refine put_right hN hc (by rw [← h]; ring) ?_
  have hNo : Odd N := h ▸ Even.add_odd ⟨2 * a ^ 2, by ring⟩ hb.pow
  have key : ∀ x y : ℕ, x ^ 2 + y ^ 2 = N → (x = 2 * a ∧ y = b) ∨ (x = b ∧ y = 2 * a) := by
    intro x y hxy
    rcases Nat.even_or_odd x with ⟨x', rfl⟩ | hx
    · have := hu.unique (y₁ := (x', y)) (y₂ := (a, b)) (by rw [← hxy]; ring) h
      simp only [Prod.mk.injEq] at this
      exact .inl ⟨by omega, this.2⟩
    rcases Nat.even_or_odd y with ⟨y', rfl⟩ | hy
    · have := hu.unique (y₁ := (y', x)) (y₂ := (a, b)) (by rw [← hxy]; ring) h
      simp only [Prod.mk.injEq] at this
      exact .inr ⟨this.2, by omega⟩
    · exact absurd (hxy ▸ Odd.add_odd hx.pow hy.pow) (Nat.not_even_iff_odd.2 hNo)
  have hne : 2 * a ≠ b := fun e ↦ Nat.not_even_iff_odd.2 hb ⟨a, by omega⟩
  rcases le_total (2 * a) b with hl | hl
  · refine ⟨(2 * a, b), ⟨hl, by rw [← h]; ring⟩, fun ⟨x, y⟩ ⟨hxy, e⟩ ↦ ?_⟩
    rcases key x y e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (le_antisymm hl hxy) hne
  · refine ⟨(b, 2 * a), ⟨hl, by rw [← h]; ring⟩, fun ⟨x, y⟩ ⟨hxy, e⟩ ↦ ?_⟩
    rcases key x y e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (le_antisymm hxy hl) hne
    · rfl

theorem three_dvd_of_sq_add_sq {u v : ℕ} (h : (u ^ 2 + v ^ 2) % 3 = 1) : 3 ∣ u ∨ 3 ∣ v := by
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod v] at h
  have hu := Nat.mod_lt u (by norm_num : 3 > 0)
  have hv := Nat.mod_lt v (by norm_num : 3 > 0)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  interval_cases u % 3 <;> interval_cases v % 3 <;> simp_all

/-- **p. 337**, put right for `9xx + yy`: the statement holds again, `18 = 9·1 + 9` alone
excepted. Every way of writing `N` as `uu + vv` has `u` or `v` divisible by `3`. -/
@[euler "E498, 337"]
theorem put_right_nine {N a b : ℕ} (hN : 1 < N) (hab : a.Coprime b) (h : 9 * a ^ 2 + b ^ 2 = N)
    (hu : ∃! q : ℕ × ℕ, 9 * q.1 ^ 2 + q.2 ^ 2 = N) (h18 : N ≠ 18) :
    N.Prime ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p := by
  by_cases h3 : 3 ∣ b
  · exfalso
    obtain ⟨c, rfl⟩ := h3
    have hc := hu.unique (y₁ := (a, 3 * c)) (y₂ := (c, 3 * a)) h (by rw [← h]; ring)
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have : a = 1 := by simpa [Nat.Coprime] using hab
    subst this
    exact h18 (by rw [← h]; norm_num)
  have hc : (3 * a).Coprime b :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3) hab
  refine put_right hN hc (by rw [← h]; ring) ?_
  have hN3 : N % 3 = 1 := by
    rw [← h, Nat.add_mod, Nat.pow_mod]
    have := Nat.mod_lt b (by norm_num : 3 > 0)
    have : b % 3 ≠ 0 := fun e ↦ h3 (Nat.dvd_of_mod_eq_zero e)
    interval_cases hb : b % 3 <;> simp_all <;> omega
  have key : ∀ x y : ℕ, x ^ 2 + y ^ 2 = N → (x = 3 * a ∧ y = b) ∨ (x = b ∧ y = 3 * a) := by
    intro x y hxy
    rcases three_dvd_of_sq_add_sq (hxy ▸ hN3) with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · have := hu.unique (y₁ := (x', y)) (y₂ := (a, b)) (by rw [← hxy]; ring) h
      simp only [Prod.mk.injEq] at this
      exact .inl ⟨by omega, this.2⟩
    · have := hu.unique (y₁ := (y', x)) (y₂ := (a, b)) (by rw [← hxy]; ring) h
      simp only [Prod.mk.injEq] at this
      exact .inr ⟨this.2, by omega⟩
  have hne : 3 * a ≠ b := fun e ↦ h3 ⟨a, e.symm⟩
  rcases le_total (3 * a) b with hl | hl
  · refine ⟨(3 * a, b), ⟨hl, by rw [← h]; ring⟩, fun ⟨x, y⟩ ⟨hxy, e⟩ ↦ ?_⟩
    rcases key x y e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (le_antisymm hl hxy) hne
  · refine ⟨(b, 3 * a), ⟨hl, by rw [← h]; ring⟩, fun ⟨x, y⟩ ⟨hxy, e⟩ ↦ ?_⟩
    rcases key x y e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (le_antisymm hxy hl) hne
    · rfl

/-- The statement for `nxx + yy`, in the second sense, at `N`: `N = n·xx + yy` with `x`, `y` prime
to each other, in no other way (`0` and common factors counted), and `N` neither a prime nor the
double of one. -/
def Fails (n N : ℕ) : Prop :=
  (∃ x y : ℕ, x.Coprime y ∧ n * x ^ 2 + y ^ 2 = N) ∧ (∃! q : ℕ × ℕ, n * q.1 ^ 2 + q.2 ^ 2 = N) ∧
    ¬ N.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ N = 2 * p

theorem fails_of {n N x y : ℕ} (hn : 0 < n) (hc : x.Coprime y) (h : n * x ^ 2 + y ^ 2 = N)
    (hs : ∀ x' ∈ Finset.range (N + 1), ∀ y' ∈ Finset.range (N + 1),
      n * x' ^ 2 + y' ^ 2 = N → x' = x ∧ y' = y)
    (hp : ¬ N.Prime) (h2 : ∀ p ∈ Finset.range (N + 1), N = 2 * p → ¬ p.Prime) : Fails n N := by
  refine ⟨⟨x, y, hc, h⟩, ⟨(x, y), h, fun ⟨x', y'⟩ e ↦ ?_⟩, hp, fun ⟨p, hp, e⟩ ↦ ?_⟩
  · have h1 : x' ≤ N := by
      have : x' ≤ x' ^ 2 := Nat.le_self_pow two_ne_zero x'
      nlinarith
    have h2 : y' ≤ N := by
      have : y' ≤ y' ^ 2 := Nat.le_self_pow two_ne_zero y'
      nlinarith
    obtain ⟨rfl, rfl⟩ := hs x' (Finset.mem_range.2 (by omega)) y' (Finset.mem_range.2 (by omega))
      e
    rfl
  · exact h2 p (Finset.mem_range.2 (by omega)) e hp

/-- **p. 337**: in the second sense the statement fails for `n = 5, 6, 7, 8, 10, 11, 12`: at
`30 = 5·1 + 25`, `15 = 6·1 + 9`, `8 = 7·1 + 1`, `12 = 8·1 + 4`, `35 = 10·1 + 25`,
`12 = 11·1 + 1` and `21 = 12·1 + 9`. -/
@[euler "E498, 337"]
theorem fails_small : Fails 5 30 ∧ Fails 6 15 ∧ Fails 7 8 ∧ Fails 8 12 ∧ Fails 10 35 ∧
    Fails 11 12 ∧ Fails 12 21 := by
  refine ⟨fails_of (x := 1) (y := 5) ?_ ?_ ?_ ?_ ?_ ?_,
    fails_of (x := 1) (y := 3) ?_ ?_ ?_ ?_ ?_ ?_, fails_of (x := 1) (y := 1) ?_ ?_ ?_ ?_ ?_ ?_,
    fails_of (x := 1) (y := 2) ?_ ?_ ?_ ?_ ?_ ?_, fails_of (x := 1) (y := 5) ?_ ?_ ?_ ?_ ?_ ?_,
    fails_of (x := 1) (y := 1) ?_ ?_ ?_ ?_ ?_ ?_, fails_of (x := 1) (y := 3) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    decide

/-! ### The formula `3xx + yy`, with the numbers `3p` allowed -/

/-- A prime other than `2` and `3` modulo which `−3` is a square is `3cc + dd`. -/
theorem three_form {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hs : IsSquare (-3 : ZMod p)) : ∃ c d : ℤ, (p : ℤ) = 3 * c ^ 2 + d ^ 2 := by
  have := Fact.mk hp
  obtain ⟨x, y, k, e, h1, h2'⟩ := E256.thue three_pos (by push_cast; exact hs)
  push_cast at h2'
  interval_cases k
  · exact ⟨y, x, by push_cast at e; linarith⟩
  · have := hp.eq_two_or_odd
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with ho | ho
    · exact (E256.excluded e 4 1 ho (by decide)).elim
    · exact (E256.excluded e 4 3 ho (by decide)).elim
  · push_cast at e
    obtain ⟨a, rfl⟩ := E256.dvd_of Int.prime_three (x := x) (y := y) (p := p) (n := 1) (k := 1)
      (by linear_combination e)
    exact ⟨a, y, by linarith⟩

/-- Euler's division for `3xx + yy`: if the prime `p = 3cc + dd` divides `N = 3aa + bb` through
`ad − bc`, the quotient `m` is `ee + 3ff`, and `N` comes back as `3(df + ce)² + (de − 3cf)²`; the
other way of putting the two together gives `3(df − ce)² + (de + 3cf)²`. Unless `m` is `1` or
`3`, or `a`, `b` have a common factor, this second way has another `x`. -/
theorem second_three {p : ℕ} {N m a b c d : ℤ} (hp : p.Prime) (hc : c ≠ 0) (hd : d ≠ 0)
    (hpd : (p : ℤ) = 3 * c ^ 2 + d ^ 2) (hN : N = 3 * a ^ 2 + b ^ 2) (hab : IsCoprime a b)
    (hdiv : (p : ℤ) ∣ a * d - b * c) (hm : N = p * m) (hm1 : m ≠ 1) (hm3 : m ≠ 3) :
    ∃ x y : ℤ, N = 3 * x ^ 2 + y ^ 2 ∧ x.natAbs ≠ a.natAbs := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨f, hf⟩ := hdiv
  have hid : (3 * a * c + b * d) ^ 2 + 3 * (a * d - b * c) ^ 2 = N * p := by
    rw [hN, hpd]; ring
  obtain ⟨e, he⟩ : (p : ℤ) ∣ 3 * a * c + b * d := by
    refine hpp.dvd_of_dvd_pow (n := 2) ⟨N - 3 * p * f ^ 2, ?_⟩
    linear_combination hid - 3 * (a * d - b * c + p * f) * hf
  have hme : m = e ^ 2 + 3 * f ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hp0) ?_
    have : (p : ℤ) ^ 2 * (e ^ 2 + 3 * f ^ 2) = N * p := by rw [← hid, he, hf]; ring
    linear_combination -(p : ℤ) * hm - this
  have ha : a = d * f + c * e := by
    refine mul_left_cancel₀ hp0 ?_
    linear_combination a * hpd + d * hf + c * he
  have hb : b = d * e - 3 * c * f := by
    refine mul_left_cancel₀ hp0 ?_
    linear_combination b * hpd + d * he - 3 * c * hf
  refine ⟨d * f - c * e, d * e + 3 * c * f, ?_, fun hx ↦ ?_⟩
  · rw [hm, hme, hpd]; ring
  have h0 : c * e * (d * f) = 0 := by
    have := Int.natAbs_eq_iff_sq_eq.1 hx
    rw [ha] at this
    have h4 : 4 * (c * e * (d * f)) = 0 := by linear_combination -this
    linarith
  rcases mul_eq_zero.1 h0 with h0 | h0 <;> rcases mul_eq_zero.1 h0 with h0 | h0
  · exact hc h0
  · subst h0
    have hu : IsUnit f := hab.isUnit_of_dvd' ⟨d, by rw [ha]; ring⟩ ⟨-3 * c, by rw [hb]; ring⟩
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> exact hm3 (by rw [hme]; norm_num)
  · exact hd h0
  · subst h0
    have hu : IsUnit e := hab.isUnit_of_dvd' ⟨c, by rw [ha]; ring⟩ ⟨d, by rw [hb]; ring⟩
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> exact hm1 (by rw [hme]; norm_num)

/-- **p. 337**, put right for `3xx + yy`: `N` is `3aa + bb` with `a`, `b` prime to each other, and
is contained once only in `3xx + yy` when `0` and the pairs with a common factor are counted too;
then `N` is a prime or three times a prime. The numbers `3p` cannot be left out (`twenty_one`),
and no even number is contained once only in this way. -/
@[euler "E498, 337"]
theorem put_right_three {N a b : ℕ} (hN : 1 < N) (hab : a.Coprime b) (h : 3 * a ^ 2 + b ^ 2 = N)
    (hu : ∃! q : ℕ × ℕ, 3 * q.1 ^ 2 + q.2 ^ 2 = N) :
    N.Prime ∨ ∃ p : ℕ, p.Prime ∧ N = 3 * p := by
  have key : ∀ p m : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → N = p * m → m = 1 ∨ m = 3 := by
    intro p m hp h2 h3 e
    by_contra hm
    simp only [not_or] at hm
    have := Fact.mk hp
    have hpa : ¬ p ∣ a := by
      intro ha
      have hb : p ∣ b ^ 2 := (Nat.dvd_add_right ((ha.pow two_ne_zero).mul_left 3)).1
        (h ▸ e ▸ dvd_mul_right p m)
      exact hp.one_lt.ne' (Nat.dvd_one.1 (Nat.Coprime.gcd_eq_one hab ▸
        Nat.dvd_gcd ha (hp.dvd_of_dvd_pow hb)))
    have hs : IsSquare (-3 : ZMod p) := by
      have hz : ((3 * a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by
        rw [h, e]; push_cast; simp
      have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      refine ⟨b * (a : ZMod p)⁻¹, ?_⟩
      push_cast at hz
      field_simp
      linear_combination -hz
    obtain ⟨c, d, hcd⟩ := three_form hp h2 h3 hs
    have hc : c ≠ 0 := by
      rintro rfl
      have : p = d.natAbs ^ 2 := by zify; simpa using hcd
      rw [this] at hp
      exact Nat.Prime.not_prime_pow le_rfl hp
    have hd : d ≠ 0 := by
      rintro rfl
      have : p = 3 * c.natAbs ^ 2 := by zify; simpa using hcd
      have := (hp.eq_one_or_self_of_dvd 3 ⟨_, this⟩).resolve_left (by norm_num)
      exact h3 this.symm
    have hN' : (N : ℤ) = 3 * a ^ 2 + b ^ 2 := by rw [← h]; push_cast; ring
    have hm' : (N : ℤ) = p * m := by rw [e]; push_cast; ring
    have hab' : IsCoprime (a : ℤ) b := Nat.isCoprime_iff_coprime.2 hab
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hdvd : (p : ℤ) ∣ 3 * ((a * d - b * c) * (a * d + b * c)) :=
      ⟨d ^ 2 * m - b ^ 2, by linear_combination d ^ 2 * hm' - d ^ 2 * hN' + b ^ 2 * hcd⟩
    have h3' : ¬ (p : ℤ) ∣ 3 := fun h3d ↦ h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
      (by exact_mod_cast h3d))
    have hm1 : (m : ℤ) ≠ 1 := by exact_mod_cast hm.1
    have hm3 : (m : ℤ) ≠ 3 := by exact_mod_cast hm.2
    obtain ⟨x, y, hxy, hx⟩ : ∃ x y : ℤ, (N : ℤ) = 3 * x ^ 2 + y ^ 2 ∧ x.natAbs ≠ a := by
      rcases (hpp.dvd_or_dvd hdvd).resolve_left h3' |> hpp.dvd_or_dvd with d1 | d1
      · simpa using second_three hp hc hd hcd hN' hab' d1 hm' hm1 hm3
      · simpa using second_three hp (neg_ne_zero.2 hc) hd (by rw [hcd]; ring) hN' hab'
          (by convert d1 using 1; ring) hm' hm1 hm3
    have h1 : 3 * x.natAbs ^ 2 + y.natAbs ^ 2 = N := by
      zify; simp only [sq_abs]; exact hxy.symm
    exact hx (congrArg Prod.fst (hu.unique (y₁ := (x.natAbs, y.natAbs)) (y₂ := (a, b)) h1 h))
  -- `N` is odd: an even `N` has `a`, `b` odd, and two more ways.
  have hodd : N % 2 = 1 := by
    by_contra hev
    have ha : a % 2 = 1 := by
      by_contra ha
      have hb : b % 2 = 0 := by
        have : b ^ 2 % 2 = b % 2 := by rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          ring_nf <;> omega
        have : a ^ 2 % 2 = a % 2 := by rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          ring_nf <;> omega
        omega
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : a % 2 = 0))
        (Nat.dvd_of_mod_eq_zero hb)
      rw [Nat.Coprime.gcd_eq_one hab] at this
      omega
    have hb : b % 2 = 1 := by
      have : b ^ 2 % 2 = b % 2 := by rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        ring_nf <;> omega
      have : a ^ 2 % 2 = a % 2 := by rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        ring_nf <;> omega
      omega
    obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 1 := ⟨a / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
    have e1 : 3 * (i + j + 1) ^ 2 + ((3 * i - j + 1 : ℤ).natAbs) ^ 2 = N := by
      zify; simp only [sq_abs]; rw [← h]; push_cast; ring
    have e2 : 3 * ((i - j : ℤ).natAbs) ^ 2 + (3 * i + j + 2) ^ 2 = N := by
      zify; simp only [sq_abs]; rw [← h]; push_cast; ring
    have u1 := congrArg Prod.fst (hu.unique (y₁ := (_, _)) (y₂ := (2 * i + 1, 2 * j + 1)) e1 h)
    have u2 := congrArg Prod.snd (hu.unique (y₁ := (_, _)) (y₂ := (2 * i + 1, 2 * j + 1)) e2 h)
    dsimp only at u1 u2
    omega
  by_cases h3 : 3 ∣ N
  · obtain ⟨c, rfl⟩ : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow
      ((Nat.dvd_add_right (dvd_mul_right 3 _)).1 (h ▸ h3))
    have ha : ¬ 3 ∣ a := fun ha ↦ by
      have := Nat.dvd_one.1 (Nat.Coprime.gcd_eq_one hab ▸ Nat.dvd_gcd ha (dvd_mul_right 3 c))
      omega
    set M := a ^ 2 + 3 * c ^ 2 with hM
    have hNM : N = 3 * M := by rw [← h]; ring
    have hM3 : ¬ 3 ∣ M := fun hd ↦ ha (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_mul_right 3 _)).1 hd))
    by_cases hM1 : M = 1
    · rw [hNM, hM1]; exact .inl Nat.prime_three
    have hq := Nat.minFac_prime hM1
    have eM := Nat.mul_div_cancel' (Nat.minFac_dvd M)
    have hq2 : M.minFac ≠ 2 := fun h2 ↦ by
      have := Nat.minFac_dvd M
      rw [h2] at this
      omega
    have hq3 : M.minFac ≠ 3 := fun h3 ↦ hM3 (h3 ▸ Nat.minFac_dvd M)
    rcases key _ (3 * (M / M.minFac)) hq hq2 hq3 (by rw [hNM, mul_left_comm, eM]) with h1 | h1
    · omega
    · refine .inr ⟨M.minFac, hq, ?_⟩
      rw [show M / M.minFac = 1 by omega, mul_one] at eM
      rw [hNM, eM]
  · have hp := Nat.minFac_prime (show N ≠ 1 by omega)
    have e := Nat.mul_div_cancel' (Nat.minFac_dvd N)
    have h2 : N.minFac ≠ 2 := fun h2 ↦ by
      have := Nat.minFac_dvd N
      rw [h2] at this
      omega
    have h3' : N.minFac ≠ 3 := fun h3' ↦ h3 (h3' ▸ Nat.minFac_dvd N)
    rcases key _ _ hp h2 h3' e.symm with h1 | h1
    · left
      rw [← e, h1, mul_one]
      exact hp
    · exact .inr ⟨N.minFac, hp, by rw [← h1, mul_comm]; exact e.symm⟩

/-! ### The formulas `nxx + yy` in general -/

/-- If `uu + vv` is `1` or `4` modulo `5`, one of `u`, `v` is divisible by `5`. -/
theorem five_dvd_of_sq_add_sq {u v : ℕ} (h : (u ^ 2 + v ^ 2) % 5 = 1 ∨ (u ^ 2 + v ^ 2) % 5 = 4) :
    5 ∣ u ∨ 5 ∣ v := by
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod v] at h
  have hu := Nat.mod_lt u (by norm_num : 5 > 0)
  have hv := Nat.mod_lt v (by norm_num : 5 > 0)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  interval_cases u % 5 <;> interval_cases v % 5 <;> simp_all

/-- **p. 337**, put right for `25xx + yy`: the statement holds again, `50 = 25·1 + 25` alone
excepted. Every way of writing `N` as `uu + vv` has `u` or `v` divisible by `5`. -/
@[euler "E498, 337"]
theorem put_right_twenty_five {N a b : ℕ} (hN : 1 < N) (hab : a.Coprime b)
    (h : 25 * a ^ 2 + b ^ 2 = N) (hu : ∃! q : ℕ × ℕ, 25 * q.1 ^ 2 + q.2 ^ 2 = N) (h50 : N ≠ 50) :
    N.Prime ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p := by
  by_cases h5 : 5 ∣ b
  · exfalso
    obtain ⟨c, rfl⟩ := h5
    have hc := hu.unique (y₁ := (a, 5 * c)) (y₂ := (c, 5 * a)) h (by rw [← h]; ring)
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have : a = 1 := by simpa [Nat.Coprime] using hab
    subst this
    exact h50 (by rw [← h]; norm_num)
  have hc : (5 * a).Coprime b :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5) hab
  refine put_right hN hc (by rw [← h]; ring) ?_
  have hN5 : N % 5 = 1 ∨ N % 5 = 4 := by
    rw [← h, Nat.add_mod, Nat.pow_mod]
    have := Nat.mod_lt b (by norm_num : 5 > 0)
    have : b % 5 ≠ 0 := fun e ↦ h5 (Nat.dvd_of_mod_eq_zero e)
    interval_cases hb : b % 5 <;> simp_all <;> omega
  have key : ∀ x y : ℕ, x ^ 2 + y ^ 2 = N → (x = 5 * a ∧ y = b) ∨ (x = b ∧ y = 5 * a) := by
    intro x y hxy
    rcases five_dvd_of_sq_add_sq (hxy ▸ hN5) with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · have := hu.unique (y₁ := (x', y)) (y₂ := (a, b)) (by rw [← hxy]; ring) h
      simp only [Prod.mk.injEq] at this
      exact .inl ⟨by omega, this.2⟩
    · have := hu.unique (y₁ := (y', x)) (y₂ := (a, b)) (by rw [← hxy]; ring) h
      simp only [Prod.mk.injEq] at this
      exact .inr ⟨this.2, by omega⟩
  have hne : 5 * a ≠ b := fun e ↦ h5 ⟨a, e.symm⟩
  rcases le_total (5 * a) b with hl | hl
  · refine ⟨(5 * a, b), ⟨hl, by rw [← h]; ring⟩, fun ⟨x, y⟩ ⟨hxy, e⟩ ↦ ?_⟩
    rcases key x y e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (le_antisymm hl hxy) hne
  · refine ⟨(b, 5 * a), ⟨hl, by rw [← h]; ring⟩, fun ⟨x, y⟩ ⟨hxy, e⟩ ↦ ?_⟩
    rcases key x y e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (le_antisymm hxy hl) hne
    · rfl

/-- `N = n + yy`, with `yy < 3n`, is `n·xx + yy` in this way only unless it is a square. -/
theorem fails_add {n y : ℕ} (hy : y ^ 2 < 3 * n) (hsq : ∀ r, r ^ 2 ≠ n + y ^ 2)
    (hp : ¬ (n + y ^ 2).Prime) (h2 : ¬ ∃ p : ℕ, p.Prime ∧ n + y ^ 2 = 2 * p) :
    Fails n (n + y ^ 2) := by
  refine ⟨⟨1, y, Nat.coprime_one_left y, by ring⟩, ⟨(1, y), by simp, fun ⟨x, z⟩ e ↦ ?_⟩, hp, h2⟩
  dsimp only at e
  rcases x with _ | _ | x
  · exact absurd (by simpa using e) (hsq z)
  · have : z ^ 2 = y ^ 2 := by simpa using e
    rw [Nat.pow_left_injective two_ne_zero this]
  · have h4 : 2 ^ 2 ≤ (x + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [Nat.mul_le_mul_left n h4]

/-- A product of two numbers at least `3` is not the double of a prime. -/
theorem not_double {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : ¬ ∃ p : ℕ, p.Prime ∧ a * b = 2 * p := by
  rintro ⟨p, hp, e⟩
  rcases Nat.even_or_odd a with ⟨a', rfl⟩ | ha'
  · have : a' * b = p := by linarith [show (a' + a') * b = 2 * (a' * b) by ring]
    exact Nat.not_prime_mul (by omega) (by omega) (this ▸ hp)
  · obtain ⟨b', rfl⟩ : 2 ∣ b :=
      (Nat.coprime_two_left.2 ha').dvd_of_dvd_mul_left ⟨p, e⟩
    have : a * b' = p := by linarith [show a * (2 * b') = 2 * (a * b') by ring]
    exact Nat.not_prime_mul (by omega) (by omega) (this ▸ hp)

/-- For `n` squarefree, `N = n(xx + n) = n·xx + n·n`, with `x` prime to `n` and `xx < 3n`, is
`n·xx + yy` in this way only unless `xx + n` is a square: `y` must be a multiple of `n`. -/
theorem fails_mul {n x : ℕ} (hn : Squarefree n) (h3 : 3 ≤ n) (hx : x.Coprime n)
    (hx3 : x ^ 2 < 3 * n) (hsq : ∀ r, r ^ 2 ≠ x ^ 2 + n) : Fails n (n * (x ^ 2 + n)) := by
  refine ⟨⟨x, n, hx, by ring⟩, ⟨(x, n), by dsimp only; ring, fun ⟨x', y'⟩ e ↦ ?_⟩,
    Nat.not_prime_mul (by omega) (by omega), not_double h3 (by omega)⟩
  dsimp only at e
  have hd : n ∣ y' ^ 2 := (Nat.dvd_add_right (dvd_mul_right n _)).1 (e ▸ dvd_mul_right n _)
  obtain ⟨z, rfl⟩ := (hn.dvd_pow_iff_dvd two_ne_zero).1 hd
  have e' : x' ^ 2 + n * z ^ 2 = x ^ 2 + n :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [← e]; ring)
  rcases z with _ | _ | z
  · exact absurd (by simpa using e') (hsq x')
  · have : x' ^ 2 = x ^ 2 := by simpa using e'
    rw [Nat.pow_left_injective two_ne_zero this]
    simp
  · have h4 : 2 ^ 2 ≤ (z + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [Nat.mul_le_mul_left n h4]

/-- For `n = pp·m`, `N = n + (cp)² = pp(m + cc)`, with `cc < 3m`, is `n·xx + yy` in this way
only unless `m + cc` is a square. -/
theorem fails_sq {n p m c : ℕ} (hp : p.Prime) (hn : n = p ^ 2 * m) (hc0 : 0 < c)
    (hc : c ^ 2 < 3 * m) (hsq : ∀ t, t ^ 2 ≠ m + c ^ 2) : Fails n (n + (c * p) ^ 2) := by
  have hp2 := hp.two_le
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hsq c (by rw [h0, zero_add])
  have hN : n + (c * p) ^ 2 = p ^ 2 * (m + c ^ 2) := by rw [hn]; ring
  have hc1 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ hc0
  have hk : 2 ≤ m + c ^ 2 := by omega
  have hpN : 2 * p < n + (c * p) ^ 2 := by rw [hN]; nlinarith
  refine fails_add (by rw [hn, mul_pow]; nlinarith) (fun r hr ↦ ?_) ?_ ?_
  · obtain ⟨t, rfl⟩ : p ∣ r := (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨m + c ^ 2, hr.trans hN⟩
    exact hsq t (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [← mul_pow, hr, hN]))
  · exact Nat.not_prime_of_dvd_of_lt ⟨p * (m + c ^ 2), by rw [hN]; ring⟩ hp2 (by omega)
  · rintro ⟨q, hq, e⟩
    rw [hN] at e
    rcases (Nat.Prime.dvd_mul hp).1 (⟨p * (m + c ^ 2), by rw [← e]; ring⟩ : p ∣ 2 * q) with
      h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      have : q = 2 * (m + c ^ 2) := by linarith
      have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 ⟨_, this⟩
      omega
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).1 h
      nlinarith

/-- A multiple of `5` greater than `10` is neither a prime nor the double of one. -/
theorem of_five {N : ℕ} (h5 : 5 ∣ N) (h : 10 < N) :
    ¬ N.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ N = 2 * p := by
  refine ⟨Nat.not_prime_of_dvd_of_lt h5 (by norm_num) (by omega), fun ⟨q, hq, e⟩ ↦ ?_⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_five).1 (e ▸ h5) with h | h
  · omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).1 h
    omega

/-- A number strictly between two consecutive squares is not a square. -/
theorem not_sq {s N : ℕ} (h1 : s ^ 2 < N) (h2 : N < (s + 1) ^ 2) : ∀ r, r ^ 2 ≠ N := by
  rintro r rfl
  rcases le_or_gt r s with h | h
  · exact absurd h1 (not_lt.2 (Nat.pow_le_pow_left h 2))
  · exact absurd h2 (not_lt.2 (Nat.pow_le_pow_left h 2))

/-- **p. 337**, the formulas `nxx + yy` in the second sense: for every `n` other than `1`, `2`, `4`,
`9` and `25` the statement fails at some `N > 1` other than `2n`. If `n` is squarefree the
witness is `n(n + 1) = n·1 + n·n`, or `n(n + 4) = n·4 + n·n` when `n + 1` is a square; if `pp`
divides `n = pp·m` it is `n + pp`, or `n + 4pp` when `m + 1` is a square, or, when `n = pp`, one
of `n + 1`, `n + 4` divisible by `5`. -/
@[euler "E498, 337"]
theorem fails_general {n : ℕ} (hn : 0 < n) (h1 : n ≠ 1) (h2 : n ≠ 2) (h4 : n ≠ 4) (h9 : n ≠ 9)
    (h25 : n ≠ 25) : ∃ N, 1 < N ∧ N ≠ 2 * n ∧ Fails n N := by
  by_cases hs : Squarefree n
  · have h3 : 3 ≤ n := by omega
    by_cases hk : ∃ k, k ^ 2 = 1 ^ 2 + n
    · obtain ⟨k, hk⟩ := hk
      rw [one_pow] at hk
      have hodd : n % 2 = 1 := by
        by_contra hev
        obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := by
          rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exfalso
            have : (j + j) ^ 2 = 4 * j ^ 2 := by ring
            omega
          · exact ⟨j, rfl⟩
        refine Nat.squarefree_iff_prime_squarefree.1 hs 2 Nat.prime_two ⟨j ^ 2 + j, ?_⟩
        have : (2 * j + 1) ^ 2 = 4 * (j ^ 2 + j) + 1 := by ring
        omega
      refine ⟨n * (2 ^ 2 + n), by nlinarith, fun e ↦ by nlinarith, fails_mul hs h3
        (Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)) (by omega) fun r hr ↦ ?_⟩
      rcases le_or_gt r k with h | h
      · have := Nat.pow_le_pow_left h 2
        omega
      · have := Nat.pow_le_pow_left h 2
        have : k ≤ 1 := by nlinarith
        have : k ^ 2 ≤ 1 := by nlinarith
        omega
    · exact ⟨n * (1 ^ 2 + n), by nlinarith, fun e ↦ by nlinarith,
        fails_mul hs h3 (Nat.coprime_one_left n) (by omega) fun r hr ↦ hk ⟨r, hr⟩⟩
  · simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hs
    obtain ⟨p, hp, m, rfl⟩ := hs
    have hp2 := hp.two_le
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
    have hpm : p * p * m = p ^ 2 * m := by ring
    by_cases hm1 : m = 1
    · subst hm1
      rw [mul_one] at h4 h9 h25 ⊢
      have h7 : 7 ≤ p := by
        by_contra h7
        interval_cases p <;> revert hp h4 h9 h25 <;> norm_num
      have hp5 : p % 5 ≠ 0 := fun h0 ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hsq : p * p % 5 = 1 ∨ p * p % 5 = 4 := by
        rw [Nat.mul_mod]
        have := Nat.mod_lt p (by norm_num : 5 > 0)
        interval_cases p % 5 <;> simp_all
      have hpp : 49 ≤ p * p := Nat.mul_le_mul h7 h7
      rcases hsq with h | h
      · refine ⟨p * p + 2 ^ 2, by omega, by omega, fails_add (by omega)
          (not_sq (s := p) (by nlinarith) (by nlinarith)) ?_ ?_⟩ <;>
          simp only [of_five (by omega : 5 ∣ p * p + 2 ^ 2) (by omega), not_false_eq_true]
      · refine ⟨p * p + 1 ^ 2, by omega, by omega, fails_add (by omega)
          (not_sq (s := p) (by nlinarith) (by nlinarith)) ?_ ?_⟩ <;>
          simp only [of_five (by omega : 5 ∣ p * p + 1 ^ 2) (by omega), not_false_eq_true]
    have hpp : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
    by_cases hk : ∃ t, t ^ 2 = m + 1 ^ 2
    · obtain ⟨t, ht⟩ := hk
      rw [one_pow] at ht
      refine ⟨p * p * m + (2 * p) ^ 2, by nlinarith, fun e ↦ ?_,
        fails_sq hp hpm two_pos (by omega) fun s hs ↦ ?_⟩
      · have hm4 : m = 4 := by
          have : p * p * m = p * p * 4 := by linarith [show (2 * p) ^ 2 = p * p * 4 by ring]
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        subst hm4
        have : t ≤ 2 := by nlinarith
        interval_cases t <;> omega
      · rcases le_or_gt s t with h | h
        · have := Nat.pow_le_pow_left h 2
          omega
        · have := Nat.pow_le_pow_left h 2
          have : t ≤ 1 := by nlinarith
          have : t ^ 2 ≤ 1 := by nlinarith
          omega
    · refine ⟨p * p * m + (1 * p) ^ 2, by nlinarith, fun e ↦ ?_,
        fails_sq hp hpm one_pos (by omega) fun t ht ↦ hk ⟨t, ht⟩⟩
      have : p * p * m = p * p * 1 := by linarith [show (1 * p) ^ 2 = p * p * 1 by ring]
      exact hm1 (Nat.eq_of_mul_eq_mul_left (by omega) this)

/-- **p. 337**, the formulas `nxx + yy` in the second sense: the statement is right, with no
exception but possibly `2n`, exactly for `n = 1, 2, 4, 9, 25`. For every other `n` it fails at
some `N > 1` other than `2n` (`fails_general`); for `n = 3` the failures are the numbers `3p`
(`put_right_three`). -/
@[euler "E498, 337"]
theorem right_iff {n : ℕ} (hn : 0 < n) :
    (∀ N, 1 < N → Fails n N → N = 2 * n) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9 ∨ n = 25 := by
  constructor
  · intro H
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨N, h1, h2, hf⟩ := fails_general hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    exact h2 (H N h1 hf)
  · rintro (rfl | rfl | rfl | rfl | rfl) N hN ⟨⟨x, y, hc, h⟩, hu, hp, h2⟩
    · have := congrArg Prod.fst (hu.unique (y₁ := (x, y)) (y₂ := (y, x)) h (by rw [← h]; ring))
      dsimp only at this
      subst this
      obtain rfl : x = 1 := by simpa using hc
      exact absurd (by rw [← h]; norm_num) hp
    · exact ((put_right_two hN hc h hu).elim hp h2).elim
    · by_contra h8
      exact ((put_right_four hN hc h hu (by omega)).elim hp h2).elim
    · by_contra h18
      exact ((put_right_nine hN hc h hu (by omega)).elim hp h2).elim
    · by_contra h50
      exact ((put_right_twenty_five hN hc h hu (by omega)).elim hp h2).elim

end Euler.E498
