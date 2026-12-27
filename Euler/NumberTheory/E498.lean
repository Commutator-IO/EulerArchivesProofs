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

**Limits.** The formulas `nxx + yy` with `n > 1` are not treated in this second sense.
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

end Euler.E498
