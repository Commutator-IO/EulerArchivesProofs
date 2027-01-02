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
# Euler, E164: numbers that are never squares (p. 167)

Leonhard Euler, « Theoremata circa divisores numerorum in hac forma `paa ± qbb` contentorum »,
Commentarii academiae scientiarum Petropolitanae 14 (1751), pp. 151–181.

**What the page states.** No number of the form `4abc − b − c` can be a square. Euler draws this
from his rules on the divisors of `aa + Nbb`, which he states without proof. The notebooks (E806,
p. 220) call it a « theorema numericum profundissimae indaginis ».

**What this file proves.** The theorem, for `a` and `b` positive (`never_square`). If
`4abc − b − c = yy`, then `(4ab − 1)(4ac − 1) = 4ayy + 1`, so that `−a` is the residue of a square
modulo `M = 4ab − 1`; but the Jacobi symbol of `−a` modulo `M` is `−1` (`jacobi_neg`).

**Theorems 1–27 (pp. 151–158).** For `q = 1, 2, 3, 5, 7, 11, 13, 17, 19` and `a`, `b` prime to
each other, the prime divisors of `aa + qbb` other than `2` and `q` lie in the forms `4qm + α` of
Euler's tables, and no divisor at all lies in the forms he excludes (`theorems_1_3` …
`theorems_25_27`). Both follow from one rule: an odd divisor `d` prime to `q` has `J(−q | d) = 1`
(`jacobi_divisor`), and `J(−q | d)` depends only on `d` modulo `4q` (`rule`). Each table is
exactly the list of the odd residues `r` prime to `q` with `J(−q | r) = 1`. Theorem 27 is also
checked with the modulus `38` that the print gives (`theorem_27`). Theorem 2, that every prime
`4m + 1` is a sum of two squares, is Mathlib's (`theorem_2`).

**Theorems 28–59 (pp. 159–174).** The same rule, for `N` different from zero (`rule_prime`), gives
the prime divisors of `aa + Nbb` for `N = 6, 10, 14, 15, 21, 35, 30` (`theorem_28` … `theorem_40`)
and of `aa − Nbb` for the eighteen `N` of Theorems 42–59 (`theorem_42` … `theorem_59`); with the
excluded forms of Theorems 30, 33 and 36. Every table is right, the `1` of Theorem 39 that the scan
leaves doubtful included; the misprinted moduli `66`, `34` and `201` are read as `56`, `84` and
`210`.

**A slip.** P. 179: the forms of the first column also need `m` and `n` prime to the coefficient of
`m + n` (`first_column`).

**Limits.** The converse theorems (5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, and the second halves
of 42–46: which primes are, or have a multiple that is, of a given form), and the forms `paa + qbb`
other than `aa + Nbb`, are not proved. The proof rests on the law of quadratic reciprocity, first
proved by Gauss, in the form Mathlib gives it for Jacobi's symbol.
-/

namespace Euler.E164

open NumberTheorySymbols

/-- For positive `a` and `b`, the Jacobi symbol of `−a` modulo `4ab − 1` is `−1`. -/
theorem jacobi_neg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : J(-(a : ℤ) | 4 * a * b - 1) = -1 := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hM : 4 * a * b - 1 = 4 * (a * b) - 1 := by rw [mul_assoc]
  have hodd : Odd (4 * a * b - 1) := by rw [hM, Nat.odd_iff]; omega
  have h3 : (4 * a * b - 1) % 4 = 3 := by omega
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four h3, jacobiSym.mod_right _ hodd]
  have hr : (4 * a * b - 1) % (4 * a) = 4 * a - 1 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : 4 * a * (c + 1) - 1 = (4 * a - 1) + 4 * a * c := by
      rw [mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [Int.natAbs_natCast, hr]
  have hodd' : Odd (4 * a - 1) := by rw [Nat.odd_iff]; omega
  have h4 : J((4 : ℤ) | 4 * a - 1) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    refine jacobiSym.sq_one' ?_
    rw [← Int.isCoprime_iff_gcd_eq_one, show ((4 * a - 1 : ℕ) : ℤ) = 4 * a - 1 by omega]
    exact ⟨2 * a, -1, by ring⟩
  have h1 : J((a : ℤ) | 4 * a - 1) = J((4 * a : ℤ) | 4 * a - 1) := by
    rw [jacobiSym.mul_left, h4, one_mul]
  have h2 : J((4 * a : ℤ) | 4 * a - 1) = 1 := by
    rw [jacobiSym.mod_left, show ((4 * a - 1 : ℕ) : ℤ) = 4 * a - 1 by omega,
      show (4 * a : ℤ) % (4 * a - 1) = 1 % (4 * a - 1) from
        Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩,
      show (4 * a - 1 : ℤ) = ((4 * a - 1 : ℕ) : ℤ) by omega, ← jacobiSym.mod_left,
      jacobiSym.one_left]
  rw [h1, h2, mul_one]

/-- **p. 167**: for `a` and `b` positive, the number `4abc − b − c` is never a square. -/
@[euler "E164, 167", euler "E806, 220"]
theorem never_square {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℕ) (y : ℤ) :
    (4 * a * b * c - b - c : ℤ) ≠ y ^ 2 := by
  intro h
  have hj := jacobi_neg ha hb
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hM : ((4 * a * b - 1 : ℕ) : ℤ) = 4 * a * b - 1 := by
    have : 1 ≤ 4 * a * b := by rw [mul_assoc]; omega
    push_cast [Nat.cast_sub this]
    ring
  have key : (4 * a * b - 1 : ℤ) * (4 * a * c - 1) = 4 * a * y ^ 2 + 1 := by
    linear_combination 4 * (a : ℤ) * h
  -- `−a · (2y)² ≡ 1` modulo `M`
  have hmod : (-(a : ℤ) * (2 * y) ^ 2) % ((4 * a * b - 1 : ℕ) : ℤ) =
      1 % ((4 * a * b - 1 : ℕ) : ℤ) := by
    refine Int.modEq_iff_dvd.mpr ⟨4 * a * c - 1, ?_⟩
    rw [hM]
    linear_combination -key
  have h1 : J(-(a : ℤ) * (2 * y) ^ 2 | 4 * a * b - 1) = 1 := by
    rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.one_left]
  have hcop : (2 * y).gcd ((4 * a * b - 1 : ℕ) : ℤ) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one, hM]
    exact ⟨-(a : ℤ) * (2 * y), 4 * a * c - 1, by linear_combination key⟩
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hcop, mul_one, hj] at h1
  norm_num at h1

/-- **p. 179**: the forms of the first column, too, need `m` and `n` prime to the coefficient of
`m + n`, which Euler requires for the second column only. -/
@[euler "E164, 179"]
theorem first_column : 28 * 6 * 6 - 9 * (6 + 6) = 30 ^ 2 ∧ 28 * 3 * 9 - 15 * (3 + 9) = 24 ^ 2 ∧
    28 * 5 * 15 - 25 * (5 + 15) = 40 ^ 2 := by
  norm_num

/-! ### The divisors of `aa + Nbb` (Theorems 1–27, pp. 151–158) -/

/-- A prime divisor `p` of `aa + Nbb`, with `a`, `b` prime to each other and `p` not dividing
`N`, has `J(−N | p) = 1`. -/
theorem jacobi_prime {N : ℤ} {p : ℕ} (hp : p.Prime) (hpN : ¬ (p : ℤ) ∣ N) {a b : ℤ}
    (hab : IsCoprime a b) (hd : (p : ℤ) ∣ a ^ 2 + N * b ^ 2) : J(-N | p) = 1 := by
  have := Fact.mk hp
  have hpZ := Nat.prime_iff_prime_int.1 hp
  have hb : ((b : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hb
    have ha : (p : ℤ) ∣ a := by
      refine hpZ.dvd_of_dvd_pow (n := 2) ?_
      have : (p : ℤ) ∣ N * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hb two_ne_zero) N
      simpa using (Int.dvd_add_left this).1 hd
    exact hpZ.not_isUnit (hab.isUnit_of_dvd' ha hb)
  have hN : (((-N : ℤ)) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    exact hpN
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  refine legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero hN hb (x := (a : ZMod p)) ?_
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  push_cast at this ⊢
  linear_combination this

/-- Every odd divisor `d` of `aa + Nbb` prime to `N` has `J(−N | d) = 1`. -/
theorem jacobi_divisor {N : ℤ} {a b : ℤ} (hab : IsCoprime a b) :
    ∀ d : ℕ, Odd d → IsCoprime (d : ℤ) N → (d : ℤ) ∣ a ^ 2 + N * b ^ 2 → J(-N | d) = 1 := by
  intro d
  induction d using Nat.recOnMul with
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ _ _; exact jacobiSym.one_right _
  | prime p hp =>
    intro _ hc hd
    refine jacobi_prime hp (fun h ↦ ?_) hab hd
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (hc.isUnit_of_dvd' dvd_rfl h)
  | mul m n hm hn =>
    intro ho hc hd
    have hm0 : m ≠ 0 := by rintro rfl; simp at ho
    have hn0 : n ≠ 0 := by rintro rfl; simp at ho
    rw [jacobiSym.mul_right' _ hm0 hn0]
    push_cast at hc hd
    rw [hm (Nat.odd_mul.1 ho).1 hc.of_mul_left_left (dvd_trans (dvd_mul_right _ _) hd),
      hn (Nat.odd_mul.1 ho).2 hc.of_mul_left_right (dvd_trans (dvd_mul_left _ _) hd), one_mul]

/-- So `J(−N | d mod 4|N|) = 1`. -/
theorem jacobi_mod {N : ℤ} {a b : ℤ} (hab : IsCoprime a b) {d : ℕ} (ho : Odd d)
    (hc : IsCoprime (d : ℤ) N) (hd : (d : ℤ) ∣ a ^ 2 + N * b ^ 2) :
    J(-N | d % (4 * N.natAbs)) = 1 := by
  rw [← Int.natAbs_neg, ← jacobiSym.mod_right _ ho]
  exact jacobi_divisor hab d ho hc hd

/-- The residues that Euler admits for the prime divisors: all odd `r < 4|N|` with `J(−N | r) = 1`
are among them. -/
def Admits (N : ℤ) (S : List ℕ) : Prop :=
  ∀ r < 4 * N.natAbs, r % 2 = 1 → J(-N | r) = 1 → r ∈ S

/-- The residues that Euler excludes for every divisor: they are odd, prime to `N`, and
`J(−N | r) ≠ 1`. -/
def Excludes (N : ℤ) (B : List ℕ) : Prop :=
  ∀ r ∈ B, r < 4 * N.natAbs ∧ r % 2 = 1 ∧ Nat.Coprime r N.natAbs ∧ J(-N | r) ≠ 1

/-- The rule for the prime divisors. -/
theorem prime_divisor {N : ℤ} {S : List ℕ} (hS : Admits N S) (hN : N ≠ 0) {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hpN : ¬ (p : ℤ) ∣ N) {a b : ℤ} (hab : IsCoprime a b)
    (hd : (p : ℤ) ∣ a ^ 2 + N * b ^ 2) : p % (4 * N.natAbs) ∈ S := by
  have ho : Odd p := hp.odd_of_ne_two h2
  have hc : IsCoprime (p : ℤ) N := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hpN
  refine hS _ (Nat.mod_lt _ (by positivity)) ?_ (jacobi_mod hab ho hc hd)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) _)]
  exact Nat.odd_iff.1 ho

/-- The rule for all the divisors. -/
theorem no_divisor {N : ℤ} {B : List ℕ} (hB : Excludes N B) {a b : ℤ} (hab : IsCoprime a b)
    {d : ℕ} (hd : (d : ℤ) ∣ a ^ 2 + N * b ^ 2) : d % (4 * N.natAbs) ∉ B := by
  intro hm
  obtain ⟨-, h2, h3, h4⟩ := hB _ hm
  have ho : Odd d := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd d (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) _)]
    exact h2
  have hc : Nat.Coprime d N.natAbs := by
    have e : d % (4 * N.natAbs) % N.natAbs = d % N.natAbs :=
      Nat.mod_mod_of_dvd d (dvd_mul_left _ 4)
    unfold Nat.Coprime at h3 ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec, ← e, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h3
  refine h4 (jacobi_mod hab ho (Int.isCoprime_iff_gcd_eq_one.2 ?_) hd)
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hc

/-- The two rules together, for `aa + qbb` where `q` has no prime divisor but itself. -/
theorem rule {q : ℕ} (hq : ∀ p : ℕ, p.Prime → p ∣ q → p = q) {S B : List ℕ}
    (hS : Admits q S) (hB : Excludes q B) {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + q * b ^ 2 → p = 2 ∨ p = q ∨ p % (4 * q) ∈ S) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + q * b ^ 2 → d % (4 * q) ∉ B := by
  have e : (q : ℤ).natAbs = q := Int.natAbs_natCast q
  refine ⟨fun p hp hd ↦ ?_, fun d hd ↦ ?_⟩
  · by_cases h2 : p = 2
    · exact Or.inl h2
    by_cases hpq : p = q
    · exact Or.inr (Or.inl hpq)
    have hq0 : (q : ℤ) ≠ 0 := by
      rintro h
      exact hpq (hq p hp (by rw [show q = 0 by exact_mod_cast h]; exact dvd_zero p))
    refine Or.inr (Or.inr ?_)
    rw [← e]
    exact prime_divisor hS hq0 hp h2 (fun h ↦ hpq (hq p hp (by exact_mod_cast h))) hab hd
  · rw [← e]
    exact no_divisor hB hab hd

/-- The check of a list of admitted residues, one residue after another. -/
macro "admits" : tactic => `(tactic| (
  intro r hr ho hj
  norm_num at hr
  interval_cases r <;> first | decide | (norm_num at ho; done) | (norm_num at hj)))

/-- **Theorem 2, p. 151**: every prime `4m + 1` is a sum of two squares. -/
@[euler "E164, 151"]
theorem theorem_2 {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  haveI := Fact.mk hp
  Nat.Prime.sq_add_sq (by omega)

/-- **Theorems 1 and 3, p. 151**: the prime divisors of `aa + bb` are `2` and the numbers `4m + 1`;
no divisor is `4m − 1`. -/
@[euler "E164, 151"]
theorem theorems_1_3 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (1 : ℕ) * b ^ 2 → p = 2 ∨ p = 1 ∨ p % (4 * 1) ∈ [1]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (1 : ℕ) * b ^ 2 → d % (4 * 1) ∉ [3] :=
  rule (fun p hp h ↦ absurd (Nat.le_of_dvd one_pos h) (by have := hp.two_le; omega))
    (by admits) (by norm_num [Excludes]) hab

/-- **Theorems 4 and 6, pp. 151–152**: the prime divisors of `aa + 2bb` are `2` and the numbers
`8m + 1`, `8m + 3`; no divisor is `8m − 1` or `8m − 3`. -/
@[euler "E164, 151"]
theorem theorems_4_6 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (2 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 2 ∨ p % (4 * 2) ∈ [1, 3]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (2 : ℕ) * b ^ 2 → d % (4 * 2) ∉ [7, 5] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 7 and 9, p. 152**: the prime divisors of `aa + 3bb` are `2`, `3` and the numbers
`12m + r` for the `r` listed; no divisor is `12m + r` for the others. -/
@[euler "E164, 152"]
theorem theorems_7_9 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (3 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 3 ∨ p % (4 * 3) ∈ [1, 7]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (3 : ℕ) * b ^ 2 → d % (4 * 3) ∉ [11, 5] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 10 and 12, pp. 152–153**: the prime divisors of `aa + 5bb` are `2`, `5` and the
numbers `20m + r` for the `r` listed; no divisor is `20m + r` for the others. -/
@[euler "E164, 152"]
theorem theorems_10_12 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (5 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 5 ∨ p % (4 * 5) ∈ [1, 3, 7, 9]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (5 : ℕ) * b ^ 2 → d % (4 * 5) ∉ [19, 17, 11, 13] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 13 and 15, p. 153**: the prime divisors of `aa + 7bb` are `2`, `7` and the numbers
`28m + r` for the `r` listed; no divisor is `28m + r` for the others. -/
@[euler "E164, 153"]
theorem theorems_13_15 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (7 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 7 ∨ p % (4 * 7) ∈ [1, 9, 25, 11, 15, 23]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (7 : ℕ) * b ^ 2 → d % (4 * 7) ∉ [3, 13, 19, 5, 17, 27] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 16 and 18, pp. 153–154**: the prime divisors of `aa + 11bb` are `2`, `11` and the
numbers `44m + r` for the `r` listed; no divisor is `44m + r` for the others. -/
@[euler "E164, 153"]
theorem theorems_16_18 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (11 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 11 ∨ p % (4 * 11) ∈ [1, 9, 37, 25, 5, 3, 27, 23, 31, 15]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (11 : ℕ) * b ^ 2 → d % (4 * 11) ∉ [7, 13, 17, 19, 21, 29, 35, 39, 41,
        43] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 19 and 21, pp. 154–155**: the prime divisors of `aa + 13bb` are `2`, `13` and the
numbers `52m + r` for the `r` listed; no divisor is `52m + r` for the others. -/
@[euler "E164, 154"]
theorem theorems_19_21 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (13 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 13 ∨ p % (4 * 13) ∈ [1, 49, 9, 25, 29, 17, 7, 31, 11, 19, 47, 15]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (13 : ℕ) * b ^ 2 → d % (4 * 13) ∉ [3, 5, 21, 23, 27, 33, 35, 37, 41,
        43, 45, 51] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 22 and 24, pp. 155–156**: the prime divisors of `aa + 17bb` are `2`, `17` and the
numbers `68m + r` for the `r` listed; no divisor is `68m + r` for the others. -/
@[euler "E164, 155"]
theorem theorems_22_24 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (17 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 17 ∨ p % (4 * 17) ∈ [1, 9, 13, 49, 33, 25, 21, 53, 3, 27, 39, 11, 31, 7, 63,
          23]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (17 : ℕ) * b ^ 2 → d % (4 * 17) ∉ [67, 59, 55, 19, 35, 43, 47, 15,
        65, 41, 29, 57, 37, 61, 5, 45] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorems 25 and 27, pp. 157–158**: the prime divisors of `aa + 19bb` are `2`, `19` and the
numbers `76m + r` for the `r` listed; no divisor is `76m + r` for the others. -/
@[euler "E164, 157"]
theorem theorems_25_27 {a b : ℤ} (hab : IsCoprime a b) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ 2 + (19 : ℕ) * b ^ 2 →
      p = 2 ∨ p = 19 ∨ p % (4 * 19) ∈ [1, 25, 17, 45, 61, 35, 39, 63, 55, 5, 49, 9, 73, 7, 23, 43,
          11, 47]) ∧
    ∀ d : ℕ, (d : ℤ) ∣ a ^ 2 + (19 : ℕ) * b ^ 2 → d % (4 * 19) ∉ [37, 33, 31, 29, 27, 21, 15, 13, 3,
        75, 71, 69, 67, 65, 59, 53, 51, 41] :=
  rule (fun p hp h ↦ (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h) (by admits)
    (by norm_num [Excludes]) hab

/-- **Theorem 27, pp. 157–158**, as printed, with the modulus `38`: no divisor of `aa + 19bb` is
`38m − 1`, `38m − 5`, `38m − 7`, `38m − 9`, `38m − 11`, `38m − 17`, `38m − 23`, `38m − 25`,
`38m − 35`. -/
@[euler "E164, 157"]
theorem theorem_27 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ a ^ 2 + (19 : ℕ) * b ^ 2) : d % 38 ∉ [37, 33, 31, 29, 27, 21, 15, 13, 3] := by
  have h := (theorems_25_27 hab).2 d hd
  intro hm
  have : d % (4 * 19) = d % 38 ∨ d % (4 * 19) = d % 38 + 38 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm h
  omega

/-- The rule for the prime divisors, for any `N` different from zero. -/
theorem rule_prime {N : ℤ} (hN : N ≠ 0) {S : List ℕ} (hS : Admits N S) {a b : ℤ}
    (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ a ^ 2 + N * b ^ 2) :
    p = 2 ∨ p ∣ N.natAbs ∨ p % (4 * N.natAbs) ∈ S := by
  by_cases h2 : p = 2
  · exact Or.inl h2
  by_cases hpN : p ∣ N.natAbs
  · exact Or.inr (Or.inl hpN)
  exact Or.inr (Or.inr (prime_divisor hS hN hp h2 (fun h ↦ hpN (Int.natCast_dvd.1 h)) hab hd))

/-- **Theorem 28, p. 159**: the prime divisors of `aa + 6bb` are `2`, the divisors of `6` and the
numbers `24m + α` for the `α` listed. -/
@[euler "E164, 159"]
theorem theorem_28 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (6 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 6 ∨ p % 24 ∈ [1, 7, 5, 11] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 30, p. 159**: no divisor of `aa + 6bb` is `24m − α` for the `α` of Theorem 28. -/
@[euler "E164, 159"]
theorem theorem_30 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ a ^ 2 + (6 : ℤ) * b ^ 2) :
    d % 24 ∉ [23, 17, 19, 13] :=
  no_divisor (N := 6) (by norm_num [Excludes]) hab hd

/-- **Theorem 33, p. 160**: no divisor of `aa + 10bb` is `40m − α` for the `α` of Theorem 31. -/
@[euler "E164, 160"]
theorem theorem_33 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ a ^ 2 + (10 : ℤ) * b ^ 2) :
    d % 40 ∉ [39, 31, 29, 21, 33, 17, 3, 27] :=
  no_divisor (N := 10) (by norm_num [Excludes]) hab hd

/-- **Theorem 36, p. 161**: no divisor of `aa + 14bb` is `56m − α` for the `α` of Theorem 34. -/
@[euler "E164, 161"]
theorem theorem_36 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ a ^ 2 + (14 : ℤ) * b ^ 2) :
    d % 56 ∉ [55, 47, 31, 41, 33, 17, 53, 29, 37, 51, 11, 43] :=
  no_divisor (N := 14) (by norm_num [Excludes]) hab hd

/-- **Theorem 31, p. 159**: the prime divisors of `aa + 10bb` are `2`, the divisors of `10` and the
numbers `40m + α` for the `α` listed. -/
@[euler "E164, 159"]
theorem theorem_31 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (10 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 10 ∨ p % 40 ∈ [1, 9, 11, 19, 7, 23, 37, 13] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 34, p. 160**: the prime divisors of `aa + 14bb` are `2`, the divisors of `14` and the
numbers `56m + α` for the `α` listed. -/
@[euler "E164, 160"]
theorem theorem_34 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (14 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 14 ∨ p % 56 ∈ [1, 9, 25, 15, 23, 39, 3, 27, 19, 5, 45, 13] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 37, p. 161**: the prime divisors of `aa + 15bb` are `2`, the divisors of `15` and the
numbers `60m + α` for the `α` listed. -/
@[euler "E164, 161"]
theorem theorem_37 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (15 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 15 ∨ p % 60 ∈ [1, 17, 19, 23, 31, 47, 49, 53] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 38, p. 161**: the prime divisors of `aa + 21bb` are `2`, the divisors of `21` and the
numbers `84m + α` for the `α` listed. -/
@[euler "E164, 161"]
theorem theorem_38 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (21 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 21 ∨ p % 84 ∈ [1, 25, 37, 55, 31, 19, 5, 41, 17, 11, 23, 71] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 39, p. 162**: the prime divisors of `aa + 35bb` are `2`, the divisors of `35` and the
numbers `140m + α` for the `α` listed. -/
@[euler "E164, 162"]
theorem theorem_39 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (35 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 35 ∨ p % 140 ∈ [1, 9, 81, 29, 121, 109, 11, 99, 51, 39, 71, 79, 3, 27, 103, 87, 83,
        47, 33, 17, 13, 117, 73, 97] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 40, p. 162**: the prime divisors of `aa + 30bb` are `2`, the divisors of `30` and the
numbers `120m + α` for the `α` listed. -/
@[euler "E164, 162"]
theorem theorem_40 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (30 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 30 ∨ p % 120 ∈ [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43, 79] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 42, p. 169**: the prime divisors of `aa − 2bb` are `2`, the divisors of `2` and the
numbers `8m ± α` for the `α` listed. -/
@[euler "E164, 169"]
theorem theorem_42 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-2 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 2 ∨ p % 8 ∈ [1, 7] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 43, p. 169**: the prime divisors of `aa − 3bb` are `2`, the divisors of `3` and the
numbers `12m ± α` for the `α` listed. -/
@[euler "E164, 169"]
theorem theorem_43 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-3 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 3 ∨ p % 12 ∈ [1, 11] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 44, p. 170**: the prime divisors of `aa − 5bb` are `2`, the divisors of `5` and the
numbers `20m ± α` for the `α` listed. -/
@[euler "E164, 170"]
theorem theorem_44 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-5 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 5 ∨ p % 20 ∈ [1, 9, 11, 19] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 45, p. 170**: the prime divisors of `aa − 7bb` are `2`, the divisors of `7` and the
numbers `28m ± α` for the `α` listed. -/
@[euler "E164, 170"]
theorem theorem_45 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-7 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 7 ∨ p % 28 ∈ [1, 3, 9, 19, 25, 27] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 46, p. 170**: the prime divisors of `aa − 11bb` are `2`, the divisors of `11` and the
numbers `44m ± α` for the `α` listed. -/
@[euler "E164, 170"]
theorem theorem_46 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-11 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 11 ∨ p % 44 ∈ [1, 5, 7, 9, 19, 25, 35, 37, 39, 43] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 47, p. 170**: the prime divisors of `aa − 13bb` are `2`, the divisors of `13` and the
numbers `52m ± α` for the `α` listed. -/
@[euler "E164, 170"]
theorem theorem_47 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-13 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 13 ∨ p % 52 ∈ [1, 3, 9, 17, 23, 25, 27, 29, 35, 43, 49, 51] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 48, p. 171**: the prime divisors of `aa − 17bb` are `2`, the divisors of `17` and the
numbers `68m ± α` for the `α` listed. -/
@[euler "E164, 171"]
theorem theorem_48 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-17 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 17 ∨ p % 68 ∈ [1, 9, 13, 15, 19, 21, 25, 33, 35, 43, 47, 49, 53, 55, 59, 67] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 49, p. 171**: the prime divisors of `aa − 19bb` are `2`, the divisors of `19` and the
numbers `76m ± α` for the `α` listed. -/
@[euler "E164, 171"]
theorem theorem_49 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-19 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 19 ∨ p % 76 ∈ [1, 3, 5, 9, 15, 17, 25, 27, 31, 45, 49, 51, 59, 61, 67, 71, 73,
        75] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 50, p. 171**: the prime divisors of `aa − 6bb` are `2`, the divisors of `6` and the
numbers `24m ± α` for the `α` listed. -/
@[euler "E164, 171"]
theorem theorem_50 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-6 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 6 ∨ p % 24 ∈ [1, 5, 19, 23] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 51, p. 171**: the prime divisors of `aa − 10bb` are `2`, the divisors of `10` and the
numbers `40m ± α` for the `α` listed. -/
@[euler "E164, 171"]
theorem theorem_51 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-10 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 10 ∨ p % 40 ∈ [1, 3, 9, 13, 27, 31, 37, 39] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 52, p. 172**: the prime divisors of `aa − 14bb` are `2`, the divisors of `14` and the
numbers `56m ± α` for the `α` listed. -/
@[euler "E164, 172"]
theorem theorem_52 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-14 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 14 ∨ p % 56 ∈ [1, 5, 9, 11, 13, 25, 31, 43, 45, 47, 51, 55] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 53, p. 172**: the prime divisors of `aa − 22bb` are `2`, the divisors of `22` and the
numbers `88m ± α` for the `α` listed. -/
@[euler "E164, 172"]
theorem theorem_53 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-22 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 22 ∨ p % 88 ∈ [1, 3, 7, 9, 13, 21, 25, 27, 29, 39, 49, 59, 61, 63, 67, 75, 79, 81,
        85, 87] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 54, p. 172**: the prime divisors of `aa − 15bb` are `2`, the divisors of `15` and the
numbers `60m ± α` for the `α` listed. -/
@[euler "E164, 172"]
theorem theorem_54 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-15 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 15 ∨ p % 60 ∈ [1, 7, 11, 17, 43, 49, 53, 59] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 55, p. 172**: the prime divisors of `aa − 21bb` are `2`, the divisors of `21` and the
numbers `84m ± α` for the `α` listed. -/
@[euler "E164, 172"]
theorem theorem_55 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-21 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 21 ∨ p % 84 ∈ [1, 5, 17, 25, 37, 41, 43, 47, 59, 67, 79, 83] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 56, p. 173**: the prime divisors of `aa − 33bb` are `2`, the divisors of `33` and the
numbers `132m ± α` for the `α` listed. -/
@[euler "E164, 173"]
theorem theorem_56 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-33 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 33 ∨ p % 132 ∈ [1, 17, 25, 29, 31, 35, 37, 41, 49, 65, 67, 83, 91, 95, 97, 101, 103,
        107, 115, 131] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 57, p. 173**: the prime divisors of `aa − 35bb` are `2`, the divisors of `35` and the
numbers `140m ± α` for the `α` listed. -/
@[euler "E164, 173"]
theorem theorem_57 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-35 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 35 ∨ p % 140 ∈ [1, 9, 13, 17, 19, 23, 29, 31, 33, 43, 59, 67, 73, 81, 97, 107, 109,
        111, 117, 121, 123, 127, 131, 139] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 58, p. 173**: the prime divisors of `aa − 30bb` are `2`, the divisors of `30` and the
numbers `120m ± α` for the `α` listed. -/
@[euler "E164, 173"]
theorem theorem_58 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-30 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 30 ∨ p % 120 ∈ [1, 7, 13, 17, 19, 29, 37, 49, 71, 83, 91, 101, 103, 107, 113,
        119] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

/-- **Theorem 59, p. 173**: the prime divisors of `aa − 105bb` are `2`, the divisors of `105` and
the numbers `420m ± α` for the `α` listed. -/
@[euler "E164, 173"]
theorem theorem_59 {a b : ℤ} (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ a ^ 2 + (-105 : ℤ) * b ^ 2) :
    p = 2 ∨ p ∣ 105 ∨ p % 420 ∈ [1, 13, 23, 41, 53, 59, 73, 79, 89, 97, 101, 103, 107, 109, 113,
        121, 131, 137, 151, 157, 169, 187, 197, 209, 211, 223, 233, 251, 263, 269, 283, 289, 299,
        307, 311, 313, 317, 319, 323, 331, 341, 347, 361, 367, 379, 397, 407, 419] :=
  rule_prime (by norm_num) (by admits) hab p hp hd

end Euler.E164
