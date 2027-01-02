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

**Theorems 1–27 (pp. 151–158).** For `q = 1, 2, 3, 5, 7, 11, 13, 17, 19` and `a`, `b` prime to each
other, the prime divisors of `aa + qbb` other than `2` and `q` lie in the forms `4qm + α` of Euler's
tables, and no divisor at all lies in the forms he excludes (`theorems_1_3` … `theorems_25_27`).
Both follow from one rule: an odd divisor `d` prime to `q` has `J(−q | d) = 1` (`jacobi_divisor`),
and `J(−q | d)` depends only on `d` modulo `4q` (`rule`). Each table is exactly the list of the odd
residues `r` prime to `q` with `J(−q | r) = 1`. Theorem 27 is also checked with the modulus `38`
that the print gives (`theorem_27`). Theorem 2, that every prime `4m + 1` is a sum of two squares,
is Mathlib's (`theorem_2`). Theorems 5, 8, 11 and 14, that the primes of the forms listed are
`aa + 2bb`, `aa + 3bb`, `aa + 5bb` or its double, `aa + 7bb`, are proved from Thue's lemma (`thue`):
some multiple `jp` with `0 < j ≤ N` is `xx + Nyy` (`form_multiple`), and the cases `j > 1` are
removed or reduced to `j = 1` (or `j = 2` for Theorem 11) modulo small numbers (`theorem_5`,
`theorem_8`, `theorem_11`, `theorem_14`).

**Theorems 28–59 (pp. 159–174).** The same rule, for `N` different from zero (`rule_prime`), gives
the prime divisors of `aa + Nbb` for `N = 6, 10, 14, 15, 21, 35, 30` (`theorem_28` … `theorem_40`)
and of `aa − Nbb` for the eighteen `N` of Theorems 42–59 (`theorem_42` … `theorem_59`); with the
excluded forms of Theorems 30, 33 and 36. The converse halves of Theorems 41–59 are proved too:
every number not `4m + 2` is a difference of two squares (`theorem_41`), every prime `8m ± 1` is
`aa − 2bb` (`theorem_42_form`), every prime `12m ± 1` is `aa − 3bb` or `3aa − bb`
(`theorem_43_form`), in infinitely many ways (`theorem_42_infinite`, `theorem_43_infinite`), and
every prime of the forms of Theorems 44–59 divides some `aa − N` (`converse_44` … `converse_59`).
Every table is right, the `1` of Theorem 39 that the scan leaves doubtful included; the misprinted
moduli `66`, `34` and `201` are read as `56`, `84` and `210`.

**The other converse theorems (17, 20, 23, 26, 29, 32, 35).** They follow from Lagrange's reduction:
every value of a positive form of discriminant `D < 0` is a value of a reduced form `|b| ≤ a ≤ c`
(`reduce`), and a prime dividing `ss + N` is a value of a reduced form of discriminant `−4N`
(`reduced_of_dvd`), of which there are few since `3aa ≤ 4N` (`reduced_bound`). For each `N` the
reduced forms are listed, and a residue modulo `4`, `3`, `5`, `7` or `17` tells which one takes the
value `p` (`theorem_17`, `theorem_20`, `theorem_23`, `theorem_26`, `theorem_29`, `theorem_32`,
`theorem_35`).

**The forms `paa + qbb` (Theorems 28–40, Annotatio 1).** An odd divisor `d` of `Paa + Qbb` prime to
`PQ` has `J(−PQ | d) = 1` (`jacobi_divisor_pq`), so that the same tables hold for `2aa + 3bb`,
`2aa + 5bb`, `2aa + 7bb`, `3aa + 5bb`, `3aa + 7bb`, `5aa + 7bb`, `2aa + 15bb`, `3aa + 10bb` and
`5aa + 6bb` (`theorem_28_2_3` … `theorem_40_5_6`), with the exclusions of Theorems 30, 33 and 36
(`theorem_30_2_3`, `theorem_33_2_5`, `theorem_36_2_7`).

**The Consectaria of Annotationes 11 and 12 (p. 168).** No number `2abc − b − c` is a square when
`b` or `c` is `4n − 1` (`consectarium_11`), nor `2abc − b + c` when `a` is odd and `b` is `4n + 1`
or `4n + 2` (`consectarium_12`), for any `c`. As for `never_square`: here
`(2ab ∓ 1)(2ac − 1) = 2ayy ± 1`, and `J(∓2a | 2ab ∓ 1) = −1` (`jacobi_11`, `jacobi_12`).

**Annotatio 9 (p. 166).** For a prime `x = 4u + 1` not dividing `N`, `+x` is a value of `α` exactly
when `N` is a square modulo `x`; for `x = 4u − 1`, exactly when it is not (`annotatio_9`). The table
for `x = 3, 5, 7, 11` is right, with the figures that the scan loses as the transcription supplies
them, and the doubtful `5` of `7n + 5` (`annotatio_9_table`).

**The other Annotationes (pp. 163–178).** They are statements on the values `α`, the residues `r`
modulo `4N` with `J(∓N | r) = 1`, and all follow from one rule: `J(a | x) J(a | y) = J(a | z)` when
`xy ≡ zxx` modulo `4|a|` (`mul_sq`). For `aa + Nbb`: of `x` and `4N − x` exactly one is a value
(`annotatio_5`), so that the values are half of the residues prime to `4N` (`annotatio_5_half`) and
their number is that of the table of Annotatio 6 (`annotatio_6`); `1`, the odd squares and the odd
`aa + N` are values (`annotatio_7`), and so are products of powers of values (`annotatio_8`); no
`4Nm − tt` is a divisor (`annotatio_10`); `x` and `2N + x` are values together for `N = 4n − 1`
(`annotatio_11`), and exactly one of them is for `N = 4n + 1` or `4n + 2` (`annotatio_12`). For
`aa − Nbb`: `x` and `4N − x` are values together (`annotatio_13`); the squares, the odd `aa − N` and
`N − aa` and the products are values (`annotatio_16`, `annotatio_8`); `p` is a value when `N` is a
square modulo `p` (`annotatio_18`), with the table of Annotatio 17 (`annotatio_17_table`, where `−1`
under `α ≠ 5` and `α ≠ 13` is a misprint for `−2`); `x` and `2N + x` are values together for
`N = 4n + 1` (`annotatio_19`), and exactly one of them is for `N = 4n + 2` or `4n − 1`
(`annotatio_20`). No number `2abc ± c + b` is a square when `a` is odd and `b` is `4n + 2` or
`4n − 1` (`consectarium_20`). For `aa − Nbb` the values are half of the residues prime to `4N` for
every `N` that is not a square (`annotatio_14`; for `N = 4n + 2` or `4n − 1` also by the shift
`x ↦ 2N + x`, `annotatio_14_half`), and there are `48` of them for `N = 105` (`annotatio_15`). Some
prime `p` divides `N` to an odd power (`odd_factorization`); writing `N = p^e C`, a number `α ≡ 1`
modulo `4C` with `J(p | α) = −1` (`exists_prime_neg`, by the Chinese remainder theorem) has
`J(N | α) = −1` (`exists_alpha_neg`), and `r ↦ αr` modulo `4N` exchanges the two halves. Annotatio
14 excepts only `N = 1`: for every square `N` all residues are values (`annotatio_14_square`).

**A slip.** P. 179: the forms of the first column also need `m` and `n` prime to the coefficient of
`m + n` (`first_column`).

**Limits.** The proof rests on the law of quadratic reciprocity, first proved by Gauss, in the form
Mathlib gives it for Jacobi's symbol.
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

/-! ### The converse theorems 5, 8, 11 and 14 -/

/-- Thue's lemma: some `x − sy` with `xx < p` and `yy < p`, not both zero, is divisible by `p`. -/
theorem thue {p : ℕ} (hp : p.Prime) (s : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ (p : ℤ) ∣ x - s * y := by
  have := Fact.mk hp
  have hk1 : p < (Nat.sqrt p + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hk0 := Nat.sqrt_le' p
  generalize Nat.sqrt p = k at hk1 hk0
  have hk2 : k ^ 2 < p := by
    rcases hk0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : k ∣ p := ⟨k, by rw [← h]; ring⟩
      rcases (Nat.dvd_prime hp).1 this with h1 | h1
      · subst h1; exact hp.one_lt.ne (by simpa using h)
      · subst h1
        have := hp.one_lt
        nlinarith
  let S := (Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))
  let f : ℕ × ℕ → ZMod p := fun q ↦ (q.1 : ZMod p) - (s : ZMod p) * q.2
  have hcard : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    nlinarith
  obtain ⟨⟨u, v⟩, huv, ⟨u', v'⟩, huv', hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ ↦ Finset.mem_coe.2
      (Finset.mem_univ _))
  simp only [S, Finset.mem_product, Finset.mem_range] at huv huv'
  refine ⟨(u : ℤ) - u', (v : ℤ) - v', ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hne (Prod.ext (by omega) (by omega))
  · have : ((u : ℤ) - u') ^ 2 ≤ (k : ℤ) ^ 2 := by
      exact sq_le_sq' (by omega) (by omega)
    have : ((k : ℤ)) ^ 2 < p := by exact_mod_cast hk2
    linarith
  · have : ((v : ℤ) - v') ^ 2 ≤ (k : ℤ) ^ 2 := by
      exact sq_le_sq' (by omega) (by omega)
    have : ((k : ℤ)) ^ 2 < p := by exact_mod_cast hk2
    linarith
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [f] at he
    push_cast
    linear_combination he

/-- If `J(−N | p) = 1`, then `p` divides some `ss + N`. -/
theorem exists_sq {N : ℤ} {p : ℕ} (hp : p.Prime) (hpN : ¬ (p : ℤ) ∣ N) (hJ : J(-N | p) = 1) :
    ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 + N := by
  have := Fact.mk hp
  have hN : ((-N : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]; exact hpN
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hN).1 hJ
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hr

/-- With Thue's lemma: some multiple `jp`, `0 < j ≤ N`, is `xx + Nyy`. -/
theorem form_multiple {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : p.Prime) {s : ℤ}
    (hs : (p : ℤ) ∣ s ^ 2 + N) :
    ∃ x y : ℤ, ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ x ^ 2 + N * y ^ 2 = j * p := by
  obtain ⟨x, y, h0, hx, hy, hd⟩ := thue hp s
  have hd' : (p : ℤ) ∣ x ^ 2 + N * y ^ 2 := by
    have : x ^ 2 + N * y ^ 2 = (x - s * y) * (x + s * y) + (s ^ 2 + N) * y ^ 2 := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hs _)
  obtain ⟨q, hq⟩ := hd'
  have hpos : 0 < x ^ 2 + N * y ^ 2 := by
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    rcases h0 with h | h
    · have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg x]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq0 : 0 < q := by
    by_contra h; push Not at h; nlinarith
  have hqN : q ≤ N := by
    by_contra h; push Not at h
    have : (N + 1 : ℤ) * p ≤ p * q := by nlinarith
    have : x ^ 2 + N * y ^ 2 < (N + 1 : ℤ) * p := by
      have hN' : (0 : ℤ) ≤ N := by positivity
      nlinarith
    linarith
  refine ⟨x, y, q.toNat, by omega, by omega, ?_⟩
  rw [hq, Int.toNat_of_nonneg hq0.le]; ring

/-- A relation `xx + Nyy = jp` read modulo `n`. -/
theorem mod_fact {n : ℕ} {x y N j : ℤ} {p r : ℕ} (h : x ^ 2 + N * y ^ 2 = j * p)
    (hr : p % n = r) :
    (x : ZMod n) ^ 2 + (N : ZMod n) * (y : ZMod n) ^ 2 = (j : ZMod n) * (r : ZMod n) := by
  have := congrArg (Int.cast : ℤ → ZMod n) h
  push_cast at this
  rw [this, ← hr, ZMod.natCast_mod]

/-- `a` is zero modulo `n` in `ZMod n` exactly when `n ∣ a`. -/
theorem dvd_of_zmod {n : ℕ} {a : ℤ} (h : (a : ZMod n) = 0) : (n : ℤ) ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a n).1 h

/-- **Theorem 5, p. 151**: every prime `8m + 1` or `8m + 3` is of the form `aa + 2bb`. -/
@[euler "E164, 151"]
theorem theorem_5 {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℤ, a ^ 2 + 2 * b ^ 2 = p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hJ : J(-(2 : ℕ) | p) = 1 := by
    rw [jacobiSym.mod_right _ hodd, show p % (4 * (-((2 : ℕ) : ℤ)).natAbs) = p % 8 by norm_num]
    rcases h with h | h <;> rw [h] <;> norm_num
  obtain ⟨s, hs⟩ := exists_sq hp (fun h ↦ by
    have := Int.le_of_dvd (by norm_num) h
    have := hp.two_le
    have : p = 2 := by omega
    omega) hJ
  obtain ⟨x, y, j, hj0, hj, hxy⟩ := form_multiple (N := 2) (by norm_num) hp hs
  interval_cases j
  · exact ⟨x, y, by push_cast at hxy; linarith⟩
  · have hm := mod_fact (n := 2) (r := 1) (j := 2) (N := 2) (x := x) (y := y) (p := p)
      (by push_cast at hxy ⊢; linarith) (by omega)
    have hx : ((x : ℤ) : ZMod 2) = 0 := by
      revert hm; generalize (x : ZMod 2) = a; generalize (y : ZMod 2) = b; revert a b; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx
    exact ⟨y, k, by push_cast at hxy; linarith⟩

example : J(-2 | 3) = 1 := by norm_num
example : J(-7 | 11) = 1 := by norm_num

/-- **Theorem 8, p. 152**: every prime `6m + 1` is of the form `aa + 3bb`. -/
@[euler "E164, 152"]
theorem theorem_8 {p : ℕ} (hp : p.Prime) (h : p % 6 = 1) : ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hJ : J(-(3 : ℕ) | p) = 1 := by
    rw [jacobiSym.mod_right _ hodd, show p % (4 * (-((3 : ℕ) : ℤ)).natAbs) = p % 12 by norm_num]
    rcases (by omega : p % 12 = 1 ∨ p % 12 = 7) with h | h <;> rw [h] <;> norm_num
  obtain ⟨s, hs⟩ := exists_sq hp (fun h' ↦ by
    have := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.1 h')
    interval_cases p <;> first | omega | norm_num at hp) hJ
  obtain ⟨x, y, j, hj0, hj, hxy⟩ := form_multiple (N := 3) (by norm_num) hp hs
  interval_cases j <;> push_cast at hxy
  · exact ⟨x, y, by linarith⟩
  · have hm := mod_fact (n := 4) (j := 2) (N := 3) (x := x) (y := y) (p := p) hxy rfl
    exfalso
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4 <;> rw [h4] at hm <;>
    · revert hm; generalize (x : ZMod 4) = a; generalize (y : ZMod 4) = b; revert a b; decide
  · have hm := mod_fact (n := 3) (j := 3) (N := 3) (x := x) (y := y) (p := p) hxy rfl
    have hx : ((x : ℤ) : ZMod 3) = 0 := by
      revert hm; generalize (x : ZMod 3) = a; generalize (y : ZMod 3) = b
      generalize (↑(p % 3) : ZMod 3) = c; revert a b c; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx
    exact ⟨y, k, by push_cast at hxy; linarith⟩

/-- **Theorem 14, p. 153**: every prime `14m + 1`, `14m + 9` or `14m + 11` is of the form
`aa + 7bb`. -/
@[euler "E164, 153"]
theorem theorem_14 {p : ℕ} (hp : p.Prime) (h : p % 14 = 1 ∨ p % 14 = 9 ∨ p % 14 = 11) :
    ∃ a b : ℤ, a ^ 2 + 7 * b ^ 2 = p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hJ : J(-(7 : ℕ) | p) = 1 := by
    rw [jacobiSym.mod_right _ hodd, show p % (4 * (-((7 : ℕ) : ℤ)).natAbs) = p % 28 by norm_num]
    rcases (by omega : p % 28 = 1 ∨ p % 28 = 15 ∨ p % 28 = 9 ∨ p % 28 = 23 ∨ p % 28 = 11 ∨
      p % 28 = 25) with h | h | h | h | h | h <;> rw [h] <;> norm_num
  obtain ⟨s, hs⟩ := exists_sq hp (fun h' ↦ by
    have := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.1 h')
    interval_cases p <;> first | omega | norm_num at hp) hJ
  have h3 : p % 3 ≠ 0 := fun h3 ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h3); omega
  have h5 : p % 5 ≠ 0 := fun h5 ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h5); omega
  obtain ⟨x, y, j, hj0, hj, hxy⟩ := form_multiple (N := 7) (by norm_num) hp hs
  interval_cases j <;> push_cast at hxy
  · exact ⟨x, y, by linarith⟩
  · have hm := mod_fact (n := 8) (j := 2) (N := 7) (x := x) (y := y) (p := p) hxy rfl
    exfalso
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h8 | h8 | h8 | h8 <;>
      rw [h8] at hm <;>
    · revert hm; generalize (x : ZMod 8) = a; generalize (y : ZMod 8) = b; revert a b; decide
  · have hm := mod_fact (n := 3) (j := 3) (N := 7) (x := x) (y := y) (p := p) hxy rfl
    exfalso
    have hx : ((x : ℤ) : ZMod 3) = 0 ∧ ((y : ℤ) : ZMod 3) = 0 := by
      revert hm; generalize (x : ZMod 3) = a; generalize (y : ZMod 3) = b
      generalize (↑(p % 3) : ZMod 3) = c; revert a b c; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx.1
    obtain ⟨l, rfl⟩ := dvd_of_zmod hx.2
    have : ((3 : ℕ) : ℤ) ∣ p := ⟨k ^ 2 + 7 * l ^ 2, by push_cast at hxy ⊢; linarith⟩
    exact h3 (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 this))
  · have hm := mod_fact (n := 8) (j := 4) (N := 7) (x := x) (y := y) (p := p) hxy rfl
    have hx : ((x : ℤ) : ZMod 8) * 4 = 0 ∧ ((y : ℤ) : ZMod 8) * 4 = 0 := by
      rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h8 | h8 | h8 | h8 <;>
        rw [h8] at hm <;>
      · revert hm; generalize (x : ZMod 8) = a; generalize (y : ZMod 8) = b; revert a b; decide
    have h1 := dvd_of_zmod (by push_cast; exact hx.1 : ((x * 4 : ℤ) : ZMod 8) = 0)
    have h2 := dvd_of_zmod (by push_cast; exact hx.2 : ((y * 4 : ℤ) : ZMod 8) = 0)
    obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ x := by push_cast at h1; omega
    obtain ⟨l, rfl⟩ : (2 : ℤ) ∣ y := by push_cast at h2; omega
    exact ⟨k, l, by linarith⟩
  · have hm := mod_fact (n := 5) (j := 5) (N := 7) (x := x) (y := y) (p := p) hxy rfl
    exfalso
    have hx : ((x : ℤ) : ZMod 5) = 0 ∧ ((y : ℤ) : ZMod 5) = 0 := by
      revert hm; generalize (x : ZMod 5) = a; generalize (y : ZMod 5) = b
      generalize (↑(p % 5) : ZMod 5) = c; revert a b c; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx.1
    obtain ⟨l, rfl⟩ := dvd_of_zmod hx.2
    have : ((5 : ℕ) : ℤ) ∣ p := ⟨k ^ 2 + 7 * l ^ 2, by push_cast at hxy ⊢; linarith⟩
    exact h5 (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 this))
  · have hm := mod_fact (n := 3) (j := 6) (N := 7) (x := x) (y := y) (p := p) hxy rfl
    exfalso
    have hx : ((x : ℤ) : ZMod 3) = 0 ∧ ((y : ℤ) : ZMod 3) = 0 := by
      revert hm; generalize (x : ZMod 3) = a; generalize (y : ZMod 3) = b
      generalize (↑(p % 3) : ZMod 3) = c; revert a b c; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx.1
    obtain ⟨l, rfl⟩ := dvd_of_zmod hx.2
    have : (3 : ℤ) ∣ 2 * p := ⟨k ^ 2 + 7 * l ^ 2, by push_cast at hxy ⊢; linarith⟩
    omega
  · have hm := mod_fact (n := 7) (j := 7) (N := 7) (x := x) (y := y) (p := p) hxy rfl
    have hx : ((x : ℤ) : ZMod 7) = 0 := by
      revert hm; generalize (x : ZMod 7) = a; generalize (y : ZMod 7) = b
      generalize (↑(p % 7) : ZMod 7) = c; revert a b c; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx
    exact ⟨y, k, by push_cast at hxy; linarith⟩

/-- A prime `20m + 1`, `20m + 3`, `20m + 7` or `20m + 9` is `aa + 5bb`, or its double is. -/
theorem five {p : ℕ} (hp : p.Prime) (h : p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) :
    (∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = p) ∨ ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 2 * p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hJ : J(-(5 : ℕ) | p) = 1 := by
    rw [jacobiSym.mod_right _ hodd, show p % (4 * (-((5 : ℕ) : ℤ)).natAbs) = p % 20 by norm_num]
    rcases h with h | h | h | h <;> rw [h] <;> norm_num
  obtain ⟨s, hs⟩ := exists_sq hp (fun h' ↦ by
    have := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.1 h')
    interval_cases p <;> first | omega | norm_num at hp) hJ
  obtain ⟨x, y, j, hj0, hj, hxy⟩ := form_multiple (N := 5) (by norm_num) hp hs
  interval_cases j <;> push_cast at hxy
  · exact Or.inl ⟨x, y, by linarith⟩
  · exact Or.inr ⟨x, y, by linarith⟩
  · have hm := mod_fact (n := 3) (j := 3) (N := 5) (x := x) (y := y) (p := p) hxy rfl
    have hx : ((x + y : ℤ) : ZMod 3) = 0 ∨ ((x - y : ℤ) : ZMod 3) = 0 := by
      push_cast
      revert hm; generalize (x : ZMod 3) = a; generalize (y : ZMod 3) = b
      generalize (↑(p % 3) : ZMod 3) = c; revert a b c; decide
    right
    rcases hx with hx | hx
    · obtain ⟨u, hu⟩ := dvd_of_zmod hx
      refine ⟨u - 2 * y, u, ?_⟩
      have hx' : x = 3 * u - y := by push_cast at hu; linarith
      subst hx'
      nlinarith
    · obtain ⟨u, hu⟩ := dvd_of_zmod hx
      refine ⟨u + 2 * y, u, ?_⟩
      have hx' : x = 3 * u + y := by push_cast at hu; linarith
      subst hx'
      nlinarith
  · have hm := mod_fact (n := 4) (j := 4) (N := 5) (x := x) (y := y) (p := p) hxy rfl
    have hx : ((x : ℤ) : ZMod 4) * 2 = 0 ∧ ((y : ℤ) : ZMod 4) * 2 = 0 := by
      revert hm; generalize (x : ZMod 4) = a; generalize (y : ZMod 4) = b
      generalize (↑(p % 4) : ZMod 4) = c; revert a b c; decide
    have h1 := dvd_of_zmod (by push_cast; exact hx.1 : ((x * 2 : ℤ) : ZMod 4) = 0)
    have h2 := dvd_of_zmod (by push_cast; exact hx.2 : ((y * 2 : ℤ) : ZMod 4) = 0)
    obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ x := by push_cast at h1; omega
    obtain ⟨l, rfl⟩ : (2 : ℤ) ∣ y := by push_cast at h2; omega
    exact Or.inl ⟨k, l, by linarith⟩
  · have hm := mod_fact (n := 5) (j := 5) (N := 5) (x := x) (y := y) (p := p) hxy rfl
    have hx : ((x : ℤ) : ZMod 5) = 0 := by
      revert hm; generalize (x : ZMod 5) = a; generalize (y : ZMod 5) = b
      generalize (↑(p % 5) : ZMod 5) = c; revert a b c; decide
    obtain ⟨k, rfl⟩ := dvd_of_zmod hx
    exact Or.inl ⟨y, k, by push_cast at hxy; linarith⟩

/-- **Theorem 11, p. 152**: the primes `20m + 1` and `20m + 9` are of the form `aa + 5bb`; the
doubles of the primes `20m + 3` and `20m + 7` are. -/
@[euler "E164, 152"]
theorem theorem_11 {p : ℕ} (hp : p.Prime) :
    ((p % 20 = 1 ∨ p % 20 = 9) → ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = p) ∧
    ((p % 20 = 3 ∨ p % 20 = 7) → ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 2 * p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases five hp (by omega) with h' | ⟨a, b, hab⟩
    · exact h'
    exfalso
    have hm := mod_fact (n := 8) (j := 2) (N := 5) (x := a) (y := b) (p := p) hab rfl
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h8 | h8 <;> rw [h8] at hm <;>
    · revert hm; generalize (a : ZMod 8) = u; generalize (b : ZMod 8) = v; revert u v; decide
  · rcases five hp (by omega) with ⟨a, b, hab⟩ | h'
    · exfalso
      have hm := mod_fact (n := 4) (j := 1) (N := 5) (x := a) (y := b) (p := p) (by linarith) rfl
      rw [show p % 4 = 3 by omega] at hm
      revert hm; generalize (a : ZMod 4) = u; generalize (b : ZMod 4) = v; revert u v; decide
    · exact h'

/-! ### The converse of Theorems 41–59 -/

/-- The converse rule: an odd prime `p` not dividing `N`, with `J(−N | p mod 4|N|) = 1`, divides
some `ss + N`. -/
theorem reciprocal {N : ℤ} {S : List ℕ} (hS : ∀ r ∈ S, J(-N | r) = 1)
    (hS' : ∀ r ∈ S, Nat.Coprime r N.natAbs) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hr : p % (4 * N.natAbs) ∈ S) : ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 + N := by
  have hpN : ¬ (p : ℤ) ∣ N := by
    intro h
    have h1 : p ∣ N.natAbs := Int.natCast_dvd.1 h
    have h3 : p ∣ p % (4 * N.natAbs) := (Nat.dvd_mod_iff (dvd_mul_of_dvd_right h1 4)).2 dvd_rfl
    have := Nat.dvd_gcd h3 h1
    rw [hS' _ hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  exact exists_sq hp hpN (by
    rw [jacobiSym.mod_right _ (hp.odd_of_ne_two h2), Int.natAbs_neg]; exact hS _ hr)

/-- **Theorem 41, p. 169**: every number that is not `4m + 2` is a difference of two squares. -/
@[euler "E164, 169"]
theorem theorem_41 (n : ℤ) (h : n % 4 ≠ 2) : ∃ a b : ℤ, a ^ 2 - b ^ 2 = n := by
  rcases (by omega : n % 2 = 1 ∨ n % 4 = 0) with h1 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    exact ⟨k + 1, k, by ring⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
    exact ⟨k + 1, k - 1, by ring⟩

/-- If `xx = Nyy` with `y ≠ 0`, then `√N` is rational. -/
theorem sqrt_rat {N : ℕ} {x y : ℤ} (h : x ^ 2 = N * y ^ 2) (hy : y ≠ 0) :
    √N ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hr : ((|(x : ℝ)|) / |(y : ℝ)|) ^ 2 = N := by
    rw [div_pow, sq_abs, sq_abs, div_eq_iff (by positivity)]
    exact_mod_cast h
  refine ⟨(|(x : ℚ)| / |(y : ℚ)|), ?_⟩
  rw [← hr, Real.sqrt_sq (by positivity)]
  push_cast
  rfl

/-- With Thue's lemma, for `N` prime: some `qp`, `−N < q < 2`, `q ≠ 0`, is `xx − Nyy`. -/
theorem form_multiple_neg {N p : ℕ} (hN : N.Prime) (hp : p.Prime) {s : ℤ}
    (hs : (p : ℤ) ∣ s ^ 2 + -N) :
    ∃ x y q : ℤ, -N < q ∧ q < 1 + 1 ∧ q ≠ 0 ∧ x ^ 2 - N * y ^ 2 = q * p := by
  obtain ⟨x, y, h0, hx, hy, hd⟩ := thue hp s
  have hd' : (p : ℤ) ∣ x ^ 2 - N * y ^ 2 := by
    have : x ^ 2 - N * y ^ 2 = (x - s * y) * (x + s * y) + (s ^ 2 + -N) * y ^ 2 := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hs _)
  obtain ⟨q, hq⟩ := hd'
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hN0 : (0 : ℤ) ≤ N := by positivity
  refine ⟨x, y, q, ?_, ?_, ?_, by linarith⟩
  · by_contra hc; push Not at hc
    have hNp : (0 : ℤ) < N := by exact_mod_cast hN.pos
    have := mul_lt_mul_of_pos_left hy hNp
    have := mul_le_mul_of_nonneg_left hc hp0.le
    nlinarith [sq_nonneg x]
  · by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hp0.le
    nlinarith [sq_nonneg y]
  · rintro rfl
    have h2 : x ^ 2 = N * y ^ 2 := by linarith
    have hy0 : y ≠ 0 := by
      rintro rfl
      rcases h0 with h0 | h0
      · exact h0 (by simpa using h2)
      · exact h0 rfl
    exact hN.irrational_sqrt (sqrt_rat h2 hy0)

/-- **Theorem 42, p. 169**: every prime `8m ± 1` is of the form `aa − 2bb`. -/
@[euler "E164, 169"]
theorem theorem_42_form {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ a b : ℤ, a ^ 2 - 2 * b ^ 2 = p := by
  obtain ⟨s, hs⟩ := reciprocal (N := -2) (S := [1, 7]) (by norm_num [List.forall_mem_cons])
    (by decide) hp (by omega) (by norm_num; omega)
  obtain ⟨x, y, q, hlo, hhi, hq0, hq⟩ := form_multiple_neg (N := 2) Nat.prime_two hp
    (by exact_mod_cast hs)
  push_cast at hlo hq
  rcases (by omega : q = -1 ∨ q = 1) with rfl | rfl
  · exact ⟨x + 2 * y, x + y, by linarith⟩
  · exact ⟨x, y, by linarith⟩

/-- **Theorem 43, p. 169**: every prime `12m ± 1` is of the form `aa − 3bb` or `3aa − bb`. -/
@[euler "E164, 169"]
theorem theorem_43_form {p : ℕ} (hp : p.Prime) (h : p % 12 = 1 ∨ p % 12 = 11) :
    (∃ a b : ℤ, a ^ 2 - 3 * b ^ 2 = p) ∨ ∃ a b : ℤ, 3 * a ^ 2 - b ^ 2 = p := by
  obtain ⟨s, hs⟩ := reciprocal (N := -3) (S := [1, 11]) (by norm_num [List.forall_mem_cons])
    (by decide) hp (by omega) (by norm_num; omega)
  obtain ⟨x, y, q, hlo, hhi, hq0, hq⟩ := form_multiple_neg (N := 3) Nat.prime_three hp
    (by exact_mod_cast hs)
  push_cast at hlo hq
  rcases (by omega : q = -2 ∨ q = -1 ∨ q = 1) with rfl | rfl | rfl
  · have hm := mod_fact (n := 4) (j := -2) (N := -3) (x := x) (y := y) (p := p)
      (by linarith) rfl
    have he : ((x + y : ℤ) : ZMod 4) * 2 = 0 := by
      push_cast
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4 <;> rw [h4] at hm <;>
      · revert hm; generalize (x : ZMod 4) = a; generalize (y : ZMod 4) = b; revert a b; decide
    have h1 := dvd_of_zmod (by push_cast at he ⊢; exact he : (((x + y) * 2 : ℤ) : ZMod 4) = 0)
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ x + y := by push_cast at h1; omega
    have hx : x = 2 * b - y := by linarith
    subst hx
    exact Or.inl ⟨b + y, b, by linarith⟩
  · exact Or.inr ⟨y, x, by linarith⟩
  · exact Or.inl ⟨x, y, by linarith⟩

/-- The converse of Theorems 44–59, as Euler states it from Theorem 44 on: every prime of the
forms listed divides some `aa − N`. -/
theorem converse {N : ℕ} {S : List ℕ} (hS : ∀ r ∈ S, J(-(-(N : ℤ)) | r) = 1)
    (hS' : ∀ r ∈ S, Nat.Coprime r N) (hS2 : ∀ r ∈ S, r % 2 = 1) {p : ℕ} (hp : p.Prime)
    (h : p % (4 * N) ∈ S) : ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - N := by
  have h2 : p ≠ 2 := by
    rintro rfl
    have := hS2 _ h
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) _)] at this
    simp at this
  obtain ⟨a, ha⟩ := reciprocal (N := -(N : ℤ)) (S := S) hS (by simpa using hS') hp h2
    (by simpa using h)
  exact ⟨a, by simpa [sub_eq_add_neg] using ha⟩

/-- **Theorem 44, p. 170**, the converse: every prime `20m ± α` divides some `aa − 5`. -/
@[euler "E164, 170"]
theorem converse_44 {p : ℕ} (hp : p.Prime)
    (h : p % 20 ∈ [1, 9, 11, 19]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 5 :=
  converse (N := 5) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 45, p. 170**, the converse: every prime `28m ± α` divides some `aa − 7`. -/
@[euler "E164, 170"]
theorem converse_45 {p : ℕ} (hp : p.Prime)
    (h : p % 28 ∈ [1, 3, 9, 19, 25, 27]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 7 :=
  converse (N := 7) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 46, p. 170**, the converse: every prime `44m ± α` divides some `aa − 11`. -/
@[euler "E164, 170"]
theorem converse_46 {p : ℕ} (hp : p.Prime)
    (h : p % 44 ∈ [1, 5, 7, 9, 19, 25, 35, 37, 39, 43]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 11 :=
  converse (N := 11) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 47, p. 170**, the converse: every prime `52m ± α` divides some `aa − 13`. -/
@[euler "E164, 170"]
theorem converse_47 {p : ℕ} (hp : p.Prime)
    (h : p % 52 ∈ [1, 3, 9, 17, 23, 25, 27, 29, 35, 43, 49, 51]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 13 :=
  converse (N := 13) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 48, p. 171**, the converse: every prime `68m ± α` divides some `aa − 17`. -/
@[euler "E164, 171"]
theorem converse_48 {p : ℕ} (hp : p.Prime)
    (h : p % 68 ∈ [1, 9, 13, 15, 19, 21, 25, 33, 35, 43, 47, 49, 53, 55, 59, 67]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 17 :=
  converse (N := 17) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 49, p. 171**, the converse: every prime `76m ± α` divides some `aa − 19`. -/
@[euler "E164, 171"]
theorem converse_49 {p : ℕ} (hp : p.Prime)
    (h : p % 76 ∈ [1, 3, 5, 9, 15, 17, 25, 27, 31, 45, 49, 51, 59, 61, 67, 71, 73, 75]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 19 :=
  converse (N := 19) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 50, p. 171**, the converse: every prime `24m ± α` divides some `aa − 6`. -/
@[euler "E164, 171"]
theorem converse_50 {p : ℕ} (hp : p.Prime)
    (h : p % 24 ∈ [1, 5, 19, 23]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 6 :=
  converse (N := 6) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 51, p. 171**, the converse: every prime `40m ± α` divides some `aa − 10`. -/
@[euler "E164, 171"]
theorem converse_51 {p : ℕ} (hp : p.Prime)
    (h : p % 40 ∈ [1, 3, 9, 13, 27, 31, 37, 39]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 10 :=
  converse (N := 10) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 52, p. 172**, the converse: every prime `56m ± α` divides some `aa − 14`. -/
@[euler "E164, 172"]
theorem converse_52 {p : ℕ} (hp : p.Prime)
    (h : p % 56 ∈ [1, 5, 9, 11, 13, 25, 31, 43, 45, 47, 51, 55]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 14 :=
  converse (N := 14) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 53, p. 172**, the converse: every prime `88m ± α` divides some `aa − 22`. -/
@[euler "E164, 172"]
theorem converse_53 {p : ℕ} (hp : p.Prime)
    (h : p % 88 ∈ [1, 3, 7, 9, 13, 21, 25, 27, 29, 39, 49, 59, 61, 63, 67, 75, 79, 81, 85, 87]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 22 :=
  converse (N := 22) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 54, p. 172**, the converse: every prime `60m ± α` divides some `aa − 15`. -/
@[euler "E164, 172"]
theorem converse_54 {p : ℕ} (hp : p.Prime)
    (h : p % 60 ∈ [1, 7, 11, 17, 43, 49, 53, 59]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 15 :=
  converse (N := 15) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 55, p. 172**, the converse: every prime `84m ± α` divides some `aa − 21`. -/
@[euler "E164, 172"]
theorem converse_55 {p : ℕ} (hp : p.Prime)
    (h : p % 84 ∈ [1, 5, 17, 25, 37, 41, 43, 47, 59, 67, 79, 83]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 21 :=
  converse (N := 21) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 56, p. 173**, the converse: every prime `132m ± α` divides some `aa − 33`. -/
@[euler "E164, 173"]
theorem converse_56 {p : ℕ} (hp : p.Prime)
    (h : p % 132 ∈ [1, 17, 25, 29, 31, 35, 37, 41, 49, 65, 67, 83, 91, 95, 97, 101, 103, 107, 115,
      131]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 33 :=
  converse (N := 33) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 57, p. 173**, the converse: every prime `140m ± α` divides some `aa − 35`. -/
@[euler "E164, 173"]
theorem converse_57 {p : ℕ} (hp : p.Prime)
    (h : p % 140 ∈ [1, 9, 13, 17, 19, 23, 29, 31, 33, 43, 59, 67, 73, 81, 97, 107, 109, 111, 117,
      121, 123, 127, 131, 139]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 35 :=
  converse (N := 35) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 58, p. 173**, the converse: every prime `120m ± α` divides some `aa − 30`. -/
@[euler "E164, 173"]
theorem converse_58 {p : ℕ} (hp : p.Prime)
    (h : p % 120 ∈ [1, 7, 13, 17, 19, 29, 37, 49, 71, 83, 91, 101, 103, 107, 113, 119]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 30 :=
  converse (N := 30) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-- **Theorem 59, p. 173**, the converse: every prime `420m ± α` divides some `aa − 105`. -/
@[euler "E164, 173"]
theorem converse_59 {p : ℕ} (hp : p.Prime)
    (h : p % 420 ∈ [1, 13, 23, 41, 53, 59, 73, 79, 89, 97, 101, 103, 107, 109, 113, 121, 131, 137,
      151, 157, 169, 187, 197, 209, 211, 223, 233, 251, 263, 269, 283, 289, 299, 307, 311, 313, 317,
      319, 323, 331, 341, 347, 361, 367, 379, 397, 407, 419]) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - 105 :=
  converse (N := 105) (by norm_num [List.forall_mem_cons]) (by decide) (by decide) hp h

/-! ### The converse theorems 17, 20, 23, 26, 29, 32 and 35: Lagrange's reduction -/

/-- Lagrange's reduction: every value of a positive form `AXX + BXY + CYY` of discriminant `D < 0`
is a value of a reduced form, `|b| ≤ a ≤ c`, of the same discriminant. -/
theorem reduce {D : ℤ} (hD : D < 0) (n : ℕ) :
    ∀ A B C : ℤ, A.toNat ≤ n → 0 < A → B ^ 2 - 4 * A * C = D → ∀ v : ℤ,
    (∃ x y : ℤ, A * x ^ 2 + B * x * y + C * y ^ 2 = v) →
    ∃ a b c : ℤ, 0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ b ^ 2 - 4 * a * c = D ∧
      ∃ x y : ℤ, a * x ^ 2 + b * x * y + c * y ^ 2 = v := by
  induction n with
  | zero => intro A B C hn hA; omega
  | succ n ih =>
    intro A B C hn hA hdisc v ⟨x, y, hv⟩
    set k := (B + A) / (2 * A) with hk
    have hr := Int.emod_add_mul_ediv (B + A) (2 * A)
    have hr0 := Int.emod_nonneg (B + A) (by omega : 2 * A ≠ 0)
    have hr1 := Int.emod_lt_of_pos (B + A) (by omega : 0 < 2 * A)
    set B' := B - 2 * A * k with hB'
    set C' := A * k ^ 2 - B * k + C with hC'
    have hb1 : -A ≤ B' := by rw [hB']; nlinarith
    have hb2 : B' ≤ A := by rw [hB']; nlinarith
    have hdisc' : B' ^ 2 - 4 * A * C' = D := by rw [hB', hC']; linear_combination hdisc
    have hv' : A * (x + k * y) ^ 2 + B' * (x + k * y) * y + C' * y ^ 2 = v := by
      rw [hB', hC']; linear_combination hv
    by_cases hAC : A ≤ C'
    · exact ⟨A, B', C', hA, abs_le.2 ⟨hb1, hb2⟩, hAC, hdisc', x + k * y, y, hv'⟩
    · push Not at hAC
      have hC0 : 0 < C' := by
        have : 0 < 4 * A * C' := by nlinarith [sq_nonneg B']
        nlinarith
      refine ih C' (-B') A (by omega) hC0 (by linear_combination hdisc') v
        ⟨y, -(x + k * y), by linear_combination hv'⟩

/-- A prime `p` dividing some `ss + N` is a value of a reduced form of discriminant `−4N`. -/
theorem reduced_of_dvd {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : 0 < p) {s : ℤ}
    (hs : (p : ℤ) ∣ s ^ 2 + N) :
    ∃ a b c : ℤ, 0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ b ^ 2 - 4 * a * c = -4 * N ∧
      ∃ x y : ℤ, a * x ^ 2 + b * x * y + c * y ^ 2 = p := by
  obtain ⟨c, hc⟩ := hs
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  exact reduce (by linarith) (p : ℤ).toNat p (2 * s) c le_rfl (by exact_mod_cast hp)
    (by linear_combination 4 * hc) p ⟨1, 0, by ring⟩

/-- For a reduced form of discriminant `−4N`, `3aa ≤ 4N`. -/
theorem reduced_bound {N a b c : ℤ} (ha : 0 < a) (hb : |b| ≤ a) (hac : a ≤ c)
    (hd : b ^ 2 - 4 * a * c = -4 * N) : 3 * a ^ 2 ≤ 4 * N := by
  have : b ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  nlinarith

/-- A relation `axx + bxy + cyy = p` read modulo `n`. -/
theorem form_mod {n : ℕ} {a b c x y : ℤ} {p r : ℕ} (h : a * x ^ 2 + b * x * y + c * y ^ 2 = p)
    (hr : p % n = r) :
    (a : ZMod n) * (x : ZMod n) ^ 2 + (b : ZMod n) * x * y + (c : ZMod n) * (y : ZMod n) ^ 2 =
      (r : ZMod n) := by
  have := congrArg (Int.cast : ℤ → ZMod n) h
  push_cast at this
  rw [this, ← hr, ZMod.natCast_mod]

/-- **Theorem 20, p. 155**: the primes of the first column are `aa + 13bb`, the doubles of those
of the second column are. -/
@[euler "E164, 155"]
theorem theorem_20 {p : ℕ} (hp : p.Prime) :
    (p % 52 ∈ [1, 49, 9, 25, 29, 17] → ∃ a b : ℤ, a ^ 2 + 13 * b ^ 2 = p) ∧
    (p % 52 ∈ [7, 31, 11, 19, 47, 15] → ∃ a b : ℤ, a ^ 2 + 13 * b ^ 2 = 2 * p) := by
  have key : p % 52 ∈ [1, 49, 9, 25, 29, 17, 7, 31, 11, 19, 47, 15] →
      (∃ x y : ℤ, x ^ 2 + 13 * y ^ 2 = p) ∨ ∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 7 * y ^ 2 = p := by
    intro h
    obtain ⟨s, hs⟩ := reciprocal (N := 13) (S := [1, 49, 9, 25, 29, 17, 7, 31, 11, 19, 47, 15])
      (by norm_num [List.forall_mem_cons]) (by decide) hp
      (by rintro rfl; norm_num at h) (by simpa using h)
    obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
      reduced_of_dvd (N := 13) (by norm_num) hp.pos (by exact_mod_cast hs)
    have hbd := reduced_bound ha hb hac hd
    push_cast at hd hbd
    have ha4 : a ≤ 4 := by nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    interval_cases a <;> interval_cases b <;> (try omega)
    · obtain rfl : c = 13 := by omega
      exact Or.inl ⟨x, y, by linear_combination hxy⟩
    · obtain rfl : c = 7 := by omega
      exact Or.inr ⟨x, -y, by linear_combination hxy⟩
    · obtain rfl : c = 7 := by omega
      exact Or.inr ⟨x, y, by linear_combination hxy⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases key (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega) with
      h' | ⟨x, y, hxy⟩
    · exact h'
    exfalso
    have hm := form_mod (n := 4) (a := 2) (b := 2) (c := 7) hxy rfl
    rw [show p % 4 = 1 by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega] at hm
    revert hm; generalize (x : ZMod 4) = u; generalize (y : ZMod 4) = v; revert u v; decide
  · rcases key (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega) with
      ⟨x, y, hxy⟩ | ⟨x, y, hxy⟩
    · exfalso
      have hm := form_mod (n := 4) (a := 1) (b := 0) (c := 13) (x := x) (y := y)
        (by linarith) rfl
      rw [show p % 4 = 3 by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega] at hm
      revert hm; generalize (x : ZMod 4) = u; generalize (y : ZMod 4) = v; revert u v; decide
    · exact ⟨2 * x + y, y, by linarith⟩

/-- A value of a form modulo `n` that none of the residues `L` can be. -/
theorem form_contra {n : ℕ} {a b c x y : ℤ} {p : ℕ} (h : a * x ^ 2 + b * x * y + c * y ^ 2 = p)
    (L : List ℕ) (hL : p % n ∈ L)
    (hdec : ∀ u v : ZMod n, ∀ r ∈ L, (a : ZMod n) * u ^ 2 + (b : ZMod n) * u * v +
      (c : ZMod n) * v ^ 2 ≠ (r : ZMod n)) : False :=
  hdec x y _ hL (form_mod h rfl)

/-- **Theorem 17, p. 154**: every prime of the ten forms of Theorem 16, or its quadruple, is of the
form `aa + 11bb`. -/
@[euler "E164, 154"]
theorem theorem_17 {p : ℕ} (hp : p.Prime) (h : p % 44 ∈ [1, 9, 37, 25, 5, 3, 27, 23, 31, 15]) :
    ∃ a b : ℤ, a ^ 2 + 11 * b ^ 2 = p ∨ a ^ 2 + 11 * b ^ 2 = 4 * p := by
  have hodd : p % 2 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  obtain ⟨s, hs⟩ := reciprocal (N := 11) (S := [1, 9, 37, 25, 5, 3, 27, 23, 31, 15])
    (by norm_num [List.forall_mem_cons]) (by decide) hp (by omega) (by simpa using h)
  obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
    reduced_of_dvd (N := 11) (by norm_num) hp.pos (by exact_mod_cast hs)
  have hbd := reduced_bound ha hb hac hd
  push_cast at hd hbd
  have haN : a ≤ 3 := by nlinarith
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  interval_cases a <;> interval_cases b <;> (try omega)
  · obtain rfl : c = 11 := by omega
    exact ⟨x, y, Or.inl (by linear_combination hxy)⟩
  · obtain rfl : c = 6 := by omega
    have : ((2 : ℕ) : ℤ) ∣ p := ⟨x ^ 2 - x * y + 3 * y ^ 2, by linear_combination -hxy⟩
    have := Int.natCast_dvd_natCast.1 this; omega
  · obtain rfl : c = 6 := by omega
    have : ((2 : ℕ) : ℤ) ∣ p := ⟨x ^ 2 + x * y + 3 * y ^ 2, by linear_combination -hxy⟩
    have := Int.natCast_dvd_natCast.1 this; omega
  · obtain rfl : c = 4 := by omega
    exact ⟨x - 4 * y, x, Or.inr (by linear_combination 4 * hxy)⟩
  · obtain rfl : c = 4 := by omega
    exact ⟨x + 4 * y, x, Or.inr (by linear_combination 4 * hxy)⟩

/-- **Theorem 23, p. 156**: the primes of the first column of Theorem 22 are `aa + 17bb` or their
ninefolds are; the triples of those of the second column are. -/
@[euler "E164, 156"]
theorem theorem_23 {p : ℕ} (hp : p.Prime) :
    (p % 68 ∈ [1, 9, 13, 49, 33, 25, 21, 53] →
      ∃ a b : ℤ, a ^ 2 + 17 * b ^ 2 = p ∨ a ^ 2 + 17 * b ^ 2 = 9 * p) ∧
    (p % 68 ∈ [3, 27, 39, 11, 31, 7, 63, 23] → ∃ a b : ℤ, a ^ 2 + 17 * b ^ 2 = 3 * p) := by
  have key : p % 68 ∈ [1, 9, 13, 49, 33, 25, 21, 53, 3, 27, 39, 11, 31, 7, 63, 23] →
      ((p % 17 ∈ [1, 9, 13, 15, 16, 8, 4, 2] →
        ∃ a b : ℤ, a ^ 2 + 17 * b ^ 2 = p ∨ a ^ 2 + 17 * b ^ 2 = 9 * p) ∧
      (p % 17 ∈ [3, 10, 5, 11, 14, 7, 12, 6] → ∃ a b : ℤ, a ^ 2 + 17 * b ^ 2 = 3 * p)) := by
    intro h
    have hodd : p % 2 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    obtain ⟨s, hs⟩ := reciprocal (N := 17)
      (S := [1, 9, 13, 49, 33, 25, 21, 53, 3, 27, 39, 11, 31, 7, 63, 23])
      (by norm_num [List.forall_mem_cons]) (by decide) hp (by omega) (by simpa using h)
    obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
      reduced_of_dvd (N := 17) (by norm_num) hp.pos (by exact_mod_cast hs)
    have hbd := reduced_bound ha hb hac hd
    push_cast at hd hbd
    have haN : a ≤ 4 := by nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    interval_cases a <;> interval_cases b <;> (try omega)
    · obtain rfl : c = 17 := by omega
      refine ⟨fun _ ↦ ⟨x, y, Or.inl (by linear_combination hxy)⟩, fun hL ↦ ?_⟩
      exact (form_contra hxy _ hL (by decide)).elim
    · obtain rfl : c = 9 := by omega
      refine ⟨fun _ ↦ ⟨x + 8 * y, x - y, Or.inr (by linear_combination 9 * hxy)⟩, fun hL ↦ ?_⟩
      exact (form_contra hxy _ hL (by decide)).elim
    · obtain rfl : c = 9 := by omega
      refine ⟨fun _ ↦ ⟨x - 8 * y, x + y, Or.inr (by linear_combination 9 * hxy)⟩, fun hL ↦ ?_⟩
      exact (form_contra hxy _ hL (by decide)).elim
    · obtain rfl : c = 6 := by omega
      exact ⟨fun hL ↦ (form_contra hxy _ hL (by decide)).elim,
        fun _ ↦ ⟨3 * x - y, y, by linear_combination 3 * hxy⟩⟩
    · obtain rfl : c = 6 := by omega
      exact ⟨fun hL ↦ (form_contra hxy _ hL (by decide)).elim,
        fun _ ↦ ⟨3 * x + y, y, by linear_combination 3 * hxy⟩⟩
  refine ⟨fun h ↦ (key ?_).1 ?_, fun h ↦ (key ?_).2 ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> omega

/-- **Theorem 26, p. 157**: every prime of the eighteen forms of Theorem 25, or its quadruple, is
of the form `aa + 19bb`. -/
@[euler "E164, 157"]
theorem theorem_26 {p : ℕ} (hp : p.Prime)
    (h : p % 76 ∈ [1, 25, 17, 45, 61, 35, 39, 63, 55, 5, 49, 9, 73, 7, 23, 43, 11, 47]) :
    ∃ a b : ℤ, a ^ 2 + 19 * b ^ 2 = p ∨ a ^ 2 + 19 * b ^ 2 = 4 * p := by
  have hodd : p % 2 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  obtain ⟨s, hs⟩ := reciprocal (N := 19)
    (S := [1, 25, 17, 45, 61, 35, 39, 63, 55, 5, 49, 9, 73, 7, 23, 43, 11, 47])
    (by norm_num [List.forall_mem_cons]) (by decide) hp (by omega) (by simpa using h)
  obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
    reduced_of_dvd (N := 19) (by norm_num) hp.pos (by exact_mod_cast hs)
  have hbd := reduced_bound ha hb hac hd
  push_cast at hd hbd
  have haN : a ≤ 5 := by nlinarith
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  interval_cases a <;> interval_cases b <;> (try omega)
  · obtain rfl : c = 19 := by omega
    exact ⟨x, y, Or.inl (by linear_combination hxy)⟩
  · obtain rfl : c = 10 := by omega
    have : ((2 : ℕ) : ℤ) ∣ p := ⟨x ^ 2 - x * y + 5 * y ^ 2, by linear_combination -hxy⟩
    have := Int.natCast_dvd_natCast.1 this; omega
  · obtain rfl : c = 10 := by omega
    have : ((2 : ℕ) : ℤ) ∣ p := ⟨x ^ 2 + x * y + 5 * y ^ 2, by linear_combination -hxy⟩
    have := Int.natCast_dvd_natCast.1 this; omega
  · obtain rfl : c = 5 := by omega
    exact ⟨4 * x - y, y, Or.inr (by linear_combination 4 * hxy)⟩
  · obtain rfl : c = 5 := by omega
    exact ⟨4 * x + y, y, Or.inr (by linear_combination 4 * hxy)⟩

/-- **Theorem 29, p. 159**: the primes `24m + 1`, `24m + 7` are `aa + 6bb`; the primes `24m + 5`,
`24m + 11` are `2aa + 3bb`. -/
@[euler "E164, 159"]
theorem theorem_29 {p : ℕ} (hp : p.Prime) :
    (p % 24 ∈ [1, 7] → ∃ a b : ℤ, a ^ 2 + 6 * b ^ 2 = p) ∧
    (p % 24 ∈ [5, 11] → ∃ a b : ℤ, 2 * a ^ 2 + 3 * b ^ 2 = p) := by
  have key : p % 24 ∈ [1, 7, 5, 11] →
      (p % 3 ∈ [1] → ∃ a b : ℤ, a ^ 2 + 6 * b ^ 2 = p) ∧
      (p % 3 ∈ [2] → ∃ a b : ℤ, 2 * a ^ 2 + 3 * b ^ 2 = p) := by
    intro h
    have hodd : p % 2 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    obtain ⟨s, hs⟩ := reciprocal (N := 6) (S := [1, 7, 5, 11])
      (by norm_num [List.forall_mem_cons]) (by decide) hp (by omega) (by simpa using h)
    obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
      reduced_of_dvd (N := 6) (by norm_num) hp.pos (by exact_mod_cast hs)
    have hbd := reduced_bound ha hb hac hd
    push_cast at hd hbd
    have haN : a ≤ 2 := by nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    interval_cases a <;> interval_cases b <;> (try omega)
    · obtain rfl : c = 6 := by omega
      exact ⟨fun _ ↦ ⟨x, y, by linear_combination hxy⟩,
        fun hL ↦ (form_contra hxy _ hL (by decide)).elim⟩
    · obtain rfl : c = 3 := by omega
      exact ⟨fun hL ↦ (form_contra hxy _ hL (by decide)).elim,
        fun _ ↦ ⟨x, y, by linear_combination hxy⟩⟩
  refine ⟨fun h ↦ (key ?_).1 ?_, fun h ↦ (key ?_).2 ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> omega

/-- **Theorem 32, p. 160**: the primes of the first column of Theorem 31 are `aa + 10bb`, those of
the second column `2aa + 5bb`. -/
@[euler "E164, 160"]
theorem theorem_32 {p : ℕ} (hp : p.Prime) :
    (p % 40 ∈ [1, 9, 11, 19] → ∃ a b : ℤ, a ^ 2 + 10 * b ^ 2 = p) ∧
    (p % 40 ∈ [7, 23, 37, 13] → ∃ a b : ℤ, 2 * a ^ 2 + 5 * b ^ 2 = p) := by
  have key : p % 40 ∈ [1, 9, 11, 19, 7, 23, 37, 13] →
      (p % 5 ∈ [1, 4] → ∃ a b : ℤ, a ^ 2 + 10 * b ^ 2 = p) ∧
      (p % 5 ∈ [2, 3] → ∃ a b : ℤ, 2 * a ^ 2 + 5 * b ^ 2 = p) := by
    intro h
    have hodd : p % 2 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    obtain ⟨s, hs⟩ := reciprocal (N := 10) (S := [1, 9, 11, 19, 7, 23, 37, 13])
      (by norm_num [List.forall_mem_cons]) (by decide) hp (by omega) (by simpa using h)
    obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
      reduced_of_dvd (N := 10) (by norm_num) hp.pos (by exact_mod_cast hs)
    have hbd := reduced_bound ha hb hac hd
    push_cast at hd hbd
    have haN : a ≤ 3 := by nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    interval_cases a <;> interval_cases b <;> (try omega)
    · obtain rfl : c = 10 := by omega
      exact ⟨fun _ ↦ ⟨x, y, by linear_combination hxy⟩,
        fun hL ↦ (form_contra hxy _ hL (by decide)).elim⟩
    · obtain rfl : c = 5 := by omega
      exact ⟨fun hL ↦ (form_contra hxy _ hL (by decide)).elim,
        fun _ ↦ ⟨x, y, by linear_combination hxy⟩⟩
  refine ⟨fun h ↦ (key ?_).1 ?_, fun h ↦ (key ?_).2 ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> omega

/-- **Theorem 35, pp. 160–161**: the primes of the first column of Theorem 34 are `aa + 14bb` or
`2aa + 7bb`; the triples of those of the second column are `aa + 14bb`. -/
@[euler "E164, 160"]
theorem theorem_35 {p : ℕ} (hp : p.Prime) :
    (p % 56 ∈ [1, 9, 25, 15, 23, 39] →
      ∃ a b : ℤ, a ^ 2 + 14 * b ^ 2 = p ∨ 2 * a ^ 2 + 7 * b ^ 2 = p) ∧
    (p % 56 ∈ [3, 27, 19, 5, 45, 13] → ∃ a b : ℤ, a ^ 2 + 14 * b ^ 2 = 3 * p) := by
  have key : p % 56 ∈ [1, 9, 25, 15, 23, 39, 3, 27, 19, 5, 45, 13] →
      (p % 7 ∈ [1, 2, 4] → ∃ a b : ℤ, a ^ 2 + 14 * b ^ 2 = p ∨ 2 * a ^ 2 + 7 * b ^ 2 = p) ∧
      (p % 7 ∈ [3, 5, 6] → ∃ a b : ℤ, a ^ 2 + 14 * b ^ 2 = 3 * p) := by
    intro h
    have hodd : p % 2 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    obtain ⟨s, hs⟩ := reciprocal (N := 14) (S := [1, 9, 25, 15, 23, 39, 3, 27, 19, 5, 45, 13])
      (by norm_num [List.forall_mem_cons]) (by decide) hp (by omega) (by simpa using h)
    obtain ⟨a, b, c, ha, hb, hac, hd, x, y, hxy⟩ :=
      reduced_of_dvd (N := 14) (by norm_num) hp.pos (by exact_mod_cast hs)
    have hbd := reduced_bound ha hb hac hd
    push_cast at hd hbd
    have haN : a ≤ 4 := by nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    interval_cases a <;> interval_cases b <;> (try omega)
    · obtain rfl : c = 14 := by omega
      exact ⟨fun _ ↦ ⟨x, y, Or.inl (by linear_combination hxy)⟩,
        fun hL ↦ (form_contra hxy _ hL (by decide)).elim⟩
    · obtain rfl : c = 7 := by omega
      exact ⟨fun _ ↦ ⟨x, y, Or.inr (by linear_combination hxy)⟩,
        fun hL ↦ (form_contra hxy _ hL (by decide)).elim⟩
    · obtain rfl : c = 5 := by omega
      exact ⟨fun hL ↦ (form_contra hxy _ hL (by decide)).elim,
        fun _ ↦ ⟨3 * x - y, y, by linear_combination 3 * hxy⟩⟩
    · obtain rfl : c = 5 := by omega
      exact ⟨fun hL ↦ (form_contra hxy _ hL (by decide)).elim,
        fun _ ↦ ⟨3 * x + y, y, by linear_combination 3 * hxy⟩⟩
  refine ⟨fun h ↦ (key ?_).1 ?_, fun h ↦ (key ?_).2 ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> omega

/-! ### The forms `paa + qbb` (Theorems 28–40 and Annotatio 1, p. 163) -/

/-- A prime divisor `r` of `Paa + Qbb`, with `a`, `b` prime to each other and `r` not dividing
`PQ`, has `J(−PQ | r) = 1`. -/
theorem jacobi_prime_pq {P Q : ℤ} {r : ℕ} (hr : r.Prime) (hrPQ : ¬ (r : ℤ) ∣ P * Q) {a b : ℤ}
    (hab : IsCoprime a b) (hd : (r : ℤ) ∣ P * a ^ 2 + Q * b ^ 2) : J(-(P * Q) | r) = 1 := by
  have := Fact.mk hr
  have hrZ := Nat.prime_iff_prime_int.1 hr
  have hP : ¬ (r : ℤ) ∣ P := fun h ↦ hrPQ (dvd_mul_of_dvd_left h Q)
  have hb : ((b : ℤ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hb
    have h1 : (r : ℤ) ∣ Q * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hb two_ne_zero) Q
    have h2 : (r : ℤ) ∣ P * a ^ 2 := (Int.dvd_add_left h1).1 hd
    rcases hrZ.dvd_or_dvd h2 with h | h
    · exact hP h
    · exact hrZ.not_isUnit (hab.isUnit_of_dvd' (hrZ.dvd_of_dvd_pow h) hb)
  have hN : ((-(P * Q) : ℤ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]; exact hrPQ
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  refine legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero hN hb (x := ((P * a : ℤ) : ZMod r)) ?_
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hd
  push_cast at this ⊢
  linear_combination (P : ZMod r) * this

/-- Every odd divisor `d` of `Paa + Qbb` prime to `PQ` has `J(−PQ | d) = 1`: so every divisor of
`Paa + Qbb` is, for this rule, a divisor of `aa + PQbb` (Annotatio 1). -/
theorem jacobi_divisor_pq {P Q : ℤ} {a b : ℤ} (hab : IsCoprime a b) :
    ∀ d : ℕ, Odd d → IsCoprime (d : ℤ) (P * Q) → (d : ℤ) ∣ P * a ^ 2 + Q * b ^ 2 →
      J(-(P * Q) | d) = 1 := by
  intro d
  induction d using Nat.recOnMul with
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ _ _; exact jacobiSym.one_right _
  | prime p hp =>
    intro _ hc hd
    refine jacobi_prime_pq hp (fun h ↦ ?_) hab hd
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (hc.isUnit_of_dvd' dvd_rfl h)
  | mul m n hm hn =>
    intro ho hc hd
    have hm0 : m ≠ 0 := by rintro rfl; simp at ho
    have hn0 : n ≠ 0 := by rintro rfl; simp at ho
    rw [jacobiSym.mul_right' _ hm0 hn0]
    push_cast at hc hd
    rw [hm (Nat.odd_mul.1 ho).1 hc.of_mul_left_left (dvd_trans (dvd_mul_right _ _) hd),
      hn (Nat.odd_mul.1 ho).2 hc.of_mul_left_right (dvd_trans (dvd_mul_left _ _) hd), one_mul]

/-- The rule for the prime divisors of `Paa + Qbb`. -/
theorem rule_prime_pq {P Q : ℤ} (hPQ : P * Q ≠ 0) {S : List ℕ} (hS : Admits (P * Q) S) {a b : ℤ}
    (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime) (hd : (r : ℤ) ∣ P * a ^ 2 + Q * b ^ 2) :
    r = 2 ∨ r ∣ (P * Q).natAbs ∨ r % (4 * (P * Q).natAbs) ∈ S := by
  by_cases h2 : r = 2
  · exact Or.inl h2
  by_cases hrN : r ∣ (P * Q).natAbs
  · exact Or.inr (Or.inl hrN)
  refine Or.inr (Or.inr ?_)
  have ho : Odd r := hr.odd_of_ne_two h2
  have hc : IsCoprime (r : ℤ) (P * Q) :=
    (Nat.prime_iff_prime_int.1 hr).coprime_iff_not_dvd.2 (fun h ↦ hrN (Int.natCast_dvd.1 h))
  refine hS _ (Nat.mod_lt _ (by have := Int.natAbs_pos.2 hPQ; omega)) ?_ ?_
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) _)]
    exact Nat.odd_iff.1 ho
  · rw [← Int.natAbs_neg, ← jacobiSym.mod_right _ ho]
    exact jacobi_divisor_pq hab r ho hc hd

/-- The rule for all the divisors of `Paa + Qbb`. -/
theorem no_divisor_pq {P Q : ℤ} {B : List ℕ} (hB : Excludes (P * Q) B) {a b : ℤ}
    (hab : IsCoprime a b) {d : ℕ} (hd : (d : ℤ) ∣ P * a ^ 2 + Q * b ^ 2) :
    d % (4 * (P * Q).natAbs) ∉ B := by
  intro hm
  obtain ⟨-, h2, h3, h4⟩ := hB _ hm
  have ho : Odd d := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd d (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) _)]
    exact h2
  have hc : Nat.Coprime d (P * Q).natAbs := by
    have e : d % (4 * (P * Q).natAbs) % (P * Q).natAbs = d % (P * Q).natAbs :=
      Nat.mod_mod_of_dvd d (dvd_mul_left _ 4)
    unfold Nat.Coprime at h3 ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec, ← e, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h3
  refine h4 ?_
  rw [← Int.natAbs_neg, ← jacobiSym.mod_right _ ho]
  refine jacobi_divisor_pq hab d ho (Int.isCoprime_iff_gcd_eq_one.2 ?_) hd
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hc

/-- **Theorem 28, p. 159**, for `2aa + 3bb`: its prime divisors are `2`, the divisors of `6`
and the numbers `24m + α` of the table. -/
@[euler "E164, 159"]
theorem theorem_28_2_3 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 2 * a ^ 2 + 3 * b ^ 2) :
    r = 2 ∨ r ∣ 6 ∨ r % 24 ∈ [1, 7, 5, 11] := by
  have h := rule_prime_pq (P := 2) (Q := 3) 
    (S := [1, 7, 5, 11]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((2 : ℤ) * 3).natAbs) = 6 by norm_num] using h

/-- **Theorem 30**, for `2aa + 3bb`: no divisor is `24m − α` for the `α` of Theorem 28. -/
@[euler "E164, 159"]
theorem theorem_30_2_3 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ 2 * a ^ 2 + 3 * b ^ 2) :
    d % 24 ∉ [23, 17, 19, 13] := by
  have h := no_divisor_pq (P := 2) (Q := 3) (B := [23, 17, 19, 13])
    (by norm_num [Excludes]) hab hd
  simpa only [show (((2 : ℤ) * 3).natAbs) = 6 by norm_num] using h

/-- **Theorem 31, p. 159**, for `2aa + 5bb`: its prime divisors are `2`, the divisors of `10`
and the numbers `40m + α` of the table. -/
@[euler "E164, 159"]
theorem theorem_31_2_5 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 2 * a ^ 2 + 5 * b ^ 2) :
    r = 2 ∨ r ∣ 10 ∨ r % 40 ∈ [1, 9, 11, 19, 7, 23, 37, 13] := by
  have h := rule_prime_pq (P := 2) (Q := 5) 
    (S := [1, 9, 11, 19, 7, 23, 37, 13]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((2 : ℤ) * 5).natAbs) = 10 by norm_num] using h

/-- **Theorem 33**, for `2aa + 5bb`: no divisor is `40m − α` for the `α` of Theorem 31. -/
@[euler "E164, 159"]
theorem theorem_33_2_5 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ 2 * a ^ 2 + 5 * b ^ 2) :
    d % 40 ∉ [39, 31, 29, 21, 33, 17, 3, 27] := by
  have h := no_divisor_pq (P := 2) (Q := 5) (B := [39, 31, 29, 21, 33, 17, 3, 27])
    (by norm_num [Excludes]) hab hd
  simpa only [show (((2 : ℤ) * 5).natAbs) = 10 by norm_num] using h

/-- **Theorem 34, p. 160**, for `2aa + 7bb`: its prime divisors are `2`, the divisors of `14`
and the numbers `56m + α` of the table. -/
@[euler "E164, 160"]
theorem theorem_34_2_7 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 2 * a ^ 2 + 7 * b ^ 2) :
    r = 2 ∨ r ∣ 14 ∨ r % 56 ∈ [1, 9, 25, 15, 23, 39, 3, 27, 19, 5, 45, 13] := by
  have h := rule_prime_pq (P := 2) (Q := 7) 
    (S := [1, 9, 25, 15, 23, 39, 3, 27, 19, 5, 45, 13]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((2 : ℤ) * 7).natAbs) = 14 by norm_num] using h

/-- **Theorem 36**, for `2aa + 7bb`: no divisor is `56m − α` for the `α` of Theorem 34. -/
@[euler "E164, 160"]
theorem theorem_36_2_7 {a b : ℤ} (hab : IsCoprime a b) (d : ℕ)
    (hd : (d : ℤ) ∣ 2 * a ^ 2 + 7 * b ^ 2) :
    d % 56 ∉ [55, 47, 31, 41, 33, 17, 53, 29, 37, 51, 11, 43] := by
  have h := no_divisor_pq (P := 2) (Q := 7) (B := [55, 47, 31, 41, 33, 17, 53, 29, 37, 51, 11, 43])
    (by norm_num [Excludes]) hab hd
  simpa only [show (((2 : ℤ) * 7).natAbs) = 14 by norm_num] using h

/-- **Theorem 37, p. 161**, for `3aa + 5bb`: its prime divisors are `2`, the divisors of `15`
and the numbers `60m + α` of the table. -/
@[euler "E164, 161"]
theorem theorem_37_3_5 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 3 * a ^ 2 + 5 * b ^ 2) :
    r = 2 ∨ r ∣ 15 ∨ r % 60 ∈ [1, 17, 19, 23, 31, 47, 49, 53] := by
  have h := rule_prime_pq (P := 3) (Q := 5) 
    (S := [1, 17, 19, 23, 31, 47, 49, 53]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((3 : ℤ) * 5).natAbs) = 15 by norm_num] using h

/-- **Theorem 38, p. 161**, for `3aa + 7bb`: its prime divisors are `2`, the divisors of `21`
and the numbers `84m + α` of the table. -/
@[euler "E164, 161"]
theorem theorem_38_3_7 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 3 * a ^ 2 + 7 * b ^ 2) :
    r = 2 ∨ r ∣ 21 ∨ r % 84 ∈ [1, 25, 37, 55, 31, 19, 5, 41, 17, 11, 23, 71] := by
  have h := rule_prime_pq (P := 3) (Q := 7) 
    (S := [1, 25, 37, 55, 31, 19, 5, 41, 17, 11, 23, 71]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((3 : ℤ) * 7).natAbs) = 21 by norm_num] using h

/-- **Theorem 39, p. 162**, for `5aa + 7bb`: its prime divisors are `2`, the divisors of `35`
and the numbers `140m + α` of the table. -/
@[euler "E164, 162"]
theorem theorem_39_5_7 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 5 * a ^ 2 + 7 * b ^ 2) :
    r = 2 ∨ r ∣ 35 ∨ r % 140 ∈ [1, 9, 81, 29, 121, 109, 11, 99, 51, 39, 71, 79, 3, 27, 103, 87, 83,
      47, 33, 17, 13, 117, 73, 97] := by
  have h := rule_prime_pq (P := 5) (Q := 7) 
    (S := [1, 9, 81, 29, 121, 109, 11, 99, 51, 39, 71, 79, 3, 27, 103, 87, 83, 47, 33, 17, 13, 117,
      73, 97]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((5 : ℤ) * 7).natAbs) = 35 by norm_num] using h

/-- **Theorem 40, p. 162**, for `2aa + 15bb`: its prime divisors are `2`, the divisors of `30`
and the numbers `120m + α` of the table. -/
@[euler "E164, 162"]
theorem theorem_40_2_15 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 2 * a ^ 2 + 15 * b ^ 2) :
    r = 2 ∨ r ∣ 30 ∨ r % 120 ∈ [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43,
      79] := by
  have h := rule_prime_pq (P := 2) (Q := 15) 
    (S := [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43,
      79]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((2 : ℤ) * 15).natAbs) = 30 by norm_num] using h

/-- **Theorem 40, p. 162**, for `3aa + 10bb`: its prime divisors are `2`, the divisors of `30`
and the numbers `120m + α` of the table. -/
@[euler "E164, 162"]
theorem theorem_40_3_10 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 3 * a ^ 2 + 10 * b ^ 2) :
    r = 2 ∨ r ∣ 30 ∨ r % 120 ∈ [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43,
      79] := by
  have h := rule_prime_pq (P := 3) (Q := 10) 
    (S := [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43,
      79]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((3 : ℤ) * 10).natAbs) = 30 by norm_num] using h

/-- **Theorem 40, p. 162**, for `5aa + 6bb`: its prime divisors are `2`, the divisors of `30`
and the numbers `120m + α` of the table. -/
@[euler "E164, 162"]
theorem theorem_40_5_6 {a b : ℤ} (hab : IsCoprime a b) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ 5 * a ^ 2 + 6 * b ^ 2) :
    r = 2 ∨ r ∣ 30 ∨ r % 120 ∈ [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43,
      79] := by
  have h := rule_prime_pq (P := 5) (Q := 6) 
    (S := [1, 13, 49, 37, 17, 101, 113, 29, 11, 23, 59, 47, 67, 31, 43,
      79]) (by norm_num) (by admits) hab r hr hd
  simpa only [show (((5 : ℤ) * 6).natAbs) = 30 by norm_num] using h

/-! ### The Consectaria of Annotationes 11 and 12 (p. 168) -/

/-- If `M ∣ zz − A` with `z` prime to `M`, then `J(A | M) = 1`. -/
theorem jacobi_of_sq {A z : ℤ} {M : ℕ} (hd : (M : ℤ) ∣ z ^ 2 - A) (hz : IsCoprime z M) :
    J(A | M) = 1 := by
  have h : A % M = z ^ 2 % M := Int.modEq_iff_dvd.2 hd
  rw [jacobiSym.mod_left, h, ← jacobiSym.mod_left]
  exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hz)

/-- `J(−2a | 2ab − 1) = −1` when `b = 4m + 3`. -/
theorem jacobi_11 {a b : ℕ} (ha : 0 < a) (hb : b % 4 = 3) :
    J(-(2 * a : ℤ) | 2 * a * b - 1) = -1 := by
  have hM : (2 * a * b - 1) % (4 * (-(2 * a : ℤ)).natAbs) = 6 * a - 1 := by
    have : (-(2 * a : ℤ)).natAbs = 2 * a := by omega
    rw [this]
    obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 3 := ⟨b / 4, by omega⟩
    have : 2 * a * (4 * k + 3) - 1 = (6 * a - 1) + 4 * (2 * a) * k := by
      rw [show 2 * a * (4 * k + 3) = 8 * a * k + 6 * a by ring]; ring_nf; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hodd : Odd (2 * a * b - 1) := by
    have : 0 < 2 * a * b := Nat.mul_pos (by omega) (by omega)
    have e : 2 * a * b = 2 * (a * b) := by ring
    rw [Nat.odd_iff]; omega
  have hodd' : Odd (6 * a - 1) := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right _ hodd, hM]
  have h3 : J((-3 : ℤ) | 6 * a - 1) = -1 := by
    rw [jacobiSym.mod_right _ hodd']
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (6 * (k + k) - 1) % (4 * (-3 : ℤ).natAbs) = 11 by norm_num; omega]; norm_num
    · rw [show (6 * (2 * k + 1) - 1) % (4 * (-3 : ℤ).natAbs) = 5 by norm_num; omega]; norm_num
  have h6 : J((-(2 * a : ℤ)) * (-3) | 6 * a - 1) = 1 := by
    rw [jacobiSym.mod_left, show ((6 * a - 1 : ℕ) : ℤ) = 6 * a - 1 by omega,
      show (-(2 * a : ℤ)) * (-3) % (6 * a - 1) = 1 % (6 * a - 1) from
        Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩,
      show (6 * a - 1 : ℤ) = ((6 * a - 1 : ℕ) : ℤ) by omega, ← jacobiSym.mod_left,
      jacobiSym.one_left]
  rw [jacobiSym.mul_left, h3] at h6
  linarith

/-- **Consectarium of Annotatio 11, p. 168**: no number `2abc − b − c` is a square when `b` or `c`
is `4n − 1`. -/
@[euler "E164, 168"]
theorem consectarium_11 {a b c : ℕ} (ha : 0 < a) (hbc : b % 4 = 3 ∨ c % 4 = 3) (y : ℤ) :
    (2 * a * b * c - b - c : ℤ) ≠ y ^ 2 := by
  wlog hb : b % 4 = 3 generalizing b c
  · have hc : c % 4 = 3 := by omega
    intro h
    exact this (b := c) (c := b) (Or.inl hc) hc (by linear_combination h)
  intro h
  have hb0 : 0 < b := by omega
  have hM : ((2 * a * b - 1 : ℕ) : ℤ) = 2 * a * b - 1 := by
    have : 1 ≤ 2 * a * b := Nat.mul_pos (by omega) hb0
    push_cast [this]; ring
  have key : (2 * a * b - 1 : ℤ) * (2 * a * c - 1) = 2 * a * y ^ 2 + 1 := by
    linear_combination 2 * a * h
  have hd : ((2 * a * b - 1 : ℕ) : ℤ) ∣ (2 * a * y) ^ 2 - (-(2 * a : ℤ)) :=
    ⟨2 * a * (2 * a * c - 1), by rw [hM]; linear_combination (-2 * a) * key⟩
  have hz : IsCoprime (2 * a * y) ((2 * a * b - 1 : ℕ) : ℤ) :=
    ⟨-y, 2 * a * c - 1, by rw [hM]; linear_combination key⟩
  have := jacobi_of_sq hd hz
  rw [jacobi_11 ha hb] at this
  norm_num at this

/-- `J(2a | 2ab + 1) = −1` when `a` is odd and `b` is `4m + 1` or `4m + 2`. -/
theorem jacobi_12 {a b : ℕ} (ha : a % 2 = 1) (hb : b % 4 = 1 ∨ b % 4 = 2) :
    J((2 * a : ℤ) | 2 * a * b + 1) = -1 := by
  have hodd : Odd (2 * a * b + 1) := by
    have e : 2 * a * b = 2 * (a * b) := by ring
    rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right _ hodd, show (2 * a : ℤ).natAbs = 2 * a by omega]
  rcases hb with hb | hb
  · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 1 := ⟨b / 4, by omega⟩
    have e : 2 * a * (4 * k + 1) + 1 = (2 * a + 1) + 4 * (2 * a) * k := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ho : Odd (2 * a + 1) := by rw [Nat.odd_iff]; omega
    rw [jacobiSym.mod_left, show ((2 * a + 1 : ℕ) : ℤ) = 2 * a + 1 by push_cast; ring,
      show (2 * a : ℤ) % (2 * a + 1) = -1 % (2 * a + 1) from Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩,
      show (2 * a + 1 : ℤ) = ((2 * a + 1 : ℕ) : ℤ) by push_cast; ring, ← jacobiSym.mod_left,
      jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 2 := ⟨b / 4, by omega⟩
    have e : 2 * a * (4 * k + 2) + 1 = (4 * a + 1) + 4 * (2 * a) * k := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ho : Odd (4 * a + 1) := by rw [Nat.odd_iff]; omega
    have h4 : J((2 * a : ℤ) * 2 | 4 * a + 1) = 1 := by
      rw [jacobiSym.mod_left, show ((4 * a + 1 : ℕ) : ℤ) = 4 * a + 1 by push_cast; ring,
        show (2 * a : ℤ) * 2 % (4 * a + 1) = -1 % (4 * a + 1) from
          Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩,
        show (4 * a + 1 : ℤ) = ((4 * a + 1 : ℕ) : ℤ) by push_cast; ring, ← jacobiSym.mod_left,
        jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four (by omega)]
    have h2 : J((2 : ℤ) | 4 * a + 1) = -1 := by
      rw [jacobiSym.mod_right _ ho, show (4 * a + 1) % (4 * (2 : ℤ).natAbs) = 5 by norm_num; omega]
      norm_num
    rw [jacobiSym.mul_left, h2] at h4
    linarith

/-- **Consectarium of Annotatio 12, p. 168**: no number `2abc − b + c` is a square when `a` is odd
and `b` is `4n + 1` or `4n + 2`. -/
@[euler "E164, 168"]
theorem consectarium_12 {a b : ℕ} (ha : a % 2 = 1) (hb : b % 4 = 1 ∨ b % 4 = 2) (c y : ℤ) :
    (2 * a * b * c - b + c : ℤ) ≠ y ^ 2 := by
  intro h
  have hM : ((2 * a * b + 1 : ℕ) : ℤ) = 2 * a * b + 1 := by push_cast; ring
  have key : (2 * a * b + 1 : ℤ) * (2 * a * c - 1) = 2 * a * y ^ 2 - 1 := by
    linear_combination 2 * a * h
  have hd : ((2 * a * b + 1 : ℕ) : ℤ) ∣ (2 * a * y) ^ 2 - (2 * a : ℤ) :=
    ⟨2 * a * (2 * a * c - 1), by rw [hM]; linear_combination (-2 * a) * key⟩
  have hz : IsCoprime (2 * a * y) ((2 * a * b + 1 : ℕ) : ℤ) :=
    ⟨y, -(2 * a * c - 1), by rw [hM]; linear_combination -key⟩
  have := jacobi_of_sq hd hz
  rw [jacobi_12 ha hb] at this
  norm_num at this

/-- **Theorem 42, p. 169**, « infinitis modis »: a prime `8m ± 1` is `aa − 2bb` with `a` as large as
one likes, by `(a, b) ↦ (3a + 4b, 2a + 3b)`. -/
@[euler "E164, 169"]
theorem theorem_42_infinite {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 7) (n : ℕ) :
    ∃ a b : ℤ, n ≤ a ∧ 0 ≤ b ∧ a ^ 2 - 2 * b ^ 2 = p := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  induction n with
  | zero =>
    obtain ⟨a, b, hab⟩ := theorem_42_form hp h
    exact ⟨|a|, |b|, by simp, abs_nonneg b, by rw [sq_abs, sq_abs]; exact hab⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    have ha1 : 1 ≤ a := by
      by_contra hc; push Not at hc
      have : a = 0 := by omega
      subst this; nlinarith [sq_nonneg b]
    exact ⟨3 * a + 4 * b, 2 * a + 3 * b, by push_cast; linarith, by linarith,
      by linear_combination hab⟩

/-- **Theorem 43, p. 169**, « infinitis modis »: a prime `12m ± 1` is `aa − 3bb` or `3aa − bb`
with `a` as large as one likes, by `(a, b) ↦ (2a + 3b, a + 2b)` or `(2a + b, 3a + 2b)`. -/
@[euler "E164, 169"]
theorem theorem_43_infinite {p : ℕ} (hp : p.Prime) (h : p % 12 = 1 ∨ p % 12 = 11) (n : ℕ) :
    (∃ a b : ℤ, n ≤ a ∧ 0 ≤ b ∧ a ^ 2 - 3 * b ^ 2 = p) ∨
      ∃ a b : ℤ, n ≤ a ∧ 0 ≤ b ∧ 3 * a ^ 2 - b ^ 2 = p := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rcases theorem_43_form hp h with ⟨a₀, b₀, h₀⟩ | ⟨a₀, b₀, h₀⟩
  · left
    induction n with
    | zero => exact ⟨|a₀|, |b₀|, by simp, abs_nonneg _, by rw [sq_abs, sq_abs]; exact h₀⟩
    | succ n ih =>
      obtain ⟨a, b, ha, hb, hab⟩ := ih
      have ha1 : 1 ≤ a := by
        by_contra hc; push Not at hc
        have : a = 0 := by omega
        subst this; nlinarith [sq_nonneg b]
      exact ⟨2 * a + 3 * b, a + 2 * b, by push_cast; linarith, by linarith,
        by linear_combination hab⟩
  · right
    induction n with
    | zero => exact ⟨|a₀|, |b₀|, by simp, abs_nonneg _, by rw [sq_abs, sq_abs]; exact h₀⟩
    | succ n ih =>
      obtain ⟨a, b, ha, hb, hab⟩ := ih
      have ha1 : 1 ≤ a := by
        by_contra hc; push Not at hc
        have : a = 0 := by omega
        subst this; nlinarith [sq_nonneg b]
      exact ⟨2 * a + b, 3 * a + 2 * b, by push_cast; linarith, by linarith,
        by linear_combination hab⟩

/-! ### Annotatio 9 (pp. 166–167) -/

/-- **Annotatio 9, p. 166**: for a prime `x = 4u + 1` not dividing `N`, `+x` is among the values
of `α` (that is, `J(−N | x) = 1`) when `N` is a square modulo `x`, and `−x` otherwise; for a prime
`x = 4u − 1`, the other way round. -/
@[euler "E164, 166"]
theorem annotatio_9 {x : ℕ} (hx : x.Prime) (h2 : x ≠ 2) {N : ℤ} (hN : ¬ (x : ℤ) ∣ N) :
    J(-N | x) = 1 ↔
      (x % 4 = 1 ∧ IsSquare (N : ZMod x)) ∨ (x % 4 = 3 ∧ ¬ IsSquare (N : ZMod x)) := by
  have := Fact.mk hx
  have ho : Odd x := hx.odd_of_ne_two h2
  have hN' : (N : ZMod x) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [show -N = -1 * N by ring, jacobiSym.mul_left, jacobiSym.at_neg_one ho,
    ← jacobiSym.legendreSym.to_jacobiSym]
  have h4 : x % 4 = 1 ∨ x % 4 = 3 := by have := Nat.odd_iff.1 ho; omega
  have e1 := legendreSym.eq_one_iff x hN'
  have e2 := legendreSym.eq_neg_one_iff x (a := N)
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    rcases legendreSym.eq_one_or_neg_one x hN' with hl | hl
    · simp [hl, h4, e1.1 hl]
    · simp [hl, h4, e2.1 hl]
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    rcases legendreSym.eq_one_or_neg_one x hN' with hl | hl
    · simp [hl, h4, e1.1 hl]
    · simp [hl, h4, e2.1 hl]

/-- **Annotatio 9, the table, p. 166**: which of `+x`, `−x` is a value of `α`
(`J(−N | x) = ±1`) for `x = 3, 5, 7, 11`, by the residue of `N` modulo `x`, as the table has it,
the figures that the scan loses included. -/
@[euler "E164, 166"]
theorem annotatio_9_table :
    (∀ N : ℤ, N % 3 = 2 → J(-N | 3) = 1) ∧
    (∀ N : ℤ, N % 3 = 1 → J(-N | 3) = -1) ∧
    (∀ N : ℤ, N % 5 = 1 ∨ N % 5 = 4 → J(-N | 5) = 1) ∧
    (∀ N : ℤ, N % 5 = 2 ∨ N % 5 = 3 → J(-N | 5) = -1) ∧
    (∀ N : ℤ, N % 7 = 3 ∨ N % 7 = 5 ∨ N % 7 = 6 → J(-N | 7) = 1) ∧
    (∀ N : ℤ, N % 7 = 1 ∨ N % 7 = 2 ∨ N % 7 = 4 → J(-N | 7) = -1) ∧
    (∀ N : ℤ, N % 11 = 2 ∨ N % 11 = 6 ∨ N % 11 = 7 ∨ N % 11 = 8 ∨ N % 11 = 10 → J(-N | 11) = 1) ∧
    (∀ N : ℤ, N % 11 = 1 ∨ N % 11 = 3 ∨ N % 11 = 4 ∨ N % 11 = 5 ∨ N % 11 = 9 →
      J(-N | 11) = -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((3 : ℕ) : ℤ)) = m
    obtain rfl : m = 1 := by push_cast at hm; omega
    norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((3 : ℕ) : ℤ)) = m
    obtain rfl : m = 2 := by push_cast at hm; omega
    norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((5 : ℕ) : ℤ)) = m
    obtain rfl | rfl : m = 4 ∨ m = 1 := by push_cast at hm; omega
    all_goals norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((5 : ℕ) : ℤ)) = m
    obtain rfl | rfl : m = 3 ∨ m = 2 := by push_cast at hm; omega
    all_goals norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((7 : ℕ) : ℤ)) = m
    obtain rfl | rfl | rfl : m = 4 ∨ m = 2 ∨ m = 1 := by push_cast at hm; omega
    all_goals norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((7 : ℕ) : ℤ)) = m
    obtain rfl | rfl | rfl : m = 6 ∨ m = 5 ∨ m = 3 := by push_cast at hm; omega
    all_goals norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((11 : ℕ) : ℤ)) = m
    obtain rfl | rfl | rfl | rfl | rfl : m = 9 ∨ m = 5 ∨ m = 4 ∨ m = 3 ∨ m = 1 :=
      by push_cast at hm; omega
    all_goals norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    generalize hm : (-N) % (((11 : ℕ) : ℤ)) = m
    obtain rfl | rfl | rfl | rfl | rfl : m = 10 ∨ m = 8 ∨ m = 7 ∨ m = 6 ∨ m = 2 :=
      by push_cast at hm; omega
    all_goals norm_num

/-! ### The values of `α` (Annotationes 3–8, 10–20) -/

/-- The rule behind the Annotationes: if `xy ≡ zxx` modulo `4|a|`, with `x`, `y` odd and `x` prime
to `a`, then `J(a | x) J(a | y) = J(a | z)`. -/
theorem mul_sq {a : ℤ} {x y z : ℕ} (hx : Odd x) (hy : Odd y) (hc : a.gcd x = 1)
    (h : x * y ≡ z * x ^ 2 [MOD 4 * a.natAbs]) : J(a | x) * J(a | y) = J(a | z) := by
  have hxy : Odd (x * y) := hx.mul hy
  have hzx : Odd (z * x ^ 2) := by
    have h2 := (Nat.ModEq.of_dvd (show 2 ∣ 4 * a.natAbs from ⟨2 * a.natAbs, by ring⟩) h)
    rw [Nat.odd_iff] at hxy ⊢; rw [← h2]; exact hxy
  have hz : Odd z := (Nat.odd_mul.1 hzx).1
  rw [← jacobiSym.mul_right' a hx.pos.ne' hy.pos.ne', jacobiSym.mod_right a hxy,
    show x * y % (4 * a.natAbs) = z * x ^ 2 % (4 * a.natAbs) from h,
    ← jacobiSym.mod_right a hzx, jacobiSym.mul_right' a hz.pos.ne' (pow_pos hx.pos 2).ne',
    jacobiSym.pow_right, jacobiSym.sq_one hc, mul_one]

/-- Reflection: `J(a | x) J(a | 4|a| − x) = J(a | 4|a| − 1)`. -/
theorem mul_reflect {a : ℤ} {x : ℕ} (hx : Odd x) (hc : a.gcd x = 1) (hlt : x < 4 * a.natAbs) :
    J(a | x) * J(a | 4 * a.natAbs - x) = J(a | 4 * a.natAbs - 1) := by
  have ho : x % 2 = 1 := Nat.odd_iff.1 hx
  refine mul_sq hx (Nat.odd_iff.2 (by omega)) hc ?_
  rw [← Int.natCast_modEq_iff]
  push_cast [Nat.cast_sub hlt.le, Nat.cast_sub (show 1 ≤ 4 * a.natAbs by omega)]
  exact Int.modEq_iff_dvd.2 ⟨x ^ 2 - x, by ring⟩

/-- Shift by half the period: `J(a | x) J(a | 2|a| + x) = J(a | 2|a| + 1)`. -/
theorem mul_shift {a : ℤ} {x : ℕ} (hx : Odd x) (hc : a.gcd x = 1) :
    J(a | x) * J(a | 2 * a.natAbs + x) = J(a | 2 * a.natAbs + 1) := by
  have ho : x % 2 = 1 := Nat.odd_iff.1 hx
  refine mul_sq hx (Nat.odd_iff.2 (by omega)) hc ?_
  generalize a.natAbs = n
  rw [← Int.natCast_modEq_iff]
  obtain ⟨k, rfl⟩ := hx
  push_cast
  exact Int.modEq_iff_dvd.2 ⟨k * (2 * k + 1), by ring⟩

/-- `J(−N | 4N − 1) = −1`. -/
theorem jacobi_four_neg {N : ℕ} (hN : 0 < N) : J(-(N : ℤ) | 4 * N - 1) = -1 := by
  simpa using jacobi_neg hN one_pos

/-- `J(N | 4N − 1) = 1`. -/
theorem jacobi_four_pos {N : ℕ} (hN : 0 < N) : J((N : ℤ) | 4 * N - 1) = 1 := by
  have ho : Odd (4 * N - 1) := Nat.odd_iff.2 (by omega)
  have := jacobiSym.neg (-(N : ℤ)) ho
  rw [neg_neg, jacobi_four_neg hN, ZMod.χ₄_nat_three_mod_four (by omega)] at this
  rw [this]; norm_num

/-- `J(N | 2N + 1)` is `1` for `N = 4n + 1`. -/
theorem jacobi_two_one {N : ℕ} (h : N % 4 = 1) : J((N : ℤ) | 2 * N + 1) = 1 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.2 (by omega)),
    jacobiSym.mod_left, show ((2 * N + 1 : ℕ) : ℤ) % (N : ℤ) = 1 % (N : ℤ) from
      Int.modEq_iff_dvd.mpr ⟨-2, by push_cast; ring⟩, ← jacobiSym.mod_left, jacobiSym.one_left]

/-- `J(N | 2N + 1)` is `−1` for `N = 4n − 1`. -/
theorem jacobi_two_three {N : ℕ} (h : N % 4 = 3) : J((N : ℤ) | 2 * N + 1) = -1 := by
  rw [jacobiSym.quadratic_reciprocity_three_mod_four h (by omega),
    jacobiSym.mod_left, show ((2 * N + 1 : ℕ) : ℤ) % (N : ℤ) = 1 % (N : ℤ) from
      Int.modEq_iff_dvd.mpr ⟨-2, by push_cast; ring⟩, ← jacobiSym.mod_left, jacobiSym.one_left]

/-- `J(N | 2N + 1)` is `−1` for `N = 4n + 2`. -/
theorem jacobi_two_two {N : ℕ} (h : N % 4 = 2) : J((N : ℤ) | 2 * N + 1) = -1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
  have hM : Odd M := Nat.odd_iff.2 (by omega)
  have h41 : (4 * M + 1) % 4 = 1 := by omega
  rw [show 2 * (2 * M) + 1 = 4 * M + 1 by ring,
    show ((2 * M : ℕ) : ℤ) = 2 * (M : ℤ) by push_cast; ring, jacobiSym.mul_left,
    jacobiSym.quadratic_reciprocity_one_mod_four' hM h41,
    jacobiSym.mod_left ((4 * M + 1 : ℕ) : ℤ) M,
    show ((4 * M + 1 : ℕ) : ℤ) % (M : ℤ) = 1 % (M : ℤ) from
      Int.modEq_iff_dvd.mpr ⟨-4, by push_cast; ring⟩, ← jacobiSym.mod_left, jacobiSym.one_left,
    mul_one, jacobiSym.mod_right _ (Nat.odd_iff.2 (by omega))]
  have : (4 * M + 1) % (4 * (2 : ℤ).natAbs) = 5 := by norm_num; omega
  rw [this]; norm_num

/-- From `u v = s` with `u = ±1`, `v = s u`. -/
theorem of_mul {u v s : ℤ} (hu : u = 1 ∨ u = -1) (h : u * v = s) : v = s * u := by
  rcases hu with rfl | rfl <;> linarith

/-- Coprimality, for the symbol of `−N`. -/
theorem gcd_neg_nat {N x : ℕ} (hc : Nat.Coprime N x) : (-(N : ℤ)).gcd x = 1 := by
  unfold Int.gcd; simpa using hc

/-- Coprimality, for the symbol of `N`. -/
theorem gcd_nat {N x : ℕ} (hc : Nat.Coprime N x) : (N : ℤ).gcd x = 1 := by exact_mod_cast hc

/-- **Annotationes 3 and 5, pp. 163–164**: of `x` and `4N − x`, exactly one is a value of `α`
for `aa + Nbb`. -/
@[euler "E164, 164"]
theorem annotatio_5 {N : ℕ} (hN : 0 < N) {x : ℕ} (hx : Odd x) (hc : Nat.Coprime N x)
    (hlt : x < 4 * N) : J(-(N : ℤ) | 4 * N - x) = -J(-(N : ℤ) | x) := by
  have hg := gcd_neg_nat hc
  have h := mul_reflect hx hg (by simpa using hlt)
  simp only [Int.natAbs_neg, Int.natAbs_natCast, jacobi_four_neg hN] at h
  rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h]; ring

/-- **Annotatio 13, p. 174**: for `aa − Nbb`, `x` and `4N − x` are values of `α` together. -/
@[euler "E164, 174"]
theorem annotatio_13 {N : ℕ} (hN : 0 < N) {x : ℕ} (hx : Odd x) (hc : Nat.Coprime N x)
    (hlt : x < 4 * N) : J((N : ℤ) | 4 * N - x) = J((N : ℤ) | x) := by
  have hg := gcd_nat hc
  have h := mul_reflect hx hg (by simpa using hlt)
  simp only [Int.natAbs_natCast, jacobi_four_pos hN] at h
  rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h]; ring

/-- `J(−N | 2N + 1)`: `1` for `N = 4n − 1`, `−1` for `N = 4n + 1` or `4n + 2`. -/
theorem jacobi_two_neg {N : ℕ} (h : N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) :
    J(-(N : ℤ) | 2 * N + 1) = if N % 4 = 3 then 1 else -1 := by
  rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega))]
  rcases h with h | h | h
  · rw [jacobi_two_one h, ZMod.χ₄_nat_three_mod_four (by omega)]; simp [h]
  · rw [jacobi_two_two h, ZMod.χ₄_nat_one_mod_four (by omega)]; simp [h]
  · rw [jacobi_two_three h, ZMod.χ₄_nat_three_mod_four (by omega)]; simp [h]

/-- **Annotatio 11, p. 167**: for `N = 4n − 1`, `x` and `2N + x` are values of `α` for `aa + Nbb`
together. -/
@[euler "E164, 167"]
theorem annotatio_11 {N : ℕ} (h : N % 4 = 3) {x : ℕ} (hx : Odd x) (hc : Nat.Coprime N x) :
    J(-(N : ℤ) | 2 * N + x) = J(-(N : ℤ) | x) := by
  have hg := gcd_neg_nat hc
  have h' := mul_shift hx hg
  simp only [Int.natAbs_neg, Int.natAbs_natCast, jacobi_two_neg (Or.inr (Or.inr h)), h,
    ↓reduceIte] at h'
  rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h']; ring

/-- **Annotatio 12, p. 168**: for `N = 4n + 1` or `4n + 2`, of `x` and `2N + x` exactly one is a
value of `α` for `aa + Nbb`. -/
@[euler "E164, 168"]
theorem annotatio_12 {N : ℕ} (h : N % 4 = 1 ∨ N % 4 = 2) {x : ℕ} (hx : Odd x)
    (hc : Nat.Coprime N x) : J(-(N : ℤ) | 2 * N + x) = -J(-(N : ℤ) | x) := by
  have hg := gcd_neg_nat hc
  have h' := mul_shift hx hg
  have h3 : N % 4 ≠ 3 := by omega
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at h'
  rw [jacobi_two_neg (by omega)] at h'
  simp only [h3, ↓reduceIte] at h'
  rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h']; ring

/-- **Annotatio 19, p. 177**: for `N = 4n + 1`, `x` and `2N + x` are values of `α` for `aa − Nbb`
together. -/
@[euler "E164, 177"]
theorem annotatio_19 {N : ℕ} (h : N % 4 = 1) {x : ℕ} (hx : Odd x) (hc : Nat.Coprime N x) :
    J((N : ℤ) | 2 * N + x) = J((N : ℤ) | x) := by
  have hg := gcd_nat hc
  have h' := mul_shift hx hg
  simp only [Int.natAbs_natCast, jacobi_two_one h] at h'
  rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h']; ring

/-- **Annotatio 20, p. 178**: for `N = 4n + 2` or `4n − 1`, of `x` and `2N + x` exactly one is a
value of `α` for `aa − Nbb`. -/
@[euler "E164, 178"]
theorem annotatio_20 {N : ℕ} (h : N % 4 = 2 ∨ N % 4 = 3) {x : ℕ} (hx : Odd x)
    (hc : Nat.Coprime N x) : J((N : ℤ) | 2 * N + x) = -J((N : ℤ) | x) := by
  have hg := gcd_nat hc
  have h' := mul_shift hx hg
  simp only [Int.natAbs_natCast] at h'
  rcases h with h | h
  · rw [jacobi_two_two h] at h'
    rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h']; ring
  · rw [jacobi_two_three h] at h'
    rw [of_mul (jacobiSym.eq_one_or_neg_one hg) h']; ring

/-- **Annotationes 4 and 7, pp. 164–165**: `1`, every odd square `tt` with `t` prime to `N`, and
every odd `aa + N` with `a` prime to `N`, are values of `α` for `aa + Nbb`. -/
@[euler "E164, 165"]
theorem annotatio_7 (N : ℕ) {t a : ℕ} (ht : Nat.Coprime N t) (ha : Nat.Coprime a N)
    (hodd : Odd (a ^ 2 + N)) :
    J(-(N : ℤ) | 1) = 1 ∧ J(-(N : ℤ) | t ^ 2) = 1 ∧ J(-(N : ℤ) | a ^ 2 + N) = 1 := by
  refine ⟨jacobiSym.one_right _, by rw [jacobiSym.pow_right, jacobiSym.sq_one (gcd_neg_nat ht)],
    ?_⟩
  have hc : IsCoprime (a : ℤ) N := Nat.isCoprime_iff_coprime.2 ha
  have := jacobi_divisor (N := N) (isCoprime_one_right (x := (a : ℤ))) (a ^ 2 + N) hodd
    (by push_cast; simpa using (hc.pow_left (m := 2)).add_mul_right_left 1)
    ⟨1, by push_cast; ring⟩
  exact this

/-- **Annotatio 16, pp. 175–176**: every square `tt` with `t` prime to `N`, and every odd `aa − N`
or `N − aa` with `a` prime to `N`, are values of `α` for `aa − Nbb`. -/
@[euler "E164, 175"]
theorem annotatio_16 (N : ℕ) {t a : ℕ} (ht : Nat.Coprime N t) (ha : Nat.Coprime a N)
    (hodd : Odd ((a : ℤ) ^ 2 - N).natAbs) :
    J((N : ℤ) | t ^ 2) = 1 ∧ J((N : ℤ) | ((a : ℤ) ^ 2 - N).natAbs) = 1 := by
  refine ⟨by rw [jacobiSym.pow_right, jacobiSym.sq_one (gcd_nat ht)], ?_⟩
  have hc : IsCoprime ((a : ℤ) ^ 2 - N) (-(N : ℤ)) := by
    have : IsCoprime (a : ℤ) (-(N : ℤ)) := (Nat.isCoprime_iff_coprime.2 ha).neg_right
    simpa [sub_eq_add_neg] using (this.pow_left (m := 2)).add_mul_right_left 1
  have := jacobi_divisor (N := -(N : ℤ)) (isCoprime_one_right (x := (a : ℤ))) _ hodd
    (by rw [Int.isCoprime_iff_gcd_eq_one] at hc ⊢; simpa [Int.gcd, Int.natAbs_abs] using hc)
    (Int.natAbs_dvd.2 ⟨1, by ring⟩)
  simpa using this

/-- **Annotationes 8 and 16, pp. 165–166, 176**: products of powers of values of `α`, reduced
modulo `4N`, are values of `α` (for either sign of `N`). -/
@[euler "E164, 166"]
theorem annotatio_8 (a : ℤ) {x y : ℕ} (hx : Odd x) (hy : Odd y) (h1 : J(a | x) = 1)
    (h2 : J(a | y) = 1) (μ ν : ℕ) : J(a | x ^ μ * y ^ ν % (4 * a.natAbs)) = 1 := by
  rw [← jacobiSym.mod_right a ((hx.pow).mul hy.pow), jacobiSym.mul_right' a
    (pow_ne_zero _ hx.pos.ne') (pow_ne_zero _ hy.pos.ne'), jacobiSym.pow_right,
    jacobiSym.pow_right, h1, h2, one_pow, one_pow, one_mul]

/-- **Annotatio 10, p. 167**: no number `4Nm − tt`, with `t` prime to `N`, divides any `aa + Nbb`
with `a`, `b` prime to each other; its symbol is `−1`. -/
@[euler "E164, 167"]
theorem annotatio_10 {N : ℕ} (hN : 0 < N) {t m : ℕ} (ht : Nat.Coprime N t) (hto : Odd t)
    (hlt : t ^ 2 < 4 * N * m) : J(-(N : ℤ) | 4 * N * m - t ^ 2) = -1 := by
  have hg : (-(N : ℤ)).gcd (t ^ 2) = 1 := gcd_neg_nat (Nat.Coprime.pow_right 2 ht)
  have ho : (t ^ 2) % 2 = 1 := Nat.odd_iff.1 hto.pow
  have e : 4 * N * m = 4 * (N * m) := by ring
  have hm : t ^ 2 * (4 * N * m - t ^ 2) ≡ (4 * N - 1) * (t ^ 2) ^ 2
      [MOD 4 * (-(N : ℤ)).natAbs] := by
    rw [← Int.natCast_modEq_iff]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    push_cast [Nat.cast_sub hlt.le, Nat.cast_sub (show 1 ≤ 4 * N by omega)]
    exact Int.modEq_iff_dvd.2 ⟨t ^ 4 - m * t ^ 2, by ring⟩
  have h := mul_sq hto.pow (Nat.odd_iff.2 (by omega)) hg hm
  rw [jacobiSym.pow_right, jacobiSym.sq_one (gcd_neg_nat ht), one_mul, jacobi_four_neg hN] at h
  exact h

/-- **Annotationes 17 and 18, pp. 176–177**: for an odd prime `p` not dividing `N`, `p` is a value
of `α` for `aa − Nbb` exactly when `N` is a square modulo `p`. -/
@[euler "E164, 177"]
theorem annotatio_18 {p : ℕ} (hp : p.Prime) {N : ℤ} (hN : ¬ (p : ℤ) ∣ N) :
    J(N | p) = 1 ↔ IsSquare (N : ZMod p) := by
  have := Fact.mk hp
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_iff p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])

/-- **Annotatio 17, the table, pp. 176–177**: `α = p` for `aa − Nbb`, that is `J(N | p) = 1`, for
`p = 3, 5, 7, 11, 13` and the residues of `N` modulo `p` that the table gives; `J(N | p) = −1` for
the others. Under `α ≠ 5` and `α ≠ 13` the print has `−1` for `−2`. -/
@[euler "E164, 176"]
theorem annotatio_17_table :
    (∀ N : ℤ, N % 3 = 1 → J(N | 3) = 1) ∧
    (∀ N : ℤ, N % 3 = 2 → J(N | 3) = -1) ∧
    (∀ N : ℤ, N % 5 = 1 ∨ N % 5 = 4 → J(N | 5) = 1) ∧
    (∀ N : ℤ, N % 5 = 2 ∨ N % 5 = 3 → J(N | 5) = -1) ∧
    (∀ N : ℤ, N % 7 = 1 ∨ N % 7 = 2 ∨ N % 7 = 4 → J(N | 7) = 1) ∧
    (∀ N : ℤ, N % 7 = 6 ∨ N % 7 = 5 ∨ N % 7 = 3 → J(N | 7) = -1) ∧
    (∀ N : ℤ, N % 11 = 1 ∨ N % 11 = 9 ∨ N % 11 = 3 ∨ N % 11 = 4 ∨ N % 11 = 5 → J(N | 11) = 1) ∧
    (∀ N : ℤ, N % 11 = 10 ∨ N % 11 = 2 ∨ N % 11 = 8 ∨ N % 11 = 7 ∨ N % 11 = 6 → J(N | 11) = -1) ∧
    (∀ N : ℤ, N % 13 = 1 ∨ N % 13 = 12 ∨ N % 13 = 3 ∨ N % 13 = 10 ∨ N % 13 = 4 ∨ N % 13 = 9 →
      J(N | 13) = 1) ∧
    (∀ N : ℤ, N % 13 = 2 ∨ N % 13 = 11 ∨ N % 13 = 5 ∨ N % 13 = 8 ∨ N % 13 = 6 ∨ N % 13 = 7 →
      J(N | 13) = -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rw [h]; norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rw [h]; norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h | h | h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h | h | h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h | h | h | h | h <;> rw [h] <;> norm_num
  · intro N h
    rw [jacobiSym.mod_left]
    push_cast
    rcases h with h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- The values of `α` for `aa + Nbb`: the residues `r < 4N` prime to `4N` with `J(−N | r) = 1`. -/
def alphas (N : ℕ) : Finset ℕ :=
  {r ∈ Finset.range (4 * N) | (4 * N).Coprime r ∧ J(-(N : ℤ) | r) = 1}

/-- **Annotatio 5, p. 164**: the values of `α` are half of the odd numbers below `4N` prime
to `N`. -/
@[euler "E164, 164"]
theorem annotatio_5_half {N : ℕ} (hN : 0 < N) : 2 * (alphas N).card = Nat.totient (4 * N) := by
  have key : ∀ r, r < 4 * N → (4 * N).Coprime r → 0 < r ∧
      J(-(N : ℤ) | 4 * N - r) = -J(-(N : ℤ) | r) ∧
      (J(-(N : ℤ) | r) = 1 ∨ J(-(N : ℤ) | r) = -1) := by
    intro r hr hc
    have hodd : Odd r := by
      rw [Nat.odd_iff]; by_contra h
      have : 2 ∣ Nat.gcd (4 * N) r := Nat.dvd_gcd ⟨2 * N, by ring⟩ (by omega)
      rw [hc] at this; norm_num at this
    have hcN : Nat.Coprime N r := Nat.Coprime.coprime_dvd_left (dvd_mul_left N 4) hc
    exact ⟨hodd.pos, annotatio_5 hN hodd hcN hr, jacobiSym.eq_one_or_neg_one (gcd_neg_nat hcN)⟩
  have hA : alphas N = {r ∈ Finset.range (4 * N) | (4 * N).Coprime r}.filter
      (fun r ↦ J(-(N : ℤ) | r) = 1) := by
    ext r; simp [alphas, and_assoc]
  have hs := Finset.card_filter_add_card_filter_not
    (s := {r ∈ Finset.range (4 * N) | (4 * N).Coprime r}) (fun r ↦ J(-(N : ℤ) | r) = 1)
  rw [Nat.totient_eq_card_coprime, ← hs, hA, two_mul]
  congr 1
  apply Finset.card_nbij' (fun r ↦ 4 * N - r) (fun r ↦ 4 * N - r)
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨⟨hr, hc⟩, hj⟩ := hr
    obtain ⟨h0, hs, -⟩ := key r hr hc
    exact ⟨⟨by omega, (Nat.coprime_self_sub_right hr.le).2 hc⟩, by rw [hs, hj]; norm_num⟩
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨⟨hr, hc⟩, hj⟩ := hr
    obtain ⟨h0, hs, h1⟩ := key r hr hc
    exact ⟨⟨by omega, (Nat.coprime_self_sub_right hr.le).2 hc⟩, by
      rw [hs, h1.resolve_left hj]; norm_num⟩
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    have := (key r hr.1.1 hr.1.2).1
    dsimp only
    omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    have := (key r hr.1.1 hr.1.2).1
    dsimp only
    omega

/-- For `N` odd there are `φ(N)` values of `α`. -/
theorem alphas_odd {N : ℕ} (hN : Odd N) : (alphas N).card = Nat.totient N := by
  have h := annotatio_5_half hN.pos
  rw [show 4 * N = 2 ^ 2 * N by ring,
    Nat.totient_mul (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hN)),
    show Nat.totient (2 ^ 2) = 2 by decide] at h
  omega

/-- For `N = 2M`, `M` odd, there are `2φ(M)` values of `α`. -/
theorem alphas_even {M : ℕ} (hM : Odd M) : (alphas (2 * M)).card = 2 * Nat.totient M := by
  have h := annotatio_5_half (show 0 < 2 * M by have := hM.pos; omega)
  rw [show 4 * (2 * M) = 2 ^ 3 * M by ring,
    Nat.totient_mul (Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 hM)),
    show Nat.totient (2 ^ 3) = 4 by decide] at h
  omega

/-- **Annotatio 6, pp. 164–165**: the number of values of `α`, for `p`, `q`, `r` odd primes
different from each other, is as the table gives it. -/
@[euler "E164, 165"]
theorem annotatio_6 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (alphas 1).card = 1 ∧ (alphas 2).card = 2 ∧ (alphas p).card = p - 1 ∧
      (alphas (2 * p)).card = 2 * (p - 1) ∧ (alphas (p * q)).card = (p - 1) * (q - 1) ∧
      (alphas (2 * (p * q))).card = 2 * ((p - 1) * (q - 1)) ∧
      (alphas (p * q * r)).card = (p - 1) * (q - 1) * (r - 1) ∧
      (alphas (2 * (p * q * r))).card = 2 * ((p - 1) * (q - 1) * (r - 1)) := by
  have op := hp.odd_of_ne_two hp2
  have oq := hq.odd_of_ne_two hq2
  have or := hr.odd_of_ne_two hr2
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cpqr : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr) ((Nat.coprime_primes hq hr).2 hqr)
  have tpq : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul cpq, Nat.totient_prime hp, Nat.totient_prime hq]
  have tpqr : Nat.totient (p * q * r) = (p - 1) * (q - 1) * (r - 1) := by
    rw [Nat.totient_mul cpqr, tpq, Nat.totient_prime hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alphas_odd odd_one]; rfl
  · rw [show (2 : ℕ) = 2 * 1 from rfl, alphas_even odd_one]; rfl
  · rw [alphas_odd op, Nat.totient_prime hp]
  · rw [alphas_even op, Nat.totient_prime hp]
  · rw [alphas_odd (op.mul oq), tpq]
  · rw [alphas_even (op.mul oq), tpq]
  · rw [alphas_odd ((op.mul oq).mul or), tpqr]
  · rw [alphas_even ((op.mul oq).mul or), tpqr]

/-- If `uv ≡ e` modulo `m`, then `J(u | m) J(v | m) = J(e | m)`. -/
theorem mul_left_mod {u v e : ℤ} {m : ℕ} (h : (m : ℤ) ∣ e - u * v) :
    J(u | m) * J(v | m) = J(e | m) := by
  rw [← jacobiSym.mul_left, jacobiSym.mod_left,
    show u * v % (m : ℤ) = e % m from Int.modEq_iff_dvd.2 h, ← jacobiSym.mod_left]

/-- `J(−2a | 2ab + 1) = −1` when `a` is odd and `b` is `4m + 2` or `4m + 3`. -/
theorem jacobi_20p {a b : ℕ} (ha : a % 2 = 1) (hb : b % 4 = 2 ∨ b % 4 = 3) :
    J(-(2 * a : ℤ) | 2 * a * b + 1) = -1 := by
  have hodd : Odd (2 * a * b + 1) := by
    have e : 2 * a * b = 2 * (a * b) := by ring
    rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right _ hodd, show (-(2 * a : ℤ)).natAbs = 2 * a by omega]
  rcases hb with hb | hb
  · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 2 := ⟨b / 4, by omega⟩
    rw [show 2 * a * (4 * k + 2) + 1 = (4 * a + 1) + 4 * (2 * a) * k by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ho : Odd (4 * a + 1) := by rw [Nat.odd_iff]; omega
    have h1 := mul_left_mod (u := -(2 * a : ℤ)) (v := -2) (e := -1) (m := 4 * a + 1)
      ⟨-1, by push_cast; ring⟩
    have h2 : J((-2 : ℤ) | 4 * a + 1) = -1 := by
      rw [jacobiSym.mod_right _ ho,
        show (4 * a + 1) % (4 * (-2 : ℤ).natAbs) = 5 by norm_num; omega]
      norm_num
    rw [h2, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four (by omega)] at h1
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 3 := ⟨b / 4, by omega⟩
    rw [show 2 * a * (4 * k + 3) + 1 = (6 * a + 1) + 4 * (2 * a) * k by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ho : Odd (6 * a + 1) := by rw [Nat.odd_iff]; omega
    have h1 := mul_left_mod (u := -(2 * a : ℤ)) (v := -3) (e := -1) (m := 6 * a + 1)
      ⟨-1, by push_cast; ring⟩
    have h2 : J((-3 : ℤ) | 6 * a + 1) = 1 := by
      rw [jacobiSym.mod_right _ ho,
        show (6 * a + 1) % (4 * (-3 : ℤ).natAbs) = 7 by norm_num; omega]
      norm_num
    rw [h2, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four (by omega)] at h1
    linarith

/-- `J(2a | 2ab − 1) = −1` when `a` is odd and `b` is `4m + 2` or `4m + 3`. -/
theorem jacobi_20m {a b : ℕ} (ha : a % 2 = 1) (hb : b % 4 = 2 ∨ b % 4 = 3) :
    J((2 * a : ℤ) | 2 * a * b - 1) = -1 := by
  have hab : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hodd : Odd (2 * a * b - 1) := by
    have e : 2 * a * b = 2 * (a * b) := by ring
    rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right _ hodd, show (2 * a : ℤ).natAbs = 2 * a by omega]
  rcases hb with hb | hb
  · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 2 := ⟨b / 4, by omega⟩
    rw [show 2 * a * (4 * k + 2) - 1 = (4 * a - 1) + 4 * (2 * a) * k by
        have : 1 ≤ a := by omega
        zify [this, show 1 ≤ 2 * a * (4 * k + 2) by nlinarith, show 1 ≤ 4 * a by omega]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ho : Odd (4 * a - 1) := by rw [Nat.odd_iff]; omega
    have h1 := mul_left_mod (u := (2 * a : ℤ)) (v := 2) (e := 1) (m := 4 * a - 1)
      ⟨-1, by push_cast [show 1 ≤ 4 * a by omega]; ring⟩
    have h2 : J((2 : ℤ) | 4 * a - 1) = -1 := by
      rw [jacobiSym.mod_right _ ho,
        show (4 * a - 1) % (4 * (2 : ℤ).natAbs) = 3 by norm_num; omega]
      norm_num
    rw [h2, jacobiSym.one_left] at h1
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 3 := ⟨b / 4, by omega⟩
    rw [show 2 * a * (4 * k + 3) - 1 = (6 * a - 1) + 4 * (2 * a) * k by
        have : 1 ≤ a := by omega
        zify [this, show 1 ≤ 2 * a * (4 * k + 3) by nlinarith, show 1 ≤ 6 * a by omega]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ho : Odd (6 * a - 1) := by rw [Nat.odd_iff]; omega
    have h1 := mul_left_mod (u := (2 * a : ℤ)) (v := 3) (e := 1) (m := 6 * a - 1)
      ⟨-1, by push_cast [show 1 ≤ 6 * a by omega]; ring⟩
    have h2 : J((3 : ℤ) | 6 * a - 1) = -1 := by
      rw [jacobiSym.mod_right _ ho,
        show (6 * a - 1) % (4 * (3 : ℤ).natAbs) = 5 by norm_num; omega]
      norm_num
    rw [h2, jacobiSym.one_left] at h1
    linarith

/-- **Consectarium of Annotatio 20, p. 178**: no number `2abc ± c + b` is a square when `a` is odd
and `b` is `4n + 2` or `4n − 1`, for any `c`. -/
@[euler "E164, 178"]
theorem consectarium_20 {a b : ℕ} (ha : a % 2 = 1) (hb : b % 4 = 2 ∨ b % 4 = 3) (c y : ℤ) :
    (2 * a * b * c + c + b : ℤ) ≠ y ^ 2 ∧ (2 * a * b * c - c + b : ℤ) ≠ y ^ 2 := by
  constructor
  · intro h
    have hM : ((2 * a * b + 1 : ℕ) : ℤ) = 2 * a * b + 1 := by push_cast; ring
    have key : (2 * a * b + 1 : ℤ) * (2 * a * c + 1) = 2 * a * y ^ 2 + 1 := by
      linear_combination 2 * a * h
    have hd : ((2 * a * b + 1 : ℕ) : ℤ) ∣ (2 * a * y) ^ 2 - (-(2 * a : ℤ)) :=
      ⟨2 * a * (2 * a * c + 1), by rw [hM]; linear_combination (-2 * a) * key⟩
    have hz : IsCoprime (2 * a * y) ((2 * a * b + 1 : ℕ) : ℤ) :=
      ⟨-y, 2 * a * c + 1, by rw [hM]; linear_combination key⟩
    have := jacobi_of_sq hd hz
    rw [jacobi_20p ha hb] at this
    norm_num at this
  · intro h
    have hM : ((2 * a * b - 1 : ℕ) : ℤ) = 2 * a * b - 1 := by
      have : 1 ≤ 2 * a * b := by
        have : 0 < a * b := Nat.mul_pos (by omega) (by omega)
        rw [mul_assoc]; omega
      push_cast [this]; ring
    have key : (2 * a * b - 1 : ℤ) * (2 * a * c + 1) = 2 * a * y ^ 2 - 1 := by
      linear_combination 2 * a * h
    have hd : ((2 * a * b - 1 : ℕ) : ℤ) ∣ (2 * a * y) ^ 2 - (2 * a : ℤ) :=
      ⟨2 * a * (2 * a * c + 1), by rw [hM]; linear_combination (-2 * a) * key⟩
    have hz : IsCoprime (2 * a * y) ((2 * a * b - 1 : ℕ) : ℤ) :=
      ⟨y, -(2 * a * c + 1), by rw [hM]; linear_combination -key⟩
    have := jacobi_of_sq hd hz
    rw [jacobi_20m ha hb] at this
    norm_num at this

/-- **Annotatio 14, p. 175**, where `N` is a square: then every odd residue prime to `N` is a value
of `α` for `aa − Nbb`, so that the forms of divisors are not half of them, for `N = 4, 9, …` as for
`N = 1`. -/
@[euler "E164, 175"]
theorem annotatio_14_square (k : ℕ) {r : ℕ} (hc : Nat.Coprime k r) :
    J(((k ^ 2 : ℕ) : ℤ) | r) = 1 := by
  push_cast; exact jacobiSym.sq_one' (gcd_nat hc)

/-- The values of `α` for `aa − Nbb`: the residues `r < 4N` prime to `4N` with `J(N | r) = 1`. -/
def alphasNeg (N : ℕ) : Finset ℕ :=
  {r ∈ Finset.range (4 * N) | (4 * N).Coprime r ∧ J((N : ℤ) | r) = 1}

/-- **Annotatio 15, p. 175**: for `N = 105` there are `48` values of `α`, the `24` forms
`420m ± α` of Theorem 59. -/
@[euler "E164, 175"]
theorem annotatio_15 : (alphasNeg 105).card = 48 := by
  have hS : Admits (-105) [1, 13, 23, 41, 53, 59, 73, 79, 89, 97, 101, 103, 107, 109, 113, 121, 131,
      137, 151, 157, 169, 187, 197, 209, 211, 223, 233, 251, 263, 269, 283, 289, 299, 307, 311, 313,
      317, 319, 323, 331, 341, 347, 361, 367, 379, 397, 407, 419] := by admits
  have hJ : ∀ r ∈ [1, 13, 23, 41, 53, 59, 73, 79, 89, 97, 101, 103, 107, 109, 113, 121, 131,
      137, 151, 157, 169, 187, 197, 209, 211, 223, 233, 251, 263, 269, 283, 289, 299, 307, 311, 313,
      317, 319, 323, 331, 341, 347, 361, 367, 379, 397, 407, 419], J((105 : ℤ) | r) = 1 := by
    norm_num [List.forall_mem_cons]
  have hc : ∀ r ∈ [1, 13, 23, 41, 53, 59, 73, 79, 89, 97, 101, 103, 107, 109, 113, 121, 131,
      137, 151, 157, 169, 187, 197, 209, 211, 223, 233, 251, 263, 269, 283, 289, 299, 307, 311, 313,
      317, 319, 323, 331, 341, 347, 361, 367, 379, 397, 407, 419], r < 420 ∧ Nat.Coprime 420 r := by
    decide
  have e : alphasNeg 105 = [1, 13, 23, 41, 53, 59, 73, 79, 89, 97, 101, 103, 107, 109, 113, 121,
      131, 137, 151, 157, 169, 187, 197, 209, 211, 223, 233, 251, 263, 269, 283, 289, 299, 307, 311,
      313, 317, 319, 323, 331, 341, 347, 361, 367, 379, 397, 407, 419].toFinset := by
    ext r
    simp only [alphasNeg, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hco, hj⟩
      have ho : r % 2 = 1 := by
        by_contra h
        have : 2 ∣ Nat.gcd 420 r := Nat.dvd_gcd (by norm_num) (by omega)
        rw [hco] at this; norm_num at this
      exact hS r (by simpa using hr) ho (by simpa using hj)
    · intro h
      exact ⟨(hc r h).1, (hc r h).2, hJ r h⟩
  rw [e, List.toFinset_card_of_nodup (by decide)]
  rfl

/-- `x` is prime to `4N` when it is odd and prime to `N`. -/
theorem coprime_four_mul {N x : ℕ} : (4 * N).Coprime x ↔ x % 2 = 1 ∧ N.Coprime x := by
  rw [Nat.coprime_mul_iff_left, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.coprime_pow_left_iff two_pos,
    Nat.coprime_two_left, Nat.odd_iff]

/-- **Annotationes 14 and 20, pp. 174–178**: for `N = 4n + 2` or `4n − 1`, the values of `α` for
`aa − Nbb` are half of the residues prime to `4N`. -/
@[euler "E164, 175"]
theorem annotatio_14_half {N : ℕ} (h : N % 4 = 2 ∨ N % 4 = 3) :
    2 * (alphasNeg N).card = Nat.totient (4 * N) := by
  have hN : 0 < N := by omega
  let f : ℕ → ℕ := fun r ↦ if r < 2 * N then r + 2 * N else r - 2 * N
  have key : ∀ r, r < 4 * N → (4 * N).Coprime r → f r < 4 * N ∧ (4 * N).Coprime (f r) ∧
      J((N : ℤ) | f r) = -J((N : ℤ) | r) ∧ f (f r) = r ∧
      (J((N : ℤ) | r) = 1 ∨ J((N : ℤ) | r) = -1) := by
    intro r hr hc
    obtain ⟨ho, hcN⟩ := coprime_four_mul.1 hc
    have h1 := jacobiSym.eq_one_or_neg_one (gcd_nat hcN)
    by_cases hlt : r < 2 * N
    · have hf : f r = r + 2 * N := by simp [f, hlt]
      have hff : f (f r) = r := by rw [hf]; simp only [f]; split_ifs <;> omega
      refine ⟨by omega, ?_, ?_, hff, h1⟩
      · rw [hf, coprime_four_mul]
        exact ⟨by omega, (Nat.coprime_add_mul_right_right N r 2).2 hcN⟩
      · rw [hf, add_comm]; exact annotatio_20 h (Nat.odd_iff.2 ho) hcN
    · have hf : f r = r - 2 * N := by simp [f, hlt]
      have hff : f (f r) = r := by rw [hf]; simp only [f]; split_ifs <;> omega
      have hcN' : N.Coprime (r - 2 * N) := by
        rw [← Nat.coprime_add_mul_right_right N _ 2, show r - 2 * N + 2 * N = r by omega]
        exact hcN
      have ho' : Odd (r - 2 * N) := Nat.odd_iff.2 (by omega)
      have := annotatio_20 h ho' hcN'
      rw [show 2 * N + (r - 2 * N) = r by omega] at this
      refine ⟨by omega, ?_, ?_, hff, h1⟩
      · rw [hf, coprime_four_mul]; exact ⟨by omega, hcN'⟩
      · rw [hf, this]; ring
  have hA : alphasNeg N = {r ∈ Finset.range (4 * N) | (4 * N).Coprime r}.filter
      (fun r ↦ J((N : ℤ) | r) = 1) := by
    ext r; simp [alphasNeg, and_assoc]
  have hs := Finset.card_filter_add_card_filter_not
    (s := {r ∈ Finset.range (4 * N) | (4 * N).Coprime r}) (fun r ↦ J((N : ℤ) | r) = 1)
  rw [Nat.totient_eq_card_coprime, ← hs, hA, two_mul]
  congr 1
  apply Finset.card_nbij' f f
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨⟨hr, hc⟩, hj⟩ := hr
    obtain ⟨h0, h1, hs, -, -⟩ := key r hr hc
    exact ⟨⟨h0, h1⟩, by rw [hs, hj]; norm_num⟩
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨⟨hr, hc⟩, hj⟩ := hr
    obtain ⟨h0, h1, hs, -, h2⟩ := key r hr hc
    exact ⟨⟨h0, h1⟩, by rw [hs, h2.resolve_left hj]; norm_num⟩
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    exact (key r hr.1.1 hr.1.2).2.2.2.1
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    exact (key r hr.1.1 hr.1.2).2.2.2.1

/-- A number that is not a square has a prime factor to an odd power. -/
theorem odd_factorization {N : ℕ} (hN : ∀ k : ℕ, k ^ 2 ≠ N) :
    ∃ p : ℕ, p.Prime ∧ Odd (N.factorization p) := by
  obtain ⟨b, a, hab, hsf⟩ := exists_sq_mul_squarefree N
  have hN0 : N ≠ 0 := fun h ↦ hN 0 (by simp [h])
  have ha1 : a ≠ 1 := by rintro rfl; exact hN b (by simpa using hab)
  have ha0 : a ≠ 0 := by rintro rfl; exact hN0 (by simp [← hab])
  have hb0 : b ≠ 0 := by rintro rfl; exact hN0 (by simp [← hab])
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
  refine ⟨p, hp, ?_⟩
  have h1 : a.factorization p = 1 :=
    le_antisymm (hsf.natFactorization_le_one p) (hp.factorization_pos_of_dvd ha0 hpa)
  rw [← hab, Nat.factorization_mul (pow_ne_zero 2 hb0) ha0, Nat.factorization_pow]
  simp only [add_apply, smul_apply, smul_eq_mul, h1]
  exact odd_two_mul_add_one _

/-- For a prime `p`, some `α ≡ 1` modulo `4C`, prime to `p`, has `J(p | α) = −1`, when `C` is prime
to `p`. -/
theorem exists_prime_neg {p C : ℕ} (hp : p.Prime) (hpC : Nat.Coprime p C) :
    ∃ α : ℕ, Nat.Coprime p α ∧ α ≡ 1 [MOD 4 * C] ∧ J((p : ℤ) | α) = -1 := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · have hC : Nat.Coprime 8 C := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl]; exact Nat.Coprime.pow_left 3 hpC
    obtain ⟨k, hk8, hkC⟩ := Nat.chineseRemainder hC 5 1
    have h8 : k % 8 = 5 := hk8
    have hko : Odd k := Nat.odd_iff.2 (by omega)
    refine ⟨k, Nat.coprime_two_left.2 hko, ?_, ?_⟩
    · have h4 : k ≡ 1 [MOD 4] := by unfold Nat.ModEq; omega
      exact (Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.Coprime.pow_left 2 hpC : Nat.Coprime (2 ^ 2) C)).1 ⟨h4, hkC⟩
    · rw [show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two hko, ← ZMod.natCast_mod, h8]
      rfl
  · have := Fact.mk hp
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hpo
    obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    have h4C : Nat.Coprime p (4 * C) := by
      refine Nat.Coprime.mul_right ?_ hpC
      rw [show (4 : ℕ) = 2 ^ 2 by rfl]
      exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
    obtain ⟨k, hkp, hkC⟩ := Nat.chineseRemainder h4C g.val 1
    have hkg : (k : ZMod p) = g := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hkp, ZMod.natCast_zmod_val]
    have hk4 : k % 4 = 1 := by
      have := Nat.ModEq.of_mul_right C hkC
      exact this
    refine ⟨k, ?_, hkC, ?_⟩
    · rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      apply hg
      rw [← hkg, (ZMod.natCast_eq_zero_iff k p).2 hd]
      exact ⟨0, by simp⟩
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpo hk4,
        ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
      push_cast; rw [hkg]; exact hg

/-- Reduction modulo `m` keeps a number prime to `m`. -/
theorem coprime_mod {m k : ℕ} (h : Nat.Coprime m k) : Nat.Coprime m (k % m) := by
  rw [Nat.coprime_comm, Nat.Coprime, (Nat.mod_modEq k m).gcd_eq]
  exact Nat.coprime_comm.1 h

/-- When `N` is not a square, some residue `α` prime to `4N` has `J(N | α) = −1`. -/
theorem exists_alpha_neg {N : ℕ} (hN : ∀ k : ℕ, k ^ 2 ≠ N) :
    ∃ α : ℕ, α < 4 * N ∧ (4 * N).Coprime α ∧ J((N : ℤ) | α) = -1 := by
  obtain ⟨p, hp, he⟩ := odd_factorization hN
  have hN0 : N ≠ 0 := fun h ↦ hN 0 (by simp [h])
  have hNC := Nat.ordProj_mul_ordCompl_eq_self N p
  set C := N / p ^ N.factorization p
  have hC0 : C ≠ 0 := by rintro h; rw [h, mul_zero] at hNC; exact hN0 hNC.symm
  obtain ⟨k, hkp, hkC, hkJ⟩ := exists_prime_neg hp (Nat.coprime_ordCompl hp hN0)
  have hk4C : Nat.Coprime (4 * C) k := by
    rw [Nat.coprime_comm, Nat.Coprime, hkC.gcd_eq, Nat.gcd_one_left]
  have hko : Odd k := by
    have := Nat.Coprime.coprime_dvd_left (show 2 ∣ 4 * C from ⟨2 * C, by ring⟩) hk4C
    exact Nat.coprime_two_left.1 this
  have hc : (4 * N).Coprime k := by
    rw [← hNC, show 4 * (p ^ N.factorization p * C) = p ^ N.factorization p * (4 * C) by ring]
    exact Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left _ hkp, hk4C⟩
  have hJC : J((C : ℤ) | k) = 1 := by
    rw [jacobiSym.mod_right _ hko, Int.natAbs_natCast, hkC, Nat.mod_eq_of_lt (by omega),
      jacobiSym.one_right]
  have hJ : J((N : ℤ) | k) = -1 := by
    rw [← hNC]; push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, hkJ, hJC, he.neg_one_pow, mul_one]
  refine ⟨k % (4 * N), Nat.mod_lt _ (by omega), coprime_mod hc, ?_⟩
  rw [← hJ, jacobiSym.mod_right _ hko, Int.natAbs_natCast]

/-- **Annotatio 14, p. 175**: when `N` is not a square, the values of `α` for `aa − Nbb` are half of
the residues prime to `4N`, whatever the form of `N`, `4n`, `4n + 1`, `4n + 2` or `4n − 1`. Euler
excepts only `N = 1`; every square `N` must be excepted (`annotatio_14_square`). -/
@[euler "E164, 175"]
theorem annotatio_14 {N : ℕ} (hN : ∀ k : ℕ, k ^ 2 ≠ N) :
    2 * (alphasNeg N).card = Nat.totient (4 * N) := by
  obtain ⟨α, -, hαc, hαJ⟩ := exists_alpha_neg hN
  set S := {r ∈ Finset.range (4 * N) | (4 * N).Coprime r}
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ hN 0 (by simp [h])
  let f : ℕ → ℕ := fun r ↦ α * r % (4 * N)
  have key : ∀ r ∈ S, f r ∈ S ∧ J((N : ℤ) | f r) = -J((N : ℤ) | r) ∧
      (J((N : ℤ) | r) = 1 ∨ J((N : ℤ) | r) = -1) := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨-, hrc⟩ := hr
    have hrc' := hαc.mul_right hrc
    have hro : Odd r := Nat.odd_iff.2 (coprime_four_mul.1 hrc).1
    have hαo : Odd α := Nat.odd_iff.2 (coprime_four_mul.1 hαc).1
    refine ⟨?_, ?_, jacobiSym.eq_one_or_neg_one (gcd_nat (coprime_four_mul.1 hrc).2)⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), coprime_mod hrc'⟩
    · have := jacobiSym.mod_right (N : ℤ) (hαo.mul hro)
      rw [Int.natAbs_natCast] at this
      simp only [f]
      rw [← this, jacobiSym.mul_right' _ hαo.pos.ne' hro.pos.ne', hαJ, neg_one_mul]
  have inj : Set.InjOn f S := by
    intro r hr r' hr' h
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr hr'
    have := Nat.ModEq.cancel_left_of_coprime hαc h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at this
  have hA : alphasNeg N = S.filter (fun r ↦ J((N : ℤ) | r) = 1) := by
    ext r; simp [S, alphasNeg, and_assoc]
  have hs := Finset.card_filter_add_card_filter_not (s := S) (fun r ↦ J((N : ℤ) | r) = 1)
  rw [Nat.totient_eq_card_coprime, ← hs, hA, two_mul]
  congr 1
  have hsub : ∀ q : ℕ → Prop, [DecidablePred q] → ((S.filter q : Finset ℕ) : Set ℕ) ⊆ S :=
    fun q _ ↦ Finset.coe_subset.2 (Finset.filter_subset _ _)
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn f (fun r hr ↦ ?_) (inj.mono (hsub _))
    simp only [Finset.mem_coe, Finset.mem_filter] at hr ⊢
    obtain ⟨h1, h2, -⟩ := key r hr.1
    exact ⟨h1, by rw [h2, hr.2]; norm_num⟩
  · refine Finset.card_le_card_of_injOn f (fun r hr ↦ ?_) (inj.mono (hsub _))
    simp only [Finset.mem_coe, Finset.mem_filter] at hr ⊢
    obtain ⟨h1, h2, h3⟩ := key r hr.1
    exact ⟨h1, by rw [h2, h3.resolve_left hr.2]; norm_num⟩

end Euler.E164
