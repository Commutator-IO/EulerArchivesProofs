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
# Euler, E283: a sieve for the primes `aa + 1` (pp. 99–153)

Leonhard Euler, « De numeris primis valde magnis », Novi Commentarii academiae scientiarum
Petropolitanae 9 (1764), pp. 99–153.

**What the pages state.** No polynomial gives only primes (p. 102). If `4n + 1 = pp + qq` is prime
and `ps − qr = ±1`, the numbers `a` with `aa + 1` divisible by it are `m(4n + 1) ± (pr + qs)`
(pp. 105–107); a table gives them for the primes below `2000` (pp. 112–117). To sort the numbers
`aa + 1` one writes beside `a` its divisors from that table that are not above `a`; where none
stands, `aa + 1` is prime (pp. 118–119). Lists follow of the `a` up to `1500` for which `aa + 1`,
or half of it, is prime (pp. 123–126), with `112` primes above `100000` and `49` above a million.

**What this file proves.** The theorem on polynomials with whole coefficients (`divisible`,
`not_all_prime`), the problem (`problem_1`), the table, with eight of its rows put right (`table`,
`table_right`, `table_complete`), and the sieve (`sieve`, `sieve_half`). With them the lists are
decided. That for `aa + 1` has two faults (`list_right`, `printed_list`): `1080` is missing, though
`1166401` is prime, and `1234` stands there, though `1522757 = 421·3617`. There are `110` primes
above `100000` and `49` above a million (`counts`). That for `(aa + 1)/2` is right (`list_half`),
but for `a = 1`, which gives `1`. The lists for `(aa + 1)/5` and `(aa + 1)/10` are right, decided
by the same sieve (`sieve_quot`), but that `3` is wanting in the first (`list_fifth`) and `553`
stands wrongly in the second (`slip_553`, `list_tenth`); their first values, `2` and `3`, give `1`.


**The number of the primes.** On p. 101 the primes are said to be to all the numbers up to `N` as
`log N` to `N`. They are many more: at least `log 2·N/log N` (`page_101`), and more than `80` up to
`1000`, whose logarithm is less than `7` (`thousand`).

The table of divisors of pp. 128–153, all `1500` rows: all are right but nineteen
(`divisor_table`, with `rowRight_spec` for what a right row is), which are put right
(`divisor_table_corrected`). Three of them account for the faults of the lists: `421` wanting
under `1234`, `773` under `1080` for `1090`, and `53` wanting under `553`.

**Limits.** The rows put right in the table of pp. 112–117 are those of `2`, `641`, `653`, `1021`,
`1033`, `1049`, `1381` and `1861`, some of them misprints of the prime only. In the table of
divisors the roots misprinted `92`, `29` and `1560` are read as `1362`, `1439` and `1460`, and the
blotted exponent under `1443` as `3`, which is right.
-/

open Polynomial

namespace Euler.E283

/-! ### No polynomial gives only primes -/

/-- **p. 102**: if `A` is the term of index `a`, then `A` divides the term of index `nA + a`. -/
@[euler "E283, 102"]
theorem divisible (f : ℤ[X]) (a n : ℤ) : f.eval a ∣ f.eval (n * f.eval a + a) := by
  have h := sub_dvd_eval_sub (n * f.eval a + a) a f
  rw [add_sub_cancel_right] at h
  exact (dvd_sub_left dvd_rfl).1 ((dvd_mul_left _ n).trans h)

/-- **p. 102**: « Nulla datur progressio algebraica, cuius omnes termini sint numeri primi. » -/
@[euler "E283, 102"]
theorem not_all_prime (f : ℤ[X]) (hf : f.natDegree ≠ 0) : ∃ n : ℕ, ¬ Prime (f.eval (n : ℤ)) := by
  by_contra! h
  have h0 := h 0
  rw [Nat.cast_zero] at h0
  obtain ⟨A, hA⟩ : ∃ A, A = f.eval 0 := ⟨_, rfl⟩
  rw [← hA] at h0
  have hz : (f - C A) * (f + C A) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (k : ℤ) * (A.natAbs : ℤ)) (fun a b hab ↦ ?_) fun k ↦ ?_)
    · have : (A.natAbs : ℤ) ≠ 0 := by simpa using h0.ne_zero
      exact_mod_cast mul_right_cancel₀ this hab
    · have h1 : A ∣ f.eval ((k : ℤ) * (A.natAbs : ℤ)) := by
        obtain ⟨c, hc⟩ : A ∣ (A.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
        have := divisible f 0 (k * c)
        rwa [← hA, add_zero, mul_assoc, mul_comm c, ← hc] at this
      have h2 := h (k * A.natAbs)
      push_cast at h2
      have h3 := h0.associated_of_dvd (by push_cast; exact h2) h1
      rw [Int.associated_iff] at h3
      simp only [Set.mem_ofPred_eq, IsRoot.def, eval_mul, eval_sub, eval_add, eval_C]
      rcases h3 with h3 | h3
      · rw [← h3, sub_self, zero_mul]
      · rw [← neg_eq_iff_eq_neg.2 h3, neg_add_cancel, mul_zero]
  apply hf
  rcases mul_eq_zero.1 hz with h1 | h1
  · rw [sub_eq_zero.1 h1, natDegree_C]
  · rw [eq_neg_of_add_eq_zero_left h1, ← C_neg, natDegree_C]

/-! ### The squares that fall one short of a multiple of a prime -/

/-- **pp. 105–107, Problema 1.** -/
@[euler "E283, 105"]
theorem problem_1 {N p q r s : ℤ} (hN : Prime N) (h : N = p ^ 2 + q ^ 2)
    (h1 : p * s - q * r = 1 ∨ p * s - q * r = -1) (a : ℤ) : N ∣ a ^ 2 + 1 ↔
      ∃ m, a = m * N + (p * r + q * s) ∨ a = m * N - (p * r + q * s) := by
  have h2 : (p * r + q * s) ^ 2 + 1 = N * (r ^ 2 + s ^ 2) := by
    have : (p * s - q * r) ^ 2 = 1 := by rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
    rw [h]
    linear_combination -this
  constructor
  · intro h3
    have h4 : N ∣ (a - (p * r + q * s)) * (a + (p * r + q * s)) := by
      have := h3.sub (Dvd.intro _ h2.symm)
      convert this using 1
      ring
    rcases hN.dvd_or_dvd h4 with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, .inl (by linear_combination hm)⟩
    · exact ⟨m, .inr (by linear_combination hm)⟩
  · rintro ⟨m, rfl | rfl⟩
    · exact ⟨m ^ 2 * N + 2 * m * (p * r + q * s) + (r ^ 2 + s ^ 2), by linear_combination h2⟩
    · exact ⟨m ^ 2 * N - 2 * m * (p * r + q * s) + (r ^ 2 + s ^ 2), by linear_combination h2⟩

/-- **pp. 107–110**: the three examples, `29`, `617` and `1709`. -/
@[euler "E283, 107"]
theorem examples (a : ℤ) :
    (29 ∣ a ^ 2 + 1 ↔ ∃ m, a = m * 29 + 12 ∨ a = m * 29 - 12) ∧
    (617 ∣ a ^ 2 + 1 ↔ ∃ m, a = m * 617 + 194 ∨ a = m * 617 - 194) ∧
    (1709 ∣ a ^ 2 + 1 ↔ ∃ m, a = m * 1709 + 390 ∨ a = m * 1709 - 390) := by
  refine ⟨?_, ?_, ?_⟩
  · exact problem_1 (p := 5) (q := 2) (r := 2) (s := 1) (Nat.prime_iff_prime_int.1 (by norm_num))
      (by norm_num) (by norm_num) a
  · exact problem_1 (p := 19) (q := 16) (r := 6) (s := 5) (Nat.prime_iff_prime_int.1 (by norm_num))
      (by norm_num) (by norm_num) a
  · exact problem_1 (p := 35) (q := 22) (r := 8) (s := 5) (Nat.prime_iff_prime_int.1 (by norm_num))
      (by norm_num) (by norm_num) a

/-- **pp. 112–117**: Euler's table, put right. In the row `(p, x, y, a)`, `p = x² + y²` and the
numbers whose squares fall one short of a multiple of `p` are `mp ± a`. -/
@[euler "E283, 112"]
def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 1, 1, 1), (5, 1, 2, 2), (13, 2, 3, 5), (17, 1, 4, 4), (29, 2, 5, 12), (37, 1, 6, 6),
   (41, 4, 5, 9), (53, 2, 7, 23), (61, 5, 6, 11), (73, 3, 8, 27), (89, 5, 8, 34), (97, 4, 9, 22),
   (101, 1, 10, 10), (109, 3, 10, 33), (113, 7, 8, 15), (137, 4, 11, 37), (149, 7, 10, 44),
   (157, 6, 11, 28), (173, 2, 13, 80), (181, 9, 10, 19), (193, 7, 12, 81), (197, 1, 14, 14),
   (229, 2, 15, 107), (233, 8, 13, 89), (241, 4, 15, 64), (257, 1, 16, 16), (269, 10, 13, 82),
   (277, 9, 14, 60), (281, 5, 16, 53), (293, 2, 17, 138), (313, 12, 13, 25), (317, 11, 14, 114),
   (337, 9, 16, 148), (349, 5, 18, 136), (353, 8, 17, 42), (373, 7, 18, 104), (389, 10, 17, 115),
   (397, 6, 19, 63), (401, 1, 20, 20), (409, 3, 20, 143), (421, 14, 15, 29), (433, 12, 17, 179),
   (449, 7, 20, 67), (457, 4, 21, 109), (461, 10, 19, 48), (509, 5, 22, 208), (521, 11, 20, 235),
   (541, 10, 21, 52), (557, 14, 19, 118), (569, 13, 20, 86), (577, 1, 24, 24), (593, 8, 23, 77),
   (601, 5, 24, 125), (613, 17, 18, 35), (617, 16, 19, 194), (641, 4, 25, 154), (653, 13, 22, 149),
   (661, 6, 25, 106), (673, 12, 23, 58), (677, 1, 26, 26), (701, 5, 26, 135), (709, 15, 22, 96),
   (733, 2, 27, 353), (757, 9, 26, 87), (761, 19, 20, 39), (769, 12, 25, 62), (773, 17, 22, 317),
   (797, 11, 26, 215), (809, 5, 28, 318), (821, 14, 25, 295), (829, 10, 27, 246),
   (853, 18, 23, 333), (857, 4, 29, 207), (877, 6, 29, 151), (881, 16, 25, 387), (929, 20, 23, 324),
   (937, 19, 24, 196), (941, 10, 29, 97), (953, 13, 28, 442), (977, 4, 31, 252), (997, 6, 31, 161),
   (1009, 15, 28, 469), (1013, 22, 23, 45), (1021, 11, 30, 374), (1033, 3, 32, 355),
   (1049, 5, 32, 426), (1061, 10, 31, 103), (1069, 13, 30, 249), (1093, 2, 33, 530),
   (1097, 16, 29, 341), (1109, 22, 25, 354), (1117, 21, 26, 214), (1129, 20, 27, 168),
   (1153, 8, 33, 140), (1181, 5, 34, 243), (1193, 13, 32, 186), (1201, 24, 25, 49),
   (1213, 22, 27, 495), (1217, 16, 31, 78), (1229, 2, 35, 597), (1237, 9, 34, 546),
   (1249, 15, 32, 585), (1277, 11, 34, 113), (1289, 8, 35, 479), (1297, 1, 36, 36),
   (1301, 25, 26, 51), (1321, 5, 36, 257), (1361, 20, 31, 614), (1373, 2, 37, 668),
   (1381, 15, 34, 366), (1409, 25, 28, 452), (1429, 23, 30, 620), (1433, 8, 37, 542),
   (1453, 3, 38, 497), (1481, 16, 35, 465), (1489, 20, 33, 225), (1493, 7, 38, 432),
   (1549, 18, 35, 88), (1553, 23, 32, 339), (1597, 21, 34, 610), (1601, 1, 40, 40),
   (1609, 3, 40, 523), (1613, 13, 38, 127), (1621, 10, 39, 166), (1637, 26, 31, 316),
   (1657, 19, 36, 783), (1669, 15, 38, 220), (1693, 18, 37, 92), (1697, 4, 41, 414),
   (1709, 22, 35, 390), (1721, 11, 40, 473), (1733, 17, 38, 410), (1741, 29, 30, 59),
   (1753, 27, 32, 713), (1777, 16, 39, 775), (1789, 5, 42, 724), (1801, 24, 35, 824),
   (1861, 30, 31, 61), (1873, 28, 33, 737), (1877, 14, 41, 137), (1889, 17, 40, 331),
   (1901, 26, 35, 218), (1913, 8, 43, 712), (1933, 13, 42, 598), (1949, 10, 43, 589),
   (1973, 23, 38, 259), (1993, 12, 43, 834), (1997, 29, 34, 412)]

theorem prime_of_small {p : ℕ} (h2 : 2 ≤ p) (h : p < 2025) (hd : ∀ d < 45, 2 ≤ d → d ∣ p → d = p) :
    p.Prime := by
  by_contra hp
  have h1 := Nat.minFac_sq_le_self (by omega) hp
  have h3 : p.minFac < 45 := by nlinarith
  have h4 := hd _ h3 (Nat.minFac_prime (by omega)).two_le (Nat.minFac_dvd p)
  exact hp (h4 ▸ Nat.minFac_prime (by omega))

/-- **pp. 112–117**: every row of the table is right. -/
@[euler "E283, 112"]
theorem table_right : ∀ t ∈ table, t.1.Prime ∧ t.1 = t.2.1 ^ 2 + t.2.2.1 ^ 2 ∧
    t.1 ∣ t.2.2.2 ^ 2 + 1 := by
  have h : ∀ t ∈ table, (2 ≤ t.1 ∧ t.1 < 2025 ∧ ∀ d < 45, 2 ≤ d → d ∣ t.1 → d = t.1) ∧
      t.1 = t.2.1 ^ 2 + t.2.2.1 ^ 2 ∧ t.1 ∣ t.2.2.2 ^ 2 + 1 := by decide +kernel
  exact fun t ht ↦ ⟨prime_of_small (h t ht).1.1 (h t ht).1.2.1 (h t ht).1.2.2, (h t ht).2⟩

/-- **pp. 112–117**: the table has all the primes below `2000` that are not of the form
`4n − 1`. -/
@[euler "E283, 112"]
theorem table_complete {p : ℕ} (hp : p.Prime) (h : p < 2000) (h4 : p % 4 ≠ 3) :
    p ∈ table.map Prod.fst := by
  have key : ∀ p < 2000, p < 2 ∨ p % 4 = 3 ∨ p ∈ table.map Prod.fst ∨
      ∃ d < 45, 2 ≤ d ∧ d ∣ p ∧ d ≠ p := by decide +kernel
  rcases key p h with h1 | h1 | h1 | ⟨d, -, h1, h2, h3⟩
  · exact absurd hp.two_le (by omega)
  · exact absurd h1 h4
  · exact h1
  · exact absurd ((hp.eq_one_or_self_of_dvd d h2).resolve_left (by omega)) h3

/-! ### The sieve -/

theorem mod_four {p a : ℕ} (hp : p.Prime) (h : p ∣ a ^ 2 + 1) : p % 4 ≠ 3 := by
  have := Fact.mk hp
  refine ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (a : ZMod p)) ?_
  have := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at this
  exact eq_neg_of_add_eq_zero_left this

/-- **pp. 118–119, Coroll. 1**: for `a` even, `aa + 1` is prime if and only if no prime `4n + 1`
that is not above `a` divides it. -/
@[euler "E283, 119"]
theorem sieve {a : ℕ} (h0 : 0 < a) (h2 : Even a) : (a ^ 2 + 1).Prime ↔
    ∀ p, p.Prime → p % 4 = 1 → p ≤ a → ¬ p ∣ a ^ 2 + 1 := by
  constructor
  · intro h p hp _ hle hd
    have := (h.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    nlinarith
  · intro h
    by_contra hn
    have h1 := Nat.minFac_sq_le_self (by omega) hn
    have hp := Nat.minFac_prime (show a ^ 2 + 1 ≠ 1 by have := pow_pos h0 2; omega)
    have hd := Nat.minFac_dvd (a ^ 2 + 1)
    have h3 : (a ^ 2 + 1).minFac ≤ a := by nlinarith
    have h4 := mod_four hp hd
    have h5 : (a ^ 2 + 1).minFac % 2 = 1 := by
      refine hp.eq_two_or_odd.resolve_left fun h5 ↦ ?_
      rw [h5] at hd
      obtain ⟨b, rfl⟩ := h2
      have : 2 ∣ (b + b) ^ 2 := ⟨2 * b ^ 2, by ring⟩
      omega
    exact h _ hp (by omega) h3 hd

/-- **p. 119, Coroll. 3**: for `a` odd, `(aa + 1)/2` is prime if and only if no prime `4n + 1` that
is not above `a` divides `aa + 1`. -/
@[euler "E283, 119"]
theorem sieve_half {a : ℕ} (h1 : 1 < a) (h2 : a % 2 = 1) : ((a ^ 2 + 1) / 2).Prime ↔
    ∀ p, p.Prime → p % 4 = 1 → p ≤ a → ¬ p ∣ a ^ 2 + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
  have hb : 0 < b := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (b ^ 2 + b) + 1 := ⟨_, rfl⟩
  have e : (2 * b + 1) ^ 2 + 1 = 2 * M := by rw [hM]; ring
  have hM1 : 2 * b + 1 < M := by nlinarith
  rw [e, Nat.mul_div_cancel_left _ two_pos]
  constructor
  · intro h p hp h4 hle hd
    have hc : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by rintro rfl; omega)
    have hd' : p ∣ M := hc.dvd_of_dvd_mul_left hd
    have := (h.eq_one_or_self_of_dvd p hd').resolve_left hp.ne_one
    omega
  · intro h
    by_contra hn
    have h3 := Nat.minFac_sq_le_self (by omega) hn
    have hp := Nat.minFac_prime (show M ≠ 1 by omega)
    have hd := Nat.minFac_dvd M
    have h4 : M.minFac ≤ 2 * b + 1 := by nlinarith
    have h5 := mod_four hp (a := 2 * b + 1) (by rw [e]; exact hd.mul_left 2)
    have h6 : M.minFac % 2 = 1 := by
      refine hp.eq_two_or_odd.resolve_left fun h6 ↦ ?_
      rw [h6] at hd
      omega
    exact h _ hp (by omega) h4 (hd.mul_left 2)

/-- The sieve by the table: no divisor stands beside `a`. -/
def free (a : ℕ) : Bool := (table.map Prod.fst).all fun p ↦ p = 2 || a < p || (a * a + 1) % p != 0

theorem free_iff {a : ℕ} (ha : a < 2000) : free a = true ↔
    ∀ p, p.Prime → p % 4 = 1 → p ≤ a → ¬ p ∣ a ^ 2 + 1 := by
  simp only [free, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro h p hp h4 hle hd
    rcases h p (table_complete hp (by omega) (by omega)) with (h1 | h1) | h1
    · omega
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd (by rwa [← pow_two]))
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, -, h2⟩ := table_right t ht
    by_cases h3 : t.1 = 2
    · exact .inl (.inl h3)
    by_cases h5 : a < t.1
    · exact .inl (.inr h5)
    refine .inr fun h6 ↦ h _ h1 ?_ (by omega) (by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero h6)
    have := mod_four h1 h2
    have := h1.eq_two_or_odd
    omega

/-- **pp. 123–125**: the roots `a` up to `1500` for which `aa + 1` is prime, put right. -/
def roots : List ℕ :=
  [1, 2, 4, 6, 10, 14, 16, 20, 24, 26, 36, 40, 54, 56, 66, 74, 84, 90, 94, 110, 116, 120, 124, 126,
   130, 134, 146, 150, 156, 160, 170, 176, 180, 184, 204, 206, 210, 224, 230, 236, 240, 250, 256,
   260, 264, 270, 280, 284, 300, 306, 314, 326, 340, 350, 384, 386, 396, 400, 406, 420, 430, 436,
   440, 444, 464, 466, 470, 474, 490, 496, 536, 544, 556, 570, 576, 584, 594, 634, 636, 644, 646,
   654, 674, 680, 686, 690, 696, 700, 704, 714, 716, 740, 750, 760, 764, 780, 784, 816, 826, 860,
   864, 890, 906, 910, 920, 930, 936, 946, 950, 960, 966, 986, 1004, 1010, 1036, 1054, 1060, 1066,
   1070, 1080, 1094, 1096, 1106, 1124, 1140, 1144, 1146, 1150, 1156, 1174, 1176, 1184, 1210, 1244,
   1246, 1274, 1276, 1290, 1294, 1306, 1314, 1316, 1320, 1324, 1340, 1350, 1354, 1366, 1374, 1376,
   1394, 1406, 1410, 1416, 1420, 1430, 1434, 1440, 1456, 1460, 1494]

/-- **pp. 123–125**: the list put right has the numbers `a` up to `1500` for which `aa + 1` is
prime, and no others. -/
@[euler "E283, 123"]
theorem list_right {a : ℕ} (h : a ≤ 1500) : (a ^ 2 + 1).Prime ↔ a ∈ roots := by
  have key : ∀ a < 1501, a ≤ 1 ∨ (a % 2 = 1 ∧ a ∉ roots) ∨
      (a % 2 = 0 ∧ (free a = true ↔ a ∈ roots)) := by decide +kernel
  rcases key a (by omega) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · interval_cases a
    · exact iff_of_false (by norm_num) (by decide)
    · exact iff_of_true (by norm_num) (by decide)
  · by_cases ha : a = 1
    · subst ha; exact iff_of_true (by norm_num) (by decide)
    refine iff_of_false (fun h3 ↦ ?_) h2
    have : a ^ 2 % 2 = 1 := by rw [Nat.pow_mod, h1]
    have h4 := (h3.eq_one_or_self_of_dvd 2 (by omega)).resolve_left (by norm_num)
    have : a ^ 2 = 1 := by omega
    exact ha (by simpa using this)
  · rcases a.eq_zero_or_pos with rfl | h3
    · exact iff_of_false (by norm_num) (by decide)
    rw [sieve h3 (Nat.even_iff.2 h1), ← free_iff (by omega), h2]

/-- **pp. 123–125**: the printed list wants `1080` and has `1234` wrongly. -/
@[euler "E283, 124, 125"]
theorem printed_list : (1080 ^ 2 + 1).Prime ∧ 1234 ^ 2 + 1 = 421 * 3617 :=
  ⟨(list_right (by norm_num)).2 (by decide +kernel), by norm_num⟩

/-- **p. 125**: `110` of these primes are above `100000`, where Euler counts `112`, and `49` are
above a million, as he says. -/
@[euler "E283, 125"]
theorem counts : (roots.filter fun a ↦ 100000 < a ^ 2 + 1).length = 110 ∧
    (roots.filter fun a ↦ 1000000 < a ^ 2 + 1).length = 49 := by decide +kernel

/-- **pp. 125–126**: Euler's list of the `a` for which `(aa + 1)/2` is prime, without `1`. -/
def halfRoots : List ℕ :=
  [3, 5, 9, 11, 15, 19, 25, 29, 35, 39, 45, 49, 51, 59, 61, 65, 69, 71, 79, 85, 95, 101, 121, 131,
   139, 141, 145, 159, 165, 169, 171, 175, 181, 195, 199, 201, 205, 209, 219, 221, 231, 245, 261,
   271, 275, 279, 289, 299, 309, 315, 321, 325, 329, 335, 345, 349, 371, 375, 379, 391, 399, 405,
   409, 415, 425, 435, 441, 445, 449, 451, 459, 461, 471, 519, 521, 529, 535, 545, 559, 569, 571,
   575, 579, 581, 595, 609, 631, 639, 641, 649, 661, 669, 685, 689, 695, 699, 711, 715, 739, 745,
   751, 779, 781, 791, 799, 815, 819, 821, 841, 855, 861, 869, 875, 881, 885, 901, 909, 921, 925,
   929, 935, 949, 951, 955, 959, 979, 981, 985, 989, 991, 1001, 1011, 1025, 1029, 1031, 1039, 1051,
   1055, 1069, 1081, 1091, 1095, 1099, 1111, 1125, 1129, 1151, 1155, 1161, 1171, 1179, 1181, 1185,
   1199, 1205, 1219, 1225, 1241, 1251, 1255, 1265, 1281, 1285, 1299, 1311, 1315, 1329, 1345, 1349,
   1359, 1361, 1389, 1391, 1405, 1411, 1419, 1421, 1439, 1459, 1465, 1469, 1489, 1495, 1499]

/-- **pp. 125–126**: the list for `(aa + 1)/2` is right; it also has `a = 1`, which gives `1`. -/
@[euler "E283, 125"]
theorem list_half {a : ℕ} (h : a ≤ 1500) (h2 : a % 2 = 1) :
    ((a ^ 2 + 1) / 2).Prime ↔ a ∈ halfRoots := by
  have key : ∀ a < 1501, a ≤ 1 ∨ a % 2 = 0 ∨ (free a = true ↔ a ∈ halfRoots) := by decide +kernel
  rcases key a (by omega) with h1 | h1 | h1
  · obtain rfl : a = 1 := by omega
    exact iff_of_false (by norm_num) (by decide)
  · omega
  · by_cases ha : a = 1
    · subst ha; exact iff_of_false (by norm_num) (by decide)
    rw [sieve_half (by omega) h2, ← free_iff (by omega), h1]

/-- **p. 127**: `9` primes above a million come from `(aa + 1)/2`, those with `a > 1414`. -/
@[euler "E283, 127"]
theorem counts_half : (halfRoots.filter fun a ↦ 1000000 < (a ^ 2 + 1) / 2).length = 9 ∧
    ∀ a ∈ halfRoots, 1000000 < (a ^ 2 + 1) / 2 ↔ 1414 < a := by decide +kernel

/-- **p. 127**: `553` stands wrongly in the list for `(aa + 1)/10`. -/
@[euler "E283, 127"]
theorem slip_553 : ¬ ((553 ^ 2 + 1) / 10).Prime := by
  rw [show (553 ^ 2 + 1) / 10 = 53 * 577 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

open Chebyshev Real in
/-- **p. 101**: the primes up to `n` are at least `log 2` times `n/log n`, and so are far more than
`log n`. -/
@[euler "E283, 101"]
theorem page_101 {n : ℕ} (hn : 7 ≤ n) : Real.log 2 * (n / Real.log n) ≤ Nat.primeCounting n := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [← mul_div_assoc, div_le_iff₀ hl, mul_comm]
  exact (psi_ge_of_seven_le hn).trans (psi_le_primeCounting_mul_log n)

/-- **p. 101**: of the numbers up to `1000` more than `80` are primes, and `log 1000 < 7`. -/
@[euler "E283, 101"]
theorem thousand : 80 < Nat.primeCounting 1000 ∧ Real.log 1000 < 7 := by
  have h7 : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    calc (1000 : ℝ) < 2.7182818283 ^ 7 := by norm_num
      _ < Real.exp 1 ^ 7 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
  refine ⟨?_, h7⟩
  have h := page_101 (n := 1000) (by norm_num)
  have h2 := Real.log_two_gt_d9
  have hl : 0 < Real.log (1000 : ℕ) := Real.log_pos (by norm_num)
  have h3 : (80 : ℝ) < Real.log 2 * ((1000 : ℕ) / Real.log (1000 : ℕ)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hl]
    push_cast
    nlinarith
  exact_mod_cast h3.trans_le h

/-! ### The lists for `(aa + 1)/5` and `(aa + 1)/10` -/

/-- **p. 120, Coroll. 4 and 5**: if `kM = aa + 1` with `k ≥ 2`, and `M` is odd and greater than
`a`, then `M` is prime if and only if no prime `4n + 1` that is not above `a` divides it. -/
@[euler "E283, 120"]
theorem sieve_quot {a k M : ℕ} (h : k * M = a ^ 2 + 1) (hk : 2 ≤ k) (ha : 0 < a) (hM : a < M)
    (hodd : M % 2 = 1) : M.Prime ↔ ∀ p, p.Prime → p % 4 = 1 → p ≤ a → ¬ p ∣ M := by
  constructor
  · intro hp p hq _ hle hd
    have := (hp.eq_one_or_self_of_dvd p hd).resolve_left hq.ne_one
    omega
  · intro h'
    by_contra hn
    have h1 := Nat.minFac_sq_le_self (by omega) hn
    have hp := Nat.minFac_prime (show M ≠ 1 by omega)
    have hd := Nat.minFac_dvd M
    have h2 : 2 * M ≤ a ^ 2 + 1 := by rw [← h]; exact Nat.mul_le_mul_right M hk
    have h3 : M.minFac ≤ a := by nlinarith
    have h4 := mod_four hp (a := a) (by rw [← h]; exact hd.mul_left k)
    have h5 : M.minFac % 2 = 1 := by
      refine hp.eq_two_or_odd.resolve_left fun h6 ↦ ?_
      rw [h6] at hd
      omega
    exact h' _ hp (by omega) h3 hd

/-- The sieve by the table, for the quotient `M`. -/
def freeQ (a M : ℕ) : Bool := (table.map Prod.fst).all fun p ↦ p = 2 || a < p || M % p != 0

theorem freeQ_iff {a M : ℕ} (ha : a < 2000) (hM : M ∣ a ^ 2 + 1) : freeQ a M = true ↔
    ∀ p, p.Prime → p % 4 = 1 → p ≤ a → ¬ p ∣ M := by
  simp only [freeQ, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro h p hp h4 hle hd
    rcases h p (table_complete hp (by omega) (by omega)) with (h1 | h1) | h1
    · omega
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hd)
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, -, h2⟩ := table_right t ht
    by_cases h3 : t.1 = 2
    · exact .inl (.inl h3)
    by_cases h5 : a < t.1
    · exact .inl (.inr h5)
    refine .inr fun h6 ↦ h _ h1 ?_ (by omega) (Nat.dvd_of_mod_eq_zero h6)
    have := mod_four h1 ((Nat.dvd_of_mod_eq_zero h6).trans hM)
    have := h1.eq_two_or_odd
    omega

/-- **pp. 126–127**: Euler's list of the `a` for which `(aa + 1)/5` is prime. -/
def fifthRoots : List ℕ :=
  [2, 8, 12, 22, 28, 42, 48, 52, 58, 62, 78, 88, 92, 102, 108, 152, 158, 178, 188, 198, 202, 222,
   238, 248, 258, 262, 272, 292, 298, 308, 312, 328, 352, 358, 362, 388, 402, 422, 428, 458, 462,
   478, 488, 492, 508, 522, 558, 572, 588, 602, 622, 628, 638, 652, 662, 692, 698, 702, 728, 738,
   758, 792, 828, 838, 842, 848, 862, 872, 898, 908, 912, 942, 962, 972, 978, 988, 1008, 1062,
   1072, 1078, 1088, 1108, 1112, 1138, 1192, 1208, 1238, 1272, 1278, 1298, 1312, 1342, 1358, 1372,
   1378, 1402, 1442, 1452, 1472, 1488, 1498]

/-- **pp. 126–127**: the list for `(aa + 1)/5` is right, but that `2` gives `1` and that `3`,
which gives `2`, is wanting. -/
@[euler "E283, 126", euler "E283, 127"]
theorem list_fifth {a : ℕ} (h : a ≤ 1500) (h5 : 5 ∣ a ^ 2 + 1) :
    ((a ^ 2 + 1) / 5).Prime ↔ a = 3 ∨ (a ≠ 2 ∧ a ∈ fifthRoots) := by
  have key : ∀ a < 1501, (a * a + 1) % 5 ≠ 0 ∨ a ≤ 4 ∨
      (a % 2 = 1 ∧ (a * a + 1) / 5 % 2 = 0 ∧ 2 < (a * a + 1) / 5 ∧ a ∉ fifthRoots) ∨
      (5 * ((a * a + 1) / 5) = a * a + 1 ∧ a < (a * a + 1) / 5 ∧ (a * a + 1) / 5 % 2 = 1 ∧
        (freeQ a ((a * a + 1) / 5) = true ↔ a ∈ fifthRoots)) := by decide +kernel
  rw [pow_two] at h5 ⊢
  rcases key a (by omega) with h1 | h1 | ⟨-, h2, h3, h4⟩ | ⟨h2, h3, h4, h6⟩
  · omega
  · interval_cases a <;> first
      | omega
      | exact iff_of_true (by norm_num) (by decide)
      | exact iff_of_false (by norm_num) (by decide)
  · refine iff_of_false (fun hp ↦ ?_) (by rintro (rfl | ⟨-, h7⟩) <;> simp_all)
    have := (hp.eq_one_or_self_of_dvd 2 (by omega)).resolve_left (by norm_num)
    omega
  · have hd : (a * a + 1) / 5 ∣ a ^ 2 + 1 := by rw [pow_two]; exact Dvd.intro_left _ h2
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h3)
    rw [sieve_quot (by rw [pow_two]; exact h2) (by norm_num) ha h3 h4, ← freeQ_iff (by omega) hd,
      h6]
    constructor
    · intro h7; exact .inr ⟨by rintro rfl; simp at h3, h7⟩
    · rintro (rfl | ⟨-, h7⟩)
      · simp at h3
      · exact h7

/-- **p. 127**: Euler's list of the `a` for which `(aa + 1)/10` is prime. -/
def tenthRoots : List ℕ :=
  [3, 7, 13, 17, 23, 27, 33, 37, 53, 63, 67, 77, 87, 97, 103, 113, 127, 137, 147, 153, 163, 167,
   197, 223, 227, 247, 263, 267, 277, 283, 287, 297, 303, 323, 347, 363, 367, 373, 383, 397, 417,
   427, 433, 453, 503, 513, 517, 527, 533, 537, 547, 553, 573, 587, 617, 627, 637, 653, 673, 677,
   683, 753, 763, 773, 777, 797, 817, 823, 833, 847, 867, 873, 877, 883, 913, 917, 923, 927, 933,
   937, 947, 953, 963, 997, 1047, 1053, 1063, 1073, 1103, 1117, 1137, 1147, 1163, 1167, 1173,
   1187, 1197, 1213, 1233, 1247, 1273, 1337, 1367, 1377, 1387, 1397, 1413, 1417, 1423, 1447, 1473,
   1497]

/-- **p. 127**: the list for `(aa + 1)/10` is right, but that `3` gives `1` and that `553` stands in
it wrongly (`slip_553`). -/
@[euler "E283, 127"]
theorem list_tenth {a : ℕ} (h : a ≤ 1500) (h10 : 10 ∣ a ^ 2 + 1) :
    ((a ^ 2 + 1) / 10).Prime ↔ a ≠ 3 ∧ a ≠ 553 ∧ a ∈ tenthRoots := by
  have key : ∀ a < 1501, (a * a + 1) % 10 ≠ 0 ∨ a ≤ 9 ∨
      (10 * ((a * a + 1) / 10) = a * a + 1 ∧ a < (a * a + 1) / 10 ∧ (a * a + 1) / 10 % 2 = 1 ∧
        (freeQ a ((a * a + 1) / 10) = true ↔ a ≠ 553 ∧ a ∈ tenthRoots)) := by decide +kernel
  rw [pow_two] at h10 ⊢
  rcases key a (by omega) with h1 | h1 | ⟨h2, h3, h4, h6⟩
  · omega
  · interval_cases a <;> first
      | omega
      | exact iff_of_true (by norm_num) (by decide)
      | exact iff_of_false (by norm_num) (by decide)
  · have hd : (a * a + 1) / 10 ∣ a ^ 2 + 1 := by rw [pow_two]; exact Dvd.intro_left _ h2
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h3)
    rw [sieve_quot (by rw [pow_two]; exact h2) (by norm_num) ha h3 h4, ← freeQ_iff (by omega) hd,
      h6]
    exact ⟨fun h7 ↦ ⟨by rintro rfl; norm_num at h3, h7⟩, fun h7 ↦ h7.2⟩

/-! ### The table of divisors (pp. 128–153) -/

set_option maxRecDepth 100000 in
-- a list of 1500 rows
/-- **pp. 128–153**: the table of divisors, as printed: beside each `a` up to `1500`, the prime
divisors of `aa + 1` with their exponents, those not above `a` (and up to `100` often the greater
ones too). The roots misprinted `92`, `29` and `1560` (for `1362`, `1439`, `1460`) are set right;
the doubtful exponent under `1443` is read `3`. -/
def divisorTable : List (ℕ × List (ℕ × ℕ)) :=
  [(1, [(2, 1)]), (2, [(5, 1)]), (3, [(2, 1), (5, 1)]), (4, [(17, 1)]), (5, [(2, 1), (13, 1)]),
   (6, [(37, 1)]), (7, [(2, 1), (5, 2)]), (8, [(5, 1), (13, 1)]), (9, [(2, 1), (41, 1)]),
   (10, [(101, 1)]), (11, [(2, 1), (61, 1)]), (12, [(5, 1), (29, 1)]),
   (13, [(2, 1), (5, 1), (17, 1)]), (14, [(197, 1)]), (15, [(2, 1), (113, 1)]), (16, [(257, 1)]),
   (17, [(2, 1), (5, 1), (29, 1)]), (18, [(5, 2), (13, 1)]), (19, [(2, 1), (181, 1)]),
   (20, [(401, 1)]), (21, [(2, 1), (13, 1), (17, 1)]), (22, [(5, 1), (97, 1)]),
   (23, [(2, 1), (5, 1), (53, 1)]), (24, [(577, 1)]), (25, [(2, 1), (313, 1)]), (26, [(677, 1)]),
   (27, [(2, 1), (5, 1), (73, 1)]), (28, [(5, 1), (157, 1)]), (29, [(2, 1), (421, 1)]),
   (30, [(17, 1), (53, 1)]), (31, [(2, 1), (13, 1), (37, 1)]), (32, [(5, 2), (41, 1)]),
   (33, [(2, 1), (5, 1), (109, 1)]), (34, [(13, 1), (89, 1)]), (35, [(2, 1), (613, 1)]),
   (36, [(1297, 1)]), (37, [(2, 1), (5, 1), (137, 1)]), (38, [(5, 1), (17, 2)]),
   (39, [(2, 1), (761, 1)]), (40, [(1601, 1)]), (41, [(2, 1), (29, 2)]), (42, [(5, 1), (353, 1)]),
   (43, [(2, 1), (5, 2), (37, 1)]), (44, [(13, 1), (149, 1)]), (45, [(2, 1), (1013, 1)]),
   (46, [(29, 1), (73, 1)]), (47, [(2, 1), (5, 1), (13, 1), (17, 1)]), (48, [(5, 1), (461, 1)]),
   (49, [(2, 1), (1201, 1)]), (50, [(41, 1), (61, 1)]), (51, [(2, 1), (1301, 1)]),
   (52, [(5, 1), (541, 1)]), (53, [(2, 1), (5, 1), (281, 1)]), (54, [(2917, 1)]),
   (55, [(2, 1), (17, 1), (89, 1)]), (56, [(3137, 1)]), (57, [(2, 1), (5, 3), (13, 1)]),
   (58, [(5, 1), (673, 1)]), (59, [(2, 1), (1741, 1)]), (60, [(13, 1), (277, 1)]),
   (61, [(2, 1), (1861, 1)]), (62, [(5, 1), (769, 1)]), (63, [(2, 1), (5, 1), (397, 1)]),
   (64, [(17, 1), (241, 1)]), (65, [(2, 1), (2113, 1)]), (66, [(4357, 1)]),
   (67, [(2, 1), (5, 1), (449, 1)]), (68, [(5, 3), (37, 1)]), (69, [(2, 1), (2381, 1)]),
   (70, [(13, 2), (29, 1)]), (71, [(2, 1), (2521, 1)]), (72, [(5, 1), (17, 1), (61, 1)]),
   (73, [(2, 1), (5, 1), (13, 1), (41, 1)]), (74, []), (75, [(2, 1), (29, 1), (97, 1)]),
   (76, [(53, 1), (109, 1)]), (77, [(2, 1), (5, 1), (593, 1)]), (78, [(5, 1)]), (79, [(2, 1)]),
   (80, [(37, 1), (173, 1)]), (81, [(2, 1), (17, 1)]), (82, [(5, 2), (193, 1), (269, 1)]),
   (83, [(2, 1), (5, 1), (13, 1), (53, 1)]), (84, []), (85, [(2, 1)]), (86, [(13, 1), (569, 1)]),
   (87, [(2, 1), (5, 1)]), (88, [(5, 1)]), (89, [(2, 1), (17, 1), (233, 1)]), (90, []),
   (91, [(2, 1), (41, 1), (101, 1)]), (92, [(5, 1)]), (93, [(2, 1), (5, 2), (173, 1)]), (94, []),
   (95, [(2, 1)]), (96, [(13, 1), (709, 1)]), (97, [(2, 1), (5, 1)]),
   (98, [(5, 1), (17, 1), (113, 1)]), (99, [(2, 1), (13, 2), (29, 1)]), (100, [(73, 1), (137, 1)]),
   (101, [(2, 1)]), (102, [(5, 1)]), (103, [(2, 1), (5, 1)]), (104, [(29, 1)]),
   (105, [(2, 1), (37, 1)]), (106, [(17, 1)]), (107, [(2, 1), (5, 2)]), (108, [(5, 1)]),
   (109, [(2, 1), (13, 1)]), (110, []), (111, [(2, 1), (61, 1), (101, 1)]),
   (112, [(5, 1), (13, 1)]), (113, [(2, 1), (5, 1)]), (114, [(41, 1)]), (115, [(2, 1), (17, 1)]),
   (116, []), (117, [(2, 1), (5, 1), (37, 2)]), (118, [(5, 2)]), (119, [(2, 1), (73, 1), (97, 1)]),
   (120, []), (121, [(2, 1)]), (122, [(5, 1), (13, 1)]), (123, [(2, 1), (5, 1), (17, 1), (89, 1)]),
   (124, []), (125, [(2, 1), (13, 1)]), (126, []), (127, [(2, 1), (5, 1)]),
   (128, [(5, 1), (29, 1), (113, 1)]), (129, [(2, 1), (53, 1)]), (130, []), (131, [(2, 1)]),
   (132, [(5, 2), (17, 1), (41, 1)]), (133, [(2, 1), (5, 1), (29, 1), (61, 1)]), (134, []),
   (135, [(2, 1), (13, 1)]), (136, [(53, 1)]), (137, [(2, 1), (5, 1)]), (138, [(5, 1), (13, 1)]),
   (139, [(2, 1)]), (140, [(17, 1)]), (141, [(2, 1)]), (142, [(5, 1), (37, 1), (109, 1)]),
   (143, [(2, 1), (5, 2)]), (144, [(89, 1)]), (145, [(2, 1)]), (146, []), (147, [(2, 1), (5, 1)]),
   (148, [(5, 1), (13, 1)]), (149, [(2, 1), (17, 1)]), (150, []), (151, [(2, 1), (13, 1)]),
   (152, [(5, 1)]), (153, [(2, 1), (5, 1)]), (154, [(37, 1)]), (155, [(2, 1), (41, 1)]), (156, []),
   (157, [(2, 1), (5, 2), (17, 1), (29, 1)]), (158, [(5, 1)]), (159, [(2, 1)]), (160, []),
   (161, [(2, 1), (13, 1)]), (162, [(5, 1), (29, 1)]), (163, [(2, 1), (5, 1)]), (164, [(13, 1)]),
   (165, [(2, 1)]), (166, [(17, 1)]), (167, [(2, 1), (5, 1)]), (168, [(5, 2)]), (169, [(2, 1)]),
   (170, []), (171, [(2, 1)]), (172, [(5, 1), (61, 1), (97, 1)]),
   (173, [(2, 1), (5, 1), (41, 1), (73, 1)]), (174, [(13, 1), (17, 1), (137, 1)]), (175, [(2, 1)]),
   (176, []), (177, [(2, 1), (5, 1), (13, 1)]), (178, [(5, 1)]), (179, [(2, 1), (37, 1)]),
   (180, []), (181, [(2, 1)]), (182, [(5, 4), (53, 1)]), (183, [(2, 1), (5, 1), (17, 1)]),
   (184, []), (185, [(2, 1), (109, 1), (157, 1)]), (186, [(29, 1)]),
   (187, [(2, 1), (5, 1), (13, 1)]), (188, [(5, 1)]), (189, [(2, 1), (53, 1)]), (190, [(13, 1)]),
   (191, [(2, 1), (17, 1), (29, 1), (37, 1)]), (192, [(5, 1), (73, 1), (101, 1)]),
   (193, [(2, 1), (5, 3), (149, 1)]), (194, [(61, 1)]), (195, [(2, 1)]), (196, [(41, 1)]),
   (197, [(2, 1), (5, 1)]), (198, [(5, 1)]), (199, [(2, 1)]), (200, [(13, 1), (17, 1), (181, 1)]),
   (201, [(2, 1)]), (202, [(5, 1)]), (203, [(2, 1), (5, 1), (13, 1)]), (204, []), (205, [(2, 1)]),
   (206, []), (207, [(2, 1), (5, 2)]), (208, [(5, 1), (17, 1)]), (209, [(2, 1)]), (210, []),
   (211, [(2, 1), (113, 1), (197, 1)]), (212, [(5, 1), (89, 1), (101, 1)]),
   (213, [(2, 1), (5, 1), (13, 1)]), (214, [(41, 1)]), (215, [(2, 1), (29, 1)]),
   (216, [(13, 1), (37, 1), (97, 1)]), (217, [(2, 1), (5, 1), (17, 1)]), (218, [(5, 2)]),
   (219, [(2, 1)]), (220, [(29, 1)]), (221, [(2, 1)]), (222, [(5, 1)]), (223, [(2, 1), (5, 1)]),
   (224, []), (225, [(2, 1), (17, 1)]), (226, [(13, 1)]), (227, [(2, 1), (5, 1)]),
   (228, [(5, 1), (37, 1)]), (229, [(2, 1), (13, 1)]), (230, []), (231, [(2, 1)]), (232, [(5, 2)]),
   (233, [(2, 1), (5, 1), (61, 1), (89, 1)]), (234, [(17, 1)]), (235, [(2, 1), (53, 1)]), (236, []),
   (237, [(2, 1), (5, 1), (41, 1), (137, 1)]), (238, [(5, 1)]), (239, [(2, 1), (13, 4)]), (240, []),
   (241, [(2, 1), (113, 1)]), (242, [(5, 1), (13, 1), (17, 1), (53, 1)]), (243, [(2, 1), (5, 2)]),
   (244, [(29, 1)]), (245, [(2, 1)]), (246, [(73, 1)]), (247, [(2, 1), (5, 1)]), (248, [(5, 1)]),
   (249, [(2, 1), (29, 1)]), (250, []), (251, [(2, 1), (17, 2), (109, 1)]),
   (252, [(5, 1), (13, 1)]), (253, [(2, 1), (5, 1), (37, 1), (173, 1)]), (254, [(149, 1)]),
   (255, [(2, 1), (13, 1), (41, 1), (61, 1)]), (256, []), (257, [(2, 1), (5, 2)]), (258, [(5, 1)]),
   (259, [(2, 1), (17, 1)]), (260, []), (261, [(2, 1)]), (262, [(5, 1)]), (263, [(2, 1), (5, 1)]),
   (264, []), (265, [(2, 1), (13, 1), (37, 1), (73, 1)]), (266, [(173, 1)]),
   (267, [(2, 1), (5, 1)]), (268, [(5, 2), (13, 2), (17, 1)]), (269, [(2, 1), (97, 1)]), (270, []),
   (271, [(2, 1)]), (272, [(5, 1)]), (273, [(2, 1), (5, 1), (29, 1), (257, 1)]), (274, [(193, 1)]),
   (275, [(2, 1)]), (276, [(17, 1)]), (277, [(2, 1), (5, 1)]),
   (278, [(5, 1), (13, 1), (29, 1), (41, 1)]), (279, [(2, 1)]), (280, []), (281, [(2, 1), (13, 1)]),
   (282, [(5, 2)]), (283, [(2, 1), (5, 1)]), (284, []), (285, [(2, 1), (17, 1)]), (286, [(157, 1)]),
   (287, [(2, 1), (5, 1)]), (288, [(5, 1), (53, 1)]), (289, [(2, 1)]), (290, [(37, 1)]),
   (291, [(2, 1), (13, 1)]), (292, [(5, 1)]), (293, [(2, 1), (5, 2), (17, 1), (101, 1)]),
   (294, [(13, 1), (61, 1), (109, 1)]), (295, [(2, 1), (53, 1)]), (296, [(41, 1)]),
   (297, [(2, 1), (5, 1)]), (298, [(5, 1)]), (299, [(2, 1)]), (300, []), (301, [(2, 1), (89, 1)]),
   (302, [(5, 1), (17, 1), (37, 1), (29, 1)]), (303, [(2, 1), (5, 1)]), (304, [(13, 1)]),
   (305, [(2, 1), (193, 1), (241, 1)]), (306, []), (307, [(2, 1), (5, 3), (13, 1), (29, 1)]),
   (308, [(5, 1)]), (309, [(2, 1)]), (310, [(17, 1)]), (311, [(2, 1), (137, 1)]), (312, [(5, 1)]),
   (313, [(2, 1), (5, 1), (97, 1), (101, 1)]), (314, []), (315, [(2, 1)]), (316, [(61, 1)]),
   (317, [(2, 1), (5, 1), (13, 1)]), (318, [(5, 3)]), (319, [(2, 1), (17, 1), (41, 1), (73, 1)]),
   (320, [(13, 1)]), (321, [(2, 1)]), (322, [(5, 1), (89, 1), (233, 1)]), (323, [(2, 1), (5, 1)]),
   (324, [(113, 1)]), (325, [(2, 1)]), (326, []), (327, [(2, 1), (5, 1), (17, 2), (37, 1)]),
   (328, [(5, 1)]), (329, [(2, 1)]), (330, [(13, 1)]), (331, [(2, 1), (29, 1)]), (332, [(5, 2)]),
   (333, [(2, 1), (5, 1), (13, 1)]), (334, [(281, 1)]), (335, [(2, 1)]),
   (336, [(17, 1), (229, 1), (29, 1)]), (337, [(2, 1), (5, 1), (41, 1), (277, 1)]),
   (338, [(5, 1), (73, 1), (313, 1)]), (339, [(2, 1), (37, 1)]), (340, []),
   (341, [(2, 1), (53, 1)]), (342, [(5, 1), (149, 1), (157, 1)]),
   (343, [(2, 1), (5, 2), (13, 1), (181, 1)]), (344, [(17, 1)]), (345, [(2, 1)]), (346, [(13, 1)]),
   (347, [(2, 1), (5, 1)]), (348, [(5, 1), (53, 1)]), (349, [(2, 1)]), (350, []),
   (351, [(2, 1), (229, 1), (269, 1)]), (352, [(5, 1)]), (353, [(2, 1), (5, 1), (17, 1)]),
   (354, [(113, 1)]), (355, [(2, 1), (61, 1)]), (356, [(13, 1)]), (357, [(2, 1), (5, 2)]),
   (358, [(5, 1)]), (359, [(2, 1), (13, 1)]), (360, [(41, 1), (109, 1), (29, 1)]),
   (361, [(2, 1), (17, 1)]), (362, [(5, 1)]), (363, [(2, 1), (5, 1)]), (364, [(37, 1)]),
   (365, [(2, 1), (29, 1)]), (366, [(97, 1)]), (367, [(2, 1), (5, 1)]), (368, [(5, 2)]),
   (369, [(2, 1), (13, 1)]), (370, [(17, 1)]), (371, [(2, 1)]), (372, [(5, 1), (13, 1)]),
   (373, [(2, 1), (5, 1)]), (374, [(137, 1)]), (375, [(2, 1)]), (376, [(37, 1)]),
   (377, [(2, 1), (5, 1), (61, 1), (233, 1)]), (378, [(5, 1), (17, 1), (41, 2)]), (379, [(2, 1)]),
   (380, [(197, 1)]), (381, [(2, 1), (181, 1)]), (382, [(5, 2), (13, 1)]), (383, [(2, 1), (5, 1)]),
   (384, []), (385, [(2, 1), (13, 1)]), (386, []), (387, [(2, 1), (5, 1), (17, 1)]),
   (388, [(5, 1)]), (389, [(2, 1), (29, 1)]), (390, [(89, 1)]), (391, [(2, 1)]),
   (392, [(5, 1), (73, 1)]), (393, [(2, 1), (5, 2)]), (394, [(53, 1), (101, 1), (29, 1)]),
   (395, [(2, 1), (13, 1), (17, 1), (353, 1)]), (396, []), (397, [(2, 1), (5, 1)]),
   (398, [(5, 1), (13, 1)]), (399, [(2, 1)]), (400, []), (401, [(2, 1), (37, 1), (41, 1), (53, 1)]),
   (402, [(5, 1)]), (403, [(2, 1), (5, 1), (109, 1), (149, 1)]), (404, [(17, 1)]), (405, [(2, 1)]),
   (406, []), (407, [(2, 1), (5, 2)]), (408, [(5, 1), (13, 2), (197, 1)]), (409, [(2, 1)]),
   (410, [(97, 1)]), (411, [(2, 1), (13, 1), (73, 1), (89, 1)]), (412, [(5, 1), (17, 1)]),
   (413, [(2, 1), (5, 1), (37, 1)]), (414, [(101, 1)]), (415, [(2, 1)]), (416, [(61, 1)]),
   (417, [(2, 1), (5, 1)]), (418, [(5, 2), (29, 1), (241, 1)]), (419, [(2, 1), (41, 1)]), (420, []),
   (421, [(2, 1), (13, 1), (17, 1), (401, 1)]), (422, [(5, 1)]), (423, [(2, 1), (5, 1), (29, 1)]),
   (424, [(13, 1)]), (425, [(2, 1)]), (426, [(173, 1)]), (427, [(2, 1), (5, 1)]), (428, [(5, 1)]),
   (429, [(2, 1), (17, 1)]), (430, []), (431, [(2, 1), (293, 1), (317, 1)]), (432, [(5, 3)]),
   (433, [(2, 1), (5, 1)]), (434, [(13, 1)]), (435, [(2, 1)]), (436, []),
   (437, [(2, 1), (5, 1), (13, 2), (113, 1)]), (438, [(5, 1), (17, 1), (37, 1), (61, 1)]),
   (439, [(2, 1), (173, 1)]), (440, []), (441, [(2, 1)]), (442, [(5, 1), (41, 1)]),
   (443, [(2, 1), (5, 4), (157, 1)]), (444, []), (445, [(2, 1)]), (446, [(17, 1)]),
   (447, [(2, 1), (5, 1), (13, 1), (53, 1), (29, 1)]), (448, [(5, 1), (137, 1), (293, 1)]),
   (449, [(2, 1)]), (450, [(13, 1), (37, 1), (421, 1)]), (451, [(2, 1)]), (452, [(5, 1), (29, 1)]),
   (453, [(2, 1), (5, 1)]), (454, [(53, 1)]), (455, [(2, 1), (17, 1)]), (456, [(269, 1)]),
   (457, [(3, 1), (5, 2)]), (458, [(5, 1)]), (459, [(2, 1)]), (460, [(13, 1), (41, 1), (397, 1)]),
   (461, [(2, 1)]), (462, [(5, 1)]), (463, [(2, 1), (5, 1), (13, 1), (17, 1), (97, 1)]), (464, []),
   (465, [(2, 1), (73, 1)]), (466, []), (467, [(2, 1), (5, 1), (113, 1), (193, 1)]),
   (468, [(5, 2)]), (469, [(2, 1), (109, 1)]), (470, []), (471, [(2, 1)]), (472, [(5, 1), (17, 1)]),
   (473, [(2, 1), (5, 1), (13, 1)]), (474, []), (475, [(2, 1), (37, 1)]), (476, [(13, 1), (29, 1)]),
   (477, [(2, 1), (5, 1), (61, 1), (373, 1)]), (478, [(5, 1)]), (479, [(2, 1), (89, 1)]),
   (480, [(17, 1)]), (481, [(2, 1), (29, 1)]), (482, [(5, 2)]), (483, [(2, 1), (5, 1), (41, 1)]),
   (484, [(73, 1)]), (485, [(2, 1), (337, 1), (349, 1)]), (486, [(13, 1)]),
   (487, [(2, 1), (5, 1), (37, 1)]), (488, [(5, 1)]), (489, [(2, 1), (13, 1), (17, 1)]), (490, []),
   (491, [(2, 1), (149, 1)]), (492, [(5, 1)]), (493, [(2, 1), (5, 2)]), (494, [(277, 1)]),
   (495, [(2, 1), (101, 1)]), (496, []), (497, [(2, 1), (5, 1), (17, 1)]),
   (498, [(5, 1), (193, 1), (257, 1)]), (499, [(2, 1), (13, 1), (61, 1), (157, 1)]),
   (500, [(53, 2), (89, 1)]), (501, [(2, 1), (41, 1)]), (502, [(5, 1), (13, 1)]),
   (503, [(2, 1), (5, 1)]), (504, [(389, 1)]), (505, [(2, 1), (29, 1)]), (506, [(17, 1)]),
   (507, [(2, 1), (5, 2), (97, 1)]), (508, [(5, 1)]), (509, [(2, 1), (281, 1), (461, 1)]),
   (510, [(29, 1)]), (511, [(2, 1), (137, 1)]), (512, [(5, 1), (13, 1), (37, 1), (109, 1)]),
   (513, [(2, 1), (5, 1)]), (514, [(17, 1)]), (515, [(2, 1), (13, 1), (101, 2)]), (516, [(449, 1)]),
   (517, [(2, 1), (5, 1)]), (518, [(5, 2)]), (519, [(2, 1)]), (520, [(317, 1)]), (521, [(2, 1)]),
   (522, [(5, 1)]), (523, [(2, 1), (5, 1), (17, 1)]), (524, [(37, 1), (41, 1), (181, 1)]),
   (525, [(2, 1), (13, 1)]), (526, [(337, 1)]), (527, [(2, 1), (5, 1)]), (528, [(5, 1), (13, 1)]),
   (529, [(2, 1)]), (530, [(257, 1)]), (531, [(2, 1), (17, 1)]), (532, [(5, 2)]),
   (533, [(2, 1), (5, 1)]), (534, [(29, 1)]), (535, [(2, 1)]), (536, []), (537, [(2, 1), (5, 1)]),
   (538, [(5, 1), (13, 1), (61, 1), (73, 1)]), (539, [(2, 1), (29, 1)]), (540, [(17, 2)]),
   (541, [(2, 1), (13, 1)]), (542, [(5, 1), (41, 1)]), (543, [(2, 1), (5, 2)]), (544, []),
   (545, [(2, 1)]), (546, [(241, 1)]), (547, [(2, 1), (5, 1)]), (548, [(5, 1), (17, 1)]),
   (549, [(2, 1), (37, 1)]), (550, [(113, 1)]), (551, [(2, 1), (13, 1)]),
   (552, [(5, 1), (149, 1), (409, 1)]), (553, [(2, 1), (5, 1)]), (554, [(13, 1)]),
   (555, [(2, 1), (233, 1)]), (556, []), (557, [(2, 1), (5, 3), (17, 1), (73, 1)]), (558, [(5, 1)]),
   (559, [(2, 1)]), (560, [(61, 1), (97, 1)]), (561, [(2, 1), (37, 1)]),
   (562, [(5, 1), (181, 1), (349, 1)]), (563, [(2, 1), (5, 1), (29, 1)]), (564, [(13, 1)]),
   (565, [(2, 1), (17, 1), (41, 1), (229, 1)]), (566, [(457, 1)]), (567, [(2, 1), (5, 1), (13, 1)]),
   (568, [(5, 3), (89, 1), (29, 1)]), (569, [(2, 1)]), (570, []), (571, [(2, 1)]), (572, [(5, 1)]),
   (573, [(2, 1), (5, 1)]), (574, [(17, 1)]), (575, [(2, 1)]), (576, []),
   (577, [(2, 1), (5, 1), (13, 2), (197, 1)]), (578, [(5, 1), (109, 1)]), (579, [(2, 1)]),
   (580, [(13, 1), (113, 1), (229, 1)]), (581, [(2, 1)]), (582, [(5, 2), (17, 1)]),
   (583, [(2, 1), (5, 1), (41, 1)]), (584, []), (585, [(2, 1), (137, 1)]), (586, [(37, 1)]),
   (587, [(2, 1), (5, 1)]), (588, [(5, 1)]), (589, [(2, 1), (89, 1)]), (590, [(13, 1)]),
   (591, [(2, 1), (17, 1)]), (592, [(5, 1), (29, 1)]), (593, [(2, 1), (5, 2), (13, 1), (541, 1)]),
   (594, []), (595, [(2, 1)]), (596, [(101, 1)]), (597, [(2, 1), (5, 1), (29, 1)]),
   (598, [(5, 1), (37, 1)]), (599, [(2, 1), (17, 1), (61, 1), (173, 1)]), (600, [(157, 1)]),
   (601, [(2, 1), (313, 1), (577, 1)]), (602, [(5, 1)]), (603, [(2, 1), (5, 1), (13, 1)]),
   (604, [(97, 1)]), (605, [(2, 1), (197, 1)]), (606, [(13, 2), (41, 1), (53, 1)]),
   (607, [(2, 1), (5, 2)]), (608, [(5, 1), (17, 1)]), (609, [(2, 1)]), (610, [(233, 1)]),
   (611, [(2, 1), (73, 1)]), (612, [(5, 1), (173, 1), (433, 1)]), (613, [(2, 1), (5, 1), (53, 1)]),
   (614, [(277, 1)]), (615, [(2, 1), (281, 1)]), (616, [(13, 1), (17, 2), (101, 1)]),
   (617, [(2, 1), (5, 1)]), (618, [(5, 2)]), (619, [(2, 1), (13, 1)]), (620, [(269, 1)]),
   (621, [(2, 1), (61, 1), (109, 1), (29, 1)]), (622, [(5, 1)]), (623, [(2, 1), (5, 1), (37, 1)]),
   (624, [(41, 1)]), (625, [(2, 1), (17, 1)]), (626, [(29, 1)]), (627, [(2, 1), (5, 1)]),
   (628, [(5, 1)]), (629, [(2, 1), (13, 1)]), (630, [(73, 1)]), (631, [(2, 1)]),
   (632, [(5, 2), (13, 1)]), (633, [(2, 1), (5, 1), (17, 1)]), (634, []), (635, [(2, 1), (37, 1)]),
   (636, []), (637, [(2, 1), (5, 1)]), (638, [(5, 1)]), (639, [(2, 1)]), (640, [(149, 1)]),
   (641, [(2, 1)]), (642, [(5, 1), (13, 1), (17, 1), (373, 1)]), (643, [(2, 1), (5, 2)]), (644, []),
   (645, [(2, 1), (13, 1)]), (646, []), (647, [(2, 1), (5, 1), (41, 1)]),
   (648, [(5, 1), (137, 1), (613, 1)]), (649, [(2, 1)]), (650, [(17, 1), (29, 1)]),
   (651, [(2, 1), (313, 1)]), (652, [(5, 1)]), (653, [(2, 1), (5, 1)]), (654, []),
   (655, [(2, 1), (13, 1), (569, 1), (29, 1)]), (656, [(157, 1)]),
   (657, [(2, 1), (5, 2), (89, 1), (97, 1)]), (658, [(5, 1), (13, 1)]),
   (659, [(2, 1), (17, 1), (53, 1), (241, 1)]), (660, [(37, 1), (61, 1), (193, 1)]),
   (661, [(2, 1)]), (662, [(5, 1)]), (663, [(2, 1), (5, 1), (113, 1), (389, 1)]), (664, [(353, 1)]),
   (665, [(2, 1), (41, 1)]), (666, [(53, 1)]), (667, [(2, 1), (5, 1), (17, 1)]),
   (668, [(5, 2), (13, 1)]), (669, [(2, 1)]), (670, [(593, 1)]), (671, [(2, 1), (13, 1)]),
   (672, [(5, 1), (37, 1)]), (673, [(2, 1), (5, 1)]), (674, []),
   (675, [(2, 1), (409, 1), (557, 1)]), (676, [(17, 1)]), (677, [(2, 1), (5, 1)]),
   (678, [(5, 1), (89, 1)]), (679, [(2, 1), (29, 1)]), (680, []), (681, [(2, 1), (13, 1)]),
   (682, [(5, 3), (61, 2)]), (683, [(2, 1), (5, 1)]), (684, [(13, 1), (17, 1), (73, 1), (29, 1)]),
   (685, [(2, 1)]), (686, []), (687, [(2, 1), (5, 1), (109, 1), (433, 1)]),
   (688, [(5, 1), (41, 1)]), (689, [(2, 1)]), (690, []), (691, [(2, 1), (193, 1)]), (692, [(5, 1)]),
   (693, [(2, 1), (5, 3), (12, 1), (113, 1)]), (694, [(13, 1)]), (695, [(2, 1)]), (696, []),
   (697, [(2, 1), (5, 1), (13, 1), (37, 1), (101, 1)]), (698, [(5, 1)]), (699, [(2, 1)]), (700, []),
   (701, [(2, 1), (17, 1), (97, 1), (149, 1)]), (702, [(5, 1)]),
   (703, [(2, 1), (5, 1), (73, 1), (677, 1)]), (704, []), (705, [(2, 1), (181, 1)]),
   (706, [(41, 1)]), (707, [(2, 1), (5, 2), (13, 1)]), (708, [(5, 1), (29, 1)]),
   (709, [(2, 1), (37, 1)]), (710, [(13, 1), (17, 1)]), (711, [(2, 1)]), (712, [(5, 1), (53, 1)]),
   (713, [(2, 1), (5, 1), (29, 1)]), (714, []), (715, [(2, 1)]), (716, []),
   (717, [(2, 1), (5, 1), (101, 1), (509, 1)]), (718, [(5, 2), (17, 1)]), (719, [(2, 1), (53, 1)]),
   (720, [(13, 1)]), (721, [(2, 1), (61, 1)]), (722, [(5, 1), (137, 1)]),
   (723, [(2, 1), (5, 1), (13, 1)]), (724, [(293, 1)]), (725, [(2, 1), (269, 1)]),
   (726, [(601, 1)]), (727, [(2, 1), (5, 1), (17, 1)]), (728, [(5, 1)]), (729, [(2, 1), (41, 1)]),
   (730, [(109, 1)]), (731, [(2, 1), (397, 1), (673, 1)]), (732, [(5, 2)]),
   (733, [(2, 1), (5, 1), (29, 1)]), (734, [(37, 1)]), (735, [(2, 1), (17, 1)]), (736, [(13, 1)]),
   (737, [(2, 1), (5, 1), (13, 1)]), (738, [(5, 1)]), (739, [(2, 1)]), (740, []),
   (741, [(2, 1), (293, 1)]), (742, [(5, 1), (29, 1)]), (743, [(2, 1), (5, 2), (61, 1), (181, 1)]),
   (744, [(17, 1)]), (745, [(2, 1)]), (746, [(13, 2), (37, 1), (89, 1)]),
   (747, [(2, 1), (5, 1), (41, 1)]), (748, [(5, 1), (317, 1), (353, 1)]), (749, [(2, 1), (13, 1)]),
   (750, []), (751, [(2, 1)]), (752, [(5, 1), (17, 1)]), (753, [(2, 1), (5, 1)]), (754, [(97, 1)]),
   (755, [(2, 1), (257, 1)]), (756, [(521, 1)]), (757, [(2, 1), (5, 2), (73, 1), (157, 1)]),
   (758, [(5, 1)]), (759, [(2, 1), (13, 1)]), (760, []), (761, [(2, 1), (17, 1)]),
   (762, [(5, 1), (13, 1)]), (763, [(2, 1), (5, 1)]), (764, []), (765, [(2, 1), (53, 1)]),
   (766, [(29, 1)]), (767, [(2, 1), (5, 1), (89, 1), (661, 1)]), (768, [(5, 2)]),
   (769, [(2, 1), (17, 1)]), (770, [(41, 1)]), (771, [(2, 1), (37, 1), (277, 1), (29, 1)]),
   (772, [(5, 1), (13, 1), (53, 1), (173, 1)]), (773, [(2, 1), (5, 1)]), (774, [(197, 1)]),
   (775, [(2, 1), (13, 2)]), (776, [(73, 2), (113, 1)]), (777, [(2, 1), (5, 1)]),
   (778, [(5, 1), (17, 1)]), (779, [(2, 1)]), (780, []), (781, [(2, 1)]),
   (782, [(5, 2), (61, 1), (401, 1)]), (783, [(2, 1), (5, 1), (37, 1)]), (784, []),
   (785, [(2, 1), (13, 1), (137, 1), (173, 1)]), (786, [(17, 1)]),
   (787, [(2, 1), (5, 1), (241, 1), (257, 1)]), (788, [(5, 1), (13, 1), (41, 1), (233, 1)]),
   (789, [(2, 1), (149, 1)]), (790, [(281, 1)]), (791, [(2, 1)]), (792, [(5, 1)]),
   (793, [(2, 1), (5, 2)]), (794, [(229, 1)]), (795, [(2, 1), (17, 1), (29, 1), (641, 1)]),
   (796, [(109, 1)]), (797, [(2, 1), (5, 1)]), (798, [(5, 1), (13, 1), (97, 1), (101, 1)]),
   (799, [(2, 1)]), (800, [(29, 2), (761, 1)]), (801, [(2, 1), (13, 1)]),
   (802, [(5, 1), (197, 1), (653, 1)]), (803, [(2, 1), (5, 1), (17, 1)]), (804, [(61, 1)]),
   (805, [(2, 1), (457, 1), (709, 1)]), (806, [(113, 1)]), (807, [(2, 1), (5, 4), (521, 1)]),
   (808, [(5, 1), (37, 1)]), (809, [(2, 1), (229, 1)]), (810, [(509, 1)]),
   (811, [(2, 1), (13, 1), (41, 1), (617, 1)]), (812, [(5, 1), (17, 1)]),
   (813, [(2, 1), (5, 1), (157, 1), (421, 1)]), (814, [(13, 1)]), (815, [(2, 1)]), (816, []),
   (817, [(2, 1), (5, 1)]), (818, [(5, 3), (53, 1), (101, 1)]), (819, [(2, 1)]),
   (820, [(17, 1), (37, 1)]), (821, [(2, 1)]), (822, [(5, 1), (337, 1), (401, 1)]),
   (823, [(2, 1), (5, 1)]), (824, [(13, 1), (29, 1)]), (825, [(2, 1), (53, 1)]), (826, []),
   (827, [(2, 1), (5, 1), (13, 1)]), (828, [(5, 1)]), (829, [(2, 1), (17, 2), (29, 1), (41, 1)]),
   (830, [(73, 1)]), (831, [(2, 1), (449, 1), (769, 1)]), (832, [(5, 2)]), (833, [(2, 1), (5, 1)]),
   (834, [(349, 1)]), (835, [(2, 1), (89, 1)]), (836, [(701, 1)]),
   (837, [(2, 1), (5, 1), (13, 1), (17, 1), (317, 1)]), (838, [(5, 1)]), (839, [(2, 1), (109, 1)]),
   (840, [(13, 1)]), (841, [(2, 1)]), (842, [(5, 1)]), (843, [(2, 1), (5, 2), (61, 1), (233, 1)]),
   (844, [(757, 1)]), (845, [(2, 1), (37, 1)]), (846, [(17, 1)]), (847, [(2, 1), (5, 1)]),
   (848, [(5, 1)]), (849, [(2, 1), (73, 1)]), (850, [(13, 1), (149, 1), (373, 1)]),
   (851, [(2, 1), (97, 1)]), (852, [(5, 1), (41, 1)]),
   (853, [(2, 1), (5, 1), (13, 1), (29, 1), (193, 1)]), (854, [(17, 1)]), (855, [(2, 1)]),
   (856, [(89, 1)]), (857, [(2, 1), (5, 2), (37, 1), (397, 1)]), (858, [(5, 1), (29, 1)]),
   (859, [(2, 1), (137, 1)]), (860, []), (861, [(2, 1)]), (862, [(5, 1)]),
   (863, [(2, 1), (5, 1), (13, 1), (17, 1), (337, 1)]), (864, []), (865, [(2, 1), (61, 1)]),
   (866, [(13, 1)]), (867, [(2, 1), (5, 1)]), (868, [(5, 2)]), (869, [(2, 1)]), (870, [(41, 1)]),
   (871, [(2, 1), (17, 1), (53, 1), (421, 1)]), (872, [(5, 1)]), (873, [(2, 1), (5, 1)]),
   (874, [(461, 1)]), (875, [(2, 1)]), (876, [(13, 1)]), (877, [(2, 1), (5, 1)]),
   (878, [(5, 1), (53, 1)]), (879, [(2, 1), (13, 1)]), (880, [(17, 1)]), (881, [(2, 1)]),
   (882, [(5, 2), (29, 2), (37, 1)]), (883, [(2, 1), (5, 1)]), (884, [(193, 1)]), (885, [(2, 1)]),
   (886, [(181, 1)]), (887, [(2, 1), (5, 1), (29, 1)]), (888, [(5, 1), (17, 1)]),
   (889, [(2, 1), (13, 1), (113, 1), (269, 1)]), (890, []), (891, [(2, 1), (277, 1)]),
   (892, [(5, 1), (13, 1)]), (893, [(2, 1), (5, 2), (41, 1), (389, 1)]), (894, [(37, 1)]),
   (895, [(2, 1), (97, 1)]), (896, [(281, 1)]), (897, [(2, 1), (5, 1), (17, 1)]), (898, [(5, 1)]),
   (899, [(2, 1), (101, 1)]), (900, [(241, 1)]), (901, [(2, 1)]), (902, [(5, 1), (13, 1)]),
   (903, [(2, 1), (5, 1), (73, 1)]), (904, [(61, 1)]), (905, [(2, 1), (13, 1), (17, 2), (109, 1)]),
   (906, []), (907, [(2, 1), (5, 2)]), (908, [(5, 1)]), (909, [(2, 1)]), (910, []),
   (911, [(2, 1), (41, 1), (349, 1), (29, 1)]), (912, [(5, 1)]), (913, [(2, 1), (5, 1)]),
   (914, [(17, 1), (157, 1), (331, 1)]), (915, [(2, 1), (13, 2)]), (916, [(29, 1)]),
   (917, [(2, 1), (5, 1)]), (918, [(5, 2), (13, 1)]), (919, [(2, 1), (37, 1), (101, 1), (113, 1)]),
   (920, []), (921, [(2, 1)]), (922, [(5, 1), (17, 1), (73, 1), (137, 1)]), (923, [(2, 1), (5, 1)]),
   (924, [(53, 1), (89, 1), (181, 1)]), (925, [(2, 1)]), (926, [(61, 1)]), (927, [(2, 1), (5, 1)]),
   (928, [(5, 1), (13, 1)]), (929, [(2, 1)]), (930, []),
   (931, [(2, 1), (13, 1), (17, 1), (37, 1), (53, 1)]), (932, [(5, 3)]), (933, [(2, 1), (5, 1)]),
   (934, [(41, 1)]), (935, [(2, 1)]), (936, []), (937, [(2, 1), (5, 1)]), (938, [(5, 1), (149, 1)]),
   (939, [(2, 1), (17, 1)]), (940, [(29, 1)]), (941, [(2, 1), (13, 1)]), (942, [(5, 1)]),
   (943, [(2, 1), (5, 3)]), (944, [(13, 2)]), (945, [(2, 1), (89, 1), (173, 1), (29, 1)]),
   (946, []), (947, [(2, 1), (5, 1)]), (948, [(5, 1), (17, 1), (97, 1), (109, 1)]), (949, [(2, 1)]),
   (950, []), (951, [(2, 1)]), (952, [(5, 1), (41, 1)]), (953, [(2, 1), (5, 1)]), (954, [(13, 1)]),
   (955, [(2, 1)]), (956, [(17, 1), (37, 1)]), (957, [(2, 1), (5, 2), (13, 1)]),
   (958, [(5, 1), (173, 1)]), (959, [(2, 1)]), (960, []), (961, [(2, 1), (409, 1)]),
   (962, [(5, 1)]), (963, [(2, 1), (5, 1)]), (964, [(313, 1)]),
   (965, [(2, 1), (17, 1), (61, 1), (449, 1)]), (966, []), (967, [(2, 1), (5, 1), (13, 1)]),
   (968, [(5, 2), (37, 1)]), (969, [(2, 1), (29, 1)]), (970, [(13, 1), (157, 1), (461, 1)]),
   (971, [(2, 1), (197, 1)]), (972, [(5, 1)]), (973, [(2, 1), (5, 1), (17, 1)]), (974, [(29, 1)]),
   (975, [(2, 1), (41, 1)]), (976, [(73, 1)]), (977, [(2, 1), (5, 1), (53, 1)]), (978, [(5, 1)]),
   (979, [(2, 1)]), (980, [(13, 1)]), (981, [(2, 1)]), (982, [(5, 2), (17, 1)]),
   (983, [(2, 1), (5, 1), (13, 1)]), (984, [(53, 1)]), (985, [(2, 1)]), (986, []),
   (987, [(2, 1), (5, 1), (61, 1)]), (988, [(5, 1)]), (989, [(2, 1)]), (990, [(17, 1)]),
   (991, [(2, 1)]), (992, [(5, 1), (97, 1)]), (993, [(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)]),
   (994, [(269, 1)]), (995, [(2, 1), (73, 1)]), (996, [(13, 1), (137, 1), (557, 1)]),
   (997, [(2, 1), (5, 1)]), (998, [(5, 1), (29, 1)]), (999, [(2, 1), (17, 1), (149, 1), (197, 1)]),
   (1000, [(101, 1)]), (1001, [(2, 1)]), (1002, [(5, 1), (113, 1)]),
   (1003, [(2, 1), (5, 1), (29, 1)]), (1004, []), (1005, [(2, 1), (37, 1)]), (1006, [(13, 1)]),
   (1007, [(2, 1), (5, 2), (17, 1)]), (1008, [(5, 1)]), (1009, [(2, 1), (13, 1)]), (1010, []),
   (1011, [(2, 1)]), (1012, [(5, 1), (257, 1), (797, 1)]), (1013, [(2, 1), (5, 1), (89, 1)]),
   (1014, [(109, 1)]), (1015, [(2, 1), (373, 1)]), (1016, [(17, 1), (41, 1)]),
   (1017, [(2, 1), (5, 1), (293, 1), (353, 1)]), (1018, [(5, 2)]), (1019, [(2, 1), (13, 1)]),
   (1020, [(101, 1)]), (1021, [(2, 1), (233, 1)]), (1022, [(5, 1), (13, 1)]),
   (1023, [(2, 1), (5, 1), (229, 1), (457, 1)]), (1024, [(17, 1)]), (1025, [(2, 1)]),
   (1026, [(61, 1)]), (1027, [(2, 1), (5, 1), (29, 1)]), (1028, [(5, 1), (241, 1), (877, 1)]),
   (1029, [(2, 1)]), (1030, [(37, 1), (53, 1), (541, 1)]), (1031, [(2, 1)]),
   (1032, [(5, 2), (13, 1), (29, 1), (113, 1)]), (1033, [(2, 1), (5, 1), (17, 1)]),
   (1034, [(41, 1), (89, 1), (293, 1)]), (1035, [(2, 1), (13, 1)]), (1036, []),
   (1037, [(2, 1), (5, 1), (53, 1)]), (1038, [(5, 1), (229, 1), (941, 1)]), (1039, [(2, 1)]),
   (1040, [(617, 1)]), (1041, [(2, 1), (17, 1)]), (1042, [(5, 1), (37, 1)]),
   (1043, [(2, 1), (5, 2)]), (1044, [(257, 1)]), (1045, [(2, 1), (13, 1), (97, 1), (433, 1)]),
   (1046, [(193, 1)]), (1047, [(2, 1), (5, 1)]), (1048, [(5, 1), (13, 1), (61, 1), (277, 1)]),
   (1049, [(2, 1), (73, 1)]), (1050, [(17, 1)]), (1051, [(2, 1)]),
   (1052, [(5, 1), (389, 1), (569, 1)]), (1053, [(2, 1), (5, 1)]), (1054, []), (1055, [(2, 1)]),
   (1056, [(29, 1)]), (1057, [(2, 1), (5, 3), (41, 1), (109, 1)]),
   (1058, [(5, 1), (13, 1), (17, 1), (1013, 1)]), (1059, [(2, 1), (137, 1)]), (1060, []),
   (1061, [(2, 1), (13, 1), (29, 1)]), (1062, [(5, 1)]), (1063, [(2, 1), (5, 1)]),
   (1064, [(857, 1)]), (1065, [(2, 1), (317, 1)]), (1066, []),
   (1067, [(2, 1), (5, 1), (17, 1), (37, 1), (181, 1)]), (1068, [(5, 5), (73, 1)]),
   (1069, [(2, 1)]), (1070, []), (1071, [(2, 1), (13, 1), (157, 1), (281, 1)]), (1072, [(5, 1)]),
   (1073, [(2, 1), (5, 1)]), (1074, [(13, 1)]), (1075, [(2, 1), (17, 1), (41, 1), (829, 1)]),
   (1076, [(233, 1)]), (1077, [(2, 1), (5, 1), (193, 1), (601, 1)]), (1078, [(5, 1)]),
   (1079, [(2, 1), (37, 1)]), (1080, [(773, 1)]), (1081, [(2, 1)]), (1082, [(5, 2)]),
   (1083, [(2, 1), (5, 1), (53, 1)]), (1084, [(13, 2), (17, 1), (409, 1)]),
   (1085, [(2, 1), (29, 1)]), (1086, [(733, 1)]),
   (1087, [(2, 1), (5, 1), (13, 1), (61, 1), (149, 1)]), (1088, [(5, 1)]),
   (1089, [(2, 1), (97, 1)]), (1090, [(29, 1), (53, 1)]), (1091, [(2, 1)]),
   (1092, [(5, 1), (17, 1)]), (1093, [(2, 1), (5, 2)]), (1094, []), (1095, [(2, 1)]), (1096, []),
   (1097, [(2, 1), (5, 1), (13, 1)]), (1098, [(5, 1), (41, 1)]), (1099, [(2, 1)]),
   (1100, [(13, 1)]), (1101, [(2, 1), (17, 1), (101, 1), (353, 1)]), (1102, [(5, 1), (89, 1)]),
   (1103, [(2, 1), (5, 1)]), (1104, [(37, 1)]), (1105, [(2, 1), (181, 1)]), (1106, []),
   (1107, [(2, 1), (5, 2)]), (1108, [(5, 1)]), (1109, [(2, 1), (17, 1), (61, 1), (593, 1)]),
   (1110, [(13, 1)]), (1111, [(2, 1)]), (1112, [(5, 1)]),
   (1113, [(2, 1), (5, 1), (13, 2), (733, 1)]), (1114, [(29, 1)]), (1115, [(2, 1), (113, 1)]),
   (1116, [(37, 1), (41, 1), (821, 1)]), (1117, [(2, 1), (5, 1)]),
   (1118, [(5, 2), (17, 2), (173, 1)]), (1119, [(2, 1), (29, 1)]), (1120, [(433, 1)]),
   (1121, [(2, 1), (101, 1)]), (1122, [(5, 1), (73, 1)]),
   (1123, [(2, 1), (5, 1), (13, 1), (89, 1), (109, 1)]), (1124, []), (1125, [(2, 1)]),
   (1126, [(13, 1), (17, 1)]), (1127, [(2, 1), (5, 1), (157, 1), (809, 1)]),
   (1128, [(5, 1), (397, 1), (641, 1)]), (1129, [(2, 1)]), (1130, [(577, 1)]),
   (1131, [(2, 1), (173, 1)]), (1132, [(5, 2)]), (1133, [(2, 1), (5, 1), (137, 1), (937, 1)]),
   (1134, [(541, 1)]), (1135, [(2, 1), (17, 1)]), (1136, [(13, 1), (53, 1)]),
   (1137, [(2, 1), (5, 1)]), (1138, [(5, 1)]), (1139, [(2, 1), (13, 1), (41, 1)]), (1140, []),
   (1141, [(2, 1), (37, 1), (73, 1), (241, 1)]), (1142, [(5, 1), (97, 1)]),
   (1143, [(2, 1), (5, 2), (17, 1), (29, 1), (53, 1)]), (1144, []), (1145, [(2, 1), (113, 1)]),
   (1146, []), (1147, [(2, 1), (5, 1)]), (1148, [(5, 1), (29, 1), (61, 1), (149, 1)]),
   (1149, [(2, 1), (13, 1)]), (1150, []), (1151, [(2, 1)]), (1152, [(5, 1), (13, 1), (17, 1)]),
   (1153, [(2, 1), (5, 1), (37, 1)]), (1154, [(317, 1)]), (1155, [(2, 1)]), (1156, []),
   (1157, [(2, 1), (5, 2), (41, 1), (653, 1)]), (1158, [(5, 1), (269, 1), (997, 1)]),
   (1159, [(2, 1), (337, 1)]), (1160, [(17, 1)]), (1161, [(2, 1)]), (1162, [(5, 1), (13, 1)]),
   (1163, [(2, 1), (5, 1)]), (1164, [(1061, 1)]), (1165, [(2, 1), (13, 1)]), (1166, [(109, 1)]),
   (1167, [(2, 1), (5, 1)]), (1168, [(5, 2), (197, 1), (277, 1)]), (1169, [(2, 1), (17, 1)]),
   (1170, [(61, 1)]), (1171, [(2, 1)]), (1172, [(5, 1), (29, 1)]), (1173, [(2, 1), (5, 1)]),
   (1174, []), (1175, [(2, 1), (13, 1)]), (1176, []),
   (1177, [(2, 1), (5, 1), (17, 1), (29, 1), (281, 1)]),
   (1178, [(5, 1), (13, 1), (37, 1), (577, 1)]), (1179, [(2, 1)]), (1180, [(41, 1)]),
   (1181, [(2, 1)]), (1182, [(5, 3)]), (1183, [(2, 1), (5, 1), (349, 1), (401, 1)]), (1184, []),
   (1185, [(2, 1)]), (1186, [(17, 1), (97, 1), (853, 1)]), (1187, [(2, 1), (5, 1)]),
   (1188, [(5, 1), (13, 1)]), (1189, [(2, 1), (53, 1)]), (1190, [(37, 1)]),
   (1191, [(2, 1), (13, 1), (89, 1), (613, 1)]), (1192, [(5, 1)]), (1193, [(2, 1), (5, 3)]),
   (1194, [(17, 2)]), (1195, [(2, 1), (73, 1)]), (1196, [(53, 1), (137, 1), (197, 1)]),
   (1197, [(2, 1), (5, 1)]), (1198, [(5, 1), (41, 1)]), (1199, [(2, 1)]), (1200, [(337, 1)]),
   (1201, [(2, 1), (13, 1), (29, 1)]), (1202, [(5, 1), (101, 1)]),
   (1203, [(2, 1), (5, 1), (17, 1)]), (1204, [(13, 1)]), (1205, [(2, 1)]), (1206, [(29, 1)]),
   (1207, [(2, 1), (5, 2)]), (1208, [(5, 1)]), (1209, [(2, 1), (61, 1)]), (1210, []),
   (1211, [(2, 1), (17, 1)]), (1212, [(5, 1), (89, 1)]), (1213, [(2, 1), (5, 1)]),
   (1214, [(13, 1), (73, 1)]), (1215, [(2, 1), (37, 1)]), (1216, [(661, 1)]),
   (1217, [(2, 1), (5, 1), (13, 1)]), (1218, [(5, 2)]), (1219, [(2, 1)]), (1220, [(17, 1)]),
   (1221, [(2, 1), (41, 1)]), (1222, [(5, 1), (101, 1)]),
   (1223, [(2, 1), (5, 1), (373, 1), (401, 1)]), (1224, [(569, 1)]), (1225, [(2, 1)]),
   (1226, [(509, 1)]), (1227, [(2, 1), (5, 1), (13, 1), (37, 1), (313, 1)]),
   (1228, [(5, 1), (17, 1), (113, 1), (157, 1)]), (1229, [(2, 1), (773, 1), (977, 1)]),
   (1230, [(13, 1), (29, 1)]), (1231, [(2, 1), (61, 1)]), (1232, [(5, 2), (109, 1), (557, 1)]),
   (1233, [(2, 1), (5, 1)]), (1234, []), (1235, [(2, 1), (29, 1)]), (1236, [(149, 1)]),
   (1237, [(2, 1), (5, 1), (17, 1)]), (1238, [(5, 1)]),
   (1239, [(2, 1), (41, 1), (97, 1), (193, 1)]), (1240, [(13, 1)]), (1241, [(2, 1)]),
   (1242, [(5, 1), (53, 1)]), (1243, [(2, 1), (5, 2), (13, 1)]), (1244, []),
   (1245, [(2, 1), (17, 1)]), (1246, []), (1247, [(2, 1), (5, 1)]), (1248, [(5, 1), (181, 1)]),
   (1249, [(2, 1), (53, 1)]), (1250, [(1201, 1)]), (1251, [(2, 1)]),
   (1252, [(5, 1), (37, 2), (229, 1)]), (1253, [(2, 1), (5, 1), (13, 2), (929, 1)]),
   (1254, [(17, 1), (233, 1), (397, 1)]), (1255, [(2, 1)]), (1256, [(13, 1)]),
   (1257, [(2, 1), (5, 2)]), (1258, [(5, 1), (113, 1)]), (1259, [(2, 1), (29, 1)]),
   (1260, [(349, 1)]), (1261, [(2, 1), (613, 1)]), (1262, [(5, 1), (17, 1), (41, 1), (457, 1)]),
   (1263, [(2, 1), (5, 1), (269, 1), (593, 1)]), (1264, [(29, 1), (37, 1)]), (1265, [(2, 1)]),
   (1266, [(13, 1)]), (1267, [(2, 1), (5, 1), (229, 1), (701, 1)]),
   (1268, [(5, 2), (73, 1), (881, 1)]), (1269, [(2, 1), (13, 1), (241, 1), (257, 1)]),
   (1270, [(61, 1), (137, 1), (193, 1)]), (1271, [(2, 1), (17, 1)]), (1272, [(5, 1)]),
   (1273, [(2, 1), (5, 1)]), (1274, []), (1275, [(2, 1), (109, 1)]), (1276, []),
   (1277, [(2, 1), (5, 1), (313, 1), (521, 1)]), (1278, [(5, 1)]),
   (1279, [(2, 1), (13, 1), (17, 1)]), (1280, [(41, 1), (89, 1), (449, 1)]), (1281, [(2, 1)]),
   (1282, [(5, 2), (13, 2), (389, 1)]), (1283, [(2, 1), (5, 1), (97, 1)]), (1284, [(157, 1)]),
   (1285, [(2, 1)]), (1286, [(181, 1)]), (1287, [(2, 1), (5, 1), (73, 1)]),
   (1288, [(5, 1), (17, 1), (29, 1), (673, 1), (1033, 1)]), (1289, [(2, 1), (37, 1)]), (1290, []),
   (1291, [(2, 1), (173, 1)]), (1292, [(5, 1), (13, 1), (61, 1)]),
   (1293, [(2, 1), (5, 2), (29, 1), (1153, 1)]), (1294, []),
   (1295, [(2, 1), (13, 1), (53, 1), (1217, 1)]), (1296, [(17, 1)]),
   (1297, [(2, 1), (5, 1), (149, 1), (1129, 1)]), (1298, [(5, 1)]), (1299, [(2, 1)]),
   (1300, [(809, 1)]), (1301, [(2, 1), (37, 1), (89, 1), (257, 1)]), (1302, [(5, 1), (53, 1)]),
   (1303, [(2, 1), (5, 1), (41, 2), (101, 1)]), (1304, [(173, 1)]),
   (1305, [(2, 1), (13, 1), (17, 1)]), (1306, []), (1307, [(2, 1), (5, 3)]),
   (1308, [(5, 1), (13, 1)]), (1309, [(2, 1), (233, 1)]), (1310, [(293, 1)]), (1311, [(2, 1)]),
   (1312, [(5, 1)]), (1313, [(2, 1), (5, 1), (17, 1)]), (1314, []), (1315, [(2, 1)]), (1316, []),
   (1317, [(2, 1), (5, 1), (29, 1)]), (1318, [(5, 3), (13, 1)]), (1319, [(2, 1), (509, 1)]),
   (1320, []), (1321, [(2, 1), (13, 1), (41, 1)]), (1322, [(5, 1), (17, 1), (29, 1), (709, 1)]),
   (1323, [(2, 1), (5, 1), (101, 1)]), (1324, []), (1325, [(2, 1), (277, 1)]), (1326, [(37, 1)]),
   (1327, [(2, 1), (5, 1), (293, 1), (601, 1)]), (1328, [(5, 1), (521, 1), (677, 1)]),
   (1329, [(2, 1)]), (1330, [(17, 1)]), (1331, [(2, 1), (13, 1), (61, 1), (1117, 1)]),
   (1332, [(5, 2)]), (1333, [(2, 1), (5, 1), (137, 1), (1297, 1)]), (1334, [(13, 1)]),
   (1335, [(2, 1), (461, 1)]), (1336, [(97, 1)]), (1337, [(2, 1), (5, 1)]),
   (1338, [(5, 1), (37, 1)]), (1339, [(2, 1), (17, 1)]), (1340, []),
   (1341, [(2, 1), (73, 1), (109, 1), (113, 1)]), (1342, [(5, 1)]), (1343, [(2, 1), (5, 2)]),
   (1344, [(13, 1), (41, 1)]), (1345, [(2, 1)]), (1346, [(29, 1)]),
   (1347, [(2, 1), (5, 1), (13, 1), (17, 1), (821, 1)]), (1348, [(5, 1), (53, 1)]),
   (1349, [(2, 1)]), (1350, []), (1351, [(2, 1), (29, 1)]), (1352, [(5, 1), (281, 1), (1301, 1)]),
   (1353, [(2, 1), (5, 1), (61, 1)]), (1354, []), (1355, [(2, 1), (53, 1)]), (1356, [(17, 1)]),
   (1357, [(2, 1), (5, 2), (13, 1)]), (1358, [(5, 1)]), (1359, [(2, 1)]),
   (1360, [(13, 1), (73, 1)]), (1361, [(2, 1)]), (1362, [(5, 1), (41, 1)]),
   (1363, [(2, 1), (5, 1), (37, 1)]), (1364, [(17, 1)]), (1365, [(2, 1), (197, 1)]), (1366, []),
   (1367, [(2, 1), (5, 1)]), (1368, [(5, 2)]), (1369, [(2, 1), (89, 1)]),
   (1370, [(13, 1), (353, 1), (409, 1)]), (1371, [(2, 1), (113, 1)]), (1372, [(5, 1)]),
   (1373, [(2, 1), (5, 1), (13, 1), (17, 1), (853, 1)]), (1374, []),
   (1375, [(2, 1), (29, 1), (37, 1), (881, 1)]), (1376, []), (1377, [(2, 1), (5, 1)]),
   (1378, [(5, 1)]), (1379, [(2, 1), (797, 1), (1193, 1)]), (1380, [(29, 1), (97, 1), (677, 1)]),
   (1381, [(2, 1), (17, 1)]), (1382, [(5, 2), (241, 1), (317, 1)]),
   (1383, [(2, 1), (5, 1), (13, 1)]), (1384, [(109, 1)]),
   (1385, [(2, 1), (41, 1), (149, 1), (157, 1)]), (1386, [(13, 1)]), (1387, [(2, 1), (5, 1)]),
   (1388, [(5, 1), (373, 1)]), (1389, [(2, 1)]), (1390, [(17, 1), (89, 1), (1277, 1)]),
   (1391, [(2, 1)]), (1392, [(5, 1), (61, 1)]), (1393, [(2, 1), (5, 2), (197, 2)]), (1394, []),
   (1395, [(2, 1), (953, 1)]), (1396, [(13, 1)]), (1397, [(2, 1), (5, 1)]),
   (1398, [(5, 1), (17, 1)]), (1399, [(2, 1), (13, 1)]), (1400, [(37, 1)]),
   (1401, [(2, 1), (53, 1)]), (1402, [(5, 1)]), (1403, [(2, 1), (5, 1), (41, 1)]),
   (1404, [(29, 1), (101, 1), (673, 1)]), (1405, [(2, 1)]), (1406, []),
   (1407, [(2, 1), (5, 2), (17, 2), (137, 1)]), (1408, [(5, 1), (53, 1)]),
   (1409, [(2, 1), (13, 1), (29, 1)]), (1410, []), (1411, [(2, 1)]),
   (1412, [(5, 1), (13, 1), (37, 1), (829, 1)]), (1413, [(2, 1), (5, 1)]),
   (1414, [(61, 1), (73, 1), (449, 1)]), (1415, [(2, 1), (17, 1)]), (1416, []),
   (1417, [(2, 1), (5, 1)]), (1418, [(5, 2)]), (1419, [(2, 1)]), (1420, []), (1421, [(2, 1)]),
   (1422, [(5, 1), (13, 2)]), (1423, [(2, 1), (5, 1)]), (1424, [(17, 1), (101, 1), (1181, 1)]),
   (1425, [(2, 1), (13, 1)]), (1426, [(41, 1)]), (1427, [(2, 1), (5, 1), (269, 1), (757, 1)]),
   (1428, [(5, 1), (617, 1), (661, 1)]), (1429, [(2, 1), (181, 1)]), (1430, []),
   (1431, [(2, 1), (461, 1)]), (1432, [(5, 4), (17, 1), (193, 1)]),
   (1433, [(2, 1), (5, 1), (29, 1), (73, 1), (97, 1)]), (1434, []), (1435, [(2, 1), (13, 1)]),
   (1436, [(641, 1)]), (1437, [(2, 1), (5, 1), (37, 1)]),
   (1438, [(5, 1), (13, 1), (29, 1), (1097, 1)]), (1439, [(2, 1)]), (1440, []),
   (1441, [(2, 1), (17, 1), (157, 1), (389, 1)]), (1442, [(5, 1)]), (1443, [(2, 1), (5, 3)]),
   (1444, [(41, 1)]), (1445, [(2, 1), (277, 1)]), (1446, [(149, 1)]), (1447, [(2, 1), (5, 1)]),
   (1448, [(5, 1), (13, 1)]), (1449, [(2, 1), (17, 1), (37, 1)]), (1450, [(109, 1)]),
   (1451, [(2, 1), (13, 2)]), (1452, [(5, 1)]), (1453, [(2, 1), (5, 1), (61, 1)]),
   (1454, [(53, 1), (113, 1), (353, 1)]), (1455, [(2, 1), (653, 1)]), (1456, []),
   (1457, [(2, 1), (5, 2)]), (1458, [(5, 1), (17, 1), (89, 1), (281, 1)]), (1459, [(2, 1)]),
   (1460, []), (1461, [(2, 1), (13, 1), (53, 1)]), (1462, [(5, 1), (29, 1)]),
   (1463, [(2, 1), (5, 1), (193, 1), (1109, 1)]), (1464, [(13, 1), (173, 1), (953, 1)]),
   (1465, [(2, 1)]), (1466, [(17, 1)]), (1467, [(2, 1), (5, 1), (29, 1), (41, 1), (181, 1)]),
   (1468, [(5, 2)]), (1469, [(2, 1)]), (1470, [(137, 1)]), (1471, [(2, 1), (317, 1)]),
   (1472, [(5, 1)]), (1473, [(2, 1), (5, 1)]), (1474, [(13, 1), (37, 1)]),
   (1475, [(2, 1), (17, 1), (61, 1), (1049, 1)]), (1476, [(769, 1)]),
   (1477, [(2, 1), (5, 1), (13, 1), (97, 1), (173, 1)]), (1478, [(5, 1), (433, 1), (1009, 1)]),
   (1479, [(2, 1), (89, 1)]), (1480, [(457, 1)]), (1481, [(2, 1), (229, 1)]), (1482, [(5, 2)]),
   (1483, [(2, 1), (5, 1), (17, 2), (761, 1)]), (1484, [(113, 1)]), (1485, [(2, 1), (41, 1)]),
   (1486, [(37, 2)]), (1487, [(2, 1), (5, 1), (13, 1), (73, 1), (233, 1)]), (1488, [(5, 1)]),
   (1489, [(2, 1)]), (1490, [(13, 1), (313, 1)]), (1491, [(2, 1), (29, 1)]),
   (1492, [(5, 1), (17, 1)]), (1493, [(2, 1), (5, 2), (109, 1), (409, 1)]), (1494, []),
   (1495, [(2, 1)]), (1496, [(29, 1), (229, 1), (337, 1)]), (1497, [(2, 1), (5, 1)]),
   (1498, [(5, 1)]), (1499, [(2, 1)]), (1500, [(13, 1), (17, 1)])]

/-- Primality by trial division, right below `101² = 10201`. -/
def smallPrime (p : ℕ) : Bool :=
  2 ≤ p && p < 10201 && (List.range 101).all fun d ↦ d < 2 || p < d * d || p % d != 0

theorem smallPrime_prime {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  by_contra hp
  have h1 := Nat.minFac_sq_le_self (by omega) hp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have h5 : p.minFac < 101 := by nlinarith
  rcases h4 _ h5 with (h6 | h6) | h6
  · exact absurd hq.two_le (by omega)
  · nlinarith
  · exact h6 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- A row is right: each `p^e` is a prime with its exact power in `aa + 1`, and every prime not
above `a` that divides `aa + 1` stands there. -/
def rowRight (a : ℕ) (ds : List (ℕ × ℕ)) : Bool :=
  ds.all (fun d ↦ smallPrime d.1 && (a * a + 1) % d.1 ^ d.2 == 0 &&
      (a * a + 1) % d.1 ^ (d.2 + 1) != 0) &&
    (table.map Prod.fst).all fun p ↦ a < p || (a * a + 1) % p != 0 || ds.any (·.1 == p)

/-- What `rowRight` says. -/
theorem rowRight_spec {a : ℕ} {ds : List (ℕ × ℕ)} (ha : a < 2000) (h : rowRight a ds = true) :
    (∀ d ∈ ds, d.1.Prime ∧ d.1 ^ d.2 ∣ a ^ 2 + 1 ∧ ¬ d.1 ^ (d.2 + 1) ∣ a ^ 2 + 1) ∧
      ∀ p, p.Prime → p ≤ a → p ∣ a ^ 2 + 1 → p ∈ ds.map Prod.fst := by
  simp only [rowRight, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun d hd ↦ ?_, fun p hp hle hd ↦ ?_⟩
  · obtain ⟨⟨h3, h4⟩, h5⟩ := h1 d hd
    refine ⟨smallPrime_prime h3, ?_, ?_⟩
    · rw [pow_two]; exact Nat.dvd_of_mod_eq_zero h4
    · rw [pow_two]; exact fun h6 ↦ h5 (Nat.mod_eq_zero_of_dvd h6)
  · rcases h2 p (table_complete hp (by omega) (mod_four hp hd)) with (h3 | h3) | ⟨d, hd', h3⟩
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd (by rwa [← pow_two])) h3
    · exact List.mem_map.2 ⟨d, hd', h3⟩

/-- **pp. 128–153**: the rows are those of `a = 1, …, 1500`, and all are right but nineteen: under
`82`, `193` stands out of place; under `457`, `3` for `2`; under `507`, `553` and `560`, `53` is
wanting; under `693`, `12` for `17`; the last divisors of `733` and `737` are exchanged; under
`914`, `331` for `313`; under `1068`, `5⁵` for `5⁶`; under `1080`, `773`, which belongs under
`1090`; under `1234`, `421` is wanting; under `1288`, `1033`, which belongs under `1388`; under `1292`,
`1318` and `1395`, `421`, `1069` and `1021` are wanting; under `1490`, `313` for nothing. -/
@[euler "E283, 128"]
theorem divisor_table :
    divisorTable.map Prod.fst = List.range' 1 1500 ∧
    (divisorTable.filter fun r ↦ !rowRight r.1 r.2).map Prod.fst =
      [82, 457, 507, 553, 560, 693, 733, 737, 914, 1068, 1080, 1090, 1234, 1288, 1292, 1318, 1388,
        1395, 1490] := by
  decide +kernel

/-- **pp. 128–153**: the nineteen rows put right. -/
@[euler "E283, 128"]
theorem divisor_table_corrected :
    [(82, [(5, 2), (269, 1)]), (457, [(2, 1), (5, 2)]), (507, [(2, 1), (5, 2), (53, 1), (97, 1)]),
      (553, [(2, 1), (5, 1), (53, 1)]), (560, [(53, 1), (61, 1), (97, 1)]),
      (693, [(2, 1), (5, 3), (17, 1), (113, 1)]), (733, [(2, 1), (5, 1), (13, 1)]),
      (737, [(2, 1), (5, 1), (29, 1)]), (914, [(17, 1), (157, 1), (313, 1)]),
      (1068, [(5, 6), (73, 1)]), (1080, []), (1090, [(29, 1), (53, 1), (773, 1)]),
      (1234, [(421, 1)]), (1288, [(5, 1), (17, 1), (29, 1), (673, 1)]),
      (1292, [(5, 1), (13, 1), (61, 1), (421, 1)]), (1318, [(5, 3), (13, 1), (1069, 1)]),
      (1388, [(5, 1), (373, 1), (1033, 1)]), (1395, [(2, 1), (953, 1), (1021, 1)]),
      (1490, [(13, 1)])].all
      (fun r : ℕ × List (ℕ × ℕ) ↦ rowRight r.1 r.2) = true := by
  decide +kernel

end Euler.E283
