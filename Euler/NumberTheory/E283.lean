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

**Limits.** The rows put right are those of `2`, `641`, `653`, `1021`, `1033`, `1049`, `1381` and
`1861`, some of them misprints of the prime only. The table of divisors of pp. 128–153 is not
treated here.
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

end Euler.E283
