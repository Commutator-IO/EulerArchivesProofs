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
# Euler, E557: the residues of the prime divisors (§§ 13–14 and 24–33, pp. 257–262 and 275–276)

Leonhard Euler, « De quibusdam eximiis proprietatibus circa divisores potestatum occurrentibus »,
Opuscula analytica 1 (1783), pp. 242–295.

**What the pages state.** §§ 13 and 14: let `4n + 1` be a prime. Every prime divisor of the numbers
`n − qq − q` is among the residues that the squares leave when divided by `4n + 1`. §§ 25–32: let
`2p + 1` be a prime. It divides `aᵖ − 1` or `aᵖ + 1`, and which of the two depends only on the
remainder of `2p + 1` by `4a`, the remainders `r` and `4a − r` giving the same. Euler prints the
tables for `a = 2, 3, 5, 6, 7, 8, 10`. He knows all this by induction, and says of the first table
that it still lacks a firm proof.

**What this file proves.** The first statement, for odd `p` as Euler's numbers require and for
`p = 2` (`divisor_is_residue`): it follows from the law of quadratic reciprocity, because
`4(n − qq − q) = (4n + 1) − (2q + 1)²`. The « theorema generale » of § 32, for every `a > 0`
(`section_32`), § 33 (`section_33`), and the seven tables, which are right (`section_25` to
`section_31`). Three slips of § 24: `233` divides `2²⁹ − 1`, not `2²⁹ + 1`, `431` divides
`2⁴³ − 1`, a simpler formula than the one given, and `371`, which stands among the primes, is
`7·53` and does not divide `2¹⁸⁵ + 1` (`section_24`).

**Limits.** The law, first proved by Gauss, is taken from Mathlib.
-/

namespace Euler.E557

/-- **pp. 275–276, § 14**: if `4n + 1` is prime and the prime `p` divides `n − qq − q`, then `p` is
congruent to a square modulo `4n + 1`. -/
@[euler "E557, 259, 275–276"]
theorem divisor_is_residue {n p : ℕ} (h : (4 * n + 1).Prime) (hp : p.Prime) {q : ℤ}
    (hd : (p : ℤ) ∣ n - q ^ 2 - q) : IsSquare (p : ZMod (4 * n + 1)) := by
  have := Fact.mk h
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := hd
  rcases hp.eq_two_or_odd with rfl | hodd
  · -- `n = 2k + q(q + 1)` is even, so `4n + 1 ≡ 1` modulo `8`
    have hq : Even (q * (q + 1)) := Int.even_mul_succ_self q
    obtain ⟨t, ht⟩ := hq
    have hn : (n : ℤ) = 2 * (k + t) := by push_cast at hk; linear_combination hk + ht
    have h8 : (4 * n + 1) % 8 = 1 := by omega
    exact_mod_cast (ZMod.exists_sq_eq_two_iff (p := 4 * n + 1) (by omega)).mpr (Or.inl h8)
  · have hs : IsSquare ((4 * n + 1 : ℕ) : ZMod p) := by
      refine ⟨((2 * q + 1 : ℤ) : ZMod p), ?_⟩
      have : ((4 * (n - q ^ 2 - q) : ℤ) : ZMod p) = 0 := by
        rw [hk]; push_cast; rw [ZMod.natCast_self]; ring
      push_cast at this ⊢
      linear_combination this
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 4 * n + 1) (q := p)
      (by omega) (by omega)).mpr hs

/-! ### Pages 257–262: the general theorem and its tables -/

open NumberTheorySymbols

/-- For `r + r' = 4a`, both odd, `a` has the same symbol modulo `r` and `r'`. -/
theorem reflect {a r r' : ℕ} (hr : Odd r) (hr' : Odd r') (h : r + r' = 4 * a) :
    J(a | r) = J(a | r') := by
  have key {s s' : ℕ} (hs : Odd s) (h : s + s' = 4 * a) : J(a | s) = J(s' | s) := by
    rw [← one_mul J(a | s), ← jacobiSym.at_four hs, ← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    rw [show (4 * a : ℤ) = s' + s * 1 by push_cast [← Int.natCast_inj] at h ⊢; linarith,
      Int.add_mul_emod_self_left]
  rw [key hr h, key hr' ((add_comm r' r).trans h)]
  have h1 := Nat.odd_iff.1 hr
  have h2 := Nat.odd_iff.1 hr'
  rcases (by omega : r % 4 = 1 ∨ r' % 4 = 1) with h4 | h4
  · exact (jacobiSym.quadratic_reciprocity_one_mod_four h4 hr').symm
  · exact jacobiSym.quadratic_reciprocity_one_mod_four h4 hr

/-- The remainders of `m` and `m'` by `4a` are equal, or their sum is `4a`. -/
def Alike (a m m' : ℕ) : Prop := m % (4 * a) = m' % (4 * a) ∨ m % (4 * a) + m' % (4 * a) = 4 * a

theorem symbol_eq {a m m' : ℕ} (hm : Odd m) (hm' : Odd m') (h : Alike a m m') :
    J(a | m) = J(a | m') := by
  rw [jacobiSym.mod_right' a hm, jacobiSym.mod_right' a hm']
  rcases h with h | h
  · rw [h]
  · have odd_mod {m : ℕ} (hm : Odd m) : Odd (m % (4 * a)) := by
      rw [show 4 * a = 2 * (2 * a) by ring]
      exact Nat.odd_iff.2 ((Nat.mod_mod_of_dvd _ (dvd_mul_right ..)).trans (Nat.odd_iff.1 hm))
    exact reflect (odd_mod hm) (odd_mod hm') h

/-- If `2p + 1` is prime, it divides `aᵖ − 1` or `aᵖ + 1` according to the symbol of `a`. -/
theorem dvd_iff (a : ℕ) {p : ℕ} (h : (2 * p + 1).Prime) :
    (((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p - 1 ↔ J(a | 2 * p + 1) = 1) ∧
      (((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p + 1 ↔ J(a | 2 * p + 1) = -1) := by
  have := Fact.mk h
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one h
  have : Fact (2 < 2 * p + 1) := ⟨by omega⟩
  have e : ((J(a | 2 * p + 1) : ℤ) : ZMod (2 * p + 1)) = (a : ZMod (2 * p + 1)) ^ p := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow,
      show (2 * p + 1) / 2 = p by omega]
    simp
  have hne := ZMod.neg_one_ne_one (n := 2 * p + 1)
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, ← e]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1]; simp⟩
    rcases jacobiSym.trichotomy a (2 * p + 1) with h2 | h2 | h2
    · rw [h2] at h1
      simp at h1
    · exact h2
    · rw [h2] at h1
      exact absurd (by simpa using h1) hne
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [add_eq_zero_iff_eq_neg, ← e]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1]; simp⟩
    rcases jacobiSym.trichotomy a (2 * p + 1) with h2 | h2 | h2
    · rw [h2] at h1
      simp at h1
    · rw [h2] at h1
      exact absurd (by simpa using h1.symm) hne
    · exact h2

/-- **§ 32, theorema generale**: let `2f + 1` and `2p + 1` be primes whose remainders by `4a` are
equal or make together `4a`. If `2f + 1` divides `aᶠ − 1`, then `2p + 1` divides `aᵖ − 1`; and if it
divides `aᶠ + 1`, then `2p + 1` divides `aᵖ + 1`. -/
@[euler "E557, 262"]
theorem section_32 {a f p : ℕ} (hf : (2 * f + 1).Prime) (hp : (2 * p + 1).Prime)
    (h : Alike a (2 * p + 1) (2 * f + 1)) :
    (((2 * f + 1 : ℕ) : ℤ) ∣ a ^ f - 1 → ((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p - 1) ∧
      (((2 * f + 1 : ℕ) : ℤ) ∣ a ^ f + 1 → ((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p + 1) := by
  rw [(dvd_iff a hf).1, (dvd_iff a hf).2, (dvd_iff a hp).1, (dvd_iff a hp).2,
    symbol_eq ⟨p, rfl⟩ ⟨f, rfl⟩ h]
  exact ⟨id, id⟩

/-- **§ 33**: a prime `2p + 1 = 4an ∓ 1` divides `aᵖ − 1`. -/
@[euler "E557, 262"]
theorem section_33 {a p : ℕ} (hp : (2 * p + 1).Prime) (h : Alike a (2 * p + 1) 1) :
    ((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p - 1 := by
  rw [(dvd_iff a hp).1, symbol_eq ⟨p, rfl⟩ odd_one h, jacobiSym.one_right]

/-- A table for the number `a`: the primes `2p + 1 = 4an ± r` divide `aᵖ − 1` for `r` in the first
list, and `aᵖ + 1` for `r` in the second. -/
@[euler "E557, 259, 260, 261, 262"]
def Table (a : ℕ) (P M : List ℕ) : Prop := ∀ p, (2 * p + 1).Prime →
  (∀ r ∈ P, Alike a (2 * p + 1) r → ((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p - 1) ∧
    ∀ r ∈ M, Alike a (2 * p + 1) r → ((2 * p + 1 : ℕ) : ℤ) ∣ a ^ p + 1

theorem table {a : ℕ} {P M : List ℕ} (hP : ∀ r ∈ P, Odd r ∧ J(a | r) = 1)
    (hM : ∀ r ∈ M, Odd r ∧ J(a | r) = -1) : Table a P M := fun p hp ↦
  ⟨fun r hr h ↦ (dvd_iff a hp).1.2 ((symbol_eq ⟨p, rfl⟩ (hP r hr).1 h).trans (hP r hr).2),
    fun r hr h ↦ (dvd_iff a hp).2.2 ((symbol_eq ⟨p, rfl⟩ (hM r hr).1 h).trans (hM r hr).2)⟩

/-- **§ 25**: the table for `a = 2`. -/
@[euler "E557, 259"]
theorem section_25 : Table 2 [1] [3] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 26**: the table for `a = 3`. -/
@[euler "E557, 259, 260"]
theorem section_26 : Table 3 [1] [5] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 27**: the table for `a = 5`. -/
@[euler "E557, 260"]
theorem section_27 : Table 5 [1, 9] [3, 7] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 28**: the table for `a = 6`. -/
@[euler "E557, 260"]
theorem section_28 : Table 6 [1, 5] [7, 11] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 29**: the table for `a = 7`. -/
@[euler "E557, 260, 261"]
theorem section_29 : Table 7 [1, 3, 9] [5, 11, 13] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 30**: the table for `a = 8`. -/
@[euler "E557, 261"]
theorem section_30 : Table 8 [1, 7, 9, 15] [3, 5, 11, 13] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 31**: the table for `a = 10`. -/
@[euler "E557, 261, 262"]
theorem section_31 : Table 10 [1, 3, 9, 13] [7, 11, 17, 19] :=
  table (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            norm_num [Nat.odd_iff])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        norm_num [Nat.odd_iff])

/-- **§ 24**: three slips in the tables. -/
@[euler "E557, 257, 258, 259"]
theorem section_24 : 233 ∣ 2 ^ 29 - 1 ∧ ¬ 233 ∣ 2 ^ 29 + 1 ∧ 431 ∣ 2 ^ 43 - 1 ∧ 371 = 7 * 53 ∧
    ¬ 371 ∣ 2 ^ 185 + 1 := by
  norm_num

end Euler.E557
