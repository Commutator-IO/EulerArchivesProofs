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
# Euler, E598: the prime divisors of pp + 39qq (§ 43, pp. 311–313)

Leonhard Euler, « De insigni promotione scientiae numerorum », Opuscula analytica 2 (1785),
pp. 275–314.

**What the pages state.** All the primes `156i + a`, for 24 values of `a`, are divisors of numbers
`pp + 39qq`, and Euler lists those up to 312.

**What this file proves.** With `103` in the place of the `113` which Euler has for `156 − 53`, the
24 values are right, and there are no others: a prime other than `2`, `3` and `13` divides a number
`pp + 39` if and only if it is `156i + a` (`dvd_iff`). The numbers `113` and `269` of Euler's list
divide no `pp + 39qq` with `p`, `q` prime to them, and `103 = 8² + 39` is missing (`wrong`). Thus
put right, the list is complete (`list_right`).

**The three classes (p. 311).** Every odd divisor of a number `pp + 39`, or its triple, or its
quintuple, is itself `pp + 39qq` (`three_classes`). The proof is the reduction of the forms of
Lagrange, which Euler uses here.
-/

namespace Euler.E598

open NumberTheorySymbols

/-- The 24 values of `a`, with `103` for `113`. -/
@[euler "E598, 312"]
def residues : List ℕ := [1, 5, 11, 25, 41, 43, 47, 49, 55, 59, 61, 71, 79, 83, 89, 103, 119, 121,
  125, 127, 133, 137, 139, 149]

/-- By the law of reciprocity `−39` is a residue of the odd number `q` when `q` is one of `39`. -/
theorem reciprocity {q : ℕ} (hq : Odd q) : J(-39 | q) = J(q | 39) := by
  have h : J(-39 | q) = J(-1 | q) * J((39 : ℕ) | q) := by
    rw [← jacobiSym.mul_left]; norm_num
  rw [h, jacobiSym.at_neg_one hq]
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hq) with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) h1]
  · rw [ZMod.χ₄_nat_three_mod_four h3,
      jacobiSym.quadratic_reciprocity_three_mod_four (by norm_num) h3]
    ring

theorem table : ∀ r : ℕ, r < 156 → r % 2 = 1 → r % 3 ≠ 0 → r % 13 ≠ 0 →
    (J((r : ℤ) | 39) = 1 ↔ r ∈ residues) := by
  intro r hr h2 h3 h13
  interval_cases r <;> first | omega | (norm_num [residues])

/-- **§ 43**, put right: the prime divisors of the numbers `pp + 39`, besides `2`, `3` and `13`, are
the primes `156i + a`. -/
@[euler "E598, 311, 312, 313"]
theorem dvd_iff {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h13 : q ≠ 13) :
    (∃ p : ℤ, (q : ℤ) ∣ p ^ 2 + 39) ↔ q % 156 ∈ residues := by
  have : Fact q.Prime := ⟨hq⟩
  have n2 : ¬ 2 ∣ q := fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h).symm
  have n3 : ¬ 3 ∣ q := fun h ↦ h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h).symm
  have n13 : ¬ 13 ∣ q := fun h ↦
    h13 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 h).symm
  have h39 : ((-39 : ℤ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h' : q ∣ 3 * 13 := by exact_mod_cast (dvd_neg.1 h)
    rcases (Nat.Prime.dvd_mul hq).1 h' with h | h
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h)
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
  rw [← table (q % 156) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega) (by omega)]
  have e : J(((q % 156 : ℕ) : ℤ) | 39) = J(q | 39) := jacobiSym.mod_left' (by push_cast; omega)
  rw [e, ← reciprocity (Nat.odd_iff.2 (by omega)), ← jacobiSym.legendreSym.to_jacobiSym,
    legendreSym.eq_one_iff q h39]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(p : ZMod q), ?_⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hp
    push_cast at *
    linear_combination -this
  · rintro ⟨r, hr⟩
    obtain ⟨p, rfl⟩ := ZMod.intCast_surjective r
    refine ⟨p, (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 ?_⟩
    push_cast at *
    linear_combination -hr

/-- **p. 313**: the list up to 312, put right: `103` for `113`, and without `269`. -/
@[euler "E598, 313"]
def list : List ℕ := [5, 11, 41, 43, 47, 59, 61, 71, 79, 83, 89, 103, 127, 137, 139, 149, 157, 167,
  181, 197, 199, 211, 227, 239, 277, 281, 283, 293]

/-- **p. 313**: the list thus put right is complete. -/
@[euler "E598, 313"]
theorem list_right : ∀ q ≤ 312, q ∈ list ↔
    q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 13 ∧ ∃ p : ℤ, (q : ℤ) ∣ p ^ 2 + 39 := by
  have h : ∀ q ≤ 312, q ∈ list ↔
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 13 ∧ q % 156 ∈ residues := by decide +kernel
  intro q hq
  rw [h q hq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, (dvd_iff h1 h2 h3 h4).2 h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, (dvd_iff h1 h2 h3 h4).1 h5⟩

/-- **pp. 312, 313**: `113` and `269` divide `pp + 39qq` only when they divide `p` and `q`, and
`103`, which is missing, is `8² + 39`. -/
@[euler "E598, 312, 313"]
theorem wrong : (∀ p q : ℤ, 113 ∣ p ^ 2 + 39 * q ^ 2 → 113 ∣ p ∧ 113 ∣ q) ∧
    (∀ p q : ℤ, 269 ∣ p ^ 2 + 39 * q ^ 2 → 269 ∣ p ∧ 269 ∣ q) ∧ (103 : ℤ) = 8 ^ 2 + 39 := by
  have a1 : ∀ p q : ZMod 113, p ^ 2 + 39 * q ^ 2 = 0 → p = 0 ∧ q = 0 := by decide +kernel
  have a2 : ∀ p q : ZMod 269, p ^ 2 + 39 * q ^ 2 = 0 → p = 0 ∧ q = 0 := by decide +kernel
  refine ⟨fun p q h ↦ ?_, fun p q h ↦ ?_, by norm_num⟩
  · obtain ⟨h1, h2⟩ := a1 p q (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 113).2 h)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 113).1 h1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 113).1 h2⟩
  · obtain ⟨h1, h2⟩ := a2 p q (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 269).2 h)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 269).1 h1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 269).1 h2⟩

/-- The forms `aRR + 2bRS + cSS` with `ac − bb = 39` are brought to those of §§ 43, I–IV. -/
theorem reduction {D : ℤ} (hD : D % 2 = 1) (n : ℕ) : ∀ a b c r s : ℤ, 0 < a → 0 < c → a + c ≤ n →
    a * c = b ^ 2 + 39 → D = a * r ^ 2 + 2 * b * r * s + c * s ^ 2 →
    ∃ k ∈ ({1, 3, 5} : Set ℤ), ∃ p q : ℤ, k * D = p ^ 2 + 39 * q ^ 2 := by
  induction n with
  | zero => intro a b c r s ha hc h; push_cast at h; omega
  | succ n ih =>
    intro a b c r s ha hc hn e hv
    push_cast at hn
    -- the four steps that make `a + c` smaller
    by_cases h1 : a < 2 * b
    · exact ih a (b - a) (c - 2 * b + a) (r + s) s ha (by nlinarith [sq_nonneg (b - a)]) (by omega)
        (by linear_combination e) (by linear_combination hv)
    by_cases h2 : a < -(2 * b)
    · exact ih a (b + a) (c + 2 * b + a) (r - s) s ha (by nlinarith [sq_nonneg (b + a)]) (by omega)
        (by linear_combination e) (by linear_combination hv)
    by_cases h3 : c < 2 * b
    · exact ih (a - 2 * b + c) (b - c) c r (s + r) (by nlinarith [sq_nonneg (b - c)]) hc (by omega)
        (by linear_combination e) (by linear_combination hv)
    by_cases h4 : c < -(2 * b)
    · exact ih (a + 2 * b + c) (b + c) c r (s - r) (by nlinarith [sq_nonneg (b + c)]) hc (by omega)
        (by linear_combination e) (by linear_combination hv)
    push Not at h1 h2 h3 h4
    have hb : 3 * b ^ 2 ≤ 39 := by
      rcases le_total 0 b with h0 | h0
      · nlinarith [mul_le_mul h1 h3 (by omega) ha.le]
      · nlinarith [mul_le_mul h2 h4 (by omega) ha.le]
    have hb1 : -3 ≤ b := by nlinarith
    have hb2 : b ≤ 3 := by nlinarith
    have ha2 : a ≤ 48 := by nlinarith
    have even : ∀ z : ℤ, D ≠ 2 * z := fun z hz ↦ by omega
    interval_cases b <;> norm_num at e h1 h2 h3 h4
    · interval_cases a <;> first
        | (exfalso; omega)
        | (obtain rfl : c = 8 := by omega
           exact (even (3 * r ^ 2 - 3 * r * s + 4 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 6 := by omega
           exact (even (4 * r ^ 2 - 3 * r * s + 3 * s ^ 2) (by linear_combination hv)).elim)
    · interval_cases a <;> (exfalso; omega)
    · interval_cases a <;> first
        | (exfalso; omega)
        | (obtain rfl : c = 20 := by omega
           exact (even (r ^ 2 - r * s + 10 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 10 := by omega
           exact (even (2 * r ^ 2 - r * s + 5 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 4 := by omega
           exact (even (5 * r ^ 2 - r * s + 2 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 2 := by omega
           exact (even (10 * r ^ 2 - r * s + s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 8 := by omega
           exact ⟨5, by simp, 5 * r - s, s, by linear_combination 5 * hv⟩)
        | (obtain rfl : c = 5 := by omega
           exact ⟨5, by simp, 5 * s - r, r, by linear_combination 5 * hv⟩)
    · interval_cases a <;> first
        | (exfalso; omega)
        | (obtain rfl : c = 39 := by omega
           exact ⟨1, by simp, r, s, by linear_combination hv⟩)
        | (obtain rfl : c = 13 := by omega
           exact ⟨3, by simp, 3 * r, s, by linear_combination 3 * hv⟩)
        | (obtain rfl : c = 3 := by omega
           exact ⟨3, by simp, 3 * s, r, by linear_combination 3 * hv⟩)
        | (obtain rfl : c = 1 := by omega
           exact ⟨1, by simp, s, r, by linear_combination hv⟩)
    · interval_cases a <;> first
        | (exfalso; omega)
        | (obtain rfl : c = 20 := by omega
           exact (even (r ^ 2 + r * s + 10 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 10 := by omega
           exact (even (2 * r ^ 2 + r * s + 5 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 4 := by omega
           exact (even (5 * r ^ 2 + r * s + 2 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 2 := by omega
           exact (even (10 * r ^ 2 + r * s + s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 8 := by omega
           exact ⟨5, by simp, 5 * r + s, s, by linear_combination 5 * hv⟩)
        | (obtain rfl : c = 5 := by omega
           exact ⟨5, by simp, 5 * s + r, r, by linear_combination 5 * hv⟩)
    · interval_cases a <;> (exfalso; omega)
    · interval_cases a <;> first
        | (exfalso; omega)
        | (obtain rfl : c = 8 := by omega
           exact (even (3 * r ^ 2 + 3 * r * s + 4 * s ^ 2) (by linear_combination hv)).elim)
        | (obtain rfl : c = 6 := by omega
           exact (even (4 * r ^ 2 + 3 * r * s + 3 * s ^ 2) (by linear_combination hv)).elim)

/-- **p. 311**: `D = F`, `3D = F` or `5D = F`, for every odd divisor `D` of a number `pp + 39`. -/
@[euler "E598, 311"]
theorem three_classes {D p : ℤ} (hD : 0 < D) (ho : D % 2 = 1) (h : D ∣ p ^ 2 + 39) :
    ∃ x y : ℤ, D = x ^ 2 + 39 * y ^ 2 ∨ 3 * D = x ^ 2 + 39 * y ^ 2 ∨
      5 * D = x ^ 2 + 39 * y ^ 2 := by
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    by_contra h0
    nlinarith [sq_nonneg p, mul_nonneg hD.le (sub_nonneg.2 (not_lt.1 h0))]
  obtain ⟨k, hk, x, y, e⟩ := reduction ho (D + c).toNat D p c 1 0 hD hc0 (by omega)
    hc.symm (by ring)
  rcases hk with rfl | rfl | rfl
  · exact ⟨x, y, .inl (by linear_combination e)⟩
  · exact ⟨x, y, .inr (.inl e)⟩
  · exact ⟨x, y, .inr (.inr e)⟩

end Euler.E598
