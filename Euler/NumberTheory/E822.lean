/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Euler.NumberTheory.E279
import Euler.Attr

@[expose] public section

/-!
# Euler, E822: a rule, a theorem and a problem sent to Lagrange (pp. 572–575)

Leonhard Euler, « Octodecim litterae ad Cel. Lagrange datae annis 1755 ad 1775 », Opera postuma 1
(1862), pp. 555–588.

**What the pages state.** The rule of p. 572: let `A` be a prime, and `A − 4nB = abb` with `a` prime
or `1`; then `A = pp ± Bqq` can be solved if and only if `a = pp ± Bqq` can. The theorem of p. 573:
if `mxx + nyy` takes the prime value `α`, all primes `α ± 4mnp` are of the same form. Euler says of
both that he has no proof. The problem: to find two numbers whose product, increased or diminished
by their sum or by their difference, gives squares. On p. 575 he has reason to believe that his
solution, in two letters `m` and `n`, contains all that are possible.

**What this file proves.** The rule is false for either sign (`rule_plus`, `rule_minus`), and the
theorem too (`theorem_573`): `47 = 6² + 11`, but neither `179 = 47 + 3·44` nor `3 = 47 − 44` is
`pp + 11qq`. The numbers of p. 573 solve the problem (`problem_573`). The numbers `4059005/604032`
and `811801/689871` solve it too, and come from Euler's formulas in four letters, but not from
those in two (`not_all`).

**Limits.** For what is right in the rule see `Euler.NumberTheory.E279`, on the same statement.
-/

namespace Euler.E822

/-- **p. 572**: the rule fails for `pp + 11qq`: `179 − 3·44 = 47` is a prime of this form, and
`97 − 2·44 = 1·3²`, where `1` is of this form, but `179` and `97` are not. -/
@[euler "E822, 572"]
theorem rule_plus : (47 : ℕ).Prime ∧ (179 : ℕ).Prime ∧ (97 : ℕ).Prime ∧
    (179 : ℤ) - 4 * 3 * 11 = 47 ∧ (47 : ℤ) = 6 ^ 2 + 11 * 1 ^ 2 ∧
    (97 : ℤ) - 4 * 2 * 11 = 1 * 3 ^ 2 ∧ (1 : ℤ) = 1 ^ 2 + 11 * 0 ^ 2 ∧
    ∀ p q : ℤ, p ^ 2 + 11 * q ^ 2 ≠ 179 ∧ p ^ 2 + 11 * q ^ 2 ≠ 97 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun p q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  all_goals
    have h1 : p < 14 := by nlinarith
    have h2 : -14 < p := by nlinarith
    have h3 : q < 5 := by nlinarith
    have h4 : -5 < q := by nlinarith
    interval_cases q <;> interval_cases p <;> omega

/-- **p. 572**: the rule fails for `pp − 34qq`: `137 − 136 = 1 = 35² − 34·6²`, but the prime `137`
is not of this form. -/
@[euler "E822, 572"]
theorem rule_minus : (137 : ℕ).Prime ∧ (137 : ℤ) - 4 * 1 * 34 = 1 * 1 ^ 2 ∧
    (1 : ℤ) = 35 ^ 2 - 34 * 6 ^ 2 ∧ ∀ p q : ℤ, p ^ 2 - 34 * q ^ 2 ≠ 137 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun b a h ↦ ?_⟩
  obtain ⟨n, hn, c, hc⟩ := E279.descent (α := 34) (m := 137) (p := 35) (q := 6) 12 (by norm_num)
    (fun a b ha hb h ↦ by
      push_cast at ha
      have h1 : 6 * b < 36 * a := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      have h2 : 34 * a < 6 * b := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩) a.natAbs b
    (by rwa [Int.natCast_natAbs, sq_abs])
  have h1 : c < 66 := by nlinarith [show (n : ℤ) ≤ 11 by omega]
  have h2 : -66 < c := by nlinarith [show (n : ℤ) ≤ 11 by omega]
  interval_cases n <;> interval_cases c <;> norm_num at hc

/-- **p. 573**: the theorem is false for `m = 1`, `n = 11`, `x = 6`, `y = 1`: the primes `47 + 3·44`
and `47 − 44` are not of the form `xx + 11yy`. -/
@[euler "E822, 573"]
theorem theorem_573 : ¬ ∀ m n x y : ℤ, ∀ α β : ℕ, 0 < m → 0 < n → α.Prime → β.Prime →
    m * x ^ 2 + n * y ^ 2 = α → (∃ p : ℤ, (β : ℤ) = α + 4 * m * n * p) →
      ∃ x y : ℤ, m * x ^ 2 + n * y ^ 2 = β := by
  intro H
  obtain ⟨x, y, h⟩ := H 1 11 6 1 47 179 (by norm_num) (by norm_num) rule_plus.1 rule_plus.2.1
    (by norm_num) ⟨3, by norm_num⟩
  exact (rule_plus.2.2.2.2.2.2.2 x y).1 (by push_cast at h; linarith)

/-- The two numbers solve the problem of p. 573. -/
@[euler "E822, 573"]
def Solves (x y : ℚ) : Prop := IsSquare (x * y + x + y) ∧ IsSquare (x * y - x - y) ∧
  IsSquare (x * y + x - y) ∧ IsSquare (x * y - x + y)

/-- **p. 573**: the numbers that Euler gives are right. -/
@[euler "E822, 573"]
theorem problem_573 : Solves (13 * 29 ^ 2 / (2 ^ 3 * 9 ^ 2)) (5 * 29 ^ 2 / (2 ^ 5 * 11 ^ 2)) := by
  refine ⟨⟨9541 / 1584, by norm_num⟩, ⟨29 / 48, by norm_num⟩,
    ⟨841 / 144, by norm_num⟩, ⟨841 / 528, by norm_num⟩⟩

/-- **p. 574**: the first number, in the four letters. -/
@[euler "E822, 574"]
def A (p q r s : ℚ) : ℚ := (p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) / (4 * p * q * r * s)

/-- **p. 574**: the second number, in the four letters. -/
@[euler "E822, 574"]
def B (p q r s : ℚ) : ℚ :=
  (p ^ 2 + s ^ 2) * (q ^ 2 + r ^ 2) / ((p ^ 2 - s ^ 2) * (q ^ 2 - r ^ 2))

/-- `4K p q q r − D (pp + qq)(qq + rr)`, with Euler's values of `p`, `q = s` and `r` in `m`
and `n`. -/
def H {R : Type*} [CommRing R] (K D m n : R) : R :=
  K * (4 * (m ^ 2 + (m - n) ^ 2) * (m ^ 2 + m * n - n ^ 2) * (m * (m - 2 * n)) *
    (m ^ 2 + m * n - n ^ 2)) -
  D * (((m ^ 2 + (m - n) ^ 2) ^ 2 + (m ^ 2 + m * n - n ^ 2) ^ 2) *
    ((m ^ 2 + m * n - n ^ 2) ^ 2 + (m * (m - 2 * n)) ^ 2))

/-- If `H` has no zero modulo a prime but `(0, 0)`, it has no other in rational numbers. -/
theorem no_zero (l : ℕ) [Fact l.Prime] {K D : ℤ}
    (hl : ∀ m n : ZMod l, H (K : ZMod l) D m n = 0 → m = 0 ∧ n = 0) {m n : ℚ}
    (h : H (K : ℚ) D m n = 0) : m = 0 ∧ n = 0 := by
  by_contra hmn
  obtain ⟨c, M, N, hc, hMN, rfl, rfl⟩ : ∃ (c : ℚ) (M N : ℤ), c ≠ 0 ∧ IsCoprime M N ∧
      m = c * M ∧ n = c * N := by
    by_cases hn : n = 0
    · exact ⟨m, 1, 0, fun h ↦ hmn ⟨h, hn⟩, isCoprime_one_left, by simp, by simp [hn]⟩
    · refine ⟨n / (m / n).den, (m / n).num, (m / n).den, div_ne_zero hn (by simp), ?_, ?_, ?_⟩
      · exact Int.isCoprime_iff_nat_coprime.2 (by simpa using (m / n).reduced)
      · rw [div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den, mul_div_cancel₀ _ hn]
      · push_cast
        rw [div_mul_cancel₀ _ (by simp)]
  have e : H (K : ℚ) D (c * M) (c * N) = c ^ 8 * ((H K D M N : ℤ) : ℚ) := by
    simp only [H]
    push_cast
    ring
  rw [e] at h
  have h0 : H K D M N = 0 := by
    exact_mod_cast (mul_eq_zero.1 h).resolve_left (pow_ne_zero 8 hc)
  have h1 : H (K : ZMod l) D (M : ZMod l) N = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod l) h0
    simp only [H] at this ⊢
    push_cast at this
    exact this
  obtain ⟨h2, h3⟩ := hl _ _ h1
  have h4 := hMN.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 h2)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 h3)
  exact (Nat.prime_iff_prime_int.1 (Fact.out : l.Prime)).not_isUnit h4

/-- **p. 575**: Euler's solution in two letters does not contain all: the numbers `4059005/604032`
and `811801/689871` solve the problem and are given by the formulas in four letters, but the first
formula in two letters gives neither of them. -/
@[euler "E822, 574, 575"]
theorem not_all : Solves (4059005 / 604032) (811801 / 689871) ∧
    A 16 121 26 3 = 4059005 / 604032 ∧ B 16 121 26 3 = 811801 / 689871 ∧
    ∀ m n p q r : ℚ, p = m ^ 2 + (m - n) ^ 2 → q = m ^ 2 + m * n - n ^ 2 → r = m * (m - 2 * n) →
      A p q r q ≠ 4059005 / 604032 ∧ A p q r q ≠ 811801 / 689871 := by
  have z31 : ∀ m n : ZMod 31, H ((4059005 : ℤ) : ZMod 31) (604032 : ℤ) m n = 0 →
      m = 0 ∧ n = 0 := by
    decide +kernel
  have z11 : ∀ m n : ZMod 11, H ((811801 : ℤ) : ZMod 11) (689871 : ℤ) m n = 0 →
      m = 0 ∧ n = 0 := by
    decide +kernel
  have p31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have p11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine ⟨⟨⟨47753 / 12012, by norm_num⟩,
    ⟨47753 / 456456, by norm_num⟩,
    ⟨837029 / 228228, by norm_num⟩,
    ⟨36941 / 24024, by norm_num⟩⟩,
    by norm_num [A], by norm_num [B], ?_⟩
  intro m n p q r hp hq hr
  have key : ∀ K D : ℚ, 0 < K → 0 < D → A p q r q = K / D →
      H K D m n = 0 ∧ ¬(m = 0 ∧ n = 0) := by
    intro K D hK hD h
    have h4 : 4 * p * q * r * q ≠ 0 := fun h0 ↦ by
      rw [A, h0, div_zero, eq_comm, div_eq_zero_iff] at h
      rcases h with h | h <;> linarith
    constructor
    · rw [A, div_eq_div_iff h4 hD.ne'] at h
      rw [H, ← hp, ← hq, ← hr]
      linear_combination -h
    · rintro ⟨rfl, rfl⟩
      exact h4 (by rw [hp]; ring)
  constructor <;> intro h
  · obtain ⟨h1, h2⟩ := key _ _ (by norm_num) (by norm_num) h
    exact h2 (no_zero 31 (K := 4059005) (D := 604032) z31 (by exact_mod_cast h1))
  · obtain ⟨h1, h2⟩ := key _ _ (by norm_num) (by norm_num) h
    exact h2 (no_zero 11 (K := 811801) (D := 689871) z11 (by exact_mod_cast h1))

end Euler.E822
