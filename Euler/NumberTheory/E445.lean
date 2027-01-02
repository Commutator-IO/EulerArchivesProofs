/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import TauCeti.Data.ZMod.Thue
import Euler.Attr

@[expose] public section

/-!
# Euler, E445: new proofs on sums of squares (Theorems I–VI, pp. 52–68)

Leonhard Euler, « Novae demonstrationes circa resolutionem numerorum in quadrata », Acta academiae
scientiarum Petropolitanae 1777: II (printed 1780), pp. 48–69 (first in Nova acta eruditorum 1773).

**What the pages state.** Theorem VI (§ 12): for every prime `N`, and coefficients `λ`, `μ`, `ν`
prime to `N`, there are squares `x²`, `y²`, `z²` *prime to `N`* such that `N` divides
`λx² + μy² + νz²`. Corollary I (p. 67): one of the squares, prime to `N`, may even be given.

**What this file proves.** The theorem is true for every prime `N ≥ 7` (`theorem_six`), and so is
the corollary (`corollary_one`). It is false for `N = 2`, `3` and `5` (`fails_two`, `fails_three`,
`fails_five`), hence true exactly when `N ≥ 7` (`theorem_six_iff`). For `N = 5` it fails exactly
when `λ² ≡ μ² ≡ ν²`, and for `N = 3` unless `λ ≡ μ ≡ ν` (`five_iff`, `three_iff`). If the squares
are only asked not to be all divisible by `N`, as in Euler's Theorem V, the statement is true for
every prime (`theorem_six_weak`).

**Where the page goes wrong.** In step 3° Euler takes `ma + n`, which is not a residue, for a
non-residue, though it can be `0`; and step 4° needs a residue other than `1`.

**The proof here is not Euler's.** There are `x`, `y` with `λx² + μy² + ν = 0`. If `y = 0`, then
`x(μt² - λ)`, `2λxt`, `μt² + λ` is a solution for every `t`; none of the three is `0` for `t = 1`
or for `t = 2`, since `λ² = μ²` and `λ² = 16μ²` would give `15μ² = 0`.

The other theorems of the work. Theorem I, on the divisors of a sum of two squares prime to each
other (`theorem_one`); Theorems II and III, on `pp + 2qq` and `pp + 3qq` (`theorem_two`,
`theorem_three`), the latter for odd divisors, since `2` divides `1 + 3` without being of the form,
the case Euler singles out (`theorem_three_two`); Theorem IV and the corollary, every number a sum
of four squares (`theorem_four`, `corollary_four_squares`, from Mathlib's Lagrange theorem).
Theorem V, three squares prime to a prime `N` with a sum divisible by `N`, is true exactly when `N`
is neither `2` nor `5` (`theorem_five_three`), and with four squares exactly when `N ≠ 3`
(`theorem_five_four`); Euler's proof misses these exceptions. The proofs of Theorems II and III
are not Euler's descent: they use Thue's lemma, from Tau Ceti.

**Limits.** The « infinitely many ways » of Theorem V is not treated.
-/

namespace Euler.E445

/-- The conclusion of Theorem VI: three squares prime to `N`, with `N ∣ λx² + μy² + νz²`. -/
def Represents (N : ℕ) (l m n : ℤ) : Prop :=
  ∃ x y z : ℤ, ¬(N : ℤ) ∣ x ∧ ¬(N : ℤ) ∣ y ∧ ¬(N : ℤ) ∣ z ∧
    (N : ℤ) ∣ l * x ^ 2 + m * y ^ 2 + n * z ^ 2

/-- Theorem VI for the number `N`. -/
def TheoremSix (N : ℕ) : Prop :=
  ∀ l m n : ℤ, ¬(N : ℤ) ∣ l → ¬(N : ℤ) ∣ m → ¬(N : ℤ) ∣ n → Represents N l m n

/-- `Represents` read among the residues. -/
theorem represents_iff (N : ℕ) (l m n : ℤ) : Represents N l m n ↔
    ∃ x y z : ZMod N, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (l : ZMod N) * x ^ 2 + m * y ^ 2 + n * z ^ 2 = 0 := by
  simp only [Represents, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨x, y, z, hx, hy, hz, by exact_mod_cast h⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨x, y, z, hx, hy, hz, by exact_mod_cast h⟩

section Field

variable {F : Type*} [Field F]

/-- From a solution with `y = 0`, one with no zero, when `30 ≠ 0`. -/
theorem move {l m n x : F} (h30 : (30 : F) ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0)
    (h : l * x ^ 2 + n = 0) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ l * x ^ 2 + m * y ^ 2 + n * z ^ 2 = 0 := by
  have h2 : (2 : F) ≠ 0 := fun h0 ↦ h30 (by linear_combination 15 * h0)
  have h15 : (15 : F) ≠ 0 := fun h0 ↦ h30 (by linear_combination 2 * h0)
  obtain ⟨t, ht, h1⟩ : ∃ t : F, t ≠ 0 ∧ (m * t ^ 2 - l) * (m * t ^ 2 + l) ≠ 0 := by
    by_contra! hno
    have e1 := hno 1 one_ne_zero
    have e2 := hno 2 h2
    exact mul_ne_zero h15 (pow_ne_zero 2 hm) (by linear_combination e2 - e1)
  refine ⟨x * (m * t ^ 2 - l), 2 * l * x * t, m * t ^ 2 + l,
    mul_ne_zero hx (left_ne_zero_of_mul h1), by simp [h2, hl, hx, ht],
    right_ne_zero_of_mul h1, ?_⟩
  linear_combination (m * t ^ 2 + l) ^ 2 * h

/-- There are `x`, `y` with `λx² + μy² + ν = 0` in a finite field with an odd number of elements. -/
theorem exists_root [Fintype F] {l m n : F} (hodd : Fintype.card F % 2 = 1) (hl : l ≠ 0)
    (hm : m ≠ 0) : ∃ x y : F, l * x ^ 2 + m * y ^ 2 + n = 0 := by
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C l * Polynomial.X ^ 2)
    (g := Polynomial.C m * Polynomial.X ^ 2 + Polynomial.C n)
    (Polynomial.degree_C_mul_X_pow 2 hl) (by compute_degree!) hodd
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  exact ⟨x, y, by linear_combination h⟩

/-- Theorem VI over a finite field in which `30 ≠ 0`. -/
theorem exists_ne_zero [Fintype F] {l m n : F} (h30 : (30 : F) ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ l * x ^ 2 + m * y ^ 2 + n * z ^ 2 = 0 := by
  classical
  have hodd : Fintype.card F % 2 = 1 := by
    refine FiniteField.odd_card_of_char_ne_two fun hc ↦ h30 ?_
    have : (2 : F) = 0 := by exact_mod_cast (ringChar.spec F 2).2 hc.dvd
    linear_combination 15 * this
  obtain ⟨x, y, h⟩ := exists_root (n := n) hodd hl hm
  by_cases hy : y = 0
  · subst hy
    have h' : l * x ^ 2 + n = 0 := by linear_combination h
    exact move h30 hl hm (by rintro rfl; exact hn (by linear_combination h')) h'
  by_cases hx : x = 0
  · subst hx
    obtain ⟨u, v, w, hu, hv, hw, e⟩ := move (n := n) h30 hm hl hy (by linear_combination h)
    exact ⟨v, u, w, hv, hu, hw, by linear_combination e⟩
  · exact ⟨x, y, 1, hx, hy, one_ne_zero, by linear_combination h⟩

end Field

/-- **Theorem VI** holds for every prime `N ≥ 7`. -/
@[euler "E445, 64-67"]
theorem theorem_six {N : ℕ} (hN : N.Prime) (h7 : 7 ≤ N) : TheoremSix N := by
  intro l m n hl hm hn
  have := Fact.mk hN
  rw [represents_iff]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hl hm hn
  refine exists_ne_zero (fun h ↦ ?_) hl hm hn
  have h30 : N ∣ 2 * (3 * 5) := (ZMod.natCast_eq_zero_iff 30 N).1 (by exact_mod_cast h)
  rcases hN.dvd_mul.1 h30 with h | h
  · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  · rcases hN.dvd_mul.1 h with h | h <;> exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)

/-- **Corollary I** for every prime `N ≥ 7`: the third square may be given. -/
@[euler "E445, 67-68"]
theorem corollary_one {N : ℕ} (hN : N.Prime) (h7 : 7 ≤ N) {l m n f : ℤ} (hl : ¬(N : ℤ) ∣ l)
    (hm : ¬(N : ℤ) ∣ m) (hn : ¬(N : ℤ) ∣ n) (hf : ¬(N : ℤ) ∣ f) :
    ∃ x y : ℤ, ¬(N : ℤ) ∣ x ∧ ¬(N : ℤ) ∣ y ∧ (N : ℤ) ∣ l * x ^ 2 + m * y ^ 2 + n * f ^ 2 := by
  have := Fact.mk hN
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := (represents_iff N l m n).1 (theorem_six hN h7 l m n hl hm hn)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hf
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective (x * ((f : ZMod N) / z))
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective (y * ((f : ZMod N) / z))
  refine ⟨u, v, ?_, ?_, ?_⟩ <;> rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [hu]; exact mul_ne_zero hx (div_ne_zero hf hz)
  · rw [hv]; exact mul_ne_zero hy (div_ne_zero hf hz)
  · push_cast
    rw [hu, hv]
    have e : (f : ZMod N) = z * (f / z) := by field_simp
    calc (l : ZMod N) * (x * (f / z)) ^ 2 + m * (y * (f / z)) ^ 2 + n * (f : ZMod N) ^ 2
        = l * (x * (f / z)) ^ 2 + m * (y * (f / z)) ^ 2 + n * (z * (f / z)) ^ 2 := by rw [← e]
      _ = (l * x ^ 2 + m * y ^ 2 + n * z ^ 2) * (f / z) ^ 2 := by ring
      _ = 0 := by rw [h, zero_mul]

/-- **Theorem VI weakened** holds for every prime `N`: the three squares are not all divisible by
`N`, as in Euler's Theorem V, instead of each prime to `N`. -/
@[euler "E445, 64-67"]
theorem theorem_six_weak {N : ℕ} (hN : N.Prime) {l m n : ℤ} (hl : ¬(N : ℤ) ∣ l)
    (hm : ¬(N : ℤ) ∣ m) :
    ∃ x y z : ℤ, ¬((N : ℤ) ∣ x ∧ (N : ℤ) ∣ y ∧ (N : ℤ) ∣ z) ∧
      (N : ℤ) ∣ l * x ^ 2 + m * y ^ 2 + n * z ^ 2 := by
  rcases hN.eq_two_or_odd with rfl | hodd
  · refine ⟨1, 1, 0, by norm_num, ?_⟩
    push_cast at hl hm ⊢
    omega
  · have := Fact.mk hN
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hl hm
    obtain ⟨x, y, h⟩ := exists_root (F := ZMod N) (n := (n : ZMod N))
      (by rwa [ZMod.card]) hl hm
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨x, y, 1, fun h1 ↦ ?_, ?_⟩
    · exact hN.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h1.2.2))
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination h

/-! ### The primes `2`, `3` and `5` -/

set_option synthInstance.maxSize 1000 in
-- the statement has six quantifiers over `ZMod 5`
/-- For `N = 5` the theorem fails exactly when `λ² ≡ μ² ≡ ν²`. -/
@[euler "E445, 64-67"]
theorem five_iff : ∀ l m n : ZMod 5, l ≠ 0 → m ≠ 0 → n ≠ 0 →
    ((∃ x y z : ZMod 5, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ l * x ^ 2 + m * y ^ 2 + n * z ^ 2 = 0) ↔
      ¬(l ^ 2 = m ^ 2 ∧ m ^ 2 = n ^ 2)) := by
  decide +kernel

/-- For `N = 3` the theorem holds only when `λ ≡ μ ≡ ν`. -/
@[euler "E445, 64-67"]
theorem three_iff : ∀ l m n : ZMod 3, l ≠ 0 → m ≠ 0 → n ≠ 0 →
    ((∃ x y z : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ l * x ^ 2 + m * y ^ 2 + n * z ^ 2 = 0) ↔
      l = m ∧ m = n) := by
  decide +kernel

/-- **Theorem VI is false for `N = 2`**: the sum of three odd squares is odd. -/
@[euler "E445, 64-65"]
theorem fails_two : ¬ Represents 2 1 1 1 := by
  rw [represents_iff]
  decide +kernel

/-- **Theorem VI is false for `N = 3`**: `x² + y² + 2z²`. -/
@[euler "E445, 64-65"]
theorem fails_three : ¬ Represents 3 1 1 2 := by
  rw [represents_iff]
  decide +kernel

/-- **Theorem VI is false for `N = 5`**: `x² + y² + z²`. -/
@[euler "E445, 64-65"]
theorem fails_five : ¬ Represents 5 1 1 1 := by
  rw [represents_iff]
  decide +kernel

/-- **Theorem VI corrected**: among the primes, it is true exactly for `N ≥ 7`. -/
@[euler "E445, 64-65"]
theorem theorem_six_iff {N : ℕ} (hN : N.Prime) : TheoremSix N ↔ 7 ≤ N := by
  refine ⟨fun h ↦ ?_, theorem_six hN⟩
  by_contra! hlt
  have h2 := hN.two_le
  interval_cases N
  · exact fails_two (h 1 1 1 (by norm_num) (by norm_num) (by norm_num))
  · exact fails_three (h 1 1 2 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hN (by norm_num)
  · exact fails_five (h 1 1 1 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hN (by norm_num)

/-! ### Theorems I–V: two, `pp + 2qq`, `pp + 3qq` and four squares -/

/-- If `N` divides `pp + kqq`, `p` and `q` prime to each other, `−k` is a square modulo `N`. -/
theorem neg_isSquare {N : ℕ} {k p q : ℤ} (hpq : IsCoprime p q)
    (hN : (N : ℤ) ∣ p ^ 2 + k * q ^ 2) :
    IsSquare (-(k : ZMod N)) := by
  have hc : IsCoprime (N : ℤ) q := by
    have h1 : IsCoprime (p ^ 2 + q * (k * q)) q := (hpq.pow_left).add_mul_left_left _
    rw [show p ^ 2 + q * (k * q) = p ^ 2 + k * q ^ 2 by ring] at h1
    exact h1.of_isCoprime_of_dvd_left hN
  obtain ⟨u, hu⟩ := (ZMod.isUnit_intCast_iff_isCoprime q N).2 hc
  have h0 : ((p ^ 2 + k * q ^ 2 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hN
  push_cast at h0
  have hw : (q : ZMod N) * ↑u⁻¹ = 1 := by rw [← hu]; simp
  refine ⟨p * ↑u⁻¹, ?_⟩
  linear_combination (-(↑u⁻¹ : ZMod N) ^ 2) * h0 + (k : ZMod N) * ((q : ZMod N) * ↑u⁻¹ + 1) * hw

/-- Thue's lemma, from Tau Ceti: for a prime `ℓ` with `tt = −k` modulo `ℓ`, there are `a`, `b` with
`ℓ ∣ aa + kbb` and `0 < aa + kbb < (k + 1)ℓ`. -/
theorem thue {ℓ : ℕ} (hp : ℓ.Prime) {k : ℤ} (hk : 0 < k) {t : ZMod ℓ} (ht : t ^ 2 = -(k : ZMod ℓ)) :
    ∃ a b c : ℤ, a ^ 2 + k * b ^ 2 = ℓ * c ∧ 0 < c ∧ c < k + 1 := by
  have : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨a, b, hab, ha1, hb1, hmod⟩ := ZMod.exists_abs_le_sqrt_and_intCast_add_mul_eq_zero ℓ t
  have hsq : ((ℓ.sqrt : ℤ)) ^ 2 < ℓ := by
    have hk' : ℓ.sqrt ^ 2 < ℓ := by
      refine lt_of_le_of_ne (Nat.sqrt_le' ℓ) fun hsq ↦ ?_
      exact Nat.Prime.not_prime_pow (le_refl 2) (hsq ▸ hp)
    exact_mod_cast hk'
  have hdvd : (ℓ : ℤ) ∣ a ^ 2 + k * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination ((a : ZMod ℓ) - t * b) * hmod + (b : ZMod ℓ) ^ 2 * ht
  have hpos : 0 < a ^ 2 + k * b ^ 2 := by
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have h1 : a ^ 2 ≤ (ℓ.sqrt : ℤ) ^ 2 := sq_le_sq' (abs_le.1 ha1).1 (abs_le.1 ha1).2
  have h2 : b ^ 2 ≤ (ℓ.sqrt : ℤ) ^ 2 := sq_le_sq' (abs_le.1 hb1).1 (abs_le.1 hb1).2
  have hlt : a ^ 2 + k * b ^ 2 < (k + 1) * ℓ := by nlinarith
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (0 : ℤ) < ℓ := by exact_mod_cast hp.pos
  refine ⟨a, b, c, hc, ?_, ?_⟩
  · by_contra hc0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.1 hc0)]
  · by_contra hc3
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc3) hp0.le]

/-- **Theorem I, p. 52**: a divisor of a sum of two squares prime to each other is itself a sum of
two squares (Mathlib's `Nat.eq_sq_add_sq_of_isSquare_mod_neg_one`). -/
@[euler "E445, 52"]
theorem theorem_one {N : ℕ} {p q : ℤ} (hpq : IsCoprime p q) (hN : (N : ℤ) ∣ p ^ 2 + q ^ 2) :
    ∃ a b : ℕ, N = a ^ 2 + b ^ 2 := by
  have h := neg_isSquare (k := 1) hpq (by simpa using hN)
  exact Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (by simpa using h)

/-- **Theorem II, p. 54**: a divisor of `pp + 2qq`, with `p`, `q` prime to each other, is of the
same form. -/
@[euler "E445, 54"]
theorem theorem_two {N : ℕ} {p q : ℤ} (hpq : IsCoprime p q) (hN : (N : ℤ) ∣ p ^ 2 + 2 * q ^ 2) :
    ∃ a b : ℤ, (N : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  induction N using Nat.recOnMul with
  | zero =>
    rw [Nat.cast_zero, zero_dvd_iff] at hN
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [hp, hq] at hpq
    exact absurd hpq not_isCoprime_zero_zero
  | one => exact ⟨1, 0, by norm_num⟩
  | prime ℓ hℓ =>
    obtain ⟨t, ht⟩ := neg_isSquare (N := ℓ) hpq hN
    obtain ⟨a, b, c, hc, hc0, hc3⟩ :=
      thue hℓ (k := 2) two_pos (t := t) (by rw [sq, ← ht])
    interval_cases c
    · exact ⟨a, b, by rw [mul_one] at hc; exact hc.symm⟩
    · have he : Even (a ^ 2) := ⟨ℓ - b ^ 2, by linarith⟩
      obtain ⟨a', rfl⟩ := (Int.even_pow' two_ne_zero).1 he
      exact ⟨b, a', by ring_nf at hc ⊢; linarith⟩
  | mul m n hm hn =>
    push_cast at hN
    obtain ⟨a, b, ha⟩ := hm (dvd_trans (dvd_mul_right _ _) hN)
    obtain ⟨c, d, hc⟩ := hn (dvd_trans (dvd_mul_left _ _) hN)
    exact ⟨a * c - 2 * b * d, b * c + a * d, by push_cast; rw [ha, hc]; ring⟩

/-- **Theorem III, p. 56**: an odd divisor of `pp + 3qq`, with `p`, `q` prime to each other, is of
the same form. -/
@[euler "E445, 56"]
theorem theorem_three {N : ℕ} (hodd : Odd N) {p q : ℤ} (hpq : IsCoprime p q)
    (hN : (N : ℤ) ∣ p ^ 2 + 3 * q ^ 2) : ∃ a b : ℤ, (N : ℤ) = a ^ 2 + 3 * b ^ 2 := by
  induction N using Nat.recOnMul with
  | zero => exact absurd hodd (by decide)
  | one => exact ⟨1, 0, by norm_num⟩
  | prime ℓ hℓ =>
    obtain ⟨t, ht⟩ := neg_isSquare (N := ℓ) hpq hN
    obtain ⟨a, b, c, hc, hc0, hc3⟩ :=
      thue hℓ (k := 3) (by norm_num) (t := t) (by rw [sq, ← ht])
    obtain ⟨m, hm⟩ := hodd
    have hℓm : (ℓ : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    interval_cases c
    · exact ⟨a, b, by rw [mul_one] at hc; exact hc.symm⟩
    · exfalso
      rcases Int.even_or_odd' a with ⟨x, rfl | rfl⟩ <;>
        rcases Int.even_or_odd' b with ⟨y, rfl | rfl⟩
      all_goals rw [hℓm] at hc; ring_nf at hc; omega
    · have h3 : (3 : ℤ) ∣ a ^ 2 := ⟨ℓ - b ^ 2, by linarith⟩
      obtain ⟨a', rfl⟩ := Int.Prime.dvd_pow' (p := 3) (by norm_num) h3
      exact ⟨b, a', by push_cast at hc; ring_nf at hc ⊢; linarith⟩
  | mul m n hm hn =>
    push_cast at hN
    rw [Nat.odd_mul] at hodd
    obtain ⟨a, b, ha⟩ := hm hodd.1 (dvd_trans (dvd_mul_right _ _) hN)
    obtain ⟨c, d, hc⟩ := hn hodd.2 (dvd_trans (dvd_mul_left _ _) hN)
    exact ⟨a * c - 3 * b * d, a * d + b * c, by push_cast; rw [ha, hc]; ring⟩

/-- **Theorem III**: the case of `2`, which Euler singles out (p. 57): `2` divides `1 + 3 = 4`
but is not of the form `aa + 3bb`. -/
@[euler "E445, 57"]
theorem theorem_three_two :
    (2 : ℤ) ∣ 1 ^ 2 + 3 * 1 ^ 2 ∧ ¬∃ a b : ℤ, (2 : ℤ) = a ^ 2 + 3 * b ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨a, b, h⟩
  have ha : a ^ 2 ≤ 2 := by nlinarith [sq_nonneg b]
  have hb : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  have hb0 : b = 0 := by nlinarith [sq_nonneg b]
  have h1 : -1 ≤ a := by nlinarith
  have h2 : a ≤ 1 := by nlinarith
  rw [hb0] at h
  interval_cases a <;> norm_num at h

/-- **Lemma IV and Theorem IV, pp. 59–61**: the product of two sums of four squares is one
(Euler's identity, in Mathlib); and every number, so in particular every divisor of a sum of four
squares, is a sum of four squares (Lagrange's theorem, `Nat.sum_four_squares`). -/
@[euler "E445, 59"]
theorem theorem_four (N : ℕ) : ∃ a b c d : ℕ, N = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares N
  exact ⟨a, b, c, d, h.symm⟩

/-- **Theorem V, p. 61**: three squares prime to a prime `N` with a sum divisible by `N` exist
exactly when `N` is neither `2` nor `5`; Euler's proof does not see these two exceptions. -/
@[euler "E445, 61-64"]
theorem theorem_five_three {N : ℕ} (hN : N.Prime) : Represents N 1 1 1 ↔ N ≠ 2 ∧ N ≠ 5 := by
  constructor
  · rintro h
    refine ⟨?_, ?_⟩ <;> rintro rfl
    exacts [fails_two h, fails_five h]
  · rintro ⟨h2, h5⟩
    by_cases h7 : 7 ≤ N
    · have h1 : ¬(N : ℤ) ∣ 1 := fun h ↦ hN.not_dvd_one (by exact_mod_cast h)
      exact theorem_six hN h7 1 1 1 h1 h1 h1
    · have := hN.two_le
      interval_cases N
      · exact absurd rfl h2
      · rw [represents_iff]; decide +kernel
      · exact absurd hN (by norm_num)
      · exact absurd rfl h5
      · exact absurd hN (by norm_num)

/-- **Theorem V**, with four squares: they exist for every prime except `3`, where four squares
prime to `3` have the sum `4 ≡ 1`. -/
@[euler "E445, 61-64"]
theorem theorem_five_four {N : ℕ} (hN : N.Prime) :
    (∃ x y z w : ℤ, ¬(N : ℤ) ∣ x ∧ ¬(N : ℤ) ∣ y ∧ ¬(N : ℤ) ∣ z ∧ ¬(N : ℤ) ∣ w ∧
      (N : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ↔ N ≠ 3 := by
  have h3 : ∀ x y z w : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 →
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ≠ 0 := by
    decide +kernel
  constructor
  · rintro ⟨x, y, z, w, hx, hy, hz, hw, h⟩ rfl
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz hw h
    push_cast at h
    exact h3 _ _ _ _ hx hy hz hw h
  · intro hne
    by_cases h7 : 7 ≤ N
    · have hn (m : ℤ) (hm : m = 1 ∨ m = 2) : ¬(N : ℤ) ∣ m := by
        rintro hd
        have := Int.le_of_dvd (by rcases hm with rfl | rfl <;> norm_num) hd
        rcases hm with rfl | rfl <;> omega
      obtain ⟨x, y, z, hx, hy, hz, h⟩ :=
        theorem_six hN h7 1 1 2 (hn 1 (.inl rfl)) (hn 1 (.inl rfl)) (hn 2 (.inr rfl))
      exact ⟨x, y, z, z, hx, hy, hz, hz, by convert h using 1; ring⟩
    · have := hN.two_le
      interval_cases N
      · exact ⟨1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide⟩
      · exact absurd rfl hne
      · exact absurd hN (by norm_num)
      · exact ⟨1, 1, 2, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact absurd hN (by norm_num)

/-- **Corollary, p. 64**: every number is a sum of four squares or fewer (Lagrange). -/
@[euler "E445, 64"]
theorem corollary_four_squares (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n :=
  Nat.sum_four_squares n

end Euler.E445
