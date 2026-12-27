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
# Euler, E445: `λx² + μy² + νz²` divisible by a prime (Theorem VI, pp. 64–68)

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

**Limits.** The other theorems of the work, on two and four squares, are left out; the theorem on
four squares does not need Theorem VI.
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

end Euler.E445
