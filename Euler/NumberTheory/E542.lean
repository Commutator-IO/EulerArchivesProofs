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
# Euler, E542: equations with equal roots (§ 24, p. 70)

Leonhard Euler, « De mirabilibus proprietatibus numerorum pentagonalium », Acta academiae
scientiarum Petropolitanae 1780: I (1783), pp. 56–75.

**What the page states.** If `1 + Ax + Bxx + Cx³ + … = 0` has `λ` roots equal to `α`, then
`1^λ·Aα + 2^λ·Bα² + 3^λ·Cα³ + … = 0`.

**What this file proves.** One too many: `1 − 2x + xx` has two roots equal to `1`, and
`−2·1² + 1·2² = 2` (`fails`). The exponent may go up to `λ − 1` (`sums`), which is enough for the
use made of it, where there are infinitely many equal roots.

**Limits.** The infinite series of the pentagonal numbers is treated in
`Euler.NumberTheory.E542Powers`.
-/

open Polynomial

namespace Euler.E542

/-- **p. 70, § 24**: two equal roots, and the exponent `2`. -/
@[euler "E542, 70"]
theorem fails : (∀ x : ℤ, 1 - 2 * x + x ^ 2 = (x - 1) ^ 2) ∧
    (1 ^ 2 * -2 * 1 + 2 ^ 2 * 1 * 1 ^ 2 : ℤ) = 2 :=
  ⟨fun x ↦ by ring, by norm_num⟩

/-- `X` times the derivative takes one root away. -/
theorem dvd_step {R : Type*} [CommRing R] {α : R} {m : ℕ} {p : R[X]}
    (h : (X - C α) ^ (m + 1) ∣ p) : (X - C α) ^ m ∣ X * derivative p := by
  obtain ⟨q, rfl⟩ := h
  refine Dvd.dvd.mul_left ?_ _
  rw [derivative_mul, derivative_X_sub_C_pow]
  refine dvd_add ⟨C ((m + 1 : ℕ) : R) * q, by simp; ring⟩ ⟨(X - C α) * derivative q, by ring⟩

/-- **p. 70, § 24**, corrected: with more than `j` roots equal to `α`, the sum with the exponent `j`
is `0`. -/
@[euler "E542, 70"]
theorem sums {R : Type*} [CommRing R] {α : R} (j : ℕ) {p : R[X]} (h : (X - C α) ^ (j + 1) ∣ p) :
    ∑ k ∈ Finset.range (p.natDegree + 1), (k : R) ^ j * p.coeff k * α ^ k = 0 := by
  suffices H : ∀ (j : ℕ) (p : R[X]) (N : ℕ), p.natDegree < N → (X - C α) ^ (j + 1) ∣ p →
      ∑ k ∈ Finset.range N, (k : R) ^ j * p.coeff k * α ^ k = 0 from
    H j p _ (Nat.lt_succ_self _) h
  intro j
  induction j with
  | zero =>
    intro p N hN h
    have h0 : p.eval α = 0 := by
      rw [zero_add, pow_one] at h
      exact dvd_iff_isRoot.1 h
    rw [eval_eq_sum_range' hN] at h0
    simpa using h0
  | succ j ih =>
    intro p N hN h
    have hd : (X * derivative p).natDegree < N := by
      refine lt_of_le_of_lt ?_ hN
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt hk, zero_mul]
    rw [← ih _ N hd (dvd_step h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring

end Euler.E542
