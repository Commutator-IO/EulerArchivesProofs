/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

@[expose] public section

/-!
# Square roots and searches for the kernel

`Nat.sqrt` is slow in the kernel. The root below is found one binary digit after another, and the
searches of the files that use it are boolean, so that `decide +kernel` runs them fast.
-/

namespace Euler

/-- `f n`, with `n` worked out before it is handed to `f`. -/
def force {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {α : Type*} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

theorem beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

/-- The root of `n`, found digit by digit: `k` digits are left, `r` is the part found so far. -/
def rootFrom : ℕ → ℕ → ℕ → ℕ
  | 0, r, _ => r
  | k + 1, r, n =>
    force (r + 2 ^ k) fun q ↦ bif Nat.ble (q * q) n then rootFrom k q n else rootFrom k r n

theorem rootFrom_eq {n t : ℕ} (h : n = t * t) :
    ∀ k r, r ≤ t → t < r + 2 ^ k → rootFrom k r n = t
  | 0, r, h1, h2 => by simp only [rootFrom]; omega
  | k + 1, r, h1, h2 => by
    rw [rootFrom, force_eq]
    rw [pow_succ] at h2
    by_cases h3 : r + 2 ^ k ≤ t
    · have : Nat.ble ((r + 2 ^ k) * (r + 2 ^ k)) n = true := by
        rw [Nat.ble_eq, h]; exact Nat.mul_le_mul h3 h3
      rw [this, Bool.cond_true]
      exact rootFrom_eq h k _ h3 (by omega)
    · have : Nat.ble ((r + 2 ^ k) * (r + 2 ^ k)) n = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq, h, not_le]
        exact Nat.mul_self_lt_mul_self (by omega)
      rw [this, Bool.cond_false]
      exact rootFrom_eq h k _ h1 (by omega)

/-- The root of a square below `1024 ^ 2`. -/
def root (n : ℕ) : ℕ := rootFrom 10 0 n

theorem root_eq {t : ℕ} (h : t < 1024) : root (t * t) = t :=
  rootFrom_eq rfl 10 0 (by omega) (by omega)

/-- A quick test: `n` may be a square, by its remainders to `3`, `5` and `7`. -/
def maybe (n : ℕ) : Bool :=
  !(Nat.beq (n % 3) 2 || Nat.beq (n % 5) 2 || Nat.beq (n % 5) 3 || Nat.beq (n % 7) 3 ||
    Nat.beq (n % 7) 5 || Nat.beq (n % 7) 6)

theorem maybe_sq (t : ℕ) : maybe (t * t) = true := by
  have h3 : ∀ r < 3, Nat.beq (r * r % 3) 2 = false := by decide
  have h5 : ∀ r < 5, Nat.beq (r * r % 5) 2 = false ∧ Nat.beq (r * r % 5) 3 = false := by decide
  have h7 : ∀ r < 7, Nat.beq (r * r % 7) 3 = false ∧ Nat.beq (r * r % 7) 5 = false ∧
      Nat.beq (r * r % 7) 6 = false := by decide
  have g3 := h3 (t % 3) (Nat.mod_lt _ (by norm_num))
  have g5 := h5 (t % 5) (Nat.mod_lt _ (by norm_num))
  have g7 := h7 (t % 7) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.mul_mod] at g3 g5 g7
  rw [maybe, g3, g5.1, g5.2, g7.1, g7.2.1, g7.2.2]
  rfl

/-- `n` is a square below `2 ^ 22`. -/
def isSq (n : ℕ) : Bool :=
  maybe n && force (rootFrom 11 0 n) fun r ↦ Nat.beq (r * r) n

theorem isSq_sq {t : ℕ} (h : t < 2048) : isSq (t * t) = true := by
  rw [isSq, maybe_sq, force_eq, rootFrom_eq rfl 11 0 (by omega) (by omega), Bool.true_and]
  exact Nat.beq_refl _

/-- `p` holds for every number below `n`. -/
def below : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && below n p

theorem of_below {p : ℕ → Bool} : ∀ {n : ℕ}, below n p = true → ∀ k < n, p k = true
  | n + 1, h, k, hk => by
    rw [below, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
    · exact of_below h.2 k h1
    · exact h.1

end Euler
