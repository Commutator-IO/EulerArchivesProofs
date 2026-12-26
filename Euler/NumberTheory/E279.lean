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
# Euler, E279: primes of the form bb − αaa (§§ 32 and 38, pp. 30 and 39)

Leonhard Euler, « De resolutione formularum quadraticarum indeterminatarum per numeros integros »,
Novi Commentarii academiae scientiarum Petropolitanae 9 (1764), pp. 3–39.

**What the pages state.** Every prime contained in one of the formulas `4αn + rr` and
`4αn + rr − α` is, in Euler's belief, of the form `bb − αaa`. He says that he cannot prove it.

**What this file proves.** The statement is false in integers (`criterion_false`). For `α = 79` the
prime `101 = 316·(−4) + 38² − 79` is of the second form, but `bb − 79aa = 101` has no solution
(`alpha_79`). A smaller case is `α = 37`, with the prime `3 = 148·(−3) + 22² − 37` (`alpha_37`).
With negative primes, which Euler allows, `α = 34` fails too: `−47 = 136·(−2) + 15²` (`alpha_34`).

The proofs go down from a solution to a smaller one by a solution of `pp − αqq = 1`: the units
`80 + 9√79`, `73 + 12√37` and `35 + 6√34`.

**Two more places.** P. 25: for `24xx + 2x − 2` no solution reached by the rule is whole
(`never_whole`). P. 32: `−79` is not `16² − 13·5²` (`minus_79`).

**Already known.** Lagrange gave the case `α = 79`, `101` in his additions to Euler's *Algebra*
(1774), as reported by F. Lemmermeyer, « The development of the principal genus theorem » (2007).
If fractions are allowed the statement is true; that is not treated here.
-/

namespace Euler.E279

/-- Descent for `bb − αaa = m`: if `pp − αqq = 1` and, for every solution in natural numbers with
`a ≥ N`, the number `|pa − qb|` is less than `a`, then a solution gives one with `a < N`. -/
theorem descent {α m p q : ℤ} (N : ℕ) (hpq : p ^ 2 - α * q ^ 2 = 1)
    (hlt : ∀ a b : ℤ, N ≤ a → 0 ≤ b → b ^ 2 - α * a ^ 2 = m → |p * a - q * b| < a)
    (k : ℕ) : ∀ b : ℤ, b ^ 2 - α * (k : ℤ) ^ 2 = m →
      ∃ a < N, ∃ c : ℤ, c ^ 2 - α * (a : ℤ) ^ 2 = m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b hb
    by_cases hk : k < N
    · exact ⟨k, hk, b, hb⟩
    have hb' : |b| ^ 2 - α * (k : ℤ) ^ 2 = m := by rwa [sq_abs]
    have h := hlt k |b| (by exact_mod_cast not_lt.mp hk) (abs_nonneg b) hb'
    rw [Int.abs_eq_natAbs (p * k - q * |b|)] at h
    refine ih (p * k - q * |b|).natAbs (by omega) (p * |b| - α * q * k) ?_
    rw [Int.natCast_natAbs, sq_abs]
    linear_combination hb' + (|b| ^ 2 - α * (k : ℤ) ^ 2) * hpq

/-- **p. 39**: `3` is a prime of the form `4αn + rr − α` for `α = 37`, but not of the form
`bb − 37aa`. -/
@[euler "E279, 30, 39"]
theorem alpha_37 : (3 : ℕ).Prime ∧ (3 : ℤ) = 4 * 37 * (-3) + 22 ^ 2 - 37 ∧
    ∀ a b : ℤ, b ^ 2 - 37 * a ^ 2 ≠ 3 := by
  refine ⟨by norm_num, by norm_num, fun a b h ↦ ?_⟩
  obtain ⟨n, hn, c, hc⟩ := descent (α := 37) (m := 3) (p := 73) (q := 12) 2 (by norm_num)
    (fun a b ha hb h ↦ by
      push_cast at ha
      have h1 : 12 * b < 74 * a := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      have h2 : 72 * a < 12 * b := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩) a.natAbs b
    (by rwa [Int.natCast_natAbs, sq_abs])
  have h1 : c < 7 := by nlinarith [show (n : ℤ) ≤ 1 by omega]
  have h2 : -7 < c := by nlinarith [show (n : ℤ) ≤ 1 by omega]
  interval_cases n <;> interval_cases c <;> norm_num at hc

/-- **p. 39**: `101` is a prime of the form `4αn + rr − α` for `α = 79`, but not of the form
`bb − 79aa` (Lagrange). -/
@[euler "E279, 30, 39"]
theorem alpha_79 : (101 : ℕ).Prime ∧ (101 : ℤ) = 4 * 79 * (-4) + 38 ^ 2 - 79 ∧
    ∀ a b : ℤ, b ^ 2 - 79 * a ^ 2 ≠ 101 := by
  refine ⟨by norm_num, by norm_num, fun a b h ↦ ?_⟩
  obtain ⟨n, hn, c, hc⟩ := descent (α := 79) (m := 101) (p := 80) (q := 9) 8 (by norm_num)
    (fun a b ha hb h ↦ by
      push_cast at ha
      have h1 : 9 * b < 81 * a := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      have h2 : 79 * a < 9 * b := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩) a.natAbs b
    (by rwa [Int.natCast_natAbs, sq_abs])
  have h1 : c < 64 := by nlinarith [show (n : ℤ) ≤ 7 by omega]
  have h2 : -64 < c := by nlinarith [show (n : ℤ) ≤ 7 by omega]
  interval_cases n <;> interval_cases c <;> norm_num at hc

/-- **p. 39**: with negative primes, `−47` is of the form `4αn + rr` for `α = 34`, but not of the
form `bb − 34aa`. -/
@[euler "E279, 30, 39"]
theorem alpha_34 : (47 : ℕ).Prime ∧ (-47 : ℤ) = 4 * 34 * (-2) + 15 ^ 2 ∧
    ∀ a b : ℤ, b ^ 2 - 34 * a ^ 2 ≠ -47 := by
  refine ⟨by norm_num, by norm_num, fun a b h ↦ ?_⟩
  obtain ⟨n, hn, c, hc⟩ := descent (α := 34) (m := -47) (p := 35) (q := 6) 5 (by norm_num)
    (fun a b ha hb h ↦ by
      push_cast at ha
      have h1 : 6 * b < 36 * a := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      have h2 : 34 * a < 6 * b := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩) a.natAbs b
    (by rwa [Int.natCast_natAbs, sq_abs])
  have h1 : c < 24 := by nlinarith [show (n : ℤ) ≤ 4 by omega]
  have h2 : -24 < c := by nlinarith [show (n : ℤ) ≤ 4 by omega]
  interval_cases n <;> interval_cases c <;> norm_num at hc

/-- **pp. 30 and 39**: it is false that every positive prime contained in `4αn + rr` or
`4αn + rr − α`, with `α` positive and not a square, is of the form `bb − αaa`. -/
@[euler "E279, 30, 39"]
theorem criterion_false : ¬ ∀ α : ℤ, 0 < α → ¬ IsSquare α → ∀ p : ℕ, p.Prime →
    (∃ n r : ℤ, (p : ℤ) = 4 * α * n + r ^ 2 ∨ (p : ℤ) = 4 * α * n + r ^ 2 - α) →
      ∃ a b : ℤ, (p : ℤ) = b ^ 2 - α * a ^ 2 := by
  intro H
  have hs : ¬ IsSquare (37 : ℤ) := by
    rintro ⟨r, hr⟩
    have h1 : r < 7 := by nlinarith
    have h2 : -7 < r := by nlinarith
    interval_cases r <;> omega
  obtain ⟨a, b, h⟩ := H 37 (by norm_num) hs 3 alpha_37.1 ⟨-3, 22, Or.inr alpha_37.2.1⟩
  exact alpha_37.2.2 a b (by exact_mod_cast h.symm)

/-- The solutions `y`, `z` of `24yy + 49 = zz` drawn from `y = 0`, `z = 7` by the rule. -/
def chain : ℕ → ℤ × ℤ
  | 0 => (0, 7)
  | k + 1 => (5 * (chain k).1 + (chain k).2, 24 * (chain k).1 + 5 * (chain k).2)

/-- **p. 25**: every second value of `x = (z − δ)/α` is said to be whole at least. For
`24xx + 2x − 2` none is, with either sign of `z`. -/
@[euler "E279, 25"]
theorem never_whole (k : ℕ) : 24 * (chain k).1 ^ 2 + 49 = (chain k).2 ^ 2 ∧
    ¬ 24 ∣ (chain k).2 - 1 ∧ ¬ 24 ∣ -(chain k).2 - 1 := by
  have h : 24 * (chain k).1 ^ 2 + 49 = (chain k).2 ^ 2 := by
    induction k with
    | zero => norm_num [chain]
    | succ k ih => simp only [chain]; linear_combination ih
  have h2 : (chain k).2 % 24 = 7 ∨ (chain k).2 % 24 = 11 := by
    clear h
    induction k with
    | zero => norm_num [chain]
    | succ k ih => simp only [chain] at *; omega
  exact ⟨h, by omega, by omega⟩

/-- **p. 32**: `−79` is not `16² − 13·5²`, and the two solutions drawn from it are false. -/
@[euler "E279, 32"]
theorem minus_79 : (16 ^ 2 - 13 * 5 ^ 2 : ℤ) = -69 ∧ (57 ^ 2 - 13 * 16 ^ 2 : ℤ) = -79 ∧
    (13 * 47 ^ 2 + 43 * 79 : ℤ) ≠ 178 ^ 2 ∧ (13 * 17 ^ 2 + 43 * 79 : ℤ) ≠ 82 ^ 2 := by
  norm_num

end Euler.E279
