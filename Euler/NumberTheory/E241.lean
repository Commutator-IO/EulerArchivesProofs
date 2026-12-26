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
# Euler, E241: when a composite 4n + 1 divides 1·2·3···2n (§ 9, p. 9)

Leonhard Euler, « Demonstratio theorematis Fermatiani omnem numerum primum formae 4n+1 esse
summam duorum quadratorum », Novi Commentarii academiae scientiarum Petropolitanae 5 (1760),
pp. 3–13.

**What the page states.** The last step of the proof rests on `1·2·3···2n` not being divisible by
`4n + 1`, and Euler points out that this needs `4n + 1` to be prime. If it had factors, they would
be less than `2n`, the product would contain them, and it would be divisible by `4n + 1`.

**What this file proves.** For a composite `4n + 1` the product is divisible by it in every case
except `9` (`dvd_factorial_iff`): `1·2·3·4 = 24` is not a multiple of `9`, because the two equal
factors `3` and `3` are contained only once. The squares of the larger primes cause no
trouble, since `d` and `2d` are both among the factors. For a prime `4n + 1` the product is not
divisible, as he says, so that the test tells the primes from the composites with the one
exception (`prime_iff`).

**Limits.** The proof of the theorem on sums of two squares is not touched by the exception.
-/

namespace Euler.E241

/-- The product of two different numbers from `1` to `m` divides `m!`. -/
theorem mul_dvd_factorial {a b m : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ m) :
    a * b ∣ m.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial hb)
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.factorial_succ, mul_comm]
  exact mul_dvd_mul_left _ (Nat.dvd_factorial ha (by omega))

/-- **p. 9**, corrected: a composite `4n + 1` divides `1·2·3···2n`, except when it is `9`. -/
@[euler "E241, 9"]
theorem dvd_factorial_iff {n : ℕ} (hn : 0 < n) (hp : ¬ (4 * n + 1).Prime) :
    4 * n + 1 ∣ (2 * n).factorial ↔ 4 * n + 1 ≠ 9 := by
  refine ⟨fun h h9 => ?_, fun h9 => ?_⟩
  · obtain rfl : n = 2 := by omega
    revert h
    decide
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).1 hp
  have ha2 : a % 2 = 1 := by
    rcases Nat.even_or_odd a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have : 2 ∣ 4 * n + 1 := hab ▸ ⟨c * b, by ring⟩
      omega
    · omega
  have hb2 : b % 2 = 1 := by
    rcases Nat.even_or_odd b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have : 2 ∣ 4 * n + 1 := hab ▸ ⟨a * c, by ring⟩
      omega
    · omega
  have ha3 : 3 ≤ a := by
    by_contra h
    obtain rfl : a = 1 := by omega
    omega
  have hb3 : 3 ≤ b := by
    by_contra h
    obtain rfl : b = 1 := by omega
    omega
  have h1 : a ≤ 2 * n := by nlinarith
  have h2 : b ≤ 2 * n := by nlinarith
  rcases lt_trichotomy a b with h | rfl | h
  · exact hab ▸ mul_dvd_factorial (by omega) h h2
  · have h5 : 5 ≤ a := by
      by_contra h
      obtain rfl : a = 3 := by omega
      omega
    have h3 : a * (2 * a) ∣ (2 * n).factorial :=
      mul_dvd_factorial (by omega) (by omega) (by nlinarith)
    exact hab ▸ dvd_trans ⟨2, by ring⟩ h3
  · rw [← hab, mul_comm]
    exact mul_dvd_factorial (by omega) h h1

/-- **p. 9**: the exception, `1·2·3·4 = 24`. -/
@[euler "E241, 9"]
theorem nine : ¬ (4 * 2 + 1).Prime ∧ ¬ 4 * 2 + 1 ∣ (2 * 2).factorial := by
  decide

/-- **p. 9**: apart from `9`, the number `4n + 1` is prime exactly when it does not divide
`1·2·3···2n`. -/
@[euler "E241, 9"]
theorem prime_iff {n : ℕ} (hn : 0 < n) (h9 : 4 * n + 1 ≠ 9) :
    (4 * n + 1).Prime ↔ ¬ 4 * n + 1 ∣ (2 * n).factorial := by
  refine ⟨fun hp h => ?_, fun h => ?_⟩
  · have := hp.dvd_factorial.1 h
    omega
  · by_contra hp
    exact h ((dvd_factorial_iff hn hp).2 h9)

end Euler.E241
