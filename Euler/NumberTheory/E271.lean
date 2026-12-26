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
# Euler, E271: numbers prime to `N` around its half (§ 27, p. 89)

Leonhard Euler, « Theoremata arithmetica nova methodo demonstrata », Novi Commentarii academiae
scientiarum Petropolitanae 8 (1763), pp. 74–104.

**What the page states.** If `α` is prime to `N`, so is `N − α`. In the same way, if `N` is even,
`N/2 − α` and `N/2 + α` are prime to `N`; and if `n` divides `N`, so are the numbers `kN/n ± α`.

**What this file proves.** For `N` even, `N/2 + α` is prime to `N` if and only if `4` divides `N`
(`half`): for `N = 6, 10, 14, …` it never is. For a divisor `n` the remark holds when every prime
that divides `N` divides `N/n` (`divisor`); it fails for `N = 15`, `n = 3`, `α = 1` (`fifteen`).

**Limits.** None: `α` is any whole number, positive or negative, so that both signs are covered.
Nothing in the rest of the memoir depends on this remark. -/

namespace Euler.E271

/-- § 27, for the half of `N = 2m`. -/
@[euler "E271, 89"]
theorem half (m α : ℤ) (h : IsCoprime α (2 * m)) : IsCoprime (m + α) (2 * m) ↔ 4 ∣ 2 * m := by
  have hα : ¬ 2 ∣ α := fun h2 ↦
    Int.prime_two.not_isUnit (h.isUnit_of_dvd' h2 (dvd_mul_right 2 m))
  constructor
  · intro h'
    have h2 : ¬ 2 ∣ m + α := fun h2 ↦
      Int.prime_two.not_isUnit (h'.isUnit_of_dvd' h2 (dvd_mul_right 2 m))
    omega
  · intro h4
    have h2 : 2 ∣ m := by omega
    refine isCoprime_of_prime_dvd (by omega) fun z hz h1 h3 ↦ hz.not_isUnit ?_
    have hm : z ∣ m := (hz.dvd_or_dvd h3).elim (fun h ↦ h.trans h2) id
    exact h.isUnit_of_dvd' ((dvd_add_right hm).1 h1) h3

/-- § 27, for any divisor `n` of `N = n d`, under the condition that is wanting. -/
@[euler "E271, 89"]
theorem divisor (n d α k : ℤ) (hN : n * d ≠ 0) (h : IsCoprime α (n * d))
    (hp : ∀ p : ℤ, Prime p → p ∣ n * d → p ∣ d) : IsCoprime (k * d + α) (n * d) := by
  refine isCoprime_of_prime_dvd (fun h0 ↦ hN h0.2) fun z hz h1 h3 ↦ hz.not_isUnit ?_
  exact h.isUnit_of_dvd' ((dvd_add_right ((hp z hz h3).mul_left k)).1 h1) h3

/-- `N = 15`, `n = 3`, `α = 1`: the number `N/3 + 1 = 6` is not prime to `15`. -/
@[euler "E271, 89"]
theorem fifteen : Nat.Coprime 1 15 ∧ 3 ∣ 15 ∧ ¬ Nat.Coprime (15 / 3 + 1) 15 := by
  decide

end Euler.E271
