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
# Euler, E557: the prime divisors of n − qq − q (§§ 13–14, pp. 259 and 275–276)

Leonhard Euler, « De quibusdam eximiis proprietatibus circa divisores potestatum occurrentibus »,
Opuscula analytica 1 (1783), pp. 242–295.

**What the pages state.** Let `4n + 1` be a prime. Every prime divisor of the numbers `n − qq − q`
is among the residues that the squares leave when divided by `4n + 1`. Euler checks it on examples
and says that it is known by induction alone, with no firm proof.

**What this file proves.** The statement, for odd `p` as Euler's numbers require and for `p = 2`
(`divisor_is_residue`). It follows from the law of quadratic reciprocity, because
`4(n − qq − q) = (4n + 1) − (2q + 1)²`.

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

end Euler.E557
