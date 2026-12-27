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
# Euler, E256: the eight theorems found by induction (§ 56, pp. 221–223)

Leonhard Euler, « Specimen de usu observationum in mathesi pura », Novi Commentarii academiae
scientiarum Petropolitanae 6 (1756/57, printed 1761), pp. 185–230.

**What the pages state.** Eight propositions on primes, « aeque certae », of which Euler says that
he has proved the first only: a prime `4n + 1` is `aa + bb`; `8n + 1` and `8n + 3` are `2aa + bb`;
`6n + 1` is `3aa + bb`; `4n + 1` is `4aa + bb`; `20n + 1` and `20n + 9` are `5aa + bb`; `24n + 1`
and `24n + 7` are `6aa + bb`; `14n + 1`, `14n + 9` and `14n + 11` are `7aa + bb`; `24n + 5` and
`24n + 11` are `3aa + 2bb`. P. 223: the primes `60n + 23` are `5aa + 3bb`.

**What this file proves.** All nine (`theorem_I` to `theorem_VIII`, `page_223`). By quadratic
reciprocity `−N` is a square modulo `p`; by the pigeonhole principle a multiple `k p` with
`1 ≤ k ≤ N` is `xx + N yy` (`thue`); congruences exclude the wrong values of `k`, and the others
lead to the form wanted.

**Limits.** The method is not Euler's. The statements are classical, and the proofs here are for
these forms only. The rule that would give them all at once, against which the page itself warns
(`947` is not `5aa + 22bb`), is not treated here.
-/

namespace Euler.E256

/-- Quadratic reciprocity: whether `a` is a square modulo `p` depends on `p` modulo `4a`. -/
theorem isSquare_of_mod {p : ℕ} [Fact p.Prime] (hodd : Odd p) {a : ℤ} {r : ℕ}
    (hr : p % (4 * a.natAbs) = r) (h : jacobiSym a r = 1) : IsSquare (a : ZMod p) :=
  ZMod.isSquare_of_jacobiSym_eq_one (by rw [jacobiSym.mod_right a hodd, hr, h])

/-- If `−N` is a square modulo the prime `p`, one of `p, 2p, …, Np` is `xx + N yy`. -/
theorem thue {p : ℕ} [hp : Fact p.Prime] {N : ℕ} (hN1 : 0 < N)
    (h : IsSquare ((-(N : ℤ) : ℤ) : ZMod p)) :
    ∃ x y k : ℤ, x ^ 2 + N * y ^ 2 = k * p ∧ 1 ≤ k ∧ k ≤ N := by
  obtain ⟨c, hc⟩ := h
  set r := p.sqrt with hr
  have h1 : r * r < p := lt_of_le_of_ne (Nat.sqrt_le p) fun e ↦
    (show Irreducible p from hp.out).not_isSquare ⟨r, e.symm⟩
  have h2 : p < (r + 1) * (r + 1) := Nat.lt_succ_sqrt p
  let f : Fin (r + 1) × Fin (r + 1) → ZMod p := fun u ↦ (u.1 : ℕ) - c * (u.2 : ℕ)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (r + 1) × Fin (r + 1)) := by
    simpa [ZMod.card] using h2
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set x : ℤ := (u.1 : ℕ) - (v.1 : ℕ) with hx
  set y : ℤ := (u.2 : ℕ) - (v.2 : ℕ) with hy
  have hxy : (x : ZMod p) = c * y := by
    simp only [f] at he
    simp only [hx, hy]
    push_cast
    linear_combination he
  have hdvd : (p : ℤ) ∣ x ^ 2 + N * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hc ⊢
    rw [hxy]
    linear_combination (-(y : ZMod p) ^ 2) * hc
  obtain ⟨k, hk⟩ := hdvd
  have bx : x ^ 2 ≤ r * r := by
    have a1 := u.1.is_le; have a2 := v.1.is_le
    have : |x| ≤ r := abs_le.2 ⟨by simp only [hx]; lia, by simp only [hx]; lia⟩
    nlinarith [sq_abs x, abs_nonneg x]
  have bY : y ^ 2 ≤ r * r := by
    have a1 := u.2.is_le; have a2 := v.2.is_le
    have : |y| ≤ r := abs_le.2 ⟨by simp only [hy]; lia, by simp only [hy]; lia⟩
    nlinarith [sq_abs y, abs_nonneg y]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have h1' : (r * r : ℤ) < p := by exact_mod_cast h1
  have hN : (0 : ℤ) ≤ N := by positivity
  refine ⟨x, y, k, by linear_combination hk, ?_, ?_⟩
  · by_contra hlt
    have hk0 : k ≤ 0 := by lia
    have h0 : x ^ 2 + N * y ^ 2 ≤ 0 := by rw [hk]; exact mul_nonpos_of_nonneg_of_nonpos hp0.le hk0
    have hx0 : x = 0 := by
      have : 0 ≤ N * y ^ 2 := by positivity
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg x))
    have hv1 : u.1 = v.1 := Fin.ext (by simp only [hx] at hx0; lia)
    have hy0 : y ≠ 0 := fun e ↦ huv (Prod.ext hv1 (Fin.ext (by simp only [hy] at e; lia)))
    have : 0 < (N : ℤ) * y ^ 2 := by positivity
    nlinarith [sq_nonneg x]
  · by_contra hlt
    have hk0 : (N : ℤ) + 1 ≤ k := by lia
    have : (p : ℤ) * (N + 1) ≤ p * k := mul_le_mul_of_nonneg_left hk0 hp0.le
    nlinarith

/-- A value `k` is excluded by a congruence modulo `m`. -/
theorem excluded {p : ℕ} {x y : ℤ} {N : ℕ} {k : ℤ} (h : x ^ 2 + N * y ^ 2 = k * p) (m r : ℕ)
    (hp : p % m = r) (hno : ∀ a b : ZMod m, a ^ 2 + (N : ZMod m) * b ^ 2 ≠ k * r) : False := by
  refine hno x y ?_
  have h1 := congrArg (Int.cast : ℤ → ZMod m) h
  push_cast at h1
  rw [h1, ← hp, ZMod.natCast_mod]

/-- If `4 p` is `xx + N yy` with `x`, `y` even, then `p` is of the same form. -/
theorem halve {p : ℕ} {x y : ℤ} {N : ℕ} (h : x ^ 2 + N * y ^ 2 = 4 * p) (hx : 2 ∣ x) (hy : 2 ∣ y) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + N * b ^ 2 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a, b, by linarith⟩

/-- A prime divisor `q` of `N` and of `xx + N yy` divides `x`. -/
theorem dvd_of {q : ℤ} (hq : Prime q) {x y n k p : ℤ} (h : x ^ 2 + q * n * y ^ 2 = q * k * p) :
    q ∣ x :=
  hq.dvd_of_dvd_pow (n := 2) ⟨k * p - n * y ^ 2, by linear_combination h⟩

/-- If `xx + N yy = 4 p` and `N` is `1` or `2` modulo `4`, then `x` and `y` are even. -/
theorem halve_four {p : ℕ} {x y : ℤ} {N : ℕ} (h : x ^ 2 + N * y ^ 2 = 4 * p)
    (hN : N % 4 = 1 ∨ N % 4 = 2) : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + N * b ^ 2 := by
  have h4 : ∀ a b c : ZMod 4, c = 1 ∨ c = 2 → a ^ 2 + c * b ^ 2 = 0 →
      a.val % 2 = 0 ∧ b.val % 2 = 0 := by decide
  have hc : (N : ZMod 4) = 1 ∨ (N : ZMod 4) = 2 := by
    rw [← ZMod.natCast_mod]
    rcases hN with e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr rfl
  have h5 := h4 x y N hc (by
    have := congrArg (Int.cast : ℤ → ZMod 4) h
    push_cast at this
    rw [this, show (4 : ZMod 4) = 0 from rfl, zero_mul])
  have h6 := ZMod.val_intCast (n := 4) x
  have h7 := ZMod.val_intCast (n := 4) y
  exact halve h (by lia) (by lia)

/-- **I**: a prime `4n + 1` is `aa + bb`. -/
@[euler "E256, 221"]
theorem theorem_I {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨a, b, e⟩ := Nat.Prime.sq_add_sq (p := p) (by lia)
  exact ⟨a, b, by exact_mod_cast e.symm⟩

/-- **II**: a prime `8n + 1` or `8n + 3` is `2aa + bb`. -/
@[euler "E256, 221"]
theorem theorem_II {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℤ, (p : ℤ) = 2 * a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  have hs : IsSquare ((-((2 : ℕ) : ℤ) : ℤ) : ZMod p) := by
    have ho : Odd p := Nat.odd_iff.2 (by lia)
    rcases h with h | h
    · exact isSquare_of_mod ho (r := 1) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 3) (by simpa using h) (by norm_num)
  obtain ⟨x, y, k, e, h1, h2⟩ := thue two_pos hs
  push_cast at h2
  interval_cases k
  · exact ⟨y, x, by push_cast at e; linarith⟩
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of Int.prime_two (x := x) (y := y) (p := p) (n := 1) (k := 1)
      (by linear_combination e)
    exact ⟨a, y, by linarith⟩

/-- **III**: a prime `6n + 1` is `3aa + bb`. -/
@[euler "E256, 221"]
theorem theorem_III {p : ℕ} (hp : p.Prime) (h : p % 6 = 1) :
    ∃ a b : ℤ, (p : ℤ) = 3 * a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  have hs : IsSquare ((-((3 : ℕ) : ℤ) : ℤ) : ZMod p) := by
    have ho : Odd p := Nat.odd_iff.2 (by lia)
    rcases (by lia : p % 12 = 1 ∨ p % 12 = 7) with h | h
    · exact isSquare_of_mod ho (r := 1) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 7) (by simpa using h) (by norm_num)
  obtain ⟨x, y, k, e, h1, h2⟩ := thue three_pos hs
  push_cast at h2
  interval_cases k
  · exact ⟨y, x, by push_cast at e; linarith⟩
  · exact (excluded e 3 1 (by lia) (by decide)).elim
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of Int.prime_three (x := x) (y := y) (p := p) (n := 1) (k := 1)
      (by linear_combination e)
    exact ⟨a, y, by linarith⟩

/-- **IV**: a prime `4n + 1` is `4aa + bb`, which is contained in the first. -/
@[euler "E256, 221"]
theorem theorem_IV {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ a b : ℤ, (p : ℤ) = 4 * a ^ 2 + b ^ 2 := by
  obtain ⟨a, b, e⟩ := theorem_I hp h
  have ho : (p : ℤ) % 2 = 1 := by lia
  rcases Int.even_or_odd' a with ⟨c, rfl | rfl⟩
  · exact ⟨c, b, by linarith⟩
  · rcases Int.even_or_odd' b with ⟨d, rfl | rfl⟩
    · exact ⟨d, 2 * c + 1, by linarith⟩
    · rw [e] at ho
      ring_nf at ho
      lia

/-- **V**: a prime `20n + 1` or `20n + 9` is `5aa + bb`. -/
@[euler "E256, 222", euler "E272, 128"]
theorem theorem_V {p : ℕ} (hp : p.Prime) (h : p % 20 = 1 ∨ p % 20 = 9) :
    ∃ a b : ℤ, (p : ℤ) = 5 * a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  have hs : IsSquare ((-((5 : ℕ) : ℤ) : ℤ) : ZMod p) := by
    have ho : Odd p := Nat.odd_iff.2 (by lia)
    rcases h with h | h
    · exact isSquare_of_mod ho (r := 1) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 9) (by simpa using h) (by norm_num)
  obtain ⟨x, y, k, e, h1, h2⟩ := thue (by norm_num) hs
  push_cast at h2
  have no : ∀ j : ℕ, j = 2 ∨ j = 3 → x ^ 2 + (5 : ℕ) * y ^ 2 ≠ (j : ℤ) * p := by
    intro j hj e
    rcases hj with rfl | rfl <;> rcases h with h | h
    · exact excluded e 5 1 (by lia) (by decide)
    · exact excluded e 5 4 (by lia) (by decide)
    · exact excluded e 5 1 (by lia) (by decide)
    · exact excluded e 5 4 (by lia) (by decide)
  interval_cases k
  · exact ⟨y, x, by push_cast at e; linarith⟩
  · exact (no 2 (by simp) e).elim
  · exact (no 3 (by simp) e).elim
  · obtain ⟨a, b, e⟩ := halve_four e (by norm_num)
    exact ⟨b, a, by push_cast at e; linarith⟩
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of (q := 5) (by norm_num) (x := x) (y := y) (p := p) (n := 1)
      (k := 1) (by linear_combination e)
    exact ⟨a, y, by linarith⟩

/-- `−6` is a square modulo the primes `24n + 1`, `24n + 5`, `24n + 7`, `24n + 11`. -/
theorem isSquare_neg_six {p : ℕ} [Fact p.Prime]
    (h : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) :
    IsSquare ((-((6 : ℕ) : ℤ) : ℤ) : ZMod p) := by
  have ho : Odd p := Nat.odd_iff.2 (by lia)
  rcases h with h | h | h | h
  · exact isSquare_of_mod ho (r := 1) (by simpa using h) (by norm_num)
  · exact isSquare_of_mod ho (r := 5) (by simpa using h) (by norm_num)
  · exact isSquare_of_mod ho (r := 7) (by simpa using h) (by norm_num)
  · exact isSquare_of_mod ho (r := 11) (by simpa using h) (by norm_num)

/-- If `xx + 6yy = 6 p`, then `p` is `6bb + yy`. -/
theorem six {p : ℕ} {x y : ℤ} (e : x ^ 2 + 6 * y ^ 2 = 6 * p) :
    ∃ b : ℤ, (p : ℤ) = 6 * b ^ 2 + y ^ 2 := by
  have h2 := dvd_of Int.prime_two (x := x) (y := y) (p := p) (n := 3) (k := 3)
    (by linear_combination e)
  have h3 := dvd_of Int.prime_three (x := x) (y := y) (p := p) (n := 2) (k := 2)
    (by linear_combination e)
  obtain ⟨b, rfl⟩ : (6 : ℤ) ∣ x := by lia
  exact ⟨b, by linarith⟩

/-- **VI**: a prime `24n + 1` or `24n + 7` is `6aa + bb`. -/
@[euler "E256, 222"]
theorem theorem_VI {p : ℕ} (hp : p.Prime) (h : p % 24 = 1 ∨ p % 24 = 7) :
    ∃ a b : ℤ, (p : ℤ) = 6 * a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨x, y, k, e, h1, h2⟩ := thue (by norm_num) (isSquare_neg_six (p := p) (by lia))
  push_cast at h2
  have h3 : p % 3 = 1 := by lia
  interval_cases k
  · exact ⟨y, x, by push_cast at e; linarith⟩
  · exact (excluded e 3 1 h3 (by decide)).elim
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of Int.prime_three (x := x) (y := y) (p := p) (n := 2) (k := 1)
      (by linear_combination e)
    have e' : (2 * y) ^ 2 + (6 : ℕ) * a ^ 2 = 2 * p := by push_cast; linarith
    exact (excluded e' 3 1 h3 (by decide)).elim
  · obtain ⟨a, b, e⟩ := halve_four e (by norm_num)
    exact ⟨b, a, by push_cast at e; linarith⟩
  · exact (excluded e 3 1 h3 (by decide)).elim
  · obtain ⟨b, e⟩ := six (by exact_mod_cast e)
    exact ⟨b, y, e⟩

/-- **VII**: a prime `14n + 1`, `14n + 9` or `14n + 11` is `7aa + bb`. -/
@[euler "E256, 222"]
theorem theorem_VII {p : ℕ} (hp : p.Prime) (h : p % 14 = 1 ∨ p % 14 = 9 ∨ p % 14 = 11) :
    ∃ a b : ℤ, (p : ℤ) = 7 * a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  have hs : IsSquare ((-((7 : ℕ) : ℤ) : ℤ) : ZMod p) := by
    have ho : Odd p := Nat.odd_iff.2 (by lia)
    rcases (by lia : p % 28 = 1 ∨ p % 28 = 15 ∨ p % 28 = 9 ∨ p % 28 = 23 ∨ p % 28 = 11 ∨
      p % 28 = 25) with h | h | h | h | h | h
    · exact isSquare_of_mod ho (r := 1) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 15) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 9) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 23) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 11) (by simpa using h) (by norm_num)
    · exact isSquare_of_mod ho (r := 25) (by simpa using h) (by norm_num)
  obtain ⟨x, y, k, e, h1, h2⟩ := thue (by norm_num) hs
  push_cast at h2
  -- modulo `7` the values `3`, `5`, `6` are excluded, modulo `8` the value `2`
  have no : ∀ j : ℕ, j = 3 ∨ j = 5 ∨ j = 6 → x ^ 2 + (7 : ℕ) * y ^ 2 ≠ (j : ℤ) * p := by
    intro j hj e
    rcases hj with rfl | rfl | rfl <;>
      rcases (by lia : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) with h | h | h <;>
      exact excluded e 7 _ h (by decide)
  have h8 : ∀ a b c : ZMod 8, c.val % 2 = 1 → a ^ 2 + 7 * b ^ 2 ≠ 2 * c := by decide
  have h9 : ∀ a b c : ZMod 8, c.val % 2 = 1 → a ^ 2 + 7 * b ^ 2 = 4 * c →
      a.val % 2 = 0 ∧ b.val % 2 = 0 := by decide
  have hpv : (p : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; lia
  have hc := congrArg (Int.cast : ℤ → ZMod 8) e
  push_cast at hc
  interval_cases k
  · exact ⟨y, x, by push_cast at e; linarith⟩
  · exact (h8 x y p hpv (by simpa using hc)).elim
  · exact (no 3 (by simp) e).elim
  · have h5 := h9 x y p hpv (by simpa using hc)
    have h6 := ZMod.val_intCast (n := 8) x
    have h7 := ZMod.val_intCast (n := 8) y
    obtain ⟨a, b, e⟩ := halve e (by lia) (by lia)
    exact ⟨b, a, by push_cast at e; linarith⟩
  · exact (no 5 (by simp) e).elim
  · exact (no 6 (by simp) e).elim
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of (q := 7) (by norm_num) (x := x) (y := y) (p := p) (n := 1)
      (k := 1) (by linear_combination e)
    exact ⟨a, y, by linarith⟩

/-- **VIII**: a prime `24n + 5` or `24n + 11` is `3aa + 2bb`. -/
@[euler "E256, 222"]
theorem theorem_VIII {p : ℕ} (hp : p.Prime) (h : p % 24 = 5 ∨ p % 24 = 11) :
    ∃ a b : ℤ, (p : ℤ) = 3 * a ^ 2 + 2 * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨x, y, k, e, h1, h2⟩ := thue (by norm_num) (isSquare_neg_six (p := p) (by lia))
  push_cast at h2
  have h3 : p % 3 = 2 := by lia
  interval_cases k
  · exact (excluded e 3 2 h3 (by decide)).elim
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of Int.prime_two (x := x) (y := y) (p := p) (n := 3) (k := 1)
      (by linear_combination e)
    exact ⟨y, a, by linarith⟩
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of Int.prime_three (x := x) (y := y) (p := p) (n := 2) (k := 1)
      (by linear_combination e)
    exact ⟨a, y, by linarith⟩
  · exact (excluded e 3 2 h3 (by decide)).elim
  · -- `5 p = xx + 6yy`: divide by `5 = 3 + 2`
    have h5 : ∀ a b : ZMod 5, a ^ 2 + 6 * b ^ 2 = 0 → a = 2 * b ∨ a = 2 * (-b) := by decide
    have hc := congrArg (Int.cast : ℤ → ZMod 5) e
    push_cast at hc
    have key : ∀ z : ℤ, x ^ 2 + 6 * z ^ 2 = 5 * p → (x : ZMod 5) = 2 * z →
        ∃ a b : ℤ, (p : ℤ) = 3 * a ^ 2 + 2 * b ^ 2 := by
      intro z hz hx
      have : ((5 : ℕ) : ℤ) ∣ x - 2 * z := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hx, sub_self]
      obtain ⟨b, hb⟩ := this
      obtain rfl : x = 2 * z + 5 * b := by push_cast at hb; linarith
      exact ⟨b, z + b, by linarith⟩
    push_cast at e
    rcases h5 x y (by rw [show (5 : ZMod 5) = 0 from rfl, zero_mul] at hc; exact hc) with hx | hx
    · exact key y e hx
    · exact key (-y) (by linarith) (by push_cast; exact hx)
  · obtain ⟨b, e⟩ := six (by exact_mod_cast e)
    have e' : y ^ 2 + (6 : ℕ) * b ^ 2 = 1 * p := by push_cast; linarith
    exact (excluded e' 3 2 h3 (by decide)).elim

/-- **p. 223**: a prime `60n + 23` is `5aa + 3bb`. -/
@[euler "E256, 223"]
theorem page_223 {p : ℕ} (hp : p.Prime) (h : p % 60 = 23) :
    ∃ a b : ℤ, (p : ℤ) = 5 * a ^ 2 + 3 * b ^ 2 := by
  have := Fact.mk hp
  have hs : IsSquare ((-((15 : ℕ) : ℤ) : ℤ) : ZMod p) :=
    isSquare_of_mod (Nat.odd_iff.2 (by lia)) (r := 23) (by simpa using h) (by norm_num)
  obtain ⟨x, y, k, e, h1, h2⟩ := thue (by norm_num) hs
  push_cast at h2
  have m3 : p % 3 = 2 := by lia
  have m5 : p % 5 = 3 := by lia
  have hodd : (p : ℤ) % 2 = 1 := by lia
  -- an odd `x` with an odd `y`, or an even `x` with an even `y`
  have hpar : ∀ j : ℤ, x ^ 2 + 15 * y ^ 2 = 2 * j * p → x % 2 = y % 2 := by
    intro j hj
    have h0 : ∀ a b : ZMod 2, a ^ 2 + 15 * b ^ 2 = 0 → a = b := by decide
    have hc := congrArg (Int.cast : ℤ → ZMod 2) hj
    push_cast at hc
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul] at hc
    exact (ZMod.intCast_eq_intCast_iff' x y 2).1 (h0 x y hc)
  have three : ∀ u v : ℤ, u ^ 2 + 15 * v ^ 2 = 3 * p →
      ∃ a b : ℤ, (p : ℤ) = 5 * a ^ 2 + 3 * b ^ 2 := by
    intro u v e
    obtain ⟨a, rfl⟩ := dvd_of Int.prime_three (x := u) (y := v) (p := p) (n := 5) (k := 1)
      (by linear_combination e)
    exact ⟨v, a, by linarith⟩
  -- `2 p` is not of the form `uu + 15vv`
  have two : ∀ u v : ℤ, u ^ 2 + 15 * v ^ 2 = 2 * p → u % 2 = v % 2 → False := by
    intro u v e huv
    have h8 : ∀ a b c : ZMod 8, c.val % 2 = 1 → a.val % 2 = b.val % 2 →
      a ^ 2 + 15 * b ^ 2 ≠ 2 * c := by decide
    have hc := congrArg (Int.cast : ℤ → ZMod 8) e
    push_cast at hc
    have h6 := ZMod.val_intCast (n := 8) u
    have h7 := ZMod.val_intCast (n := 8) v
    exact h8 u v p (by rw [ZMod.val_natCast]; lia) (by lia) hc
  interval_cases k
  · exact (excluded e 3 2 m3 (by decide)).elim
  · exact (two x y (by exact_mod_cast e) (hpar 1 (by push_cast at e; linarith))).elim
  · exact three x y (by exact_mod_cast e)
  · exact (excluded e 3 2 m3 (by decide)).elim
  · push_cast at e
    obtain ⟨a, rfl⟩ := dvd_of (q := 5) (by norm_num) (x := x) (y := y) (p := p) (n := 3)
      (k := 1) (by linear_combination e)
    exact ⟨a, y, by linarith⟩
  · exact (excluded e 5 3 m5 (by decide)).elim
  · exact (excluded e 3 2 m3 (by decide)).elim
  · -- `8 p = xx + 15yy`
    push_cast at e
    have hp4 := hpar 4 (by linarith)
    rcases Int.even_or_odd' x with ⟨u, rfl | rfl⟩
    · obtain ⟨v, rfl⟩ : (2 : ℤ) ∣ y := by lia
      have e' : u ^ 2 + 15 * v ^ 2 = 2 * p := by linarith
      refine (two u v e' ?_).elim
      have h0 : ∀ a b : ZMod 2, a ^ 2 + 15 * b ^ 2 = 0 → a = b := by decide
      have hc := congrArg (Int.cast : ℤ → ZMod 2) e'
      push_cast at hc
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at hc
      exact (ZMod.intCast_eq_intCast_iff' u v 2).1 (h0 u v hc)
    · have key : ∀ z : ℤ, (2 * u + 1) ^ 2 + 15 * z ^ 2 = 8 * p → 8 ∣ (2 * u + 1) - 5 * z →
          ∃ a b : ℤ, (p : ℤ) = 5 * a ^ 2 + 3 * b ^ 2 := by
        intro z hz ⟨b, hb⟩
        have hx : 2 * u + 1 = 5 * z + 8 * b := by linarith
        rw [hx] at hz
        exact ⟨z + b, b, by linarith⟩
      have h16 : ∀ a b c : ZMod 16, c.val % 2 = 1 → a.val % 2 = 1 → a ^ 2 + 15 * b ^ 2 = 8 * c →
          (a.val + 11 * b.val) % 8 = 0 ∨ (a.val + 5 * b.val) % 8 = 0 := by decide +kernel
      have hc := congrArg (Int.cast : ℤ → ZMod 16) e
      have h6 := ZMod.val_intCast (n := 16) (2 * u + 1)
      have h7 := ZMod.val_intCast (n := 16) y
      rw [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_mul] at hc
      have h9 := h16 ((2 * u + 1 : ℤ) : ZMod 16) y p (by rw [ZMod.val_natCast]; lia) (by lia)
        (by simpa using hc)
      rcases h9 with h9 | h9
      · exact key y e (by lia)
      · exact key (-y) (by linarith) (by lia)
  · exact (excluded e 5 3 m5 (by decide)).elim
  · exact (excluded e 3 2 m3 (by decide)).elim
  · exact (excluded e 5 3 m5 (by decide)).elim
  · -- `12 p = xx + 15yy`
    push_cast at e
    have h9 : ∀ a b c : ZMod 8, a ^ 2 + 15 * b ^ 2 = 12 * c → c.val % 2 = 1 →
        a.val % 2 = 0 ∧ b.val % 2 = 0 := by decide +kernel
    have hc := congrArg (Int.cast : ℤ → ZMod 8) e
    push_cast at hc
    have h5 := h9 x y p hc (by rw [ZMod.val_natCast]; lia)
    have h6 := ZMod.val_intCast (n := 8) x
    have h7 := ZMod.val_intCast (n := 8) y
    obtain ⟨u, rfl⟩ : (2 : ℤ) ∣ x := by lia
    obtain ⟨v, rfl⟩ : (2 : ℤ) ∣ y := by lia
    exact three u v (by linarith)
  · exact (excluded e 3 2 m3 (by decide)).elim
  · exact (excluded e 5 3 m5 (by decide)).elim
  · push_cast at e
    have h3 := dvd_of Int.prime_three (x := x) (y := y) (p := p) (n := 5) (k := 5)
      (by linear_combination e)
    have h5 := dvd_of (q := 5) (by norm_num) (x := x) (y := y) (p := p) (n := 3) (k := 3)
      (by linear_combination e)
    obtain ⟨b, rfl⟩ : (15 : ℤ) ∣ x := by lia
    have e' : y ^ 2 + (15 : ℕ) * b ^ 2 = 1 * p := by push_cast; linarith
    exact (excluded e' 3 2 m3 (by decide)).elim

end Euler.E256
