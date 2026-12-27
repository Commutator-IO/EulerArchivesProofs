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
# Euler, E716 and E806: `aⁿ + bⁿ = cⁿ`, what Euler had and what he hoped for

Leonhard Euler, « Resolutio formulae Diophanteae ab(maa + nbb) = cd(mcc + ndd) per numeros
rationales », Nova acta academiae scientiarum Petropolitanae 13 (1795/6, printed 1802), pp. 45–63;
and « Fragmenta arithmetica ex Adversariis mathematicis depromta », Opera postuma 1 (1862),
pp. 157–266, extracts from the notebooks.

**What the pages state.** E716, §§ 1–2: neither the sum nor the difference of two powers of the same
order is a power of this order, except in the first and the second. This is proved for cubes, and so
when `n` is a multiple of three; and for fourth powers, and so when `n` is a multiple of four. A
proof for every `n` « maxime adhuc desideratur ». E806, p. 242: from `aⁿ + bⁿ = cⁿ` follow three
squares, `4aⁿcⁿ + b²ⁿ = (2aⁿ + bⁿ)²`, `4bⁿcⁿ + a²ⁿ` and `c²ⁿ − 4aⁿbⁿ`; it is enough to treat prime
exponents; as `a + b` divides `aⁿ + bⁿ`, « debet ergo etiam esse » `a + b = pⁿ`, and `c − a = qⁿ`,
`c − b = rⁿ`; and for `a = b = 1` the first formula, `4cⁿ + 1`, is never a square.

**What this file proves.** The two cases, with every multiple of `3` and of `4`, for the sum and for
the difference (`section_2`). The three squares (`squares`), and the reduction to odd primes
(`odd_primes`). For an odd prime `n` and numbers without a common divisor, `a + b` is an `n`-th
power if `n` does not divide `c` (`sum_is_power`), and so for `c − b` and `c − a`
(`differences_are_powers`). `4cⁿ + 1` is not a square for any `n ≥ 2` and `c ≥ 1`
(`four_mul_pow_add_one`).

**Where the page fails.** « Debet ergo » leaves out a case. The factors `a + b` and
`(aⁿ + bⁿ)/(a + b)` may have the divisor `n` in common. If `n` divides `c`, then `a + b` is never an
`n`-th power (`sum_not_power`). As `n` may divide one of the three numbers, one of the three
conditions may be false.

**Limits.** The theorem was proved by A. Wiles in 1995, and is not proved here. The two cases are
applied from Mathlib. The exponent `5` is given on an assumption (`five_of_kummer`): Kummer's
theorem on the exponents prime to the class number of the cyclotomic field, which is a hypothesis
here and is proved in Lean in the project flt-regular; that the class number is `1` for `5` is in
Mathlib.
-/

open NumberField

namespace Euler.E806Fermat

/-- **E716, § 2**: the theorem for the multiples of three and of four, for the sum and for the
difference. -/
@[euler "E716, 45, 46"]
theorem section_2 {n : ℕ} (hn : 3 ∣ n ∨ 4 ∣ n) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ n + b ^ n ≠ c ^ n ∧ a ^ n - b ^ n ≠ c ^ n := by
  have h : FermatLastTheoremFor n := hn.elim (fun h ↦ fermatLastTheoremThree.mono h)
    fun h ↦ fermatLastTheoremFour.mono h
  have h' := fermatLastTheoremFor_iff_int.1 h
  exact ⟨h' a b c ha hb hc, fun e ↦ h' c b a hc hb ha (by linarith)⟩

/-- **E716, §§ 1–2** for the exponent `5`, if Kummer's theorem is granted. -/
@[euler "E716, 45"]
theorem five_of_kummer (kummer : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      p.Coprime (classNumber (CyclotomicField p ℚ)) → FermatLastTheoremFor p) :
    FermatLastTheoremFor 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  refine kummer 5 (by norm_num) ?_
  rw [classNumber_eq_one_iff.2 (IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ))]
  exact Nat.coprime_one_right 5

/-- **E806, p. 242**: the three squares. -/
@[euler "E806, 242"]
theorem squares {n : ℕ} {a b c : ℤ} (h : a ^ n + b ^ n = c ^ n) :
    4 * a ^ n * c ^ n + b ^ (2 * n) = (2 * a ^ n + b ^ n) ^ 2 ∧
      4 * b ^ n * c ^ n + a ^ (2 * n) = (2 * b ^ n + a ^ n) ^ 2 ∧
      c ^ (2 * n) - 4 * a ^ n * b ^ n = (a ^ n - b ^ n) ^ 2 := by
  simp only [mul_comm 2 n, pow_mul]
  rw [← h]
  exact ⟨by ring, by ring, by ring⟩

/-- **E806, p. 242**: it is enough to examine the odd primes, the exponent `4` being known. -/
@[euler "E806, 242"]
theorem odd_primes (h : ∀ p : ℕ, p.Prime → Odd p → FermatLastTheoremFor p) : FermatLastTheorem :=
  FermatLastTheorem.of_odd_primes h

section Prime

variable {n : ℕ} {a b c : ℤ}

/-- **E806, p. 242**: `a + b` is an `n`-th power, if `n` does not divide `c`. -/
@[euler "E806, 242"]
theorem sum_is_power (hn : n.Prime) (h2 : n ≠ 2) (hab : IsCoprime a b)
    (h : a ^ n + b ^ n = c ^ n) (hc : ¬ (n : ℤ) ∣ c) : ∃ p : ℤ, a + b = p ^ n := by
  have ho : Odd n := hn.odd_of_ne_two h2
  have hn' : Prime (n : ℤ) := Nat.prime_iff_prime_int.1 hn
  have hf : (a - -b) * ∑ i ∈ Finset.range n, a ^ i * (-b) ^ (n - 1 - i) = c ^ n := by
    rw [mul_comm, geom_sum₂_mul, ho.neg_pow, sub_neg_eq_add, h]
  have hco : IsCoprime (a - -b) (∑ i ∈ Finset.range n, a ^ i * (-b) ^ (n - 1 - i)) := by
    refine isCoprime_of_prime_dvd (fun h0 ↦ ?_) fun q hq h1 h3 ↦ ?_
    · rw [h0.1, zero_mul] at hf
      exact hc ((pow_eq_zero_iff hn.ne_zero).1 hf.symm ▸ dvd_zero _)
    · rcases hq.dvd_or_dvd ((dvd_geom_sum₂_iff_of_dvd_sub h1).1 h3) with h4 | h4
      · have h5 : (n : ℤ) ∣ q := ((hq.dvd_prime_iff_associated hn').1 h4).symm.dvd
        exact hc (hn'.dvd_of_dvd_pow (hf ▸ (h5.trans h1).mul_right _))
      · have h5 : q ∣ b := (dvd_neg.1 (hq.dvd_of_dvd_pow h4))
        have h6 : q ∣ a := by simpa using dvd_sub h1 h5
        exact hq.not_isUnit (hab.isUnit_of_dvd' h6 h5)
  obtain ⟨p, hp⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hco ho hf
  exact ⟨p, by rw [← hp, sub_neg_eq_add]⟩

/-- **E806, p. 242**: so are `c − b` and `c − a`, if `n` does not divide `a`, or `b`. -/
@[euler "E806, 242"]
theorem differences_are_powers (hn : n.Prime) (h2 : n ≠ 2) (hab : IsCoprime a b)
    (h : a ^ n + b ^ n = c ^ n) :
    (¬ (n : ℤ) ∣ a → ∃ r : ℤ, c - b = r ^ n) ∧ (¬ (n : ℤ) ∣ b → ∃ q : ℤ, c - a = q ^ n) := by
  have ho : Odd n := hn.odd_of_ne_two h2
  have key : ∀ {x y : ℤ}, IsCoprime x y → x ^ n + y ^ n = c ^ n → ¬ (n : ℤ) ∣ x →
      ∃ r : ℤ, c - y = r ^ n := by
    intro x y hxy e hx
    have hcy : IsCoprime c (-y) := by
      refine IsCoprime.neg_right ((IsCoprime.pow_left_iff hn.pos).1 ?_)
      rw [← e]
      have h1 : IsCoprime (x ^ n) y := hxy.pow_left
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne_zero
      rw [show y ^ n = y * y ^ m by rw [hm, pow_succ']]
      exact IsCoprime.add_mul_left_left h1 _
    exact sum_is_power hn h2 hcy (by rw [ho.neg_pow]; linarith) hx
  exact ⟨key hab h, key hab.symm (by linarith)⟩

/-- **E806, p. 242, put right**: if `n` divides `c`, then `a + b` is not an `n`-th power. -/
@[euler "E806, 242"]
theorem sum_not_power (hn : n.Prime) (h2 : n ≠ 2) (hab : IsCoprime a b) (hc0 : c ≠ 0)
    (h : a ^ n + b ^ n = c ^ n) (hc : (n : ℤ) ∣ c) (p : ℤ) : a + b ≠ p ^ n := by
  intro e
  have ho : Odd n := hn.odd_of_ne_two h2
  have : Fact n.Prime := ⟨hn⟩
  have hn' : Prime (n : ℤ) := Nat.prime_iff_prime_int.1 hn
  -- `n` divides `a + b`, by the theorem of Fermat on `aⁿ − a`
  have hs : (n : ℤ) ∣ a + b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congrArg (Int.cast : ℤ → ZMod n) h
    push_cast at h1 ⊢
    rwa [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card,
      (ZMod.intCast_zmod_eq_zero_iff_dvd c n).2 hc] at h1
  have ha : ¬ (n : ℤ) ∣ a := fun ha ↦
    hn'.not_isUnit (hab.isUnit_of_dvd' ha ((dvd_add_right ha).1 hs))
  have hm := Int.emultiplicity_pow_add_pow hn ho hs ha ho
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne_zero] at e
    rw [eq_neg_of_add_eq_zero_left e, ho.neg_pow, neg_add_cancel] at h
    exact hc0 ((pow_eq_zero_iff hn.ne_zero).1 h.symm)
  rw [h, e, emultiplicity_pow hn', emultiplicity_pow hn'] at hm
  have f1 := (Int.finiteMultiplicity_iff.2 ⟨by simpa using hn.ne_one, hc0⟩ :
    FiniteMultiplicity (n : ℤ) c)
  have f2 := (Int.finiteMultiplicity_iff.2 ⟨by simpa using hn.ne_one, hp0⟩ :
    FiniteMultiplicity (n : ℤ) p)
  rw [f1.emultiplicity_eq_multiplicity, f2.emultiplicity_eq_multiplicity,
    (Nat.finiteMultiplicity_iff.2 ⟨hn.ne_one, hn.pos⟩).emultiplicity_eq_multiplicity,
    Nat.multiplicity_self hn.one_lt] at hm
  have h3 : n * multiplicity (n : ℤ) c = n * multiplicity (n : ℤ) p + 1 := by exact_mod_cast hm
  have h4 : n ∣ 1 := (Nat.dvd_add_right (dvd_mul_right n _)).1 (h3 ▸ dvd_mul_right n _)
  exact hn.one_lt.ne' (Nat.dvd_one.1 h4)

end Prime

/-- Two powers of the same order do not differ by `1`. -/
theorem succ_pow_ne {n t u : ℕ} (hn : 2 ≤ n) (ht : 0 < t) : t ^ n + 1 ≠ u ^ n := by
  intro h
  have h1 : t < u := lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) (by lia)
  have h2 : (t + 1) ^ n ≤ u ^ n := Nat.pow_le_pow_left h1 n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h3 : t ^ (m + 1) ≤ (t + 1) ^ (m + 1) := Nat.pow_le_pow_left (by lia) _
  have h4 : 2 ≤ (t + 1) ^ (m + 1) := calc
    2 ≤ t + 1 := by lia
    _ ≤ _ := Nat.le_self_pow (by lia) _
  have h5 : (t + 1) ^ (m + 2) = t * (t + 1) ^ (m + 1) + (t + 1) ^ (m + 1) := by ring
  have h6 : t ^ (m + 2) = t * t ^ (m + 1) := by ring
  have h7 := Nat.mul_le_mul_left t h3
  lia

/-- **E806, p. 242**: `4cⁿ + 1` is never a square. -/
@[euler "E806, 242"]
theorem four_mul_pow_add_one {n c : ℕ} (hn : 2 ≤ n) (hc : 0 < c) : ¬ IsSquare (4 * c ^ n + 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨m, rfl⟩ : Odd r := by
    by_contra h
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 h
    lia
  have h : m * (m + 1) = c ^ n := by nlinarith
  have hco : IsUnit (gcd m (m + 1)) := by
    rw [Nat.isUnit_iff]
    exact (Nat.coprime_self_add_right (m := m) (n := 1)).2 (Nat.coprime_one_right m)
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow hco h
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm]) ((mul_comm _ _).trans h)
  refine succ_pow_ne (t := t) (u := u) hn (Nat.pos_of_ne_zero ?_) (by rw [← ht, hu])
  rintro rfl
  rw [ht, zero_pow (by lia), zero_mul] at h
  exact (pow_pos hc n).ne h

/-- For `n = 1` it may be: `4·2 + 1 = 9`. -/
@[euler "E806, 242"]
theorem exponent_one : IsSquare (4 * 2 ^ 1 + 1) := ⟨3, by norm_num⟩

end Euler.E806Fermat
