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
# Euler, E388: the cubes of the form `pp + 3qq` (no. 243, p. 513)

Leonhard Euler, « Vollständige Anleitung zur Algebra », second part, St. Petersburg 1770.

**What the page states.** In the proof that no two cubes add up to a cube, Euler has to make
`pp + 3qq` a cube, with `p` and `q` prime to each other. This happens, he says, when
`p + q√−3 = (t + u√−3)³`, that is `p = t(tt − 9uu)` and `q = 3u(tt − uu)`. What he uses afterwards
is that it happens in no other way. The page does not prove this, and the general rule given for it
on p. 409 is false (`Euler.E388.cube`, in `E388Slips`).

**What this file proves.** The missing step (`only_way`): if `p` and `q` are prime to each other and
`pp + 3qq = s³`, then there are `t` and `u` with `p = t(tt − 9uu)`, `q = 3u(tt − uu)` and
`s = tt + 3uu`. `converse` is the direction shown by Euler.

**The proof.** `s` is odd and not divisible by 3. A pigeonhole argument gives `t`, `u` with
`tt + 3uu = s` such that `t + u√−3` divides `p + q√−3` (`divisor`). The same number then divides the
quotient, and the quotient of the quotient (`again`), because `p` and `q` have no common factor.
What is left is `±1`.

**Limits.** This is one step of the proof for the exponent 3, not the whole proof. The argument is
not Euler's.
-/

namespace Euler.E388

/-- The direction which the page shows: these values make `pp + 3qq` a cube. -/
@[euler "E388, 513"]
theorem converse (t u : ℤ) :
    (t * (t ^ 2 - 9 * u ^ 2)) ^ 2 + 3 * (3 * u * (t ^ 2 - u ^ 2)) ^ 2 =
      (t ^ 2 + 3 * u ^ 2) ^ 3 := by ring

/-- Two small numbers, not both zero, with `s ∣ q t − p u`: the pigeonhole principle. -/
theorem pigeonhole (p q : ℤ) {s : ℕ} (hs : 0 < s) : ∃ t u : ℤ, (t ≠ 0 ∨ u ≠ 0) ∧
    t ^ 2 ≤ s ∧ u ^ 2 ≤ s ∧ (s : ℤ) ∣ q * t - p * u := by
  have : NeZero s := ⟨hs.ne'⟩
  let k := Nat.sqrt s
  let f : Fin (k + 1) × Fin (k + 1) → ZMod s := fun x => (q : ZMod s) * x.1.val - p * x.2.val
  have hc : Fintype.card (ZMod s) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    simpa [ZMod.card] using Nat.lt_succ_sqrt s
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hk : (k : ℤ) ^ 2 ≤ s := by exact_mod_cast Nat.sqrt_le' s
  have hb (a b : Fin (k + 1)) : ((a.val : ℤ) - b.val) ^ 2 ≤ s := by
    have ha := a.is_le
    have hb := b.is_le
    refine le_trans (sq_le_sq' ?_ ?_) hk <;> omega
  refine ⟨x.1.val - y.1.val, x.2.val - y.2.val, ?_, hb _ _, hb _ _, ?_⟩
  · by_contra h
    push Not at h
    exact hxy (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [f] at hf
    push_cast
    linear_combination -hf

/-- What divides `pp + 3qq` has no common factor with `q`. -/
theorem coprime_of_dvd {p q s : ℤ} (h : IsCoprime p q) (hd : s ∣ p ^ 2 + 3 * q ^ 2) :
    IsCoprime s q := by
  refine IsCoprime.of_isCoprime_of_dvd_left ?_ hd
  have h2 := (h.pow_left (m := 2)).add_mul_left_left (3 * q)
  rwa [show p ^ 2 + q * (3 * q) = p ^ 2 + 3 * q ^ 2 by ring] at h2

/-- If `s` is odd, prime to 3 and divides `pp + 3qq`, with `p` and `q` prime to each other, then
`s = tt + 3uu`, where `t + u√−3` divides `p + q√−3`. -/
theorem divisor {p q : ℤ} {s : ℕ} (h : IsCoprime p q) (hodd : Odd (s : ℤ)) (h3 : ¬ (3 : ℤ) ∣ s)
    (hd : (s : ℤ) ∣ p ^ 2 + 3 * q ^ 2) :
    ∃ t u : ℤ, t ^ 2 + 3 * u ^ 2 = s ∧ (s : ℤ) ∣ q * t - p * u := by
  have hq := coprime_of_dvd h hd
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · simp [h0] at h3
    · exact h0
  obtain ⟨t, u, h0, ht, hu, hdv⟩ := pigeonhole p q hs
  have hN : (s : ℤ) ∣ t ^ 2 + 3 * u ^ 2 := by
    refine (hq.pow_right (n := 2)).dvd_of_dvd_mul_left ?_
    have := (hdv.mul_right (q * t + p * u)).add (hd.mul_left (u ^ 2))
    convert this using 1
    ring
  obtain ⟨k, hk⟩ := hN
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hpos : 0 < t ^ 2 + 3 * u ^ 2 := by
    rcases h0 with h0 | h0 <;> positivity
  have k0 : 0 < k := by
    rw [hk] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).1 hsZ
  have k4 : k ≤ 4 := by nlinarith
  obtain ⟨j, hj⟩ := hodd
  interval_cases k
  · exact ⟨t, u, by linarith, hdv⟩
  · exfalso
    rcases Int.even_or_odd' t with ⟨a, rfl | rfl⟩ <;>
      rcases Int.even_or_odd' u with ⟨b, rfl | rfl⟩ <;>
      ring_nf at hk <;> omega
  · have h3t : (3 : ℤ) ∣ t := by
      refine Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨s - u ^ 2, by linarith⟩
    obtain ⟨v, rfl⟩ := h3t
    refine ⟨u, -v, by linarith, ?_⟩
    have h3s : IsCoprime (s : ℤ) 3 := ((Int.prime_three.coprime_iff_not_dvd).2 h3).symm
    refine h3s.dvd_of_dvd_mul_left (hq.dvd_of_dvd_mul_left ?_)
    have := (hdv.mul_left p).add (hd.mul_left u)
    convert this using 1
    ring
  · have e1 : t ^ 2 = s := by linarith
    have e2 : u ^ 2 = s := by linarith
    have t0 : t ≠ 0 := by rintro rfl; simp at e1; omega
    have hto : IsCoprime t q := by
      refine IsCoprime.of_isCoprime_of_dvd_left hq ⟨t, by rw [← e1]; ring⟩
    have ht4 : t ∣ 4 * q ^ 2 := by
      have hh : t ∣ p ^ 2 + 3 * q ^ 2 := (Dvd.intro_left t (by rw [← e1]; ring)).trans hd
      have hw : t ∣ (p - q) * (p + q) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e2.trans e1.symm) with rfl | rfl
        · obtain ⟨c, hc⟩ := hdv
          refine Dvd.dvd.mul_right ⟨-c, mul_left_cancel₀ t0 ?_⟩ _
          rw [← e1] at hc
          linear_combination -hc
        · obtain ⟨c, hc⟩ := hdv
          refine Dvd.dvd.mul_left ⟨c, mul_left_cancel₀ t0 ?_⟩ _
          rw [← e1] at hc
          linear_combination hc
      convert hh.sub hw using 1
      ring
    have ht2 : IsCoprime t 2 := by
      have : IsCoprime (s : ℤ) 2 := ⟨1, -j, by rw [hj]; ring⟩
      exact IsCoprime.of_isCoprime_of_dvd_left this ⟨t, by rw [← e1]; ring⟩
    have hunit : IsUnit t := by
      refine (IsCoprime.isUnit_of_dvd' (a := t) (b := 4 * q ^ 2) ?_ dvd_rfl ht4)
      rw [show (4 : ℤ) * q ^ 2 = 2 ^ 2 * q ^ 2 by ring]
      exact ht2.pow_right.mul_right hto.pow_right
    have s1 : (s : ℤ) = 1 := by
      rw [← e1]
      exact Int.isUnit_sq hunit
    exact ⟨1, 0, by rw [s1]; ring, by rw [s1]; exact one_dvd _⟩

/-- When `s = tt + 3uu` divides both `aa + 3bb` and `b t − a u`, the number `t + u√−3` divides
`a + b√−3`. -/
theorem quotient {t u a b s : ℤ} (hs : t ^ 2 + 3 * u ^ 2 = s) (s0 : s ≠ 0)
    (hd : s ∣ a ^ 2 + 3 * b ^ 2) (h1 : s ∣ b * t - a * u) :
    ∃ c d : ℤ, a = t * c - 3 * u * d ∧ b = t * d + u * c := by
  have h2 : s ∣ a * t + 3 * b * u := by
    rw [← Int.pow_dvd_pow_iff (n := 2) two_ne_zero]
    have := (mul_dvd_mul_left s hd).sub (sq s ▸ (pow_dvd_pow_of_dvd h1 2).mul_left 3)
    convert this using 1
    · ring
    · rw [← hs]; ring
  obtain ⟨d, hd'⟩ := h1
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, d, mul_left_cancel₀ s0 ?_, mul_left_cancel₀ s0 ?_⟩
  · linear_combination (-a) * hs + t * hc - 3 * u * hd'
  · linear_combination (-b) * hs + t * hd' + u * hc

/-- `t + u√−3`, once taken out of `p + q√−3`, divides the quotient `a + b√−3` too. -/
theorem again {q t u a b s : ℤ} (hq : q = t * b + u * a) (hs : t ^ 2 + 3 * u ^ 2 = s) (s0 : s ≠ 0)
    (hd : s ∣ a ^ 2 + 3 * b ^ 2) (h3 : IsCoprime s q) :
    ∃ c d : ℤ, a = t * c - 3 * u * d ∧ b = t * d + u * c := by
  refine quotient hs s0 hd (h3.dvd_of_dvd_mul_left ?_)
  have := (Dvd.intro (b ^ 2) rfl : s ∣ s * b ^ 2).sub (hd.mul_left (u ^ 2))
  convert this using 1
  rw [hq, ← hs]
  ring

/-- **p. 513, no. 243, VII**: the missing step. If `p` and `q` are prime to each other and
`pp + 3qq` is a cube, then `p + q√−3` is the cube of a number `t + u√−3`. -/
@[euler "E388, 513"]
theorem only_way {p q s : ℤ} (h : IsCoprime p q) (hc : p ^ 2 + 3 * q ^ 2 = s ^ 3) :
    ∃ t u : ℤ, p = t * (t ^ 2 - 9 * u ^ 2) ∧ q = 3 * u * (t ^ 2 - u ^ 2) ∧
      s = t ^ 2 + 3 * u ^ 2 := by
  have hpos : 0 < p ^ 2 + 3 * q ^ 2 := by
    rcases eq_or_ne p 0 with rfl | hp
    · rcases eq_or_ne q 0 with rfl | hq
      · exact absurd h not_isCoprime_zero_zero
      · positivity
    · positivity
  have hs : 0 < s := by
    rw [hc] at hpos
    exact (Odd.pow_pos_iff (by decide)).1 hpos
  have hodd : Odd s := by
    by_contra he
    rw [Int.not_odd_iff_even] at he
    obtain ⟨j, hj⟩ := he.two_dvd
    have h8 : p ^ 2 + 3 * q ^ 2 = 8 * j ^ 3 := by rw [hc, hj]; ring
    rcases Int.even_or_odd' p with ⟨a, ha | ha⟩ <;> rcases Int.even_or_odd' q with ⟨b, hb | hb⟩
    · have := h.isUnit_of_dvd' (x := 2) ⟨a, ha⟩ ⟨b, hb⟩
      norm_num [Int.isUnit_iff] at this
    · subst ha hb; ring_nf at h8; omega
    · subst ha hb; ring_nf at h8; omega
    · subst ha hb
      have ea : (2 : ℤ) ∣ a * (a + 1) := (Int.even_mul_succ_self a).two_dvd
      have eb : (2 : ℤ) ∣ b * (b + 1) := (Int.even_mul_succ_self b).two_dvd
      ring_nf at h8 ea eb
      omega
  have h3 : ¬ (3 : ℤ) ∣ s := by
    rintro ⟨j, rfl⟩
    have h3p : (3 : ℤ) ∣ p :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨9 * j ^ 3 - q ^ 2, by linear_combination hc⟩
    obtain ⟨v, rfl⟩ := h3p
    have h3q : (3 : ℤ) ∣ q :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨3 * j ^ 3 - v ^ 2, by linarith⟩
    have := h.isUnit_of_dvd' (x := 3) ⟨v, rfl⟩ h3q
    norm_num [Int.isUnit_iff] at this
  have hsd : s ∣ p ^ 2 + 3 * q ^ 2 := ⟨s ^ 2, by rw [hc]; ring⟩
  obtain ⟨t, u, hn, hdv⟩ : ∃ t u : ℤ, t ^ 2 + 3 * u ^ 2 = s ∧ s ∣ q * t - p * u := by
    lift s to ℕ using hs.le
    exact divisor h hodd h3 hsd
  have key {x y a b : ℤ} (hx : x = t * a - 3 * u * b) (hy : y = t * b + u * a) :
      x ^ 2 + 3 * y ^ 2 = s * (a ^ 2 + 3 * b ^ 2) := by
    rw [hx, hy, ← hn]; ring
  obtain ⟨a, b, hp, hq⟩ := quotient hn hs.ne' hsd hdv
  have n1 : a ^ 2 + 3 * b ^ 2 = s ^ 2 := mul_left_cancel₀ hs.ne' (by rw [← key hp hq, hc]; ring)
  have h1 : IsCoprime a b := by
    obtain ⟨x, y, hxy⟩ := h
    exact ⟨x * t + y * u, y * t - 3 * x * u, by rw [← hxy, hp, hq]; ring⟩
  have d1 : s ∣ a ^ 2 + 3 * b ^ 2 := ⟨s, by rw [n1]; ring⟩
  obtain ⟨c, d, ha, hb⟩ := again hq hn hs.ne' d1 (coprime_of_dvd h hsd)
  have n2 : c ^ 2 + 3 * d ^ 2 = s := mul_left_cancel₀ hs.ne' (by rw [← key ha hb, n1]; ring)
  obtain ⟨e, f, hc', hd'⟩ := again hb hn hs.ne' (by rw [n2]) (coprime_of_dvd h1 d1)
  have n3 : e ^ 2 + 3 * f ^ 2 = 1 := mul_left_cancel₀ hs.ne' (by rw [← key hc' hd', n2]; ring)
  have f0 : f = 0 := by
    by_contra hf
    have : 0 < f ^ 2 := by positivity
    linarith [sq_nonneg e]
  subst f0
  have e2 : e ^ 2 = 1 := by linarith
  subst hc' hd' ha hb
  rcases mul_self_eq_one_iff.1 ((sq e).symm.trans e2) with rfl | rfl
  · exact ⟨t, u, by rw [hp]; ring, by rw [hq]; ring, hn.symm⟩
  · exact ⟨-t, -u, by rw [hp]; ring, by rw [hq]; ring, by rw [← hn]; ring⟩

end Euler.E388
