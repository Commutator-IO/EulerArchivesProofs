/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E702
import Euler.Attr

@[expose] public section

/-!
# Euler, E806: the conjecture on `xy(xx − yy) = A²F` (p. 251)

Leonhard Euler, « Fragmenta arithmetica ex Adversariis mathematicis depromta », Opera postuma 1
(1862), pp. 157–266, extracts from the notebooks made by P. H. and N. Fuss.

**What the page states.** « Conjectura »: if `xy(xx − yy) = A²F`, all the prime numbers seem to
occur among the numbers `F`, either themselves or their doubles or sometimes both, except `2`. A
table gives `x` and `y` for `F = 6, 5, 7, 14, 22, 13, 34, 38, 23, 46, 29, 31`.

**What this file proves.** The table is right (`table`), and the conjecture holds for the odd
primes below `73` (`below_73`). It is false for `73`: neither `73` nor `146` occurs (`not_73`,
`not_146`, `conjecture_false`). These numbers `F` are now called congruent. The proof is
elementary: a solution gives four numbers prime to each other, which are squares but for one factor
`73`; in one case this gives a smaller solution, and in each of the others the squares are
impossible modulo `8` or `16`, after a factorisation of the form `(S − 73C)(S + 73C) = 8W²` drawn
from `73 = 8² + 3² = 9² − 2·2² = 1² + 2·6²`.

**Limits.** That `73` and `146` are not congruent is known: it follows from Tunnell's criterion, and
for `73` from the one announced by Bastien in 1915, for primes `p = a² + b²` with `(a + b)²` equal
to `9` modulo `16` (reported by J. Evink, J. Top and J. D. Top, arXiv 2105.01450; Bastien not
consulted). Only `73` and `146` are treated here. The page also excepts `2`; that `2` does not
occur is not proved here.
-/

namespace Euler.E806

open Euler.E702

/-! ### Factors of a square, or of a prime times a square -/

theorem sq_split {a b w : ℤ} (h : IsCoprime a b) (ha : 0 < a) (hb : 0 < b) (e : a * b = w ^ 2) :
    ∃ s t : ℤ, a = s ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨s, hs | hs⟩ := Int.sq_of_isCoprime h e
  · obtain ⟨t, ht | ht⟩ := Int.sq_of_isCoprime h.symm (by rw [mul_comm, e])
    · exact ⟨s, t, hs, ht⟩
    · nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg s]

theorem prime_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (h : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (e : a * b = p * w ^ 2) :
    (∃ s t : ℤ, a = s ^ 2 ∧ b = p * t ^ 2) ∨ (∃ s t : ℤ, a = p * s ^ 2 ∧ b = t ^ 2) := by
  rcases hp.dvd_mul.1 (Dvd.intro _ e.symm) with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨s, t, hs, ht⟩ := sq_split (a := c) (b := b) (w := w) h.of_mul_left_right
      (pos_of_mul_pos_right ha hp0.le) hb (mul_left_cancel₀ hp0.ne' (by linear_combination e))
    exact .inr ⟨s, t, by rw [hs], ht⟩
  · obtain ⟨s, t, hs, ht⟩ := sq_split (a := a) (b := c) (w := w) h.of_mul_right_right ha
      (pos_of_mul_pos_right hb hp0.le) (mul_left_cancel₀ hp0.ne' (by linear_combination e))
    exact .inl ⟨s, t, hs, by rw [ht]⟩

theorem gcd_split {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : ∃ g c d : ℤ, 0 < g ∧ 0 < c ∧ 0 < d ∧
    a = g * c ∧ b = g * d ∧ IsCoprime c d := by
  obtain ⟨c, d, hcd, hc, hd⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left b ha.ne')
  have hg : (0 : ℤ) < Int.gcd a b := by exact_mod_cast Int.gcd_pos_of_ne_zero_left b ha.ne'
  exact ⟨Int.gcd a b, c, d, hg, pos_of_mul_pos_left (hc ▸ ha) hg.le,
    pos_of_mul_pos_left (hd ▸ hb) hg.le, by rw [mul_comm]; exact hc, by rw [mul_comm]; exact hd,
    Int.isCoprime_iff_gcd_eq_one.2 hcd⟩

theorem both_pos {a b x : ℤ} (hs : 0 < a + b) (hx : 0 < x) (e : a * b = x) : 0 < a ∧ 0 < b := by
  constructor <;> by_contra! h
  · have : 0 < b := by omega
    nlinarith
  · have : 0 < a := by omega
    nlinarith

theorem dvd_73 {g : ℤ} (h0 : 0 < g) (h : g ∣ 73) : g = 1 ∨ g = 73 := by
  have := (Nat.dvd_prime (by norm_num : Nat.Prime 73)).1 (Int.natAbs_dvd_natAbs.2 h)
  omega

/-- Two factors of a square, common divisor `1` or `73`. -/
theorem key_one {a b w : ℤ} (hs : 0 < a + b) (hw : w % 2 = 1) (e : a * b = w ^ 2)
    (hg : ∀ g : ℤ, g ∣ a → g ∣ b → g ∣ w → g % 2 = 1 → g ∣ 73) :
    ∃ s t : ℤ, s % 2 = 1 ∧ t % 2 = 1 ∧
      ((a = s ^ 2 ∧ b = t ^ 2) ∨ (a = 73 * s ^ 2 ∧ b = 73 * t ^ 2)) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨ha, hb⟩ := both_pos hs (by positivity) e
  obtain ⟨g, c, d, h0, hc, hd, rfl, rfl, hcd⟩ := gcd_split ha hb
  obtain ⟨m, rfl⟩ : g ∣ w := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨c * d, by rw [← e]; ring⟩
  have hg2 : g % 2 = 1 ∧ m % 2 = 1 := by
    constructor <;> by_contra h
    · have : g % 2 = 0 := by omega
      simp [Int.mul_emod, this] at hw
    · have : m % 2 = 0 := by omega
      simp [Int.mul_emod, this] at hw
  have e' : c * d = m ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 h0.ne') (by linear_combination e)
  obtain ⟨s, t, rfl, rfl⟩ := sq_split hcd hc hd e'
  have hst : s % 2 = 1 ∧ t % 2 = 1 := by
    have : (s * t) ^ 2 % 2 = 1 := by
      rw [show (s * t) ^ 2 = m ^ 2 by linear_combination e']
      have := sq_odd hg2.2; omega
    constructor <;> by_contra h
    · have h : s % 2 = 0 := by omega
      simp [pow_two, Int.mul_emod, h] at this
    · have h : t % 2 = 0 := by omega
      simp [pow_two, Int.mul_emod, h] at this
  refine ⟨s, t, hst.1, hst.2, ?_⟩
  rcases dvd_73 h0 (hg g ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ hg2.1) with rfl | rfl
  · exact .inl ⟨by ring, by ring⟩
  · exact .inr ⟨rfl, rfl⟩

theorem two_forms {g : ℤ} (s t : ℤ) (h : g = 1 ∨ g = 73)
    (hodd : (g * s ^ 2 + g * (2 * t ^ 2)) % 2 = 1) :
    ((g * s ^ 2 + g * (2 * t ^ 2)) % 8 = 1 ∨ (g * s ^ 2 + g * (2 * t ^ 2)) % 8 = 3) ∧
      ((g * s ^ 2 - g * (2 * t ^ 2)) % 8 = 1 ∨ (g * s ^ 2 - g * (2 * t ^ 2)) % 8 = 7) := by
  have hs : s ^ 2 % 8 = 1 := by
    refine sq_odd ?_
    by_contra h'
    have := sq_even (a := s) (by omega)
    rcases h with rfl | rfl <;> omega
  have := sq_eight t
  rcases h with rfl | rfl <;> omega

/-- Two factors of twice a square, common divisor `1` or `73`: their sum and their difference,
modulo `8`. -/
theorem key_two {a b w : ℤ} (hs : 0 < a + b) (hodd : (a + b) % 2 = 1) (hw : w ≠ 0)
    (e : a * b = 2 * w ^ 2) (hg : ∀ g : ℤ, g ∣ a → g ∣ b → g ∣ w → g % 2 = 1 → g ∣ 73) :
    ((a + b) % 8 = 1 ∨ (a + b) % 8 = 3) ∧ ((a - b) % 8 = 1 ∨ (a - b) % 8 = 7) := by
  obtain ⟨ha, hb⟩ := both_pos hs (by positivity) e
  obtain ⟨g, c, d, h0, hc, hd, rfl, rfl, hcd⟩ := gcd_split ha hb
  have hg2 : g % 2 = 1 := by
    by_contra h
    have : g % 2 = 0 := by omega
    simp [← mul_add, Int.mul_emod, this] at hodd
  obtain ⟨m, rfl⟩ : g ∣ w := by
    refine (Int.pow_dvd_pow_iff two_ne_zero).1 (((coprime_of_odd hg2).pow_left
      (m := 2)).dvd_of_dvd_mul_left ⟨c * d, ?_⟩)
    rw [← e]; ring
  have e' : c * d = 2 * m ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 h0.ne') (by linear_combination e)
  have h73 := dvd_73 h0 (hg g ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ hg2)
  rcases prime_split Int.prime_two two_pos hcd hc hd e' with ⟨s, t, rfl, rfl⟩ | ⟨s, t, rfl, rfl⟩
  · exact two_forms s t h73 hodd
  · rw [add_comm] at hodd ⊢
    obtain ⟨h1, h2⟩ := two_forms t s h73 hodd
    refine ⟨h1, ?_⟩
    clear hodd h1 hg e e' h73
    omega

/-- The same, written with the sum `S` and the difference `73C`. -/
theorem key_diff {S C W : ℤ} (hS : 0 < S) (hS2 : S % 2 = 1) (hC : C % 2 = 1) (hW : W ≠ 0)
    (e : S ^ 2 - 73 ^ 2 * C ^ 2 = 8 * W ^ 2)
    (hg : ∀ g : ℤ, g ∣ S → g ∣ W → g % 2 = 1 → g ∣ 73) :
    (S % 8 = 1 ∨ S % 8 = 3) ∧ (C % 8 = 1 ∨ C % 8 = 7) := by
  obtain ⟨x, hx⟩ : (2 : ℤ) ∣ S + 73 * C := by omega
  obtain ⟨y, hy⟩ : (2 : ℤ) ∣ S - 73 * C := by omega
  have h1 : x + y = S := by omega
  have h2 : x - y = 73 * C := by omega
  have e' : (2 * x) * (2 * y) = 8 * W ^ 2 := by rw [← hx, ← hy]; linear_combination e
  obtain ⟨h3, h4⟩ := key_two (a := x) (b := y) (w := W) (by omega) (by omega) hW (by linarith)
    fun g g1 g2 g3 g4 ↦ hg g (h1 ▸ dvd_add g1 g2) g3 g4
  rw [h1] at h3
  rw [h2] at h4
  exact ⟨h3, by omega⟩

theorem prime_73 : Prime (73 : ℤ) := by
  have := Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 73)
  exact_mod_cast this

/-- Four numbers prime to each other whose product is `73` times a square. -/
theorem four_split {a b c d w : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (had : IsCoprime a d) (hbc : IsCoprime b c)
    (hbd : IsCoprime b d) (hcd : IsCoprime c d) (e : a * (b * (c * d)) = 73 * w ^ 2) :
    ∃ p q r s : ℤ, (a = 73 * p ^ 2 ∧ b = q ^ 2 ∧ c = r ^ 2 ∧ d = s ^ 2) ∨
      (a = p ^ 2 ∧ b = 73 * q ^ 2 ∧ c = r ^ 2 ∧ d = s ^ 2) ∨
      (a = p ^ 2 ∧ b = q ^ 2 ∧ c = 73 * r ^ 2 ∧ d = s ^ 2) ∨
      (a = p ^ 2 ∧ b = q ^ 2 ∧ c = r ^ 2 ∧ d = 73 * s ^ 2) := by
  have hp := prime_73
  have h1 : IsCoprime b (c * d) := hbc.mul_right hbd
  rcases prime_split hp (by norm_num) (hab.mul_right (hac.mul_right had)) ha (by positivity) e with
    ⟨p, m, h2, e2⟩ | ⟨p, m, h2, e2⟩
  · rcases prime_split hp (by norm_num) h1 hb (by positivity) e2 with
      ⟨q, n, h3, e3⟩ | ⟨q, n, h3, e3⟩
    · rcases prime_split hp (by norm_num) hcd hc hd e3 with ⟨r, s, h4, h5⟩ | ⟨r, s, h4, h5⟩
      · exact ⟨p, q, r, s, .inr (.inr (.inr ⟨h2, h3, h4, h5⟩))⟩
      · exact ⟨p, q, r, s, .inr (.inr (.inl ⟨h2, h3, h4, h5⟩))⟩
    · obtain ⟨r, s, h4, h5⟩ := sq_split hcd hc hd e3
      exact ⟨p, q, r, s, .inr (.inl ⟨h2, h3, h4, h5⟩)⟩
  · obtain ⟨q, n, h3, e3⟩ := sq_split h1 hb (by positivity) e2
    obtain ⟨r, s, h4, h5⟩ := sq_split hcd hc hd e3
    exact ⟨p, q, r, s, .inl ⟨h2, h3, h4, h5⟩⟩

/-! ### Squares modulo `16` -/

theorem sq_sixteen {a : ℤ} (h : a % 8 = 1) : a ^ 2 % 16 = 1 := by
  obtain h | h : a % 16 = 1 ∨ a % 16 = 9 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]

theorem sq_sixteen_zero {a : ℤ} (h : a % 4 = 0) : a ^ 2 % 16 = 0 := by
  obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero h
  rw [show (4 * b) ^ 2 = 16 * b ^ 2 by ring]
  omega

theorem sq_sixteen_odd {a : ℤ} (h : a % 2 = 1) :
    ((a % 8 = 1 ∨ a % 8 = 7) ∧ a ^ 2 % 16 = 1) ∨ ((a % 8 = 3 ∨ a % 8 = 5) ∧ a ^ 2 % 16 = 9) := by
  obtain h | h | h | h | h | h | h | h : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 7 ∨
    a % 16 = 9 ∨ a % 16 = 11 ∨ a % 16 = 13 ∨ a % 16 = 15 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]
  all_goals omega

theorem root_mod_eight {a x : ℤ} (hx : x % 16 = 1) (h : x = 73 * a ^ 2) :
    a % 8 = 3 ∨ a % 8 = 5 := by
  have h2 : a % 2 = 1 := by
    by_contra h'
    have := sq_even (a := a) (by omega)
    omega
  have := sq_sixteen_odd h2
  omega

theorem odd_ne_of_dvd {g x : ℤ} (hg : g % 2 = 1) (h : g ∣ 2 * x) : g ∣ x :=
  (coprime_of_odd hg).dvd_of_dvd_mul_left h

/-! ### The equations that have no solution -/

/-- `u⁴ + 4v⁴ = 73a²`, `u` odd. -/
theorem no_a {u v a : ℤ} (hu : u % 2 = 1) (huv : IsCoprime u v) (ha : 0 < a)
    (e : (u ^ 2) ^ 2 + 4 * (v ^ 2) ^ 2 = 73 * a ^ 2) : False := by
  have hu8 := sq_odd hu
  obtain ⟨s, t, hs, ht, h⟩ := key_one (a := 73 * a - (8 * u ^ 2 + 6 * v ^ 2))
    (b := 73 * a + (8 * u ^ 2 + 6 * v ^ 2)) (w := 3 * u ^ 2 - 16 * v ^ 2) (by linarith) (by omega)
    (by linear_combination (-73) * e) (by
      intro g h1 h2 h3 h4
      have h5 : g ∣ 4 * u ^ 2 + 3 * v ^ 2 := by
        refine odd_ne_of_dvd h4 (odd_ne_of_dvd h4 ?_)
        convert dvd_sub h2 h1 using 1; ring
      refine dvd_of_sq huv ?_ ?_
      · convert (h5.mul_left 16).add (h3.mul_left 3) using 1; ring
      · convert (h5.mul_left 3).sub (h3.mul_left 4) using 1; ring)
  have h1 := sq_sixteen_odd hs
  have h2 := sq_sixteen_odd ht
  have hv : v ^ 2 % 4 = 0 := by
    have := sq_eight v
    rcases h with h | h <;> omega
  have ha8 := root_mod_eight (x := (u ^ 2) ^ 2 + 4 * (v ^ 2) ^ 2) (by
    have := sq_sixteen hu8
    have := sq_sixteen_zero hv
    omega) e
  rcases h with h | h <;> omega

/-- `(mm + nn)² + (2mn)² = 73c²`, `m` and `n` one odd and the other even. -/
theorem no_b {m n c : ℤ} (hmn : IsCoprime m n) (hpar : (m + n) % 2 = 1)
    (e : (m ^ 2 + n ^ 2) ^ 2 + 4 * (m * n) ^ 2 = 73 * c ^ 2) : False := by
  have hm := sq_eight m
  have hn := sq_eight n
  have hc : c % 2 = 1 := by
    by_contra h
    have h1 := sq_even (a := c) (by omega)
    have h2 := sq_odd (a := m ^ 2 + n ^ 2) (by omega)
    omega
  have hS : 0 < 9 * m ^ 2 + 19 * n ^ 2 := by
    have : 0 ≤ m ^ 2 := sq_nonneg m
    have : 0 ≤ n ^ 2 := sq_nonneg n
    omega
  obtain ⟨h1, h2⟩ := key_diff (W := m ^ 2 - 6 * n ^ 2) hS (by omega) hc (by omega)
    (by linear_combination 73 * e) (by
      intro g h5 h3 h4
      refine dvd_of_sq hmn ?_ ?_
      · convert (h5.mul_left 6).add (h3.mul_left 19) using 1; ring
      · convert h5.sub (h3.mul_left 9) using 1; ring)
  have h3 : m % 4 = 0 ∨ n % 4 = 0 := by omega
  have h4 : (m * n) ^ 2 % 16 = 0 := by
    refine sq_sixteen_zero ?_
    rcases h3 with h | h <;> simp [Int.mul_emod, h]
  have h5 := sq_sixteen (a := m ^ 2 + n ^ 2) (by omega)
  have := root_mod_eight (by omega) e
  omega

/-- `u⁴ + v⁴ = 73a²`, `u` odd and `v` even. -/
theorem no_c {u v a : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 0) (huv : IsCoprime u v) (ha : 0 < a)
    (e : (u ^ 2) ^ 2 + (v ^ 2) ^ 2 = 73 * a ^ 2) : False := by
  have hu8 := sq_odd hu
  have hv4 := sq_even hv
  have ha8 : a % 8 = 3 ∨ a % 8 = 5 := by
    refine root_mod_eight (x := (u ^ 2) ^ 2 + (v ^ 2) ^ 2) ?_ e
    have := sq_sixteen hu8
    have := sq_sixteen_zero hv4
    omega
  -- first: the point `8, 3` of `x² + y² = 73`
  have h1 : a % 8 = 1 ∨ a % 8 = 5 := by
    obtain ⟨s, t, hs, ht, h⟩ := key_one (a := 73 * a - (8 * u ^ 2 + 3 * v ^ 2))
      (b := 73 * a + (8 * u ^ 2 + 3 * v ^ 2)) (w := 3 * u ^ 2 - 8 * v ^ 2) (by linarith)
      (by omega) (by linear_combination (-73) * e) (by
        intro g h1 h2 h3 h4
        have h5 : g ∣ 8 * u ^ 2 + 3 * v ^ 2 := by
          refine odd_ne_of_dvd h4 ?_
          convert dvd_sub h2 h1 using 1; ring
        refine dvd_of_sq huv ?_ ?_
        · convert (h5.mul_left 8).add (h3.mul_left 3) using 1; ring
        · convert (h5.mul_left 3).sub (h3.mul_left 8) using 1; ring)
    have h1 := sq_sixteen_odd hs
    have h2 := sq_sixteen_odd ht
    clear e
    rcases h with h | h <;> omega
  -- then: the point `1, 6` of `x² + 2y² = 73`
  have h2 : a % 8 = 1 ∨ a % 8 = 3 := by
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero hv
    have e2 : ((2 * w) ^ 2) = 4 * w ^ 2 := by ring
    have hP : (u ^ 2 - (2 * w) ^ 2 + 12 * (u * (2 * w))) % 2 = 1 := by
      rw [show 12 * (u * (2 * w)) = 2 * (12 * (u * w)) by ring]; omega
    obtain ⟨T, hT⟩ : ∃ T, T = u ^ 2 - (2 * w) ^ 2 + 12 * (u * (2 * w)) := ⟨_, rfl⟩
    rw [← hT] at hP
    obtain ⟨x, hx⟩ : (2 : ℤ) ∣ 73 * a - T := by omega
    obtain ⟨y, hy⟩ : (2 : ℤ) ∣ 73 * a + T := by omega
    have h3 : x + y = 73 * a := by omega
    have h4 : y - x = T := by omega
    have e' : (2 * x) * (2 * y) = 8 * (3 * (u ^ 2 - (2 * w) ^ 2) - u * w) ^ 2 := by
      rw [← hx, ← hy, hT]; linear_combination (-73) * e
    have hW : (3 * (u ^ 2 - (2 * w) ^ 2) - u * w) ≠ 0 := by
      intro h
      have hu12 : u ∣ 12 := (huv.of_mul_right_right.pow_right (n := 2)).dvd_of_dvd_mul_right
        ⟨3 * u - w, by linear_combination -h⟩
      have hw3 : w ∣ 3 := (huv.of_mul_right_right.symm.pow_right (n := 2)).dvd_of_dvd_mul_right
        ⟨12 * w + u, by linear_combination h⟩
      have b1 := Int.le_of_dvd (by norm_num) hu12
      have b2 := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hu12)
      have b3 := Int.le_of_dvd (by norm_num) hw3
      have b4 := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hw3)
      clear * - h b1 b2 b3 b4 hu
      have b5 : -12 ≤ u := by omega
      have b6 : -3 ≤ w := by omega
      interval_cases w <;> interval_cases u <;> omega
    have := (key_two (a := x) (b := y) (w := 3 * (u ^ 2 - (2 * w) ^ 2) - u * w) (by omega)
      (by omega) hW (by linarith) (by
        intro g h1 h2 h5 h6
        have h7 : g ∣ T := h4 ▸ dvd_sub h2 h1
        rw [hT] at h7
        have h8 : g ∣ 73 * (u * (2 * w)) := by
          convert (h7.mul_left 6).sub (h5.mul_left 2) using 1; ring
        have h9 : g ∣ 73 * (u ^ 2 - (2 * w) ^ 2) := by
          convert h7.add (h5.mul_left 24) using 1; ring
        obtain ⟨x, y, hxy⟩ : IsCoprime (u ^ 2 - (2 * w) ^ 2) (u * (2 * w)) := by
          refine IsCoprime.mul_right ?_ ?_
          · have := (huv.symm.pow_left (m := 2)).neg_left.add_mul_right_left u
            convert this using 1; ring
          · have := (huv.pow_left (m := 2)).add_mul_right_left (-(2 * w))
            convert this using 1; ring
        have h10 := (h9.mul_left x).add (h8.mul_left y)
        convert h10 using 1
        linear_combination (-73) * hxy)).1
    rw [h3] at this
    omega
  omega

/-- `(rr + 2ss)² + 8(rs)² = 73c²`, `r` odd. -/
theorem no_d {r s c : ℤ} (hr : r % 2 = 1) (hrs : IsCoprime r s)
    (e : (r ^ 2 + 2 * s ^ 2) ^ 2 + 8 * (r * s) ^ 2 = 73 * c ^ 2) : False := by
  have hr8 := sq_odd hr
  have hs8 := sq_eight s
  have hc : c % 2 = 1 := by
    by_contra h
    have h1 := sq_even (a := c) (by omega)
    have h2 := sq_odd (a := r ^ 2 + 2 * s ^ 2) (by omega)
    omega
  have hS : 0 < 9 * r ^ 2 + 38 * s ^ 2 := by
    have : 0 ≤ r ^ 2 := sq_nonneg r
    have : 0 ≤ s ^ 2 := sq_nonneg s
    omega
  obtain ⟨h1, h2⟩ := key_diff (W := r ^ 2 - 12 * s ^ 2) hS (by omega) hc (by omega)
    (by linear_combination 73 * e) (by
      intro g h5 h3 h4
      refine dvd_of_sq hrs ?_ (odd_ne_of_dvd h4 ?_)
      · convert (h5.mul_left 6).add (h3.mul_left 19) using 1; ring
      · convert h5.sub (h3.mul_left 9) using 1; ring)
  have hs : s % 2 = 0 := by omega
  have h4 : (r * s) ^ 2 % 4 = 0 := sq_even (by simp [Int.mul_emod, hs])
  have h5 := sq_sixteen (a := r ^ 2 + 2 * s ^ 2) (by omega)
  have := root_mod_eight (by omega) e
  omega

/-- `(rr − 2ss)² − 8(rs)² = 73c²`, `r` odd. -/
theorem no_e {r s c : ℤ} (hr : r % 2 = 1) (hrs : IsCoprime r s) (hc0 : c ≠ 0)
    (e : (r ^ 2 - 2 * s ^ 2) ^ 2 - 8 * (r * s) ^ 2 = 73 * c ^ 2) : False := by
  have hr8 := sq_odd hr
  have hs8 := sq_eight s
  by_cases hs : s % 2 = 0
  · have h4 : (r * s) ^ 2 % 4 = 0 := sq_even (by simp [Int.mul_emod, hs])
    have h5 := sq_sixteen (a := r ^ 2 - 2 * s ^ 2) (by omega)
    have h6 := root_mod_eight (by omega) e
    have hg : ∀ g : ℤ, g ∣ 9 * r ^ 2 - 38 * s ^ 2 → g ∣ r ^ 2 + 12 * s ^ 2 → g % 2 = 1 →
        g ∣ 73 := by
      intro g h5 h3 h4
      refine dvd_of_sq hrs ?_ (odd_ne_of_dvd h4 ?_)
      · convert (h5.mul_left 6).add (h3.mul_left 19) using 1; ring
      · convert (h3.mul_left 9).sub h5 using 1; ring
    have hW : r ^ 2 + 12 * s ^ 2 ≠ 0 := by omega
    rcases lt_trichotomy 0 (9 * r ^ 2 - 38 * s ^ 2) with h | h | h
    · have := (key_diff h (by omega) (C := c) (by omega) hW (by linear_combination 73 * e) hg).2
      omega
    · omega
    · have := (key_diff (S := -(9 * r ^ 2 - 38 * s ^ 2)) (by omega) (by omega) (C := c) (by omega)
        hW (by linear_combination 73 * e) fun g h1 ↦ hg g ((dvd_neg).1 h1)).1
      omega
  · have hs1 : s % 2 = 1 := by omega
    have hrs' : (r * s) % 2 = 1 := by simp [Int.mul_emod, hr, hs1]
    have hcop : IsCoprime (r ^ 2 + 4 * (r * s) + 2 * s ^ 2) (r ^ 2 - 4 * (r * s) + 2 * s ^ 2) := by
      have h1 : IsCoprime (r ^ 2 + 4 * (r * s) + 2 * s ^ 2) r := by
        have : IsCoprime (2 * s ^ 2) r := (coprime_of_odd hr).symm.mul_left hrs.symm.pow_left
        have := this.add_mul_right_left (r + 4 * s)
        convert this using 1; ring
      have h2 : IsCoprime (r ^ 2 + 4 * (r * s) + 2 * s ^ 2) s := by
        have : IsCoprime (r ^ 2) s := hrs.pow_left
        have := this.add_mul_right_left (4 * r + 2 * s)
        convert this using 1; ring
      have h3 : IsCoprime (r ^ 2 + 4 * (r * s) + 2 * s ^ 2) 8 := (coprime_eight (by omega)).symm
      have h4 := (h3.mul_right (h1.mul_right h2)).neg_right
      have := h4.add_mul_left_right 1
      convert this using 1; ring
    have h0 : 0 < r ^ 2 := by have := sq_nonneg r; omega
    have h0' : 0 ≤ s ^ 2 := sq_nonneg s
    have e' : (r ^ 2 + 4 * (r * s) + 2 * s ^ 2) * (r ^ 2 - 4 * (r * s) + 2 * s ^ 2) =
        73 * c ^ 2 := by linear_combination e
    obtain ⟨ha, hb⟩ := both_pos (by linarith) (by positivity) e'
    rcases prime_split prime_73 (by norm_num) hcop ha hb e' with
      ⟨x, y, h, -⟩ | ⟨x, y, h, -⟩
    · have := sq_eight x
      omega
    · have := sq_eight x
      omega

/-! ### Right triangles -/

theorem coprime_of_sum {x y k : ℤ} (h : IsCoprime (x + y) (x * y * k)) : IsCoprime x y := by
  obtain ⟨u, v, e⟩ := h
  exact ⟨u + v * y * k, u, by linear_combination e⟩

theorem coprime_of_sum_sq {x y k : ℤ} (h : IsCoprime (x ^ 2 + y ^ 2) (x * y * k)) :
    IsCoprime x y := by
  obtain ⟨u, v, e⟩ := h
  exact ⟨u * x + v * y * k, u * y, by linear_combination e⟩

/-- `R² = f² + 8n²`, with `R` odd and prime to `n`. -/
theorem two_squares {R f n : ℤ} (hR : 0 < R) (hR2 : R % 2 = 1) (hf : f % 2 = 1) (hn : n ≠ 0)
    (h : IsCoprime R n) (e : R ^ 2 - f ^ 2 = 8 * n ^ 2) :
    ∃ g k : ℤ, g % 2 = 1 ∧ IsCoprime g k ∧ R = g ^ 2 + 2 * k ^ 2 ∧ n ^ 2 = (g * k) ^ 2 ∧
      f ^ 2 = (g ^ 2 - 2 * k ^ 2) ^ 2 := by
  obtain ⟨x, hx⟩ : (2 : ℤ) ∣ R + f := by omega
  obtain ⟨y, hy⟩ : (2 : ℤ) ∣ R - f := by omega
  have h1 : x + y = R := by omega
  have h2 : x - y = f := by omega
  have e1 : x * y = 2 * n ^ 2 := by
    have : (2 * x) * (2 * y) = 8 * n ^ 2 := by rw [← hx, ← hy]; linear_combination e
    linarith
  obtain ⟨p1, p2⟩ := both_pos (by omega) (by positivity) e1
  have hc : IsCoprime x y := by
    refine coprime_of_sum (k := 1) ?_
    rw [mul_one, e1, h1]
    exact (coprime_of_odd hR2).mul_right h.pow_right
  rcases prime_split Int.prime_two two_pos hc p1 p2 e1 with ⟨g, k, hg, hk⟩ | ⟨k, g, hk, hg⟩
  · rw [hg, hk] at hc h1 h2 e1
    refine ⟨g, k, ?_, (IsCoprime.pow_iff two_pos two_pos).1 hc.of_mul_right_right, h1.symm, ?_, ?_⟩
    · by_contra h
      have := sq_even (a := g) (by omega)
      omega
    · linarith
    · rw [← h2]
  · rw [hg, hk] at hc h1 h2 e1
    refine ⟨g, k, ?_, ((IsCoprime.pow_iff two_pos two_pos).1 hc.of_mul_left_right).symm,
      by rw [← h1]; ring, ?_, ?_⟩
    · by_contra h
      have := sq_even (a := g) (by omega)
      omega
    · linarith
    · rw [← h2]; ring

/-- `K₁² − 2n²` a square and `K² − 2n²` `73` times a square, where `K₁ − K = 2n = 4m`. -/
theorem no_f {K m f g : ℤ} (hK : 0 < K) (hK1 : 0 < K + 4 * m) (hK2 : K % 2 = 1) (hm : m ≠ 0)
    (h : IsCoprime K m) (e1 : (K + 4 * m) ^ 2 - 8 * m ^ 2 = g ^ 2)
    (e2 : K ^ 2 - 8 * m ^ 2 = 73 * f ^ 2) : False := by
  have k8 := sq_odd hK2
  have hf : f % 2 = 1 := by
    by_contra h'
    have := sq_even (a := f) (by omega)
    omega
  have hg : g % 2 = 1 := by
    by_contra h'
    have := sq_even (a := g) (by omega)
    have := sq_odd (a := K + 4 * m) (by omega)
    omega
  have hc : IsCoprime (K + 4 * m) m := h.add_mul_right_left 4
  obtain ⟨a, b, ha, -, h1, h2, -⟩ := two_squares hK1 (by omega) hg hm hc (by linarith)
  have ha8 := sq_odd ha
  have hT : 0 < 9 * K - 8 * m := by
    have h3 : 8 * m ^ 2 < K ^ 2 := by
      have : 0 < f ^ 2 := by have := sq_odd hf; have := sq_nonneg f; omega
      linarith
    by_contra! h4
    nlinarith
  by_cases hW : K - 9 * m = 0
  · have hK9 : K = 9 * m := by linarith
    subst hK9
    have : IsUnit m := h.of_mul_left_right.isUnit_of_dvd' dvd_rfl dvd_rfl
    rcases Int.isUnit_iff.1 this with rfl | rfl
    · have := sq_eight b
      omega
    · omega
  obtain ⟨h3, h4⟩ := key_diff (S := 9 * K - 8 * m) (C := f) (W := K - 9 * m) hT (by omega) hf hW
    (by linear_combination 73 * e2) (by
      intro g h5 h6 _
      obtain ⟨u, v, huv⟩ := h
      have h7 : g ∣ 73 * K := by
        convert (h5.mul_left 9).sub (h6.mul_left 8) using 1; ring
      have h8 : g ∣ 73 * m := by
        convert h5.sub (h6.mul_left 9) using 1; ring
      convert (h7.mul_left u).add (h8.mul_left v) using 1
      linear_combination (-73) * huv)
  have hm8 := sq_eight m
  have hb8 := sq_eight b
  by_cases hb : b % 2 = 0
  · have h5 : (a * b) ^ 2 % 4 = 0 := sq_even (by simp [Int.mul_emod, hb])
    have h6 : m % 2 = 0 := by omega
    have h7 := sq_sixteen (a := K) (by omega)
    have := root_mod_eight (by omega) e2
    omega
  · have h5 : (a * b) ^ 2 % 8 = 1 := by
      refine sq_odd ?_
      have : b % 2 = 1 := by omega
      simp [Int.mul_emod, ha, this]
    omega

/-- A solution with `m`, `n` of any signs gives one with `0 < y < x`. -/
theorem normal {m n B F : ℤ} (hF : 0 < F) (hB : B ≠ 0) (h : IsCoprime m n)
    (e : m * n * (m ^ 2 - n ^ 2) = F * B ^ 2) : ∃ x y : ℤ, 0 < y ∧ y < x ∧ IsCoprime x y ∧
      x * y * (x ^ 2 - y ^ 2) = F * B ^ 2 ∧ x ^ 2 ≤ m ^ 2 + n ^ 2 := by
  have hpos : 0 < m * n * (m ^ 2 - n ^ 2) := by rw [e]; positivity
  have hm : m ≠ 0 := by rintro rfl; simp at hpos
  have hn : n ≠ 0 := by rintro rfl; simp at hpos
  have hm' := abs_pos.2 hm
  have hn' := abs_pos.2 hn
  have hc : IsCoprime |m| |n| := h.abs_abs
  rcases lt_or_ge 0 (m * n) with h1 | h1
  · have h2 : 0 < m ^ 2 - n ^ 2 := pos_of_mul_pos_right hpos h1.le
    refine ⟨|m|, |n|, hn', sq_lt_sq.1 (by linarith), hc, ?_, by rw [sq_abs]; nlinarith⟩
    rw [← abs_mul, abs_of_pos h1, sq_abs, sq_abs, e]
  · have h2 : m ^ 2 - n ^ 2 < 0 := by nlinarith
    refine ⟨|n|, |m|, hm', sq_lt_sq.1 (by linarith), hc.symm, ?_, by rw [sq_abs]; nlinarith⟩
    rw [← abs_mul, mul_comm n m, abs_of_nonpos h1, sq_abs, sq_abs, ← e]
    ring

/-- The halves of the sum and of the difference of two odd numbers. -/
theorem halves {r s x y : ℤ} (hr : r % 2 = 1) (hs : s % 2 = 1) (h : IsCoprime x y)
    (e1 : x + y = r ^ 2) (e2 : x - y = s ^ 2) : ∃ X Y : ℤ, r = X + Y ∧ s = X - Y ∧
      X ^ 2 + Y ^ 2 = x ∧ 2 * (X * Y) = y ∧ IsCoprime X Y := by
  obtain ⟨X, hX⟩ : (2 : ℤ) ∣ r + s := by omega
  obtain ⟨Y, hY⟩ : (2 : ℤ) ∣ r - s := by omega
  have hr : r = X + Y := by omega
  have hs : s = X - Y := by omega
  subst hr hs
  have h1 : X ^ 2 + Y ^ 2 = x := by linarith
  have h2 : 2 * (X * Y) = y := by linarith
  refine ⟨X, Y, rfl, rfl, h1, h2, coprime_of_sum_sq (k := 2) ?_⟩
  rw [h1, mul_comm _ (2 : ℤ), h2]
  exact h

/-- The descent: `a² + y` and `a² − y` squares, `y = 4Fb²`. -/
theorem descend {F a b r s : ℤ} (hF : 0 < F) (ha : 0 < a) (ha2 : a % 2 = 1) (hb : b ≠ 0)
    (h : IsCoprime (a ^ 2) (4 * (F * b ^ 2))) (e1 : a ^ 2 + 4 * (F * b ^ 2) = r ^ 2)
    (e2 : a ^ 2 - 4 * (F * b ^ 2) = s ^ 2) : ∃ x y : ℤ, 0 < y ∧ y < x ∧ IsCoprime x y ∧
      x * y * (x ^ 2 - y ^ 2) = F * b ^ 2 ∧ x < a ^ 2 := by
  have ha8 := sq_odd ha2
  have hr : r % 2 = 1 := by
    by_contra h'
    have := sq_even (a := r) (by omega)
    omega
  have hs : s % 2 = 1 := by
    by_contra h'
    have := sq_even (a := s) (by omega)
    omega
  obtain ⟨X, Y, -, -, h1, h2, hXY⟩ := halves hr hs h e1 e2
  have fin : ∀ m n : ℤ, IsCoprime m n → a ^ 2 = (m ^ 2 + n ^ 2) ^ 2 →
      m * n * (m ^ 2 - n ^ 2) = F * b ^ 2 → ∃ x y : ℤ, 0 < y ∧ y < x ∧ IsCoprime x y ∧
      x * y * (x ^ 2 - y ^ 2) = F * b ^ 2 ∧ x < a ^ 2 := by
    intro m n hmn h3 h4
    obtain ⟨x, y, hy, hyx, hc, he, hle⟩ := normal hF hb hmn h4
    have h5 : a = m ^ 2 + n ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h5 | h5
      · exact h5
      · nlinarith [sq_nonneg m, sq_nonneg n]
    exact ⟨x, y, hy, hyx, hc, he, by nlinarith⟩
  have hX := sq_eight X
  have hY := sq_eight Y
  by_cases hX2 : X % 2 = 1
  · obtain ⟨m, n, h3, h4, hmn, -⟩ := triangle hX2 hXY ⟨a, by rw [h1]; ring⟩
    refine fin m n hmn (by rw [← h1, h3, h4]; ring) ?_
    rw [h3, h4] at h2
    linarith
  · obtain ⟨m, n, h3, h4, hmn, -⟩ := triangle (A := Y) (B := X) (by omega) hXY.symm
      ⟨a, by rw [add_comm, h1]; ring⟩
    refine fin m n hmn (by rw [← h1, h3, h4]; ring) ?_
    rw [h3, h4] at h2
    linarith

/-! ### `73` and `146` -/

/-- Half the sum and half the difference of two odd numbers give a smaller solution. -/
theorem odd_reduction {x y F A : ℤ} (hF : F = 73 ∨ F = 146) (hA : A ≠ 0) (hy : 0 < y) (hyx : y < x)
    (hx2 : x % 2 = 1) (hy2 : y % 2 = 1) (h : IsCoprime x y)
    (e : x * y * (x ^ 2 - y ^ 2) = F * A ^ 2) : ∃ m n B : ℤ, B ≠ 0 ∧ 0 < n ∧ n < m ∧
      IsCoprime m n ∧ m * n * (m ^ 2 - n ^ 2) = F * B ^ 2 ∧ m < x := by
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ x + y := by omega
  obtain ⟨n, hn⟩ : (2 : ℤ) ∣ x - y := by omega
  have hx : x = m + n := by omega
  have hy' : y = m - n := by omega
  subst hx hy'
  have e1 : F * A ^ 2 = 4 * (m * n * (m ^ 2 - n ^ 2)) := by rw [← e]; ring
  have hA2 : A % 2 = 0 := by
    by_contra h'
    have := sq_odd (a := A) (by omega)
    rcases hF with rfl | rfl <;> omega
  obtain ⟨B, rfl⟩ := Int.dvd_of_emod_eq_zero hA2
  refine ⟨m, n, B, by rintro rfl; simp at hA, by omega, by omega, ?_, by linarith, by omega⟩
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, u - v, by linear_combination huv⟩

theorem coprime_sums {x y : ℤ} (h : IsCoprime x y) (hodd : (x + y) % 2 = 1) :
    IsCoprime x (x + y) ∧ IsCoprime x (x - y) ∧ IsCoprime y (x + y) ∧ IsCoprime y (x - y) ∧
      IsCoprime (x + y) (x - y) := by
  have h1 : IsCoprime x (x + y) := by
    have := h.add_mul_left_right 1; convert this using 1; ring
  have h2 : IsCoprime x (x - y) := by
    have := h.neg_right.add_mul_left_right 1; convert this using 1; ring
  have h3 : IsCoprime y (x + y) := by
    have := h.symm.add_mul_left_right 1; convert this using 1; ring
  have h4 : IsCoprime y (x - y) := by
    have := h.symm.add_mul_left_right (-1); convert this using 1; ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  have := ((coprime_of_odd hodd).mul_right h3.symm).neg_right.add_mul_left_right 1
  convert this using 1; ring

theorem abs_odd {a : ℤ} (h : a % 2 = 1) : |a| % 2 = 1 := by
  rcases abs_choice a with h' | h' <;> omega

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a ^ 2) (b ^ 2)) : IsCoprime a b :=
  (IsCoprime.pow_iff two_pos two_pos).1 h

/-- The root of a square, taken positive. -/
theorem root_pos {a x : ℤ} (hx : 0 < x) (h : x = a ^ 2) : ∃ b : ℤ, 0 < b ∧ x = b ^ 2 := by
  refine ⟨|a|, abs_pos.2 ?_, by rw [sq_abs, h]⟩
  rintro rfl
  simp at h
  omega

/-- The root of `73` times a square, taken positive. -/
theorem root_pos' {a x : ℤ} (hx : 0 < x) (h : x = 73 * a ^ 2) :
    ∃ b : ℤ, 0 < b ∧ x = 73 * b ^ 2 := by
  refine ⟨|a|, abs_pos.2 ?_, by rw [sq_abs, h]⟩
  rintro rfl
  simp at h
  omega

theorem one_of_sq {x a : ℤ} (hx : x % 2 = 1) (h : x = a ^ 2 ∨ x = 73 * a ^ 2) :
    x % 8 = 1 ∧ a % 2 = 1 := by
  have := sq_eight a
  rcases h with h | h <;> omega

theorem even_of_sq {x a : ℤ} (hx : x % 4 = 0) (h : x = a ^ 2 ∨ x = 73 * a ^ 2) : a % 2 = 0 := by
  have := sq_eight a
  rcases h with h | h <;> omega

theorem even_of_sq' {x a : ℤ} (hx : x % 2 = 0) (h : x = a ^ 2 ∨ x = 73 * a ^ 2) : a % 2 = 0 := by
  have := sq_eight a
  rcases h with h | h <;> omega

/-- In all four cases `x` is odd and `y` divisible by `4`. -/
theorem parities {x y r s : ℤ} (hodd : (x + y) % 2 = 1) (hr : x + y = r ^ 2 ∨ x + y = 73 * r ^ 2)
    (hs : x - y = s ^ 2 ∨ x - y = 73 * s ^ 2) :
    x % 2 = 1 ∧ y % 4 = 0 ∧ r % 2 = 1 ∧ s % 2 = 1 := by
  have h1 := one_of_sq hodd hr
  have h2 := one_of_sq (by omega) hs
  omega

set_option maxHeartbeats 1000000 in
-- five cases in one induction
/-- No solution for `73`, by descent. -/
theorem descent_73 (N : ℕ) : ∀ x y A : ℤ, x.toNat = N → A ≠ 0 → 0 < y → y < x → IsCoprime x y →
    x * y * (x ^ 2 - y ^ 2) ≠ 73 * A ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x y A hN hA hy hyx h e
  have next : ¬ ∃ m n B : ℤ, B ≠ 0 ∧ 0 < n ∧ n < m ∧ IsCoprime m n ∧
      m * n * (m ^ 2 - n ^ 2) = 73 * B ^ 2 ∧ m < x := by
    rintro ⟨m, n, B, hB, hn, hnm, hmn, e', hlt⟩
    exact ih m.toNat (by omega) m n B rfl hB hn hnm hmn e'
  by_cases hodd : (x + y) % 2 = 1
  swap
  · have hx2 : ¬ (x % 2 = 0 ∧ y % 2 = 0) := fun h' ↦ not_both h (by norm_num) h'.1 h'.2
    exact next (odd_reduction (.inl rfl) hA hy hyx (by omega) (by omega) h e)
  obtain ⟨h1, h2, h3, h4, h5⟩ := coprime_sums h hodd
  obtain ⟨p, q, r, s, H | H | H | H⟩ := four_split (by omega) hy (by omega) (by omega) h h1 h2 h3 h4
    h5 (w := A) (by linear_combination e)
  · obtain ⟨hx, hy', hr, hs⟩ := H
    obtain ⟨p, hp0, hx⟩ := root_pos' (by omega) hx
    obtain ⟨q, hq0, hy'⟩ := root_pos hy hy'
    obtain ⟨r, hr0, hr⟩ := root_pos (by omega) hr
    obtain ⟨s, hs0, hs⟩ := root_pos (by omega) hs
    obtain ⟨hx2, hy4, hr2, hs2⟩ := parities hodd (.inl hr) (.inl hs)
    obtain ⟨X, Y, hX, hY, e1, e2, hXY⟩ := halves hr2 hs2 h hr hs
    have hrs : s < r := by nlinarith
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero (even_of_sq hy4 (.inl hy'))
    have e3 : X * Y = 2 * w ^ 2 := by rw [hy'] at e2; linarith
    have hw : w ≠ 0 := by rintro rfl; simp at hq0
    obtain ⟨pX, pY⟩ := both_pos (by omega) (by positivity) e3
    rw [hx] at e1 hx2
    rcases prime_split Int.prime_two two_pos hXY pX pY e3 with
      ⟨u, v, rfl, rfl⟩ | ⟨v, u, rfl, rfl⟩
    · refine no_a (u := u) (v := v) ?_ (coprime_roots hXY.of_mul_right_right) hp0
        (by linear_combination e1)
      by_contra h'
      have := sq_even (a := u) (by omega)
      omega
    · refine no_a (u := u) (v := v) ?_ (coprime_roots hXY.of_mul_left_right).symm hp0
        (by linear_combination e1)
      by_contra h'
      have := sq_even (a := u) (by omega)
      omega
  · obtain ⟨hx, hy', hr, hs⟩ := H
    obtain ⟨p, hp0, hx⟩ := root_pos (by omega) hx
    obtain ⟨hx2, hy4, -, -⟩ := parities hodd (.inl hr) (.inl hs)
    have hp2 := (one_of_sq hx2 (.inl hx)).2
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero (even_of_sq hy4 (.inr hy'))
    have hy2 : y = 4 * (73 * w ^ 2) := by rw [hy']; ring
    have hw : w ≠ 0 := by rintro rfl; simp at hy2; omega
    rw [hx, hy2] at h hr hs
    obtain ⟨m, n, hn, hnm, hmn, e', hlt⟩ := descend (by norm_num) hp0 hp2 hw h hr hs
    exact next ⟨m, n, w, hw, hn, hnm, hmn, e', by omega⟩
  · obtain ⟨hx, hy', hr, hs⟩ := H
    obtain ⟨-, -, -, hs2⟩ := parities hodd (.inr hr) (.inl hs)
    have hsq : IsCoprime s q := by
      rw [hs, hy'] at h4
      exact (coprime_roots h4).symm
    obtain ⟨m, n, h6, h7, hmn, hpar⟩ := triangle (A := s) (B := q) hs2 hsq
      ⟨p, by linarith⟩
    refine no_b hmn hpar (c := r) ?_
    rw [← hr]
    have h8 : x = (m ^ 2 + n ^ 2) ^ 2 := by
      rw [show x = s ^ 2 + y by linarith, hy', h6, h7]; ring
    rw [h8, hy', h7]
    ring
  · obtain ⟨hx, hy', hr, hs⟩ := H
    obtain ⟨p, hp0, hx⟩ := root_pos (by omega) hx
    obtain ⟨q, hq0, hy'⟩ := root_pos hy hy'
    obtain ⟨hx2, hy4, -, -⟩ := parities hodd (.inl hr) (.inr hs)
    have hp2 := (one_of_sq hx2 (.inl hx)).2
    have hq2 := even_of_sq hy4 (.inl hy')
    have hpq : IsCoprime p q := by
      rw [hx, hy'] at h
      exact coprime_roots h
    have hlt : q < p := by nlinarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
    obtain ⟨m, n, h6, h7, hmn, hpar⟩ := triangle hp2 hpq ⟨r, by linarith⟩
    obtain ⟨-, -, -, -, h8⟩ := coprime_sums hpq (by omega)
    have e1 : (p + q) * (p - q) = 73 * s ^ 2 := by rw [← hs, hx, hy']; ring
    have m8 := sq_eight m
    have n8 := sq_eight n
    have hmp : 0 < (m + n) * (m - n) := by
      rw [show (m + n) * (m - n) = p by rw [h6]; ring]
      exact hp0
    have hn0 : n ≠ 0 := by rintro rfl; simp at h7; omega
    -- the four cases of sign and of place for the factor `73`
    have fin : ∀ M N f g : ℤ, 0 < M + N → 0 < M - N → N ≠ 0 → IsCoprime M N → (M + N) % 2 = 1 →
        N % 2 = 0 → (M + N) ^ 2 - 2 * N ^ 2 = g ^ 2 → (M - N) ^ 2 - 2 * N ^ 2 = 73 * f ^ 2 →
        False := by
      intro M N f g g1 g2 g3 g4 g5 g6 g7 g8
      obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero g6
      have hc : IsCoprime (M - 2 * k) k := by
        have := g4.of_mul_right_right.add_mul_right_left (-2)
        convert this using 1; ring
      exact no_f (K := M - 2 * k) (m := k) (f := f) (g := g) g2 (by linarith) (by omega)
        (by rintro rfl; simp at g3) hc
        (by linear_combination g7) (by linear_combination g8)
    have hsum : p + q = (m + n) ^ 2 - 2 * n ^ 2 := by rw [h6, h7]; ring
    have hdiff : p - q = (m - n) ^ 2 - 2 * n ^ 2 := by rw [h6, h7]; ring
    have hn2 : (p + q) % 8 = 1 → (p - q) % 8 = 1 → n % 2 = 0 := by
      intro g1 g2
      have g3 : p % 4 = 1 := by omega
      rw [h6] at g3
      clear * - g3 m8 n8 hpar
      omega
    rcases prime_split prime_73 (by norm_num) h8 (by omega) (by omega) e1 with
      ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    on_goal 1 =>
      have hn2 := hn2 (one_of_sq (by omega) (.inl ha)).1 (one_of_sq (by omega) (.inr hb)).1
    on_goal 2 =>
      have hn2 := hn2 (one_of_sq (by omega) (.inr ha)).1 (one_of_sq (by omega) (.inl hb)).1
    all_goals rcases lt_or_ge 0 (m + n) with hs1 | hs1
    · have hs2 : 0 < m - n := pos_of_mul_pos_right hmp hs1.le
      exact fin m n b a hs1 hs2 hn0 hmn hpar hn2 (by rw [← hsum, ha]) (by rw [← hdiff, hb])
    · have hs2 : m - n < 0 := by nlinarith
      exact fin (-m) (-n) b a (by
        rcases hs1.lt_or_eq with h' | h'
        · linarith
        · rw [h'] at hmp; simp at hmp) (by linarith) (neg_ne_zero.2 hn0) hmn.neg_neg (by omega)
        (by omega) (by rw [← ha, hsum]; ring) (by rw [← hb, hdiff]; ring)
    · have hs2 : 0 < m - n := pos_of_mul_pos_right hmp hs1.le
      exact fin m (-n) a b (by linarith) (by linarith) (neg_ne_zero.2 hn0) hmn.neg_right (by omega)
        (by omega) (by rw [← hb, hdiff]; ring) (by rw [← ha, hsum]; ring)
    · have hs2 : m - n < 0 := by nlinarith
      exact fin (-m) n a b (by linarith) (by
        rcases hs1.lt_or_eq with h' | h'
        · linarith
        · rw [h'] at hmp; simp at hmp) hn0 hmn.neg_left (by omega)
        hn2 (by rw [← hb, hdiff]; ring) (by rw [← ha, hsum]; ring)

set_option maxHeartbeats 1000000 in
-- six cases in one induction
/-- No solution for `146`, by descent. -/
theorem descent_146 (N : ℕ) : ∀ x y A : ℤ, x.toNat = N → A ≠ 0 → 0 < y → y < x → IsCoprime x y →
    x * y * (x ^ 2 - y ^ 2) ≠ 146 * A ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x y A hN hA hy hyx h e
  have next : ¬ ∃ m n B : ℤ, B ≠ 0 ∧ 0 < n ∧ n < m ∧ IsCoprime m n ∧
      m * n * (m ^ 2 - n ^ 2) = 146 * B ^ 2 ∧ m < x := by
    rintro ⟨m, n, B, hB, hn, hnm, hmn, e', hlt⟩
    exact ih m.toNat (by omega) m n B rfl hB hn hnm hmn e'
  by_cases hodd : (x + y) % 2 = 1
  swap
  · have hx2 : ¬ (x % 2 = 0 ∧ y % 2 = 0) := fun h' ↦ not_both h (by norm_num) h'.1 h'.2
    exact next (odd_reduction (.inr rfl) hA hy hyx (by omega) (by omega) h e)
  obtain ⟨h1, h2, h3, h4, h5⟩ := coprime_sums h hodd
  by_cases hx2 : x % 2 = 0
  · obtain ⟨z, rfl⟩ := Int.dvd_of_emod_eq_zero hx2
    obtain ⟨p, q, r, s, H⟩ := four_split (by omega) hy (by omega) (by omega) h.of_mul_left_right
      h1.of_mul_left_right h2.of_mul_left_right h3 h4 h5 (w := A) (by linarith)
    have H' : (2 * z + y) % 8 = 1 ∧ (2 * z - y) % 8 = 1 ∧ y % 8 = 1 := by
      rcases H with ⟨-, H1, H2, H3⟩ | ⟨-, H1, H2, H3⟩ | ⟨-, H1, H2, H3⟩ | ⟨-, H1, H2, H3⟩
      · exact ⟨(one_of_sq hodd (.inl H2)).1, (one_of_sq (by omega) (.inl H3)).1,
          (one_of_sq (by omega) (.inl H1)).1⟩
      · exact ⟨(one_of_sq hodd (.inl H2)).1, (one_of_sq (by omega) (.inl H3)).1,
          (one_of_sq (by omega) (.inr H1)).1⟩
      · exact ⟨(one_of_sq hodd (.inr H2)).1, (one_of_sq (by omega) (.inl H3)).1,
          (one_of_sq (by omega) (.inl H1)).1⟩
      · exact ⟨(one_of_sq hodd (.inl H2)).1, (one_of_sq (by omega) (.inr H3)).1,
          (one_of_sq (by omega) (.inl H1)).1⟩
    omega
  obtain ⟨z, rfl⟩ := Int.dvd_of_emod_eq_zero (show y % 2 = 0 by omega)
  obtain ⟨p, q, r, s, H⟩ := four_split (by omega) (by omega) (by omega) (by omega)
    h.of_mul_right_right h1 h2 h3.of_mul_left_right h4.of_mul_left_right h5 (w := A) (by linarith)
  rcases H with H | H | H | H
  · obtain ⟨hx, hz, hr, hs⟩ := H
    obtain ⟨p, hp0, hx⟩ := root_pos' (by omega) hx
    obtain ⟨r, hr0, hr⟩ := root_pos (by omega) hr
    obtain ⟨s, hs0, hs⟩ := root_pos (by omega) hs
    obtain ⟨-, hy4, hr2, hs2⟩ := parities hodd (.inl hr) (.inl hs)
    have hq2 := even_of_sq' (by omega) (.inl hz)
    obtain ⟨X, Y, hX, hY, e1, e2, hXY⟩ := halves hr2 hs2 h hr hs
    have e3 : X * Y = q ^ 2 := by linarith
    have hq : q ≠ 0 := by rintro rfl; simp at hz; omega
    have hrs : s < r := by nlinarith
    obtain ⟨pX, pY⟩ := both_pos (by omega) (by positivity) e3
    obtain ⟨u, v, rfl, rfl⟩ := sq_split hXY pX pY e3
    have huv := coprime_roots hXY
    have huv2 : (u % 2 = 1 ∧ v % 2 = 0) ∨ (v % 2 = 1 ∧ u % 2 = 0) := by
      have u8 := sq_eight u
      have v8 := sq_eight v
      rw [hX] at hr2
      clear * - hr2 u8 v8
      omega
    rcases huv2 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact no_c g1 g2 huv hp0 (by rw [e1, hx])
    · exact no_c g1 g2 huv.symm hp0 (by rw [add_comm, e1, hx])
  · obtain ⟨hx, hz, hr, hs⟩ := H
    obtain ⟨p, hp0, hx⟩ := root_pos (by omega) hx
    obtain ⟨hx2, hy4, -, -⟩ := parities hodd (.inl hr) (.inl hs)
    have hp2 := (one_of_sq hx2 (.inl hx)).2
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero (even_of_sq' (by omega) (.inr hz))
    have hy2 : 2 * z = 4 * (146 * w ^ 2) := by rw [hz]; ring
    have hw : w ≠ 0 := by rintro rfl; simp at hz; omega
    rw [hx, hy2] at h hr hs
    obtain ⟨m, n, hn, hnm, hmn, e', hlt⟩ := descend (by norm_num) hp0 hp2 hw h hr hs
    exact next ⟨m, n, w, hw, hn, hnm, hmn, e', by omega⟩
  · obtain ⟨hx, hz, hr, hs⟩ := H
    obtain ⟨p, hp0, hx⟩ := root_pos (by omega) hx
    obtain ⟨hx2, hy4, -, hs2⟩ := parities hodd (.inr hr) (.inl hs)
    have hp2 := (one_of_sq hx2 (.inl hx)).2
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero (even_of_sq' (by omega) (.inl hz))
    have hw : w ≠ 0 := by rintro rfl; simp at hz; omega
    have hc : IsCoprime p w := by
      have := h.of_mul_right_right
      rw [hx, hz] at this
      exact (coprime_roots this).of_mul_right_right
    obtain ⟨g, k, hg, hgk, e1, e2, -⟩ := two_squares hp0 hp2 (f := s) hs2 hw hc
      (by rw [← hx, ← hs, hz]; ring)
    refine no_d hg hgk (c := r) ?_
    rw [← hr, ← e1, ← e2, hx, hz]
    ring
  · obtain ⟨hx, hz, hr, hs⟩ := H
    obtain ⟨r, hr0, hr⟩ := root_pos (by omega) hr
    obtain ⟨hx2, hy4, hr2, -⟩ := parities hodd (.inl hr) (.inr hs)
    have hp2 := (one_of_sq hx2 (.inl hx)).2
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero (even_of_sq' (by omega) (.inl hz))
    have hw : w ≠ 0 := by rintro rfl; simp at hz; omega
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
    have hc : IsCoprime r w := by
      have := h3.of_mul_left_right
      rw [hr, hz] at this
      exact (coprime_roots this).symm.of_mul_right_right
    obtain ⟨g, k, hg, hgk, -, e2, e3⟩ := two_squares hr0 hr2 (f := p) hp2 hw hc
      (by rw [← hx, ← hr, hz]; ring)
    refine no_e hg hgk hs0 ?_
    rw [← hs, ← e2, ← e3, hx, hz]
    ring

theorem dvd_of_squarefree {m a F : ℤ} (hF : Squarefree F) (hm : m ≠ 0) (h : m ^ 2 ∣ a ^ 2 * F) :
    m ∣ a := by
  obtain ⟨c, b, hcb, hc, hb⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left a hm)
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = Int.gcd m a := ⟨_, rfl⟩
  rw [← hg] at hc hb
  subst hc hb
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hm
  obtain ⟨k, hk⟩ := h
  have h1 : c ^ 2 ∣ b ^ 2 * F :=
    ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hg0) (by linear_combination hk)⟩
  have h2 : c ^ 2 ∣ F := ((Int.isCoprime_iff_gcd_eq_one.2 hcb).pow).dvd_of_dvd_mul_left h1
  have h3 : IsUnit c := hF c (by rwa [← pow_two])
  exact mul_dvd_mul h3.dvd dvd_rfl

/-- `F` occurs in the form `xy(xx − yy) = A²F`, with `A` not zero. -/
def Occurs (F : ℤ) : Prop := ∃ x y A : ℤ, A ≠ 0 ∧ x * y * (x ^ 2 - y ^ 2) = A ^ 2 * F

theorem Occurs.reduced {F : ℤ} (hF : F = 73 ∨ F = 146) (h : Occurs F) : ∃ x y A : ℤ, A ≠ 0 ∧
    0 < y ∧ y < x ∧ IsCoprime x y ∧ x * y * (x ^ 2 - y ^ 2) = F * A ^ 2 := by
  obtain ⟨x, y, A, hA, e⟩ := h
  have hF0 : 0 < F := by omega
  have hx : x ≠ 0 := by
    rintro rfl
    have : 0 < A ^ 2 * F := by positivity
    simp at e
    omega
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left y hx)
  have hg : (Int.gcd x y : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  obtain ⟨g, hg'⟩ : ∃ g : ℤ, g = Int.gcd x y := ⟨_, rfl⟩
  rw [← hg'] at ha hb hg
  subst ha hb
  have e1 : A ^ 2 * F = (g ^ 2) ^ 2 * (a * b * (a ^ 2 - b ^ 2)) := by rw [← e]; ring
  have hsq : Squarefree F := by
    rcases hF with rfl | rfl
    · exact prime_73.squarefree
    · refine Int.squarefree_natAbs.1 (show Squarefree 146 from ?_)
      rw [show 146 = 2 * 73 by norm_num, Nat.squarefree_mul (by norm_num)]
      exact ⟨Nat.prime_two.squarefree, (by norm_num : Nat.Prime 73).squarefree⟩
  obtain ⟨B, rfl⟩ : g ^ 2 ∣ A := dvd_of_squarefree hsq (pow_ne_zero 2 hg) ⟨_, e1⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hA
  have e2 : a * b * (a ^ 2 - b ^ 2) = F * B ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hg)) (by linear_combination -e1)
  obtain ⟨x, y, h1, h2, h3, h4, -⟩ := normal hF0 hB (Int.isCoprime_iff_gcd_eq_one.2 hab) e2
  exact ⟨x, y, B, hB, h1, h2, h3, h4⟩

/-- **p. 251**: `73` does not occur among the numbers `F`. -/
@[euler "E806, 251"]
theorem not_73 : ¬ Occurs 73 := fun h ↦ by
  obtain ⟨x, y, A, hA, hy, hyx, hxy, e⟩ := h.reduced (.inl rfl)
  exact descent_73 _ x y A rfl hA hy hyx hxy e

/-- **p. 251**: nor does its double, `146`. -/
@[euler "E806, 251"]
theorem not_146 : ¬ Occurs 146 := fun h ↦ by
  obtain ⟨x, y, A, hA, hy, hyx, hxy, e⟩ := h.reduced (.inr rfl)
  exact descent_146 _ x y A rfl hA hy hyx hxy e

/-- **p. 251**: Euler's table, with his `x` and `y`: `6, 5, 7, 14, 22, 13, 34, 38, 23, 46, 29, 31`
occur. -/
@[euler "E806, 251"]
theorem table : Occurs 6 ∧ Occurs 5 ∧ Occurs 7 ∧ Occurs 14 ∧ Occurs 22 ∧ Occurs 13 ∧
    Occurs 34 ∧ Occurs 38 ∧ Occurs 23 ∧ Occurs 46 ∧ Occurs 29 ∧ Occurs 31 :=
  ⟨⟨2, 1, 1, by norm_num, by norm_num⟩,
    ⟨5, 4, 6, by norm_num, by norm_num⟩,
    ⟨16, 9, 60, by norm_num, by norm_num⟩,
    ⟨9, 7, 12, by norm_num, by norm_num⟩,
    ⟨50, 49, 105, by norm_num, by norm_num⟩,
    ⟨325, 36, 9690, by norm_num, by norm_num⟩,
    ⟨9, 8, 6, by norm_num, by norm_num⟩,
    ⟨1250, 289, 118575, by norm_num, by norm_num⟩,
    ⟨24336, 17689, 72306780, by norm_num, by norm_num⟩,
    ⟨121, 23, 924, by norm_num, by norm_num⟩,
    ⟨4901, 4900, 90090, by norm_num, by norm_num⟩,
    ⟨1600, 81, 103320, by norm_num, by norm_num⟩⟩

/-- **p. 251**: the conjecture holds for the odd primes below `73`: each of them, or its double,
occurs. Euler's table stops at `31`. -/
@[euler "E806, 251"]
theorem below_73 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h : p < 73) :
    Occurs p ∨ Occurs (2 * p) := by
  have h3 := hp.two_le
  have h4 : p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] := by
    interval_cases p <;> first | decide | (exact absurd rfl h2) | (exfalso; revert hp; norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
  rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨2, 1, 1, by norm_num, by norm_num⟩
  · exact .inl ⟨5, 4, 6, by norm_num, by norm_num⟩
  · exact .inl ⟨16, 9, 60, by norm_num, by norm_num⟩
  · exact .inr ⟨50, 49, 105, by norm_num, by norm_num⟩
  · exact .inl ⟨325, 36, 9690, by norm_num, by norm_num⟩
  · exact .inr ⟨9, 8, 6, by norm_num, by norm_num⟩
  · exact .inr ⟨1250, 289, 118575, by norm_num, by norm_num⟩
  · exact .inl ⟨24336, 17689, 72306780, by norm_num, by norm_num⟩
  · exact .inl ⟨4901, 4900, 90090, by norm_num, by norm_num⟩
  · exact .inl ⟨1600, 81, 103320, by norm_num, by norm_num⟩
  · exact .inl ⟨777925, 1764, 4737551070, by norm_num, by norm_num⟩
  · exact .inl ⟨25, 16, 60, by norm_num, by norm_num⟩
  · exact .inr ⟨338, 49, 4641, by norm_num, by norm_num⟩
  · exact .inr ⟨14112, 529, 3974124, by norm_num, by norm_num⟩
  · exact .inl ⟨1873180325, 1158313156, 297855654284978790, by norm_num, by norm_num⟩
  · exact .inr ⟨716311250, 19298449, 7750240619060775, by norm_num, by norm_num⟩
  · exact .inl ⟨12079525, 10227204, 9147755349330, by norm_num, by norm_num⟩
  · exact .inr ⟨2084882, 14161, 30946159797, by norm_num, by norm_num⟩
  · exact .inl ⟨3600, 121, 281820, by norm_num, by norm_num⟩

/-- **p. 251**: the conjecture is false, `73` being the first exception. -/
@[euler "E806, 251"]
theorem conjecture_false : ¬ ∀ p : ℕ, p.Prime → p ≠ 2 → Occurs p ∨ Occurs (2 * p) := fun h ↦ by
  rcases h 73 (by norm_num) (by norm_num) with h | h
  · exact not_73 h
  · exact not_146 (by norm_num at h; exact h)

end Euler.E806
