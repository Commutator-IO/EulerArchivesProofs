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
# Euler, E702: A² + B² and A² + NB² both squares (§§ 2, 21 and 32, pp. 78, 87 and 91)

Leonhard Euler, « De novo genere quaestionum arithmeticarum pro quibus solvendis certa methodus
adhuc desideratur », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 11 (1798),
pp. 78–93.

**What the pages state.** The numbers `N` for which `AA + BB` and `AA + NBB` can both be squares,
with neither `A` nor `B` zero. § 32 lists those up to `100` and says that the others « exclusi sunt
putandi », are to be thought excluded; among these are `47`, `83` and `93`.

**What this file proves.** The three numbers `47`, `83` and `93` belong to the list
(`forty_seven`, `eighty_three`, `ninety_three`). The numbers `64` and `81`, which the list has, do
not belong to it (`sixty_four`, `eighty_one`): Euler's formulas give only `A = 0` for them
(`trivial_64_81`). The proof is a descent, after the manner of Fermat: a solution prime to its
factors gives two right triangles with a common leg, and their generators a smaller solution.

**Limits.** That the other numbers up to `100` which the list omits are rightly omitted is not
proved here. The identities for `47` and `83` are in the literature (E. W. Weisstein, « Concordant
form », MathWorld).
-/

namespace Euler.E702

/-- `N` is suitable: `AA + BB` and `AA + NBB` are both squares, with `A` and `B` not zero. -/
def Suitable (N : ℤ) : Prop :=
  ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2)

/-- **p. 91, § 32**: `47` is missing from Euler's list. -/
@[euler "E702, 91"]
theorem forty_seven : Suitable 47 :=
  ⟨14663, 111384, by norm_num, by norm_num, ⟨112345, by norm_num⟩, ⟨763751, by norm_num⟩⟩

/-- **p. 91, § 32**: `83` is missing from Euler's list. -/
@[euler "E702, 91"]
theorem eighty_three : Suitable 83 :=
  ⟨2873161, 2401080, by norm_num, by norm_num, ⟨3744361, by norm_num⟩, ⟨22062761, by norm_num⟩⟩

/-- **p. 91, § 32**: `93` is missing from Euler's list. -/
@[euler "E702, 91"]
theorem ninety_three : Suitable 93 :=
  ⟨37961, 3120, by norm_num, by norm_num, ⟨38089, by norm_num⟩, ⟨48439, by norm_num⟩⟩

/-! ### The numbers `64` and `81` -/

theorem sq_odd {a : ℤ} (h : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  obtain h | h | h | h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]

theorem sq_even {a : ℤ} (h : a % 2 = 0) : a ^ 2 % 4 = 0 := by
  obtain h | h : a % 4 = 0 ∨ a % 4 = 2 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]

theorem sq_three {a : ℤ} (h : a % 3 ≠ 0) : a ^ 2 % 3 = 1 := by
  obtain h | h : a % 3 = 1 ∨ a % 3 = 2 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]

theorem sq_seven (a : ℤ) : (a % 7 = 0 ∧ a ^ 2 % 7 = 0) ∨ a ^ 2 % 7 = 1 ∨ a ^ 2 % 7 = 2 ∨
    a ^ 2 % 7 = 4 := by
  obtain h | h | h | h | h | h | h : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨
    a % 7 = 5 ∨ a % 7 = 6 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]

theorem not_both {a b n : ℤ} (h : IsCoprime a b) (hn : 1 < n) (ha : a % n = 0) (hb : b % n = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.1 this with h | h <;> omega

theorem coprime_of_odd {a : ℤ} (h : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩

theorem coprime_eight {a : ℤ} (h : a % 2 = 1) : IsCoprime 8 a := by
  have := (coprime_of_odd h).symm.pow_left (m := 3)
  norm_num at this
  exact this

theorem coprime_three {a : ℤ} (h : a % 3 ≠ 0) : IsCoprime a 3 := by
  obtain h | h : a % 3 = 1 ∨ a % 3 = 2 := by omega
  · exact ⟨1, -(a / 3), by omega⟩
  · exact ⟨-1, a / 3 + 1, by omega⟩

/-- The legs of a primitive right triangle in whole numbers, the first one odd. -/
theorem triangle {A B : ℤ} (hA : A % 2 = 1) (h : IsCoprime A B) (hs : IsSquare (A ^ 2 + B ^ 2)) :
    ∃ p q : ℤ, A = p ^ 2 - q ^ 2 ∧ B = 2 * p * q ∧ IsCoprime p q ∧ (p + q) % 2 = 1 := by
  obtain ⟨C, hC⟩ := hs
  have h0 : C ≠ 0 := by
    rintro rfl
    have := sq_odd hA
    have : A ^ 2 = 0 := by nlinarith [sq_nonneg B, sq_nonneg A]
    omega
  have ht : PythagoreanTriple A B |C| := by
    rw [PythagoreanTriple, abs_mul_abs_self]
    linear_combination hC
  obtain ⟨p, q, h1, h2, -, h3, h4, -⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.1 h) hA (abs_pos.2 h0)
  exact ⟨p, q, h1, h2, Int.isCoprime_iff_gcd_eq_one.2 h3, by omega⟩

/-- Two factorisations of one number have a common refinement. -/
theorem refine_factors {p q r s : ℤ} (hr : r ≠ 0) (h : r * s = p * q) :
    ∃ a b c d : ℤ, p = a * b ∧ q = c * d ∧ r = a * c ∧ s = b * d := by
  obtain ⟨a, c, ⟨b, hb⟩, ⟨d, hd⟩, hac⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro s h)
  refine ⟨a, b, c, d, hb, hd, hac, mul_left_cancel₀ hr ?_⟩
  rw [h, hb, hd, hac]
  ring

theorem ratio {b c X Y : ℤ} (h : IsCoprime b c) (hb : b ≠ 0) (e : b ^ 2 * X = c ^ 2 * Y) :
    ∃ k, X = c ^ 2 * k ∧ Y = b ^ 2 * k := by
  obtain ⟨k, hk⟩ := (h.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left (Dvd.intro X e)
  refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hb) ?_, hk⟩
  rw [e, hk]
  ring

theorem dvd_of_sq {k N a d : ℤ} (h : IsCoprime a d) (h1 : k ∣ N * a ^ 2) (h2 : k ∣ N * d ^ 2) :
    k ∣ N := by
  obtain ⟨u, v, e⟩ := h.pow (m := 2) (n := 2)
  have := dvd_add (h1.mul_left u) (h2.mul_left v)
  rwa [show u * (N * a ^ 2) + v * (N * d ^ 2) = N by linear_combination N * e] at this

/-- The step common to the two parts of the descent for `64`. -/
theorem step_64 {a b c d : ℤ} (hbc : IsCoprime b c) (had : IsCoprime a d) (hb : b ≠ 0)
    (e : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (64 * a ^ 2 + d ^ 2)) :
    d ^ 2 + a ^ 2 = c ^ 2 ∧ d ^ 2 + 64 * a ^ 2 = b ^ 2 := by
  obtain ⟨k, h1, h2⟩ := ratio hbc hb e
  have hk : k ∣ 63 := dvd_of_sq had ⟨b ^ 2 - c ^ 2, by linear_combination h2 - h1⟩
    ⟨64 * c ^ 2 - b ^ 2, by linear_combination 64 * h1 - h2⟩
  have hpos : 0 < k := by
    by_contra! h
    have h3 : a ^ 2 + d ^ 2 ≤ 0 := by rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg d]
    exact not_both (n := 2) had (by norm_num) (by simp [ha]) (by simp [hd])
  have h3 : k % 3 ≠ 0 := by
    intro h
    obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero h
    have h4 : (a ^ 2 + d ^ 2) % 3 = 0 := by
      rw [h1]; exact Int.emod_eq_zero_of_dvd ⟨c ^ 2 * m, by ring⟩
    refine not_both (n := 3) had (by norm_num) ?_ ?_ <;> by_contra h5
    · have := sq_three h5
      by_cases h6 : d % 3 = 0
      · have : d ^ 2 % 3 = 0 := by simp [pow_two, Int.mul_emod, h6]
        omega
      · have := sq_three h6; omega
    · have := sq_three h5
      by_cases h6 : a % 3 = 0
      · have : a ^ 2 % 3 = 0 := by simp [pow_two, Int.mul_emod, h6]
        omega
      · have := sq_three h6; omega
  have h7 : k % 7 ≠ 0 := by
    intro h
    obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero h
    have h4 : (a ^ 2 + d ^ 2) % 7 = 0 := by
      rw [h1]; exact Int.emod_eq_zero_of_dvd ⟨c ^ 2 * m, by ring⟩
    have ha := sq_seven a
    have hd := sq_seven d
    exact not_both (n := 7) had (by norm_num) (by omega) (by omega)
  have hle := Int.le_of_dvd (by norm_num) hk
  obtain rfl : k = 1 := by
    obtain ⟨m, hm⟩ := hk
    interval_cases k <;> omega
  exact ⟨by linear_combination h1, by linear_combination h2⟩

theorem abs_lt_of_factor {a m : ℤ} (h : 2 * (a * m) ≠ 0) : a.natAbs < (2 * (a * m)).natAbs := by
  have hm : m.natAbs ≠ 0 := by
    intro h0; apply h; rw [Int.natAbs_eq_zero.1 h0]; ring
  have ha : a.natAbs ≠ 0 := by
    intro h0; apply h; rw [Int.natAbs_eq_zero.1 h0]; ring
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have : a.natAbs * 1 ≤ a.natAbs * m.natAbs := Nat.mul_le_mul_left _ (by omega)
  simp only [Int.reduceAbs]
  omega

/-- The descent for `64`, `A` odd. -/
theorem descent_64 (n : ℕ) : ∀ A B : ℤ, B.natAbs = n → B ≠ 0 → A % 2 = 1 → IsCoprime A B →
    IsSquare (A ^ 2 + B ^ 2) → ¬ IsSquare (A ^ 2 + 64 * B ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hB hA hAB h1 h2
  obtain ⟨p, q, hp, hq, hpq, hpar⟩ := triangle hA hAB h1
  have h8 : IsCoprime A (8 * B) :=
    (coprime_eight hA).symm.mul_right hAB
  obtain ⟨r, s, hr, hs, hrs, hpar'⟩ := triangle hA h8 (by convert h2 using 1; ring)
  have e : r * s = 8 * (p * q) := by linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hB (by linarith)
  obtain h | h : r % 2 = 0 ∨ s % 2 = 0 := by omega
  · have hd : (8 : ℤ) ∣ r := (coprime_eight (a := s) (by omega)).dvd_of_dvd_mul_right ⟨_, e⟩
    obtain ⟨r, rfl⟩ := hd
    obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
      refine_factors (r := r) (s := s) (p := p) (q := q) (by rintro rfl; simp at hr0) (by linarith)
    have hb : b ≠ 0 := by rintro rfl; exact hB (by rw [hq]; ring)
    have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_right_left
    have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right
    obtain ⟨e1, e2⟩ := step_64 hbc had hb (by linear_combination hr - hp)
    have hB' : B = 2 * (a * (b * (c * d))) := by rw [hq]; ring
    refine ih a.natAbs ?_ d a rfl ?_ ?_ had.symm ⟨c, by rw [e1]; ring⟩ ⟨b, by rw [e2]; ring⟩
    · rw [← hn, hB']; exact abs_lt_of_factor (hB' ▸ hB)
    · rintro rfl; exact hB (by rw [hq]; ring)
    · by_contra h'
      have : d % 2 = 0 := by omega
      have : b * d % 2 = 0 := by simp [Int.mul_emod, this]
      omega
  · have hd : (8 : ℤ) ∣ s := (coprime_eight (a := r) (by omega)).dvd_of_dvd_mul_left ⟨_, e⟩
    obtain ⟨s, rfl⟩ := hd
    obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
      refine_factors (r := r) (s := s) (p := p) (q := q) hr0 (by linarith)
    have hc : c ≠ 0 := by rintro rfl; exact hB (by rw [hq]; ring)
    have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_right_left
    have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right
    obtain ⟨e1, e2⟩ := step_64 hbc.symm had.symm hc (by linear_combination hp - hr)
    have hB' : B = 2 * (d * (a * (b * c))) := by rw [hq]; ring
    refine ih d.natAbs ?_ a d rfl ?_ ?_ had ⟨b, by rw [e1]; ring⟩ ⟨c, by rw [e2]; ring⟩
    · rw [← hn, hB']; exact abs_lt_of_factor (hB' ▸ hB)
    · rintro rfl; exact hB (by rw [hq]; ring)
    · by_contra h'
      have : a % 2 = 0 := by omega
      have : a * c % 2 = 0 := by simp [Int.mul_emod, this]
      omega

/-- A square factor can be taken out of a square. -/
theorem square_cancel {g x : ℤ} (hg : g ≠ 0) (h : IsSquare (g ^ 2 * x)) : IsSquare x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨m, rfl⟩ : g ∣ c := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨x, by rw [hc]; ring⟩
  exact ⟨m, mul_left_cancel₀ (pow_ne_zero 2 hg) (by rw [hc]; ring)⟩

/-- A solution can be freed from common factors. -/
theorem Suitable.coprime {N : ℤ} (h : Suitable N) : ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ IsCoprime A B ∧
    IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2) := by
  obtain ⟨A, B, hA, hB, h1, h2⟩ := h
  have hg : (Int.gcd A B : ℤ) ≠ 0 := by
    exact_mod_cast fun h ↦ hA (Int.gcd_eq_zero_iff.1 h).1
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left B hA)
  set g : ℤ := (Int.gcd A B : ℤ)
  refine ⟨a, b, ?_, ?_, Int.isCoprime_iff_gcd_eq_one.2 hab, square_cancel hg ?_,
    square_cancel hg ?_⟩
  · rintro rfl; simp at ha; exact hA ha
  · rintro rfl; simp at hb; exact hB hb
  · convert h1 using 1; rw [ha, hb]; ring
  · convert h2 using 1; rw [ha, hb]; ring

/-- The square of an integer, modulo `8`. -/
theorem sq_eight (a : ℤ) : (a % 2 = 1 ∧ a ^ 2 % 8 = 1) ∨ (a % 4 = 2 ∧ a ^ 2 % 8 = 4) ∨
    (a % 4 = 0 ∧ a ^ 2 % 8 = 0) := by
  obtain h | h | h | h | h | h | h | h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
    a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  all_goals simp [pow_two, Int.mul_emod, h]
  all_goals omega

/-- **p. 91, § 32**: `64` does not belong to the list: `AA + BB` and `AA + 64BB` are never both
squares, unless `A = 0` or `B = 0`. -/
@[euler "E702, 91"]
theorem sixty_four : ¬ Suitable 64 := by
  intro h
  obtain ⟨A, B, hA, hB, hAB, h1, h2⟩ := h.coprime
  by_cases hodd : A % 2 = 1
  · exact descent_64 _ A B rfl hB hodd hAB h1 h2
  have hBo : B % 2 = 1 := by
    by_contra h'
    exact not_both (n := 2) hAB (by norm_num) (by omega) (by omega)
  have hA4 : A % 4 = 0 := by
    obtain ⟨c, hc⟩ := h1
    have := sq_eight A; have := sq_eight B; have := sq_eight c
    rw [← pow_two] at hc
    omega
  obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero hA4
  have h3 : IsSquare (a ^ 2 + 4 * B ^ 2) :=
    square_cancel (g := 4) (by norm_num) (by convert h2 using 1; ring)
  have ha : a % 2 = 0 := by
    obtain ⟨c, hc⟩ := h3
    have := sq_eight a; have := sq_eight B; have := sq_eight c
    rw [← pow_two] at hc
    omega
  obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  refine descent_64 _ B a rfl (by rintro rfl; simp at hA) hBo ?_ ?_ ?_
  · exact hAB.symm.of_mul_right_right.of_mul_right_right
  · exact square_cancel (g := 2) (by norm_num) (by convert h3 using 1; ring)
  · convert h1 using 1; ring

theorem one_even {a b c d : ℤ} (h : (a * b + c * d) % 2 = 1) :
    a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 ∨ d % 2 = 0 := by
  by_contra! h'
  have ha : a % 2 = 1 := by omega
  have hb : b % 2 = 1 := by omega
  have hc : c % 2 = 1 := by omega
  have hd : d % 2 = 1 := by omega
  simp [Int.add_emod, Int.mul_emod, ha, hb, hc, hd] at h

/-- The square of an integer, modulo `3`. -/
theorem sq_three' (a : ℤ) : (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 ≠ 0 ∧ a ^ 2 % 3 = 1) := by
  by_cases h : a % 3 = 0
  · exact .inl ⟨h, by simp [pow_two, Int.mul_emod, h]⟩
  · exact .inr ⟨h, sq_three h⟩

theorem pos_of_eq {x c k : ℤ} (hx : 0 < x) (h : x = c ^ 2 * k) : 0 < k :=
  pos_of_mul_pos_right (h ▸ hx) (sq_nonneg c)

/-- The divisors `k` of `80` that a sum `x` of squares of the form `cck`, not divisible by `3`,
leaves possible. -/
theorem quotients {k c x : ℤ} (hk : k ∣ 80) (hx : 0 < x) (h : x = c ^ 2 * k) (h3 : x % 3 = 1) :
    k = 1 ∨ k = 4 ∨ k = 10 ∨ k = 16 ∨ k = 40 := by
  have hpos := pos_of_eq hx h
  have hle := Int.le_of_dvd (by norm_num) hk
  have hk3 : k % 3 = 1 := by
    rw [h, Int.mul_emod] at h3
    rcases sq_three' c with ⟨-, hc⟩ | ⟨-, hc⟩
    · simp [hc] at h3
    · simpa [hc] using h3
  obtain ⟨m, hm⟩ := hk
  interval_cases k <;> omega

/-- The step for `81`: the quotient `k` divides `80`, and only `1` is left. -/
theorem step_81 {a b c d : ℤ} (hbc : IsCoprime b c) (had : IsCoprime a d) (hb : b ≠ 0)
    (hd : d % 3 ≠ 0) (hpar : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 ∨ d % 2 = 0)
    (e : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (81 * a ^ 2 + d ^ 2)) :
    d ^ 2 + a ^ 2 = c ^ 2 ∧ d ^ 2 + 81 * a ^ 2 = b ^ 2 := by
  obtain ⟨k, h1, h2⟩ := ratio hbc hb e
  have hk : k ∣ 80 := dvd_of_sq had ⟨b ^ 2 - c ^ 2, by linear_combination h2 - h1⟩
    ⟨81 * c ^ 2 - b ^ 2, by linear_combination 81 * h1 - h2⟩
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hk5 := quotients hk (by positivity) h2 (by have := sq_three hd; have := sq_three' a; omega)
  have h2' : ¬ (a % 2 = 0 ∧ d % 2 = 0) := fun h ↦ not_both had (by norm_num) h.1 h.2
  have := sq_eight a; have := sq_eight b; have := sq_eight c; have := sq_eight d
  obtain rfl : k = 1 := by
    rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨by linear_combination h1, by linear_combination h2⟩

theorem no_ratio_27 {a b c d k : ℤ} (hbc : IsCoprime b c) (had : IsCoprime a d)
    (hd : d % 3 ≠ 0) (hpar : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 ∨ d % 2 = 0)
    (h1 : 27 * a ^ 2 + d ^ 2 = c ^ 2 * k) (h2 : a ^ 2 + 3 * d ^ 2 = b ^ 2 * k) : False := by
  have hk : k ∣ 80 := dvd_of_sq had ⟨3 * c ^ 2 - b ^ 2, by linear_combination 3 * h1 - h2⟩
    ⟨27 * b ^ 2 - c ^ 2, by linear_combination 27 * h2 - h1⟩
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hk5 := quotients hk (by positivity) h1 (by have := sq_three hd; have := sq_three' a; omega)
  have h2' : ¬ (a % 2 = 0 ∧ d % 2 = 0) := fun h ↦ not_both had (by norm_num) h.1 h.2
  have h3' : ¬ (b % 2 = 0 ∧ c % 2 = 0) := fun h ↦ not_both hbc (by norm_num) h.1 h.2
  clear hbc had hd hk hd0
  have hb := sq_eight b
  have hc := sq_eight c
  rcases sq_eight a with ha | ha | ha <;> rcases sq_eight d with hd | hd | hd
  all_goals try (refine absurd (And.intro ?_ ?_) h2' <;> omega)
  all_goals rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> omega

theorem not_three_dvd_mul {a b : ℤ} (h : a * b % 3 ≠ 0) : a % 3 ≠ 0 ∧ b % 3 ≠ 0 :=
  ⟨fun h1 ↦ h (by simp [Int.mul_emod, h1]), fun h1 ↦ h (by simp [Int.mul_emod, h1])⟩

/-- `uu + 9vv` and `9uu + vv` are not both squares, `u` even. -/
theorem not_nine_even {u v : ℤ} (huv : IsCoprime u v) (hu : u % 2 = 0) (hu3 : u % 3 ≠ 0)
    (hv3 : v % 3 ≠ 0) (h1 : IsSquare (9 * u ^ 2 + v ^ 2)) (h2 : IsSquare (u ^ 2 + 9 * v ^ 2)) :
    False := by
  have hv : v % 2 = 1 := by
    by_contra h
    exact not_both huv (n := 2) (by norm_num) hu (by omega)
  obtain ⟨p, q, hp, hq, hpq, hpar⟩ := triangle hv ((coprime_three hv3).mul_right huv.symm)
    (by convert h1 using 1; ring)
  obtain ⟨r, s, hr, hs, -, -⟩ := triangle (A := 3 * v) (B := u) (by omega)
    ((coprime_three hu3).symm.mul_left huv.symm) (by convert h2 using 1; ring)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hs; simp [hs] at hu3
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; simp [hs] at hu3
  have e : p * q = 3 * (r * s) := by linarith
  rcases Int.prime_three.dvd_mul.1 (Dvd.intro _ e.symm) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
      refine_factors (r := r) (s := s) (p := p) (q := q) hr0 (by linarith)
    have h3 := not_three_dvd_mul (a := c) (b := d) fun h ↦
      not_both hpq (n := 3) (by norm_num) (by omega) h
    have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_left_right.of_mul_right_left
    have had : IsCoprime a d := hpq.of_mul_left_right.of_mul_left_left.of_mul_right_right
    obtain ⟨k, k1, k2⟩ := ratio (X := 27 * a ^ 2 + d ^ 2) (Y := a ^ 2 + 3 * d ^ 2) hbc
      (left_ne_zero_of_mul hs0) (by linear_combination hr - 3 * hp)
    exact no_ratio_27 hbc had h3.2 (one_even (by omega)) k1 k2
  · obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
      refine_factors (r := r) (s := s) (p := p) (q := q) hr0 (by linarith)
    have h3 := not_three_dvd_mul (a := a) (b := b) fun h ↦
      not_both hpq (n := 3) (by norm_num) h (by omega)
    have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_right_right.of_mul_right_left
    have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right.of_mul_right_right
    obtain ⟨k, k1, k2⟩ := ratio (X := 27 * d ^ 2 + a ^ 2) (Y := d ^ 2 + 3 * a ^ 2) hbc.symm
      (right_ne_zero_of_mul hr0) (by linear_combination 3 * hp - hr)
    have := one_even (a := a) (b := b) (c := c) (d := d) (by omega)
    exact no_ratio_27 hbc.symm had.symm h3.1 (by omega) k1 k2

theorem not_nine {u v : ℤ} (huv : IsCoprime u v) (hu3 : u % 3 ≠ 0) (hv3 : v % 3 ≠ 0)
    (h1 : IsSquare (9 * u ^ 2 + v ^ 2)) (h2 : IsSquare (u ^ 2 + 9 * v ^ 2)) : False := by
  obtain h | h : u % 2 = 0 ∨ v % 2 = 0 := by
    obtain ⟨c, hc⟩ := h1
    have := sq_eight u; have := sq_eight v; have := sq_eight c
    rw [← pow_two] at hc
    omega
  · exact not_nine_even huv h hu3 hv3 h1 h2
  · exact not_nine_even huv.symm h hv3 hu3 (by rwa [add_comm]) (by rwa [add_comm])

/-- For `81`, with `A` even and prime to `3`. -/
theorem even_81 {A B : ℤ} (hA : A % 2 = 0) (hA3 : A % 3 ≠ 0) (hAB : IsCoprime A B)
    (h1 : IsSquare (A ^ 2 + B ^ 2)) (h2 : IsSquare (A ^ 2 + 81 * B ^ 2)) : False := by
  have hB : B % 2 = 1 := by
    by_contra h
    exact not_both hAB (n := 2) (by norm_num) hA (by omega)
  obtain ⟨p, q, hp, hq, hpq, hpar⟩ := triangle hB hAB.symm (by rwa [add_comm])
  have h9 : IsCoprime (9 * B) A := by
    have := (coprime_three hA3).symm
    exact (show (9 : ℤ) = 3 * 3 by norm_num) ▸ (this.mul_left this).mul_left hAB.symm
  obtain ⟨r, s, hr, hs, -, -⟩ := triangle (by omega) h9 (by convert h2 using 1; ring)
  have h3 : (p * q) % 3 ≠ 0 := by
    intro h; have : A = 2 * (p * q) := by rw [hq]; ring
    omega
  have hr0 : r ≠ 0 := by rintro rfl; simp at hs; simp [hs] at hA3
  obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
    refine_factors (r := r) (s := s) (p := p) (q := q) hr0 (by linarith)
  obtain ⟨h4, h5⟩ := not_three_dvd_mul h3
  obtain ⟨ha, hb⟩ := not_three_dvd_mul h4
  obtain ⟨hc, hd⟩ := not_three_dvd_mul h5
  have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_right_left
  have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hr0
  obtain ⟨k, k1, k2⟩ := ratio (X := 9 * a ^ 2 + d ^ 2) (Y := a ^ 2 + 9 * d ^ 2) hbc
    (by rintro rfl; simp at hb) (by linear_combination hr - 9 * hp)
  have hk : k ∣ 80 := dvd_of_sq had ⟨9 * c ^ 2 - b ^ 2, by linear_combination 9 * k1 - k2⟩
    ⟨9 * b ^ 2 - c ^ 2, by linear_combination 9 * k2 - k1⟩
  have hk5 := quotients hk (by positivity) k1 (by have := sq_three hd; have := sq_three' a; omega)
  have h2' : ¬ (a % 2 = 0 ∧ d % 2 = 0) := fun h ↦ not_both had (by norm_num) h.1 h.2
  have := one_even hpar
  have := sq_eight a; have := sq_eight b; have := sq_eight c; have := sq_eight d
  obtain rfl : k = 1 := by
    rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> omega
  exact not_nine had ha hd ⟨c, by rw [k1]; ring⟩ ⟨b, by rw [k2]; ring⟩

/-- The descent for `81`, `A` prime to `3`. -/
theorem descent_81 (n : ℕ) : ∀ A B : ℤ, B.natAbs = n → B ≠ 0 → A % 3 ≠ 0 → IsCoprime A B →
    IsSquare (A ^ 2 + B ^ 2) → ¬ IsSquare (A ^ 2 + 81 * B ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hB hA3 hAB h1 h2
  by_cases hA : A % 2 = 0
  · exact even_81 hA hA3 hAB h1 h2
  replace hA : A % 2 = 1 := by omega
  obtain ⟨p, q, hp, hq, hpq, hpar⟩ := triangle hA hAB h1
  have h3 := coprime_three hA3
  have h9 : IsCoprime A (9 * B) :=
    (show (9 : ℤ) = 3 * 3 by norm_num) ▸ (h3.mul_right h3).mul_right hAB
  obtain ⟨r, s, hr, hs, hrs, -⟩ := triangle hA h9 (by convert h2 using 1; ring)
  have e : r * s = 9 * (p * q) := by linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hB (by linarith)
  have hrs3 : ¬ (r % 3 = 0 ∧ s % 3 = 0) := fun h ↦ not_both hrs (by norm_num) h.1 h.2
  by_cases h : s % 3 = 0
  · have hr3 : r % 3 ≠ 0 := by omega
    have h4 := (coprime_three hr3).symm
    have hd : (9 : ℤ) ∣ s := ((show (9 : ℤ) = 3 * 3 by norm_num) ▸ h4.mul_left h4 :
      IsCoprime (9 : ℤ) r).dvd_of_dvd_mul_left ⟨_, e⟩
    obtain ⟨s, rfl⟩ := hd
    obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
      refine_factors (r := r) (s := s) (p := p) (q := q) hr0 (by linarith)
    have hc : c ≠ 0 := by rintro rfl; exact hB (by rw [hq]; ring)
    have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_right_left
    have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right
    have ha3 := (not_three_dvd_mul hr3).1
    have := one_even hpar
    obtain ⟨e1, e2⟩ := step_81 hbc.symm had.symm hc ha3 (by omega) (by linear_combination hp - hr)
    have hB' : B = 2 * (d * (a * (b * c))) := by rw [hq]; ring
    refine ih d.natAbs ?_ a d rfl ?_ ha3 had ⟨b, by rw [e1]; ring⟩ ⟨c, by rw [e2]; ring⟩
    · rw [← hn, hB']; exact abs_lt_of_factor (hB' ▸ hB)
    · rintro rfl; exact hB (by rw [hq]; ring)
  · have h4 := (coprime_three h).symm
    have hd : (9 : ℤ) ∣ r := ((show (9 : ℤ) = 3 * 3 by norm_num) ▸ h4.mul_left h4 :
      IsCoprime (9 : ℤ) s).dvd_of_dvd_mul_right ⟨_, e⟩
    obtain ⟨r, rfl⟩ := hd
    obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ :=
      refine_factors (r := r) (s := s) (p := p) (q := q) (by rintro rfl; simp at hr0) (by linarith)
    have hb : b ≠ 0 := by rintro rfl; exact hB (by rw [hq]; ring)
    have hbc : IsCoprime b c := hpq.of_mul_left_right.of_mul_right_left
    have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right
    have hd3 := (not_three_dvd_mul h).2
    obtain ⟨e1, e2⟩ := step_81 hbc had hb hd3 (one_even hpar) (by linear_combination hr - hp)
    have hB' : B = 2 * (a * (b * (c * d))) := by rw [hq]; ring
    refine ih a.natAbs ?_ d a rfl ?_ hd3 had.symm ⟨c, by rw [e1]; ring⟩ ⟨b, by rw [e2]; ring⟩
    · rw [← hn, hB']; exact abs_lt_of_factor (hB' ▸ hB)
    · rintro rfl; exact hB (by rw [hq]; ring)

/-- **p. 91, § 32**: `81` does not belong to the list: `AA + BB` and `AA + 81BB` are never both
squares, unless `A = 0` or `B = 0`. -/
@[euler "E702, 91"]
theorem eighty_one : ¬ Suitable 81 := by
  intro h
  obtain ⟨A, B, hA, hB, hAB, h1, h2⟩ := h.coprime
  by_cases h3 : A % 3 = 0
  swap
  · exact descent_81 _ A B rfl hB h3 hAB h1 h2
  have hB3 : B % 3 ≠ 0 := fun h ↦ not_both hAB (by norm_num) h3 h
  obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero h3
  have h4 : IsSquare (a ^ 2 + 9 * B ^ 2) :=
    square_cancel (g := 3) (by norm_num) (by convert h2 using 1; ring)
  by_cases h5 : a % 3 = 0
  swap
  · exact not_nine hAB.of_mul_left_right h5 hB3 (by convert h1 using 1; ring) h4
  obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero h5
  refine descent_81 _ B a rfl (by rintro rfl; simp at hA) hB3
    hAB.symm.of_mul_right_right.of_mul_right_right ?_ ?_
  · exact square_cancel (g := 3) (by norm_num) (by convert h4 using 1; ring)
  · convert h1 using 1; ring

/-- **p. 87, § 21**: `64 = 2·6² − 8` and `81 = 2·6² + 9`. Both are squares, and for a square
`N = nn` there is always the solution `A = 0`, `B = 1`, which Euler excludes. -/
@[euler "E702, 87"]
theorem trivial_64_81 : (64 : ℤ) = 2 * 6 ^ 2 - 8 ∧ (81 : ℤ) = 2 * 6 ^ 2 + 9 ∧
    ∀ n : ℤ, IsSquare ((0 : ℤ) ^ 2 + 1 ^ 2) ∧ IsSquare ((0 : ℤ) ^ 2 + n ^ 2 * 1 ^ 2) :=
  ⟨by norm_num, by norm_num, fun n ↦ ⟨⟨1, by norm_num⟩, ⟨n, by ring⟩⟩⟩

end Euler.E702
