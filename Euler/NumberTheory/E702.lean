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

**The excluded numbers.** The other numbers up to `100` that § 32 excludes are rightly excluded: for
each of the 54 of them, `AA + BB` and `AA + NBB` are never both squares unless `A = 0` or `B = 0`
(`excluded_2`, …, `excluded_98`), so that of Euler's excluded numbers exactly `47`, `83` and `93`
are suitable (`omitted_suitable_iff`). The proof is one descent for every `N` (`descent_step`,
`not_suitable_of_reduces`): a solution prime to its factors gives the generators of the right
triangle `A, B` and the factorisation `(D − A)(D + A) = N·BB`, and their common factors `a, b, c, d`
satisfy `bb + Ecc = kdd`, `Fbb + cc = kaa` with `EF = N` and `k` dividing `N − 1`. For each `N`,
each of these systems is either the first one again with a smaller solution, or impossible in
numbers prime to each other, by a quadratic character modulo an odd prime (`rule_E`, …, `rule_NE`)
or by the squares modulo `16`. For the squares `4, 9, 16, 25, 36` the system that comes from `A = 0`
is avoided by passing from `A, B` to `B, A/m` when `m` divides `A` (`not_suitable_sq`). This is a
complete `2`-descent on `yy = x(x + 1)(x + N)`.

**Limits.** Nothing is left open for the excluded numbers of § 32. The numbers that the list accepts
are not all proved suitable here; only `64` and `81` are examined, and found wrongly accepted. The
identities for `47` and `83` are in the literature (E. W. Weisstein, « Concordant form »,
MathWorld).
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

/-! ### The numbers that the list omits: a descent

A solution `A, B` prime to each other, with `AA + BB = CC` and `AA + NBB = DD`, gives the
generators `p, q` of the right triangle `A, B` and the factorisation `(D − A)(D + A) = N·BB`.
Split into their common factors `a, b, c, d`, these satisfy `bb + Ecc = kdd` and
`Fbb + cc = kaa`, with `EF = N` and `k` a divisor of `N − 1` (`descent_step`). For each `N` below,
each such system either is the first one again, with a smaller `B`, or has no solution with
`a, b, c, d` prime to each other, because some prime `p` would have to divide two of them
(a quadratic residue modulo `p`, or the squares modulo `16`). This is a `2`-descent on the curve
`yy = x(x + 1)(x + N)`. -/

/-- Two coprime numbers whose product is `M·mm` are `e·rr` and `f·ss`, with `ef = M`, `rs = m`. -/
theorem split_coprime {X Y M m : ℤ} (hm : m ≠ 0) (h : IsCoprime X Y) (e : X * Y = M * m ^ 2) :
    ∃ e f r s : ℤ, X = e * r ^ 2 ∧ Y = f * s ^ 2 ∧ e * f = M ∧ r * s = m := by
  obtain ⟨g, x, s, hg, hxs, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right X hm)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hs0 : s ≠ 0 := by rintro rfl; simp at hm
  have hgY : IsCoprime (g : ℤ) Y := h.of_mul_left_right
  have e1 : x * Y = M * s ^ 2 * g := mul_left_cancel₀ hg0 (by linear_combination e)
  obtain ⟨e', rfl⟩ : (g : ℤ) ∣ x := hgY.dvd_of_dvd_mul_right ⟨M * s ^ 2, by rw [e1]; ring⟩
  have e2 : e' * Y = M * s ^ 2 := mul_left_cancel₀ hg0 (by linear_combination e1)
  have hes : IsCoprime e' (s ^ 2) :=
    ((Int.isCoprime_iff_gcd_eq_one.2 hxs).of_mul_left_right).pow_right
  obtain ⟨f, rfl⟩ : s ^ 2 ∣ Y := hes.symm.dvd_of_dvd_mul_left ⟨M, by rw [e2]; ring⟩
  exact ⟨e', f, g, s, by ring, by ring,
    mul_left_cancel₀ (pow_ne_zero 2 hs0) (by linear_combination e2), by ring⟩

/-- The heart of the descent: from `XY = N·(PQ)²` and `PP − QQ = Y − X` comes a solution of
`bb + Ecc = kdd`, `Fbb + cc = kaa`, with `EF = N`, `k` a divisor of `N − 1`, `P = ab` and
`Q = cd`. -/
theorem descent_core {N X Y P Q : ℤ} (hX : 0 < X) (hY : 0 < Y) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : IsCoprime P Q) (hXY : X * Y = N * (P * Q) ^ 2)
    (hg : ∀ g, g ∣ X → g ∣ Y → IsCoprime g (P * Q)) (hd : P ^ 2 - Q ^ 2 = Y - X) :
    ∃ E F k a b c d : ℤ, 0 < E ∧ 0 < F ∧ E * F = N ∧ 0 < k ∧ k ∣ N - 1 ∧
      b ^ 2 + E * c ^ 2 = k * d ^ 2 ∧ F * b ^ 2 + c ^ 2 = k * a ^ 2 ∧
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime a d ∧ IsCoprime b c ∧ IsCoprime b d ∧
      IsCoprime c d ∧ P = a * b ∧ Q = c * d := by
  obtain ⟨g, X, Y, hg0, hco, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX.ne')
  have hg1 : (0 : ℤ) < g := by exact_mod_cast hg0
  have hcop := hg g (dvd_mul_left _ _) (dvd_mul_left _ _)
  obtain ⟨M, rfl⟩ : (g : ℤ) ^ 2 ∣ N := (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right
    ⟨X * Y, by rw [← hXY]; ring⟩
  have hXY' : X * Y = M * (P * Q) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 hg1.ne') (by linear_combination hXY)
  obtain ⟨e, f, r, s, rfl, rfl, hef, hrs⟩ :=
    split_coprime (mul_ne_zero hP hQ) (Int.isCoprime_iff_gcd_eq_one.2 hco) hXY'
  subst hef
  have hr0 : r ≠ 0 := by rintro rfl; simp at hX
  obtain ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩ := refine_factors hr0 hrs
  have hrs' : IsCoprime (a * c) (b * d) := by
    have := (Int.isCoprime_iff_gcd_eq_one.2 hco).of_mul_left_right.of_mul_right_right
    exact (IsCoprime.pow_left_iff two_pos).1 ((IsCoprime.pow_right_iff two_pos).1 this)
  have ha : a ≠ 0 := left_ne_zero_of_mul hP
  have had : IsCoprime a d := hPQ.of_mul_left_left.of_mul_right_right
  have hbc : IsCoprime b c := hPQ.of_mul_left_right.of_mul_right_left
  obtain ⟨k, k1, k2⟩ := ratio (X := b ^ 2 + (g : ℤ) * e * c ^ 2)
    (Y := c ^ 2 + (g : ℤ) * f * b ^ 2) had ha
    (by linear_combination hd)
  have hE : 0 < (g : ℤ) * e := by
    have : 0 < e * (a * c) ^ 2 := pos_of_mul_pos_left hX hg1.le
    exact mul_pos hg1 (pos_of_mul_pos_left this (sq_nonneg _))
  have hF : 0 < (g : ℤ) * f := by
    have : 0 < f * (b * d) ^ 2 := pos_of_mul_pos_left hY hg1.le
    exact mul_pos hg1 (pos_of_mul_pos_left this (sq_nonneg _))
  have hb : b ≠ 0 := right_ne_zero_of_mul hP
  refine ⟨(g : ℤ) * e, (g : ℤ) * f, k, a, b, c, d, hE, hF, by ring, ?_, ?_,
    by linear_combination k1, by linear_combination k2, hrs'.of_mul_left_left.of_mul_right_left,
    hPQ.of_mul_left_left.of_mul_right_left, had, hbc, hPQ.of_mul_left_right.of_mul_right_right,
    hrs'.of_mul_left_right.of_mul_right_right, rfl, rfl⟩
  · have : 0 < b ^ 2 + (g : ℤ) * e * c ^ 2 := by positivity
    exact pos_of_eq this k1
  · refine dvd_of_sq hbc (a := b) (d := c) ⟨(g : ℤ) * e * a ^ 2 - d ^ 2, ?_⟩
      ⟨(g : ℤ) * f * d ^ 2 - a ^ 2, ?_⟩
    · linear_combination ((g : ℤ) * e) * k2 - k1
    · linear_combination ((g : ℤ) * f) * k1 - k2

/-- A solution can be freed from common factors without making `B` or `AB` larger. -/
theorem coprime_le {N A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (h1 : IsSquare (A ^ 2 + B ^ 2))
    (h2 : IsSquare (A ^ 2 + N * B ^ 2)) : ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧
      b.natAbs ≤ B.natAbs ∧ (a * b).natAbs ≤ (A * B).natAbs ∧ IsSquare (a ^ 2 + b ^ 2) ∧
      IsSquare (a ^ 2 + N * b ^ 2) := by
  have hg : (Int.gcd A B : ℤ) ≠ 0 := by
    exact_mod_cast fun h ↦ hA (Int.gcd_eq_zero_iff.1 h).1
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left B hA)
  set g : ℤ := (Int.gcd A B : ℤ)
  have hg' := Int.natAbs_pos.2 hg
  refine ⟨a, b, ?_, ?_, Int.isCoprime_iff_gcd_eq_one.2 hab, ?_, ?_, square_cancel hg ?_,
    square_cancel hg ?_⟩
  · rintro rfl; simp at ha; exact hA ha
  · rintro rfl; simp at hb; exact hB hb
  · rw [hb, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ hg'
  · rw [ha, hb, show a * g * (b * g) = a * b * (g * g) by ring, Int.natAbs_mul (a * b)]
    exact Nat.le_mul_of_pos_right _ (by rw [Int.natAbs_mul]; positivity)
  · convert h1 using 1; rw [ha, hb]; ring
  · convert h2 using 1; rw [ha, hb]; ring

theorem coprime_add_sub {p q : ℤ} (h : IsCoprime p q) (hpq : (p + q) % 2 = 1) :
    IsCoprime (p + q) (p - q) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨t, ht⟩ : ∃ t, p + q = 2 * t + 1 := ⟨(p + q) / 2, by omega⟩
  exact ⟨1 - t * (u + v), -(t * (u - v)), by linear_combination ht - 2 * t * huv⟩

theorem abs_lt_of_sq {A D : ℤ} (hD : 0 ≤ D) (h : A ^ 2 < D ^ 2) : -D < A ∧ A < D := by
  have := abs_lt_of_sq_lt_sq h hD
  exact ⟨by linarith [neg_abs_le A], by linarith [le_abs_self A]⟩

/-- One step of the descent: a solution prime to its factors gives a solution of the system
`bb + Ecc = kdd`, `Fbb + cc = kaa`, with `EF = N`, `k` a divisor of `N − 1`, the four numbers
prime to each other, `abcd` not larger than `B`, and `aabb − ccdd` equal to `A` or to `2A`. -/
theorem descent_step {N A B : ℤ} (hN : 0 < N) (hA : A ≠ 0) (hB : B ≠ 0) (hAB : IsCoprime A B)
    (h1 : IsSquare (A ^ 2 + B ^ 2)) (h2 : IsSquare (A ^ 2 + N * B ^ 2)) :
    ∃ E F k a b c d : ℤ, 0 < E ∧ 0 < F ∧ E * F = N ∧ 0 < k ∧ k ∣ N - 1 ∧
      b ^ 2 + E * c ^ 2 = k * d ^ 2 ∧ F * b ^ 2 + c ^ 2 = k * a ^ 2 ∧
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime a d ∧ IsCoprime b c ∧ IsCoprime b d ∧
      IsCoprime c d ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ (a * b * c * d).natAbs ≤ B.natAbs ∧
      (a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 = A ∨ 4 ∣ A ∧ a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 = 2 * A) := by
  obtain ⟨D₀, hD₀⟩ := h2
  set D := |D₀|
  have hD : A ^ 2 + N * B ^ 2 = D ^ 2 := by rw [sq_abs, hD₀]; ring
  have hNB : 0 < N * B ^ 2 := mul_pos hN (pow_pos (abs_pos.2 hB) 2 |>.trans_eq (sq_abs B))
  have hlt : -D < A ∧ A < D := abs_lt_of_sq (abs_nonneg _) (by linarith)
  by_cases hodd : A % 2 = 1
  · obtain ⟨p, q, rfl, rfl, hpq, -⟩ := triangle hodd hAB h1
    have hp : p ≠ 0 := by rintro rfl; simp at hB
    have hq : q ≠ 0 := by rintro rfl; simp at hB
    have hDo : D % 2 = 1 := by
      by_contra h'
      have := sq_even (a := D) (by omega)
      have := sq_odd hodd
      have e : D ^ 2 = (p ^ 2 - q ^ 2) ^ 2 + 4 * (N * p ^ 2 * q ^ 2) := by rw [← hD]; ring
      omega
    obtain ⟨X, hX⟩ : ∃ X, D = p ^ 2 - q ^ 2 + 2 * X := ⟨(D - (p ^ 2 - q ^ 2)) / 2, by omega⟩
    have hApq : IsCoprime (p ^ 2 - q ^ 2) (p * q) := by
      rw [mul_assoc] at hAB; exact hAB.of_mul_right_right
    obtain ⟨E, F, k, a, b, c, d, hE, hF, hEF, hk, hkN, e1, e2, hab, hac, had, hbc, hbd, hcd,
      rfl, rfl⟩ := descent_core (N := N) (X := X) (Y := X + (p ^ 2 - q ^ 2)) (by omega) (by omega)
        hp hq hpq
        (mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by rw [hX] at hD; linear_combination -hD))
        (fun g h1 h2 ↦ hApq.of_isCoprime_of_dvd_left (by simpa using dvd_sub h2 h1)) (by ring)
    refine ⟨E, F, k, a, b, c, d, hE, hF, hEF, hk, hkN, e1, e2, hab, hac, had, hbc, hbd, hcd,
      ?_, ?_, ?_, ?_, ?_, .inl (by ring)⟩
    all_goals try (rintro rfl; simp at *)
    rw [show 2 * (a * b) * (c * d) = 2 * (a * b * c * d) by ring, Int.natAbs_mul 2]
    simp only [Int.reduceAbs]
    omega
  · have hBo : B % 2 = 1 := by
      by_contra h'
      exact not_both (n := 2) hAB (by norm_num) (by omega) (by omega)
    obtain ⟨p, q, rfl, rfl, hpq, hpar⟩ := triangle hBo hAB.symm (by rwa [add_comm])
    have hP : p + q ≠ 0 := by omega
    have hQ : p - q ≠ 0 := by omega
    have h2A : IsCoprime (2 * (2 * p * q)) ((p + q) * (p - q)) := by
      rw [show (p + q) * (p - q) = p ^ 2 - q ^ 2 by ring]
      exact (coprime_of_odd hBo).symm.mul_left hAB
    obtain ⟨E, F, k, a, b, c, d, hE, hF, hEF, hk, hkN, e1, e2, hab, hac, had, hbc, hbd, hcd,
      hP', hQ'⟩ := descent_core (N := N) (X := D - 2 * p * q) (Y := D + 2 * p * q) (by omega)
        (by omega) hP hQ (coprime_add_sub hpq hpar) (by linear_combination -hD)
        (fun g h1 h2 ↦ h2A.of_isCoprime_of_dvd_left (by
          have := dvd_sub h2 h1; rwa [show D + 2 * p * q - (D - 2 * p * q) = 2 * (2 * p * q)
            by ring] at this)) (by ring)
    have h4 : 4 ∣ 2 * p * q := by
      have : p * q % 2 = 0 := by
        rcases (by omega : p % 2 = 0 ∨ q % 2 = 0) with h | h <;> simp [Int.mul_emod, h]
      exact ⟨p * q / 2, by rw [mul_assoc]; omega⟩
    refine ⟨E, F, k, a, b, c, d, hE, hF, hEF, hk, hkN, e1, e2, hab, hac, had, hbc, hbd, hcd,
      ?_, ?_, ?_, ?_, ?_, .inr ⟨h4, by
      linear_combination -(p + q + a * b) * hP' + (p - q + c * d) * hQ'⟩⟩
    all_goals try (rintro rfl; simp at hP' hQ'; omega)
    rw [show a * b * c * d = a * b * (c * d) by ring, ← hP', ← hQ',
      show (p + q) * (p - q) = p ^ 2 - q ^ 2 by ring]

/-- What the descent asks of `N`: every solution of the system `bb + Ecc = kdd`,
`Fbb + cc = kaa` that the descent can produce gives a solution with `B` smaller than `abcd`. -/
def Reduces (N : ℤ) : Prop :=
  ∀ E F k a b c d : ℤ, 0 < E → 0 < F → E * F = N → 0 < k → k ∣ N - 1 →
    b ^ 2 + E * c ^ 2 = k * d ^ 2 → F * b ^ 2 + c ^ 2 = k * a ^ 2 →
    IsCoprime a b → IsCoprime a c → IsCoprime a d → IsCoprime b c → IsCoprime b d →
    IsCoprime c d → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ B.natAbs < (a * b * c * d).natAbs ∧ IsSquare (A ^ 2 + B ^ 2) ∧
      IsSquare (A ^ 2 + N * B ^ 2)

/-- The descent: if `N` satisfies `Reduces`, then `N` is not suitable. -/
theorem not_suitable_of_reduces {N : ℤ} (hN : 0 < N) (hR : Reduces N) : ¬ Suitable N := by
  suffices H : ∀ n : ℕ, ∀ A B : ℤ, B.natAbs = n → A ≠ 0 → B ≠ 0 → IsSquare (A ^ 2 + B ^ 2) →
      IsSquare (A ^ 2 + N * B ^ 2) → False by
    rintro ⟨A, B, hA, hB, h1, h2⟩
    exact H _ A B rfl hA hB h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A₀ B₀ hn hA₀ hB₀ h1₀ h2₀
  obtain ⟨A, B, hA, hB, hAB, hle, -, h1, h2⟩ := coprime_le hA₀ hB₀ h1₀ h2₀
  obtain ⟨E, F, k, a, b, c, d, hE, hF, hEF, hk, hkN, e1, e2, hab, hac, had, hbc, hbd, hcd, ha,
    hb, hc, hd, hsz, -⟩ := descent_step hN hA hB hAB h1 h2
  obtain ⟨A', B', hA', hB', hlt', h1', h2'⟩ :=
    hR E F k a b c d hE hF hEF hk hkN e1 e2 hab hac had hbc hbd hcd ha hb hc hd
  exact ih _ (by omega) A' B' rfl hA' hB' h1' h2'

/-! ### The local obstructions -/

/-- If `s` is not a square modulo the prime `p`, and `p` divides `u(xx − syy)` but not `u`,
then `x` and `y` are not coprime. -/
theorem legendre_rule {p : ℕ} (hp : p.Prime) {s u x y m w : ℤ} (hJ : jacobiSym s p = -1)
    (h : u * (x ^ 2 - s * y ^ 2) = m * w) (hm : (p : ℤ) ∣ m) (hu : ¬ (p : ℤ) ∣ u)
    (hxy : IsCoprime x y) : False := by
  have := Fact.mk hp
  have h1 : (p : ℤ) ∣ u * (x ^ 2 - s * y ^ 2) := h ▸ hm.mul_right w
  obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJ
    ((Int.Prime.dvd_mul' hp h1).resolve_left hu)
  have := Int.isUnit_iff.1 (hxy.isUnit_of_dvd' hx hy)
  have := hp.two_le
  omega

/-- The square of an integer, modulo `16`. -/
theorem sq_sixteen (a : ℤ) : (a % 2 = 1 ∧ (a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 9)) ∨
    (a % 4 = 2 ∧ a ^ 2 % 16 = 4) ∨ (a % 4 = 0 ∧ a ^ 2 % 16 = 0) := by
  have h := Int.emod_emod_of_dvd a (by norm_num : (2 : ℤ) ∣ 16)
  have h' := Int.emod_emod_of_dvd a (by norm_num : (4 : ℤ) ∣ 16)
  have : a ^ 2 % 16 = (a % 16) ^ 2 % 16 := by simp [pow_two, Int.mul_emod]
  rw [this, ← h, ← h']
  have : 0 ≤ a % 16 := Int.emod_nonneg a (by norm_num)
  have : a % 16 < 16 := Int.emod_lt_of_pos a (by norm_num)
  interval_cases a % 16 <;> simp

theorem not_both_even {a b : ℤ} (h : IsCoprime a b) : ¬ (a % 2 = 0 ∧ b % 2 = 0) :=
  fun h' ↦ not_both h (by norm_num) h'.1 h'.2

/-- `c` is smaller than `abcd`, unless `aa = bb = dd = 1`. -/
theorem natAbs_lt {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ¬ (a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ d ^ 2 = 1)) : c.natAbs < (a * b * c * d).natAbs := by
  simp only [Int.natAbs_mul]
  have ha' := Int.natAbs_pos.2 ha
  have hb' := Int.natAbs_pos.2 hb
  have hc' := Int.natAbs_pos.2 hc
  have hd' := Int.natAbs_pos.2 hd
  by_contra h'
  apply h
  have h1 : a.natAbs * b.natAbs * d.natAbs = 1 := by
    have : a.natAbs * b.natAbs * c.natAbs * d.natAbs = (a.natAbs * b.natAbs * d.natAbs) *
      c.natAbs := by ring
    have h2 : 1 ≤ a.natAbs * b.natAbs * d.natAbs := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  simp only [mul_eq_one] at h1
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Int.natAbs_sq] <;> simp [h1]

/-- A system with `F = mm` and `k = jj` is the first one again, with `A = mb`, `B = c`. -/
theorem trivial_F {N E F k a b c d : ℤ} (m j : ℤ)
    (h : N = E * m ^ 2 ∧ F = m ^ 2 ∧ k = j ^ 2 ∧ m ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2) (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2)
    (hs : ¬ (a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ d ^ 2 = 1)) :
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ B.natAbs < (a * b * c * d).natAbs ∧ IsSquare (A ^ 2 + B ^ 2) ∧
      IsSquare (A ^ 2 + N * B ^ 2) := by
  obtain ⟨rfl, rfl, rfl, hm⟩ := h
  exact ⟨m * b, c, mul_ne_zero hm hb, hc, natAbs_lt ha hb hc hd hs,
    ⟨j * a, by linear_combination e2⟩, ⟨m * j * d, by linear_combination m ^ 2 * e1⟩⟩

/-- A system with `E = mm` and `k = jj` is the first one again, with `A = mc`, `B = b`. -/
theorem trivial_E {N E F k a b c d : ℤ} (m j : ℤ)
    (h : N = F * m ^ 2 ∧ E = m ^ 2 ∧ k = j ^ 2 ∧ m ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2) (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2)
    (hs : ¬ (d ^ 2 = 1 ∧ c ^ 2 = 1 ∧ a ^ 2 = 1)) :
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ B.natAbs < (a * b * c * d).natAbs ∧ IsSquare (A ^ 2 + B ^ 2) ∧
      IsSquare (A ^ 2 + N * B ^ 2) := by
  rw [show a * b * c * d = d * c * b * a by ring]
  exact trivial_F (E := F) (F := E) m j h hd hc hb ha (by linear_combination e2)
    (by linear_combination e1) hs

theorem divisor_of {n : ℕ} {E : ℤ} (hE : 0 < E) (h : E ∣ (n : ℤ)) (hn : n ≠ 0) :
    ∃ e ∈ n.divisors, E = e :=
  ⟨E.toNat, Nat.mem_divisors.2 ⟨by exact_mod_cast (Int.toNat_of_nonneg hE.le).symm ▸ h, hn⟩,
    (Int.toNat_of_nonneg hE.le).symm⟩

/-- Of four numbers prime to each other, at most one is even. -/
theorem parities {a b c d : ℤ} (hab : IsCoprime a b) (hac : IsCoprime a c)
    (had : IsCoprime a d) (hbc : IsCoprime b c) (hbd : IsCoprime b d) (hcd : IsCoprime c d) :
    (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1) ∨ (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧
      d % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1 ∧ d % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 1 ∧
      c % 2 = 0 ∧ d % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0) := by
  have := not_both_even hab; have := not_both_even hac; have := not_both_even had
  have := not_both_even hbc; have := not_both_even hbd; have := not_both_even hcd
  omega

theorem not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  fun h ↦ hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

section Rules

variable {P : Prop} {E F k a b c d : ℤ}

/-- `bb − kdd = −Ecc`: if `p` divides `E` and `k` is not a square modulo `p`, `p` divides `b`
and `d`. -/
theorem rule_E (p : ℕ) (h : p.Prime ∧ jacobiSym k p = -1 ∧ (p : ℤ) ∣ E)
    (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2) (hbd : IsCoprime b d) : P :=
  (legendre_rule h.1 h.2.1 (u := 1) (m := -E) (w := c ^ 2) (by linear_combination e1)
    (dvd_neg.2 h.2.2) (not_dvd_one h.1) hbd).elim

/-- `cc − kaa = −Fbb`: if `p` divides `F` and `k` is not a square modulo `p`, `p` divides `c`
and `a`. -/
theorem rule_F (p : ℕ) (h : p.Prime ∧ jacobiSym k p = -1 ∧ (p : ℤ) ∣ F)
    (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2) (hac : IsCoprime a c) : P :=
  (legendre_rule h.1 h.2.1 (u := 1) (m := -F) (w := b ^ 2) (by linear_combination e2)
    (dvd_neg.2 h.2.2) (not_dvd_one h.1) hac.symm).elim

/-- `bb + Ecc = kdd`: if `p` divides `k` and `−E` is not a square modulo `p`, `p` divides `b`
and `c`. -/
theorem rule_kE (p : ℕ) (h : p.Prime ∧ jacobiSym (-E) p = -1 ∧ (p : ℤ) ∣ k)
    (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2) (hbc : IsCoprime b c) : P :=
  (legendre_rule h.1 h.2.1 (u := 1) (m := k) (w := d ^ 2) (by linear_combination e1)
    h.2.2 (not_dvd_one h.1) hbc).elim

/-- `Fbb + cc = kaa`: if `p` divides `k` and `−F` is not a square modulo `p`, `p` divides `b`
and `c`. -/
theorem rule_kF (p : ℕ) (h : p.Prime ∧ jacobiSym (-F) p = -1 ∧ (p : ℤ) ∣ k)
    (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2) (hbc : IsCoprime b c) : P :=
  (legendre_rule h.1 h.2.1 (u := 1) (m := k) (w := a ^ 2) (by linear_combination e2)
    h.2.2 (not_dvd_one h.1) hbc.symm).elim

/-- `k(aa − Fdd) = (1 − EF)cc`: if `p` divides `EF − 1` but not `k`, and `F` is not a square
modulo `p`, then `p` divides `a` and `d`. -/
theorem rule_NF (p : ℕ) (h : p.Prime ∧ jacobiSym F p = -1 ∧ (p : ℤ) ∣ E * F - 1 ∧ ¬ (p : ℤ) ∣ k)
    (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2) (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2)
    (had : IsCoprime a d) : P :=
  (legendre_rule h.1 h.2.1 (u := k) (m := 1 - E * F) (w := c ^ 2)
    (by linear_combination F * e1 - e2) (by simpa using (dvd_neg.2 h.2.2.1)) h.2.2.2 had).elim

/-- `k(dd − Eaa) = (1 − EF)bb`: if `p` divides `EF − 1` but not `k`, and `E` is not a square
modulo `p`, then `p` divides `d` and `a`. -/
theorem rule_NE (p : ℕ) (h : p.Prime ∧ jacobiSym E p = -1 ∧ (p : ℤ) ∣ E * F - 1 ∧ ¬ (p : ℤ) ∣ k)
    (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2) (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2)
    (had : IsCoprime a d) : P :=
  (legendre_rule h.1 h.2.1 (u := k) (m := 1 - E * F) (w := b ^ 2)
    (by linear_combination E * e2 - e1) (by simpa using (dvd_neg.2 h.2.2.1)) h.2.2.2
    had.symm).elim

end Rules

/-! ### The numbers that are not squares -/

/-- The cases left by `Reduces N`: `E` and `k` are divisors of `N` and `N − 1`. -/
theorem divisor_cases {n : ℕ} {E F k : ℤ} (hn : 1 < n) (hE : 0 < E) (hEF : E * F = n)
    (hk : 0 < k) (hkN : k ∣ (n : ℤ) - 1) :
    (∃ e ∈ n.divisors, E = e) ∧ (∃ e ∈ (n - 1).divisors, k = e) ∧ F = n / E := by
  refine ⟨divisor_of hE (Dvd.intro F hEF) (by omega), divisor_of hk ?_ (by omega), ?_⟩
  · rwa [Nat.cast_sub (by omega), Nat.cast_one]
  · rw [← hEF, Int.mul_ediv_cancel_left _ hE.ne']

/-- The descent for a given `N`, with the cases `E ∣ N`, `k ∣ N − 1` laid out. -/
theorem not_suitable_of_cases {N : ℕ} (hN : 1 < N)
    (h : ∀ E ∈ N.divisors, ∀ k ∈ (N - 1).divisors, ∀ a b c d : ℤ,
      b ^ 2 + (E : ℤ) * c ^ 2 = k * d ^ 2 → ((N / E : ℕ) : ℤ) * b ^ 2 + c ^ 2 = k * a ^ 2 →
      IsCoprime a b → IsCoprime a c → IsCoprime a d → IsCoprime b c → IsCoprime b d →
      IsCoprime c d → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → 0 < b ^ 2 → 0 < c ^ 2 →
      ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ B.natAbs < (a * b * c * d).natAbs ∧
        IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2)) :
    ¬ Suitable N := by
  refine not_suitable_of_reduces (by positivity) fun E F k a b c d hE _ hEF hk hkN e1 e2 hab hac
    had hbc hbd hcd ha hb hc hd ↦ ?_
  obtain ⟨⟨e, he, rfl⟩, ⟨k, hk', rfl⟩, rfl⟩ := divisor_cases hN hE hEF hk hkN
  exact h e he k hk' a b c d e1 (by rwa [Int.natCast_div]) hab hac had hbc hbd hcd ha hb hc hd
    (by positivity) (by positivity)

/-- **p. 91, § 32**: `2` is rightly excluded. -/
theorem excluded_2 : ¬ Suitable 2 := by
  refine not_suitable_of_cases (N := 2) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `3` is rightly excluded. -/
theorem excluded_3 : ¬ Suitable 3 := by
  refine not_suitable_of_cases (N := 3) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `5` is rightly excluded. -/
theorem excluded_5 : ¬ Suitable 5 := by
  refine not_suitable_of_cases (N := 5) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `6` is rightly excluded. -/
theorem excluded_6 : ¬ Suitable 6 := by
  refine not_suitable_of_cases (N := 6) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `8` is rightly excluded. -/
theorem excluded_8 : ¬ Suitable 8 := by
  refine not_suitable_of_cases (N := 8) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 7 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `12` is rightly excluded. -/
theorem excluded_12 : ¬ Suitable 12 := by
  refine not_suitable_of_cases (N := 12) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 11 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `13` is rightly excluded. -/
theorem excluded_13 : ¬ Suitable 13 := by
  refine not_suitable_of_cases (N := 13) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 13 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 13 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `14` is rightly excluded. -/
theorem excluded_14 : ¬ Suitable 14 := by
  refine not_suitable_of_cases (N := 14) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_NF 13 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `15` is rightly excluded. -/
theorem excluded_15 : ¬ Suitable 15 := by
  refine not_suitable_of_cases (N := 15) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_NF 7 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `18` is rightly excluded. -/
theorem excluded_18 : ¬ Suitable 18 := by
  refine not_suitable_of_cases (N := 18) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_NF 17 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 3 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 3 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `19` is rightly excluded. -/
theorem excluded_19 : ¬ Suitable 19 := by
  refine not_suitable_of_cases (N := 19) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 19 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 19 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `21` is rightly excluded. -/
theorem excluded_21 : ¬ Suitable 21 := by
  refine not_suitable_of_cases (N := 21) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `26` is rightly excluded. -/
theorem excluded_26 : ¬ Suitable 26 := by
  refine not_suitable_of_cases (N := 26) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 13 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 5 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 13 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 5 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `28` is rightly excluded. -/
theorem excluded_28 : ¬ Suitable 28 := by
  refine not_suitable_of_cases (N := 28) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `29` is rightly excluded. -/
theorem excluded_29 : ¬ Suitable 29 := by
  refine not_suitable_of_cases (N := 29) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 7 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 29 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 29 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `32` is rightly excluded. -/
theorem excluded_32 : ¬ Suitable 32 := by
  refine not_suitable_of_cases (N := 32) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 31 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `33` is rightly excluded. -/
theorem excluded_33 : ¬ Suitable 33 := by
  refine not_suitable_of_cases (N := 33) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 4 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 4 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `35` is rightly excluded. -/
theorem excluded_35 : ¬ Suitable 35 := by
  refine not_suitable_of_cases (N := 35) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_NF 17 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `37` is rightly excluded. -/
theorem excluded_37 : ¬ Suitable 37 := by
  refine not_suitable_of_cases (N := 37) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 37 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 37 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `38` is rightly excluded. -/
theorem excluded_38 : ¬ Suitable 38 := by
  refine not_suitable_of_cases (N := 38) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 19 ?_ e2 hac; · norm_num)
  | (refine rule_NF 37 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 19 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `39` is rightly excluded. -/
theorem excluded_39 : ¬ Suitable 39 := by
  refine not_suitable_of_cases (N := 39) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 13 ?_ e2 hac; · norm_num)
  | (refine rule_NF 19 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 13 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `40` is rightly excluded. -/
theorem excluded_40 : ¬ Suitable 40 := by
  refine not_suitable_of_cases (N := 40) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_kE 13 ?_ e1 hbc; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `43` is rightly excluded. -/
theorem excluded_43 : ¬ Suitable 43 := by
  refine not_suitable_of_cases (N := 43) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_kE 7 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 43 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 43 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `44` is rightly excluded. -/
theorem excluded_44 : ¬ Suitable 44 := by
  refine not_suitable_of_cases (N := 44) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 11 ?_ e2 hac; · norm_num)
  | (refine rule_E 11 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 43 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `46` is rightly excluded. -/
theorem excluded_46 : ¬ Suitable 46 := by
  refine not_suitable_of_cases (N := 46) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 23 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 23 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `48` is rightly excluded. -/
theorem excluded_48 : ¬ Suitable 48 := by
  refine not_suitable_of_cases (N := 48) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `51` is rightly excluded. -/
theorem excluded_51 : ¬ Suitable 51 := by
  refine not_suitable_of_cases (N := 51) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 17 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 5 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 17 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 5 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `54` is rightly excluded. -/
theorem excluded_54 : ¬ Suitable 54 := by
  refine not_suitable_of_cases (N := 54) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 53 ?_ e1 e2 had; · norm_num)
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 3 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 3 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `55` is rightly excluded. -/
theorem excluded_55 : ¬ Suitable 55 := by
  refine not_suitable_of_cases (N := 55) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine rule_F 11 ?_ e2 hac; · norm_num)
  | (refine rule_E 11 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `56` is rightly excluded. -/
theorem excluded_56 : ¬ Suitable 56 := by
  refine not_suitable_of_cases (N := 56) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_kE 11 ?_ e1 hbc; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `62` is rightly excluded. -/
theorem excluded_62 : ¬ Suitable 62 := by
  refine not_suitable_of_cases (N := 62) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 31 ?_ e2 hac; · norm_num)
  | (refine rule_NF 61 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 31 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `63` is rightly excluded. -/
theorem excluded_63 : ¬ Suitable 63 := by
  refine not_suitable_of_cases (N := 63) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 31 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 3 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 3 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `65` is rightly excluded. -/
theorem excluded_65 : ¬ Suitable 65 := by
  refine not_suitable_of_cases (N := 65) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 4 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 8 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 4 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 8 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `66` is rightly excluded. -/
theorem excluded_66 : ¬ Suitable 66 := by
  refine not_suitable_of_cases (N := 66) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 11 ?_ e2 hac; · norm_num)
  | (refine rule_NF 13 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 11 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `67` is rightly excluded. -/
theorem excluded_67 : ¬ Suitable 67 := by
  refine not_suitable_of_cases (N := 67) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_kE 11 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 67 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 67 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `69` is rightly excluded. -/
theorem excluded_69 : ¬ Suitable 69 := by
  refine not_suitable_of_cases (N := 69) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 17 ?_ e1 e2 had; · norm_num)
  | (refine rule_kE 17 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 23 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 23 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `70` is rightly excluded. -/
theorem excluded_70 : ¬ Suitable 70 := by
  refine not_suitable_of_cases (N := 70) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_NF 23 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `73` is rightly excluded. -/
theorem excluded_73 : ¬ Suitable 73 := by
  refine not_suitable_of_cases (N := 73) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `75` is rightly excluded. -/
theorem excluded_75 : ¬ Suitable 75 := by
  refine not_suitable_of_cases (N := 75) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_NF 37 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 5 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 5 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `78` is rightly excluded. -/
theorem excluded_78 : ¬ Suitable 78 := by
  refine not_suitable_of_cases (N := 78) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_kE 7 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 11 ?_ e1 e2 had; · norm_num)
  | (refine rule_NF 7 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 13 ?_ e2 hac; · norm_num)
  | (refine rule_E 13 ?_ e1 hbd; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `80` is rightly excluded. -/
theorem excluded_80 : ¬ Suitable 80 := by
  refine not_suitable_of_cases (N := 80) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 79 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `84` is rightly excluded. -/
theorem excluded_84 : ¬ Suitable 84 := by
  refine not_suitable_of_cases (N := 84) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 83 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `87` is rightly excluded. -/
theorem excluded_87 : ¬ Suitable 87 := by
  refine not_suitable_of_cases (N := 87) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 29 ?_ e2 hac; · norm_num)
  | (refine rule_NF 43 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 29 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `88` is rightly excluded. -/
theorem excluded_88 : ¬ Suitable 88 := by
  refine not_suitable_of_cases (N := 88) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_F 11 ?_ e2 hac; · norm_num)
  | (refine rule_NF 29 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 11 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `89` is rightly excluded. -/
theorem excluded_89 : ¬ Suitable 89 := by
  refine not_suitable_of_cases (N := 89) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 11 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 2 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `91` is rightly excluded. -/
theorem excluded_91 : ¬ Suitable 91 := by
  refine not_suitable_of_cases (N := 91) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_F 13 ?_ e2 hac; · norm_num)
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine rule_E 13 ?_ e1 hbd; · norm_num)

/-- **p. 91, § 32**: `95` is rightly excluded. -/
theorem excluded_95 : ¬ Suitable 95 := by
  refine not_suitable_of_cases (N := 95) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine rule_F 19 ?_ e2 hac; · norm_num)
  | (refine rule_NF 47 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 19 ?_ e1 hbd; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `96` is rightly excluded. -/
theorem excluded_96 : ¬ Suitable 96 := by
  refine not_suitable_of_cases (N := 96) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_kE 19 ?_ e1 hbc; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 4 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 2 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])

/-- **p. 91, § 32**: `98` is rightly excluded. -/
theorem excluded_98 : ¬ Suitable 98 := by
  refine not_suitable_of_cases (N := 98) (by norm_num) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd _ _ <;> first
  | (refine rule_E 7 ?_ e1 hbd; · norm_num)
  | (refine rule_F 7 ?_ e2 hac; · norm_num)
  | (refine rule_NF 97 ?_ e1 e2 had; · norm_num)
  | (refine trivial_E 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 7 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_E 7 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])
  | (refine trivial_F 1 1 ?_ ha hb hc hd e1 e2 ?_ <;> [(· norm_num); (· omega)])


/-! ### The squares that the list omits

For `N = mm` the system `bb + mcc = (m + 1)dd`, `mbb + cc = (m + 1)aa` has the solution
`a = b = c = d = 1`, which comes from `A = 0`. The descent reaches it only when `m` divides
`aabb − ccdd`, which is `A` or `2A`, and so only when `m` divides `A`; then `B, A/m` is a solution
with a smaller product `AB`, and the descent goes on with that. -/

/-- What the descent asks of a square `N = mm`: as `Reduces`, but only for systems with
`aabb − ccdd` not divisible by `m`, and with `AB` smaller than `abcd`. -/
def ReducesSq (N m : ℤ) : Prop :=
  ∀ E F k a b c d : ℤ, 0 < E → 0 < F → E * F = N → 0 < k → k ∣ N - 1 →
    b ^ 2 + E * c ^ 2 = k * d ^ 2 → F * b ^ 2 + c ^ 2 = k * a ^ 2 →
    IsCoprime a b → IsCoprime a c → IsCoprime a d → IsCoprime b c → IsCoprime b d →
    IsCoprime c d → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → ¬ m ∣ a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 →
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ (A * B).natAbs < (a * b * c * d).natAbs ∧
      IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2)

/-- The descent for a square `N = mm`. When `m` divides `A`, the solution `A, B` gives the
solution `B, A/m`; otherwise the descent goes on as for the other numbers. -/
theorem not_suitable_sq {m : ℤ} (hm : 1 < m) (h4 : ∀ A : ℤ, 4 ∣ A → m ∣ 2 * A → m ∣ A)
    (hR : ReducesSq (m ^ 2) m) : ¬ Suitable (m ^ 2) := by
  suffices H : ∀ n : ℕ, ∀ A B : ℤ, (A * B).natAbs = n → A ≠ 0 → B ≠ 0 →
      IsSquare (A ^ 2 + B ^ 2) → IsSquare (A ^ 2 + m ^ 2 * B ^ 2) → False by
    rintro ⟨A, B, hA, hB, h1, h2⟩
    exact H _ A B rfl hA hB h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A₀ B₀ hn hA₀ hB₀ h1₀ h2₀
  obtain ⟨A, B, hA, hB, hAB, -, hle, h1, h2⟩ := coprime_le hA₀ hB₀ h1₀ h2₀
  by_cases hmA : m ∣ A
  · obtain ⟨A₁, rfl⟩ := hmA
    have hA₁ : A₁ ≠ 0 := right_ne_zero_of_mul hA
    refine ih _ ?_ B A₁ rfl hB hA₁ (square_cancel (g := m) (by positivity) ?_)
      (by convert h1 using 1; ring)
    · rw [← hn]
      refine lt_of_lt_of_le ?_ hle
      rw [show m * A₁ * B = m * (B * A₁) by ring, Int.natAbs_mul m]
      have : 0 < (B * A₁).natAbs := Int.natAbs_pos.2 (mul_ne_zero hB hA₁)
      have : 1 < m.natAbs := by omega
      nlinarith
    · convert h2 using 1; ring
  obtain ⟨E, F, k, a, b, c, d, hE, hF, hEF, hk, hkN, e1, e2, hab, hac, had, hbc, hbd, hcd, ha,
    hb, hc, hd, hsz, hA'⟩ := descent_step (by positivity) hA hB hAB h1 h2
  obtain ⟨A', B', hA', hB', hlt', h1', h2'⟩ :=
    hR E F k a b c d hE hF hEF hk hkN e1 e2 hab hac had hbc hbd hcd ha hb hc hd (by
      rcases hA' with h | ⟨h4A, h⟩ <;> rw [h]
      · exact hmA
      · exact fun h ↦ hmA (h4 A h4A h))
  refine ih _ ?_ A' B' rfl hA' hB' h1' h2'
  have : B.natAbs ≤ (A * B).natAbs := by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hA)
  omega

/-- In the system `bb + mcc = (m + 1)dd`, `mbb + cc = (m + 1)aa`, `m` divides `aabb − ccdd`. -/
theorem rule_sq {P : Prop} {m k a b c d : ℤ} (h : k = m + 1)
    (e1 : b ^ 2 + m * c ^ 2 = k * d ^ 2) (e2 : m * b ^ 2 + c ^ 2 = k * a ^ 2)
    (hm : ¬ m ∣ a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2) : P :=
  (hm ⟨b ^ 2 * d ^ 2 - a ^ 2 * c ^ 2, by subst h; linear_combination a ^ 2 * e1 - d ^ 2 * e2⟩).elim

/-- A system with `F = mm` and `k = 1` is the first one again, with `A = mb`, `B = c`, and
`AB` smaller than `abcd`. -/
theorem trivial_F_sq {N E F k a b c d : ℤ} (m : ℤ) (h : N = E * m ^ 2 ∧ F = m ^ 2 ∧ k = 1 ∧ m ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2)
    (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2) :
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ (A * B).natAbs < (a * b * c * d).natAbs ∧
      IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2) := by
  obtain ⟨rfl, rfl, rfl, hm⟩ := h
  have hma : m.natAbs < a.natAbs := by
    rw [Int.natAbs_lt_iff_sq_lt]
    have : 0 < c ^ 2 := by positivity
    have : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb; omega
    nlinarith
  refine ⟨m * b, c, mul_ne_zero hm hb, hc, ?_, ⟨a, by linear_combination e2⟩,
    ⟨m * d, by linear_combination m ^ 2 * e1⟩⟩
  simp only [Int.natAbs_mul]
  have := Int.natAbs_pos.2 hb
  have := Int.natAbs_pos.2 hc
  have := Int.natAbs_pos.2 hd
  have : m.natAbs * b.natAbs * c.natAbs < a.natAbs * b.natAbs * c.natAbs :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hma (by omega)) (by omega)
  exact this.trans_le (Nat.le_mul_of_pos_right _ (by omega))

/-- A system with `E = mm` and `k = 1` is the first one again, with `A = mc`, `B = b`. -/
theorem trivial_E_sq {N E F k a b c d : ℤ} (m : ℤ) (h : N = F * m ^ 2 ∧ E = m ^ 2 ∧ k = 1 ∧ m ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (e1 : b ^ 2 + E * c ^ 2 = k * d ^ 2)
    (e2 : F * b ^ 2 + c ^ 2 = k * a ^ 2) :
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ (A * B).natAbs < (a * b * c * d).natAbs ∧
      IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2) := by
  rw [show a * b * c * d = d * c * b * a by ring]
  exact trivial_F_sq (E := F) (F := E) (k := k) (a := d) (b := c) (c := b) (d := a) m h hc hb ha
    (by linear_combination e2) (by linear_combination e1)

/-- The descent for a square `N = mm`, with the cases `E ∣ N`, `k ∣ N − 1` laid out. -/
theorem not_suitable_sq_of_cases {N : ℕ} (m : ℤ) (hN : (N : ℤ) = m ^ 2) (hm : 1 < m)
    (h4 : ∀ A : ℤ, 4 ∣ A → m ∣ 2 * A → m ∣ A)
    (h : ∀ E ∈ N.divisors, ∀ k ∈ (N - 1).divisors, ∀ a b c d : ℤ,
      b ^ 2 + (E : ℤ) * c ^ 2 = k * d ^ 2 → ((N / E : ℕ) : ℤ) * b ^ 2 + c ^ 2 = k * a ^ 2 →
      IsCoprime a b → IsCoprime a c → IsCoprime a d → IsCoprime b c → IsCoprime b d →
      IsCoprime c d → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → ¬ m ∣ a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 →
      ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ (A * B).natAbs < (a * b * c * d).natAbs ∧
        IsSquare (A ^ 2 + B ^ 2) ∧ IsSquare (A ^ 2 + N * B ^ 2)) :
    ¬ Suitable N := by
  have hN1 : 1 < N := by
    have : (1 : ℤ) < N := by rw [hN]; nlinarith
    exact_mod_cast this
  rw [hN]
  refine not_suitable_sq hm h4 fun E F k a b c d hE _ hEF hk hkN e1 e2 hab hac had hbc hbd hcd
    ha hb hc hd hm' ↦ ?_
  rw [← hN] at hEF hkN ⊢
  obtain ⟨⟨e, he, rfl⟩, ⟨k, hk', rfl⟩, rfl⟩ := divisor_cases hN1 hE hEF hk hkN
  exact h e he k hk' a b c d e1 (by rwa [Int.natCast_div]) hab hac had hbc hbd hcd ha hb hc hd hm'

/-- **p. 91, § 32**: `4` is rightly excluded. -/
theorem excluded_4 : ¬ Suitable 4 := by
  refine not_suitable_sq_of_cases (N := 4) 2 (by norm_num) (by norm_num) (by omega) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd hm' <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine trivial_F_sq 2 ?_ hb hc hd e1 e2; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_sq ?_ e1 e2 hm'; · norm_num)
  | (refine trivial_F_sq 1 ?_ hb hc hd e1 e2; · norm_num)

/-- **p. 91, § 32**: `9` is rightly excluded. -/
theorem excluded_9 : ¬ Suitable 9 := by
  refine not_suitable_sq_of_cases (N := 9) 3 (by norm_num) (by norm_num) (by omega) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd hm' <;> first
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine trivial_F_sq 3 ?_ hb hc hd e1 e2; · norm_num)
  | (refine rule_sq ?_ e1 e2 hm'; · norm_num)
  | (refine trivial_F_sq 1 ?_ hb hc hd e1 e2; · norm_num)
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `16` is rightly excluded. -/
theorem excluded_16 : ¬ Suitable 16 := by
  refine not_suitable_sq_of_cases (N := 16) 4 (by norm_num) (by norm_num) (by omega) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd hm' <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_kE 5 ?_ e1 hbc; · norm_num)
  | (refine trivial_F_sq 4 ?_ hb hc hd e1 e2; · norm_num)
  | (refine trivial_F_sq 2 ?_ hb hc hd e1 e2; · norm_num)
  | (refine rule_sq ?_ e1 e2 hm'; · norm_num)
  | (refine trivial_F_sq 1 ?_ hb hc hd e1 e2; · norm_num)
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `25` is rightly excluded. -/
theorem excluded_25 : ¬ Suitable 25 := by
  refine not_suitable_sq_of_cases (N := 25) 5 (by norm_num) (by norm_num) (by omega) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd hm' <;> first
  | (refine rule_kE 3 ?_ e1 hbc; · norm_num)
  | (refine rule_NF 3 ?_ e1 e2 had; · norm_num)
  | (refine rule_E 5 ?_ e1 hbd; · norm_num)
  | (refine rule_F 5 ?_ e2 hac; · norm_num)
  | (refine trivial_F_sq 5 ?_ hb hc hd e1 e2; · norm_num)
  | (refine rule_sq ?_ e1 e2 hm'; · norm_num)
  | (refine trivial_F_sq 1 ?_ hb hc hd e1 e2; · norm_num)
  | (rcases parities hab hac had hbc hbd hcd with h | h | h | h | h <;>
      have := sq_sixteen a <;> have := sq_sixteen b <;> have := sq_sixteen c <;>
      have := sq_sixteen d <;> omega)

/-- **p. 91, § 32**: `36` is rightly excluded. -/
theorem excluded_36 : ¬ Suitable 36 := by
  refine not_suitable_sq_of_cases (N := 36) 6 (by norm_num) (by norm_num) (by omega) ?_
  simp only [Nat.divisors_ofNat, Nat.reduceSub, Nat.reduceDiv, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat, Nat.cast_one]
  and_intros <;> intro a b c d e1 e2 hab hac had hbc hbd hcd ha hb hc hd hm' <;> first
  | (refine rule_E 3 ?_ e1 hbd; · norm_num)
  | (refine rule_NF 5 ?_ e1 e2 had; · norm_num)
  | (refine rule_F 3 ?_ e2 hac; · norm_num)
  | (refine rule_kE 7 ?_ e1 hbc; · norm_num)
  | (refine trivial_F_sq 6 ?_ hb hc hd e1 e2; · norm_num)
  | (refine trivial_F_sq 3 ?_ hb hc hd e1 e2; · norm_num)
  | (refine rule_NF 7 ?_ e1 e2 had; · norm_num)
  | (refine rule_sq ?_ e1 e2 hm'; · norm_num)
  | (refine trivial_F_sq 2 ?_ hb hc hd e1 e2; · norm_num)
  | (refine trivial_F_sq 1 ?_ hb hc hd e1 e2; · norm_num)


/-! ### The list of § 32 -/

/-- The numbers up to `100` that § 32 puts among the excluded ones. -/
def omitted : Finset ℤ :=
  {2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 18, 19, 21, 25, 26, 28, 29, 32, 33, 35, 36, 37, 38, 39,
  40, 43, 44, 46, 47, 48, 51, 54, 55, 56, 62, 63, 65, 66, 67, 69, 70, 73, 75, 78, 80, 83, 84, 87,
  88, 89, 91, 93, 95, 96, 98}

/-- **p. 91, § 32**: of the numbers up to `100` that Euler excludes, `47`, `83` and `93` are
suitable, and all the others are rightly excluded: for them `AA + BB` and `AA + NBB` are never both
squares, unless `A = 0` or `B = 0`. -/
@[euler "E702, 91"]
theorem omitted_suitable_iff : ∀ N ∈ omitted, Suitable N ↔ N = 47 ∨ N = 83 ∨ N = 93 := by
  simp only [omitted, Finset.mem_insert, Finset.mem_singleton]
  rintro N (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals norm_num
  exacts [excluded_2, excluded_3, excluded_4, excluded_5, excluded_6, excluded_8, excluded_9,
    excluded_12, excluded_13, excluded_14, excluded_15, excluded_16, excluded_18, excluded_19,
    excluded_21, excluded_25, excluded_26, excluded_28, excluded_29, excluded_32, excluded_33,
    excluded_35, excluded_36, excluded_37, excluded_38, excluded_39, excluded_40, excluded_43,
    excluded_44, excluded_46, forty_seven, excluded_48, excluded_51, excluded_54, excluded_55,
    excluded_56, excluded_62, excluded_63, excluded_65, excluded_66, excluded_67, excluded_69,
    excluded_70, excluded_73, excluded_75, excluded_78, excluded_80, eighty_three, excluded_84,
    excluded_87, excluded_88, excluded_89, excluded_91, ninety_three, excluded_95, excluded_96,
    excluded_98]

end Euler.E702
