/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E683
import Euler.Attr

@[expose] public section

/-!
# Euler, E683: the exponents of `x² + 7 = 2^m` are numerators of convergents of `π/Φ`

Leonhard Euler, « De singulari genere quaestionum Diophantearum et methodo maxime recondita eas
resolvendi », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 9 (1795), pp. 3–18. The
companion of `Euler/NumberTheory/E683.lean`, whose `powPair` gives Euler's `A`, `B`.

**What the pages state.** Page 8 (§ 8): `B` is small when `λΦ` is close to a multiple `iπ` of
`π`, so `λ/i` is close to `π/Φ`; all the cases with `B = 1` « must surely be found » (« certe
reperiri debere ») among the convergents of the continued fraction of `π/Φ`, `λ` the numerator,
`i` the denominator. Pages 12–14 (§§ 14–17) apply this to `N = 2`, `n = 7`, `a = b = ½`,
`tang Φ = √7`, where `B = ±½` gives `2^(λ+2) = x² + 7`.

**What this file proves.** With `Φ = arctan √7`, `ζ = √−7` and `α = (1 + ζ)/2`, so that
`(1 + ζ)^λ = 2^λ α^λ` and `powPair 7 1 1 λ` is `2^λ` times Euler's `(A_λ, B_λ)`:
* (Proposition 1, `sq_add_seven_eq_two_pow`) if `x² + 7 = 2^m`, then `m ≥ 3` and
  `(x + ζ)/2 = ±α^(m−2)` or `±ᾱ^(m−2)`, written on the integers as
  `2^(m−3) x = ε A`, `2^(m−3) = εδ B` with `(A, B) = powPair 7 1 1 (m − 2)` and `ε, δ = ±1`;
  hence `B_(m−2) = ±½`, that is `2 |B| = 2^(m−2)`. The proof is an elementary descent (divide by
  `α` or by `ᾱ` according to `x mod 4`), with the invariant that `2A_μ`, `2B_μ` are odd and
  congruent mod `4` (`powPair_seven_two_adic`); it does not use that `ℤ[α]` is principal.
* (Proposition 2, `exists_convergent_eq`) if `λ ≥ 7` and `B_λ = ±½`, and `i` is the integer
  nearest to `λΦ/π`, then `λ/i` is a convergent of `π/Φ`, with numerator `λ` and denominator `i`
  (Legendre's criterion, `Real.exists_rat_eq_convergent`). Hence
  `exists_convergent_of_sq_add_seven`: if `x² + 7 = 2^m` with `m ≥ 9`, then `m − 2` is the
  numerator of a convergent of `π/Φ`. The proof follows the note: `sin² θ = 7/2^(λ+2)` for
  `θ = λΦ − iπ` (from the polar form, `powPair_seven_polar`), Jordan's inequality
  `|θ| ≤ (π/2)|sin θ|`, the inequality `7(λ + 3/2)² < 2^(λ+2)` for `λ ≥ 7` (with `Φ > π/3`,
  `seven_mul_sq_lt_two_pow`), and `gcd(λ, i) = 1` because `|2B_μ| ≥ 1` for every `μ ≥ 1`.

**Where they differ.**
* Euler's claim of § 8 is a general expectation; it is proved here only for `N = 2`, `n = 7`
  and `B = ±½`, and only for `λ ≥ 7`. The smaller exponents `λ = 1, 2, 3, 5` are the numerators
  of `1/0, 2/1, 3/1, 5/2`, which would need the first quotients of `π/Φ`; they are not proved.
* Left out: the converse of Proposition 1 (`B_λ = ±½` gives the solution `x = |2A_λ|`); the
  inequality `(a_(k+1) + 2) q_k > 2^(p_k/2 + 2) Φ/(π√7)` on the next partial quotient, which is
  the modern form of Euler's argument of § 17; and the completeness of the list of solutions
  (the Ramanujan–Nagell theorem), which Euler's argument does not prove; it is
  `two_pow_eq_sq_add_seven_iff` in `Euler.NumberTheory.E683`, taken from lean-pool.
-/

namespace Euler.E683

open Real

theorem powPair_succ (n a b : ℤ) (k : ℕ) :
    powPair n a b (k + 1) = ((powPair n a b k).1 * a - n * (powPair n a b k).2 * b,
      (powPair n a b k).1 * b + (powPair n a b k).2 * a) :=
  rfl

/-! ### `2A_μ` and `2B_μ` are odd -/

/-- `powPair 7 1 1 (k + 1) = 2^k (a, b)` with `a`, `b` odd and `a ≡ b (mod 4)`: Euler's `2A`,
`2B` (`a = b = ½`) are odd for every exponent `≥ 1`. -/
theorem powPair_seven_two_adic (k : ℕ) :
    ∃ a b : ℤ, (powPair 7 1 1 (k + 1)).1 = 2 ^ k * a ∧ (powPair 7 1 1 (k + 1)).2 = 2 ^ k * b ∧
      a % 2 = 1 ∧ (a - b) % 4 = 0 := by
  induction k with
  | zero => exact ⟨1, 1, by decide +kernel, by decide +kernel, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨a, b, hA, hB, ha, hab⟩ := ih
    obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hab
    refine ⟨2 * w - 3 * b, b + 2 * w, ?_, ?_, by omega, by omega⟩
    · rw [powPair_succ]
      dsimp only
      rw [hA, hB]
      linear_combination (2 : ℤ) ^ k * hw
    · rw [powPair_succ]
      dsimp only
      rw [hA, hB]
      linear_combination (2 : ℤ) ^ k * hw

/-- `|2B_(k+1)| ≥ 1`, on the scale of `powPair`: `4^k ≤ B²`. -/
theorem four_pow_le_sq (k : ℕ) : (4 : ℤ) ^ k ≤ (powPair 7 1 1 (k + 1)).2 ^ 2 := by
  obtain ⟨a, b, -, hB, ha, hab⟩ := powPair_seven_two_adic k
  have hb1 : 1 ≤ b ^ 2 := by
    rcases (by omega : 1 ≤ b ∨ b ≤ -1) with h | h <;> nlinarith
  have h4 : ((2 : ℤ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hB, mul_pow, h4]
  exact le_mul_of_one_le_right (by positivity) hb1

/-! ### Proposition 1: `(x + √−7)/2 = ±α^(m−2)` or `±ᾱ^(m−2)` -/

theorem odd_of_sq_add {u v P : ℤ} (hv : v % 2 = 1) (h : u ^ 2 + 7 * v ^ 2 = 2 * P) :
    u % 2 = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, v = 2 * s + 1 := ⟨v / 2, by omega⟩
  by_contra hu
  obtain ⟨a, rfl⟩ : ∃ a, u = 2 * a := ⟨u / 2, by omega⟩
  have e : 2 * (2 * a ^ 2 + 14 * s ^ 2 + 14 * s + 3) + 1 = 2 * P := by linear_combination h
  generalize 2 * a ^ 2 + 14 * s ^ 2 + 14 * s + 3 = X at e
  omega

/-- The descent: if `u² + 7v² = 2^(k+3)` with `v` odd, then `(u + v√−7)/2` is `±α^(k+1)` or
`±ᾱ^(k+1)`, that is `2^k u = εA`, `2^k v = εδB` with `(A, B) = powPair 7 1 1 (k + 1)`. -/
theorem descent (k : ℕ) : ∀ u v : ℤ, v % 2 = 1 → u ^ 2 + 7 * v ^ 2 = 2 ^ (k + 3) →
    ∃ ε δ : ℤ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
      2 ^ k * u = ε * (powPair 7 1 1 (k + 1)).1 ∧
      2 ^ k * v = ε * δ * (powPair 7 1 1 (k + 1)).2 := by
  induction k with
  | zero =>
    intro u v hv h
    have h1 : (powPair 7 1 1 (0 + 1)).1 = 1 ∧ (powPair 7 1 1 (0 + 1)).2 = 1 := by
      decide +kernel
    norm_num at h
    have hv1 : v = 1 ∨ v = -1 := by
      have : v ≤ 1 := by nlinarith [sq_nonneg u]
      have : -1 ≤ v := by nlinarith [sq_nonneg u]
      omega
    have hu2 : u ^ 2 = 1 := by rcases hv1 with rfl | rfl <;> linarith
    have hu : u = 1 ∨ u = -1 := by
      have : (u - 1) * (u + 1) = 0 := by linear_combination hu2
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    refine ⟨u, u * v, hu, ?_, ?_, ?_⟩
    · rcases hu with rfl | rfl <;> rcases hv1 with rfl | rfl <;> norm_num
    · rw [h1.1]; ring
    · rw [h1.2]; linear_combination (-v) * hu2
  | succ k ih =>
    intro u v hv h
    obtain ⟨a, b, hA, hB, -, hab⟩ := powPair_seven_two_adic k
    -- the case `u ≡ v (mod 4)`: `(u + v√−7)/2 = α · (u' + v'√−7)/2`
    have key : ∀ u v : ℤ, v % 2 = 1 → u ^ 2 + 7 * v ^ 2 = 2 ^ (k + 1 + 3) → (u - v) % 4 = 0 →
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 2 ^ (k + 1) * u = ε * (powPair 7 1 1 (k + 1 + 1)).1 ∧
          2 ^ (k + 1) * v = ε * (powPair 7 1 1 (k + 1 + 1)).2 := by
      intro u v hv h h4
      obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h4
      have e8 : 8 * (v ^ 2 + v * w + 2 * w ^ 2) = 8 * 2 ^ (k + 1) := by
        linear_combination h - (u + v + 4 * w) * hw
      have e := mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) e8
      have hw1 : w % 2 = 1 := by
        by_contra hw0
        obtain ⟨s, rfl⟩ : ∃ s, v = 2 * s + 1 := ⟨v / 2, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, w = 2 * c := ⟨w / 2, by omega⟩
        have e' : 2 * (2 * s ^ 2 + 2 * s + 2 * s * c + c + 4 * c ^ 2) + 1 = 2 * 2 ^ k := by
          linear_combination e
        generalize 2 * s ^ 2 + 2 * s + 2 * s * c + c + 4 * c ^ 2 = X at e'
        generalize (2 : ℤ) ^ k = P at e'
        omega
      obtain ⟨ε, δ, hε, hδ, h1, h2⟩ := ih (w + 2 * v) (-w) (by omega)
        (by linear_combination 4 * e)
      rw [hA] at h1
      rw [hB] at h2
      refine ⟨ε, hε, ?_⟩
      rcases hδ with rfl | rfl
      · rw [powPair_succ]
        dsimp only
        rw [hA, hB]
        constructor
        · linear_combination (2 : ℤ) ^ (k + 1) * hw + h1 - 7 * h2
        · linear_combination h1 + h2
      · exfalso
        have h0 : (2 : ℤ) ^ k * (2 * v - ε * (a - b)) = 0 := by linear_combination h1 + h2
        have h0' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ two_ne_zero)
        rcases hε with rfl | rfl <;> omega
    have hu := odd_of_sq_add (u := u) (P := 2 ^ (k + 3)) hv (by linear_combination h)
    rcases (by omega : (u - v) % 4 = 0 ∨ (u + v) % 4 = 0) with h4 | h4
    · obtain ⟨ε, hε, h1, h2⟩ := key u v hv h h4
      exact ⟨ε, 1, hε, Or.inl rfl, h1, by linear_combination h2⟩
    · obtain ⟨ε, hε, h1, h2⟩ := key u (-v) (by omega) (by linear_combination h) (by omega)
      exact ⟨ε, -1, hε, Or.inr rfl, h1, by linear_combination (-1 : ℤ) * h2⟩

/-- **Proposition 1.** If `x² + 7 = 2^m`, then `m ≥ 3` and `(x + √−7)/2 = ±α^(m−2)` or
`±ᾱ^(m−2)` with `α = (1 + √−7)/2`: on the scale of `powPair`, `2^(m−3) x = εA` and
`2^(m−3) = εδB` with `(A, B) = powPair 7 1 1 (m − 2)`, `ε, δ = ±1`. Hence Euler's
`B_(m−2) = ±½`, that is `2|B| = 2^(m−2)`. -/
@[euler "E683, 8"]
theorem sq_add_seven_eq_two_pow {x m : ℕ} (h : x ^ 2 + 7 = 2 ^ m) :
    3 ≤ m ∧ (∃ ε δ : ℤ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
      2 ^ (m - 3) * (x : ℤ) = ε * (powPair 7 1 1 (m - 2)).1 ∧
      2 ^ (m - 3) = ε * δ * (powPair 7 1 1 (m - 2)).2) ∧
      2 * |(powPair 7 1 1 (m - 2)).2| = 2 ^ (m - 2) := by
  have hm : 3 ≤ m := by
    by_contra hc
    have h4 : 2 ^ m ≤ 4 :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : m ≤ 2)).trans (by norm_num)
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega]
  have hz : (x : ℤ) ^ 2 + 7 = 2 ^ (k + 3) := by exact_mod_cast h
  obtain ⟨ε, δ, hε, hδ, h1, h2⟩ := descent k x 1 (by norm_num) (by linear_combination hz)
  have hεδ : |ε * δ| = 1 := by
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  have habs : |(powPair 7 1 1 (k + 1)).2| = 2 ^ k := by
    calc |(powPair 7 1 1 (k + 1)).2| = |ε * δ| * |(powPair 7 1 1 (k + 1)).2| := by
          rw [hεδ, one_mul]
      _ = |ε * δ * (powPair 7 1 1 (k + 1)).2| := (abs_mul _ _).symm
      _ = 2 ^ k := by rw [← h2, mul_one, abs_of_pos (by positivity)]
  exact ⟨hm, ⟨ε, δ, hε, hδ, h1, by linear_combination h2⟩, by linear_combination 2 * habs⟩

/-! ### Euler's angle `Φ = arctan √7` -/

theorem sqrt_eight_mul_cos : √8 * Real.cos (Real.arctan √7) = 1 := by
  rw [Real.cos_arctan, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
    show (1 : ℝ) + 7 = 8 by norm_num]
  exact mul_one_div_cancel (by positivity)

theorem sqrt_eight_mul_sin : √8 * Real.sin (Real.arctan √7) = √7 := by
  rw [Real.sin_arctan, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
    show (1 : ℝ) + 7 = 8 by norm_num, mul_comm]
  exact div_mul_cancel₀ _ (by positivity)

theorem pi_div_three_lt_arctan : π / 3 < Real.arctan √7 := by
  have h := Real.arctan_tan (x := π / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.tan_pi_div_three] at h
  rw [← h]
  exact Real.arctan_strictMono (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- Euler's polar form (§ 7) for `a = b = 1`, `n = 7`: `A = √8^λ cos λΦ`, `B√7 = √8^λ sin λΦ`. -/
theorem powPair_seven_polar (k : ℕ) :
    ((powPair 7 1 1 k).1 : ℝ) = √8 ^ k * Real.cos (k * Real.arctan √7) ∧
      ((powPair 7 1 1 k).2 : ℝ) * √7 = √8 ^ k * Real.sin (k * Real.arctan √7) := by
  induction k with
  | zero => simp [powPair]
  | succ k ih =>
    obtain ⟨hA, hB⟩ := ih
    have hc := sqrt_eight_mul_cos
    have hs := sqrt_eight_mul_sin
    have h7 : √7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
    have e : ((k + 1 : ℕ) : ℝ) * Real.arctan √7 = k * Real.arctan √7 + Real.arctan √7 := by
      push_cast
      ring
    rw [powPair_succ, e, Real.cos_add, Real.sin_add]
    dsimp only
    push_cast
    constructor
    · linear_combination hA - √8 ^ k * Real.cos (k * Real.arctan √7) * hc +
        ((powPair 7 1 1 k).2 : ℝ) * h7 - √7 * hB + √8 ^ k * Real.sin (k * Real.arctan √7) * hs
    · linear_combination √7 * hA + hB - √8 ^ k * Real.sin (k * Real.arctan √7) * hc -
        √8 ^ k * Real.cos (k * Real.arctan √7) * hs

theorem sin_sub_nat_mul_pi_sq (x : ℝ) (n : ℕ) : Real.sin (x - n * π) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_sub_nat_mul_pi, mul_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

/-- `7B² = 8^λ sin²(λΦ − nπ)` for every integer `n ≥ 0`. -/
theorem sq_snd_mul_seven (k n : ℕ) :
    ((powPair 7 1 1 k).2 : ℝ) ^ 2 * 7 = 8 ^ k * Real.sin (k * Real.arctan √7 - n * π) ^ 2 := by
  have h := (powPair_seven_polar k).2
  have h7 : √7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  have h8 : (√8 ^ k) ^ 2 = (8 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [sin_sub_nat_mul_pi_sq]
  linear_combination (((powPair 7 1 1 k).2 : ℝ) * √7 + √8 ^ k * Real.sin (k * Real.arctan √7)) *
      h - ((powPair 7 1 1 k).2 : ℝ) ^ 2 * h7 + Real.sin (k * Real.arctan √7) ^ 2 * h8

/-- Jordan's inequality, squared: `4θ² ≤ π² sin² θ` on `[−π/2, π/2]`. -/
theorem four_mul_sq_le {θ : ℝ} (h1 : -(π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    4 * θ ^ 2 ≤ π ^ 2 * Real.sin θ ^ 2 := by
  have hπ := Real.pi_pos
  rcases le_total 0 θ with h | h
  · have hj := Real.mul_le_sin h h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at hj
    nlinarith
  · have hj := Real.mul_le_sin (neg_nonneg.mpr h) (by linarith)
    rw [Real.sin_neg, div_mul_eq_mul_div, div_le_iff₀ hπ] at hj
    nlinarith

/-- `7(2λ + 3)² < 2^(λ+4)` for `λ ≥ 7`: the note's `√7(λΦ + π/2) < 2^(λ/2+1)Φ`, with `Φ > π/3`. -/
theorem seven_mul_sq_lt_two_pow {l : ℕ} (hl : 7 ≤ l) : 7 * (2 * l + 3) ^ 2 < 2 ^ (l + 4) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have e : 2 ^ (l + 1 + 4) = 2 * 2 ^ (l + 4) := by ring
    rw [e]
    nlinarith

/-! ### Proposition 2: `λ` is the numerator of a convergent of `π/Φ` -/

/-- `4 · 2^λ sin²(λΦ − nπ) = 7` when Euler's `B_λ = ±½`: the note's
`|sin θ| = √7/2^(λ/2+1)`. -/
theorem four_mul_two_pow_mul_sin_sq {l : ℕ} (hB : 2 * |(powPair 7 1 1 l).2| = 2 ^ l) (n : ℕ) :
    4 * 2 ^ l * Real.sin (l * Real.arctan √7 - n * π) ^ 2 = 7 := by
  have hsq := sq_snd_mul_seven l n
  have hBZ : (powPair 7 1 1 l).2 ^ 2 * 4 = ((2 : ℤ) ^ l) ^ 2 := by
    rw [← hB, mul_pow, sq_abs]
    ring
  have hBR : ((powPair 7 1 1 l).2 : ℝ) ^ 2 * 4 = ((2 : ℝ) ^ l) ^ 2 := by exact_mod_cast hBZ
  have h8 : (8 : ℝ) ^ l = ((2 : ℝ) ^ l) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h0 : ((2 : ℝ) ^ l) ^ 2 * (4 * 2 ^ l * Real.sin (l * Real.arctan √7 - n * π) ^ 2 - 7) =
      0 := by
    linear_combination (-4) * hsq + 7 * hBR -
      4 * Real.sin (l * Real.arctan √7 - n * π) ^ 2 * h8
  have hne : ((2 : ℝ) ^ l) ^ 2 ≠ 0 := by positivity
  have h1 := (mul_eq_zero.mp h0).resolve_left hne
  linarith

/-- The step to Legendre's criterion: if `i ≥ 1` is at most `λΦ/π + ½`, `λ ≥ 7`, and
`θ` satisfies Jordan's inequality with `4 · 2^λ sin² θ = 7`, then `2i|θ| < Φ`. -/
theorem two_mul_abs_lt {l : ℕ} (hl : 7 ≤ l) {i : ℝ} (hi0 : 0 < i)
    (hd : (i - 1 / 2) * π ≤ l * Real.arctan √7) {θ : ℝ}
    (hJ : 4 * θ ^ 2 ≤ π ^ 2 * Real.sin θ ^ 2) (hsθ : 4 * 2 ^ l * Real.sin θ ^ 2 = 7) :
    2 * i * |θ| < Real.arctan √7 := by
  have hπ := Real.pi_pos
  have hΦ3 := pi_div_three_lt_arctan
  have hΦ : 0 < Real.arctan √7 := by linarith
  have hineq : 7 * ((l : ℝ) + 3 / 2) ^ 2 < 4 * 2 ^ l := by
    have hR : (7 : ℝ) * (2 * l + 3) ^ 2 < 2 ^ (l + 4) := by
      exact_mod_cast seven_mul_sq_lt_two_pow hl
    have e : (2 : ℝ) ^ (l + 4) = 16 * 2 ^ l := by ring
    linarith
  have hmain : 7 * (π * i) ^ 2 < Real.arctan √7 ^ 2 * (4 * 2 ^ l) := by
    have h1 : 0 ≤ π * i := mul_nonneg hπ.le hi0.le
    have h2 : π * i ≤ Real.arctan √7 * (l + 3 / 2) := by linarith
    have h3 := mul_self_le_mul_self h1 h2
    calc 7 * (π * i) ^ 2 ≤ 7 * (Real.arctan √7 * (l + 3 / 2)) ^ 2 := by linarith
      _ = Real.arctan √7 ^ 2 * (7 * ((l : ℝ) + 3 / 2) ^ 2) := by ring
      _ < Real.arctan √7 ^ 2 * (4 * 2 ^ l) := mul_lt_mul_of_pos_left hineq (pow_pos hΦ 2)
  have h3 : i ^ 2 * π ^ 2 * Real.sin θ ^ 2 < Real.arctan √7 ^ 2 := by
    have hY : (0 : ℝ) ≤ 4 * 2 ^ l := by positivity
    have : i ^ 2 * π ^ 2 * Real.sin θ ^ 2 * (4 * 2 ^ l) < Real.arctan √7 ^ 2 * (4 * 2 ^ l) := by
      calc i ^ 2 * π ^ 2 * Real.sin θ ^ 2 * (4 * 2 ^ l) = 7 * (π * i) ^ 2 := by
            linear_combination (i ^ 2 * π ^ 2) * hsθ
        _ < Real.arctan √7 ^ 2 * (4 * 2 ^ l) := hmain
    exact lt_of_mul_lt_mul_right this hY
  have h4 : (2 * i * |θ|) ^ 2 ≤ i ^ 2 * π ^ 2 * Real.sin θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hJ (sq_nonneg i)
    rw [mul_pow, sq_abs]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hΦ.le (h4.trans_lt h3)

/-- The fraction `λ/n` is reduced when `θ = λΦ − nπ` is as small as `B_λ = ±½` makes it,
because `|2B_μ| ≥ 1` for every `μ ≥ 1`. -/
theorem coprime_of_sq_le {l n : ℕ} (hl : 0 < l)
    (hθb : (l * Real.arctan √7 - n * π) ^ 2 * (16 * 2 ^ l) ≤ 7 * π ^ 2) : Nat.Coprime l n := by
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ, Φ = Real.arctan √7 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = l * Φ - n * π := ⟨_, rfl⟩
  rw [← hΦdef, ← hθ] at hθb
  by_contra hg
  have hg2 : 2 ≤ Nat.gcd l n := by
    have h0 := Nat.gcd_pos_of_pos_left n hl
    have h1 : Nat.gcd l n ≠ 1 := hg
    omega
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left l n
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right l n
  generalize Nat.gcd l n = g at hg2 hp hq
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [mul_zero] at hp
    omega
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hlk : k + 2 ≤ l := by nlinarith [Nat.mul_le_mul hg2 (le_refl (k + 1))]
  have hT : (2 : ℝ) ^ (k + 2) ≤ 2 ^ l := by
    exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) hlk
  have hlR' : (l : ℝ) = g * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hp
  have hnR' : (n : ℝ) = g * q := by exact_mod_cast hq
  obtain ⟨θ', hθ'⟩ : ∃ t : ℝ, t = ((k + 1 : ℕ) : ℝ) * Φ - q * π := ⟨_, rfl⟩
  have hθθ' : θ = g * θ' := by rw [hθ, hθ', hlR', hnR']; ring
  have hsq2 := sq_snd_mul_seven (k + 1) q
  rw [← hΦdef, ← hθ'] at hsq2
  have hlow : (4 : ℝ) ^ k ≤ ((powPair 7 1 1 (k + 1)).2 : ℝ) ^ 2 := by
    exact_mod_cast four_pow_le_sq k
  have hsin : Real.sin θ' ^ 2 ≤ θ' ^ 2 := Real.sin_sq_le_sq
  have h4k : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h8k : (8 : ℝ) ^ (k + 1) = 8 * (2 ^ k) ^ 3 := by
    rw [pow_succ, ← pow_mul, mul_comm k 3, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num]
    ring
  have s1 : (7 : ℝ) * (2 ^ k) ^ 2 ≤ 8 * (2 ^ k) ^ 3 * θ' ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ 8 ^ (k + 1))
    rw [h8k] at h1 hsq2
    linarith
  have s2 : (7 : ℝ) * (2 ^ k) ^ 2 * (g : ℝ) ^ 2 * (16 * 2 ^ l) ≤
      8 * (2 ^ k) ^ 3 * (7 * π ^ 2) := by
    calc (7 : ℝ) * (2 ^ k) ^ 2 * (g : ℝ) ^ 2 * (16 * 2 ^ l)
        ≤ 8 * (2 ^ k) ^ 3 * θ' ^ 2 * ((g : ℝ) ^ 2 * (16 * 2 ^ l)) := by
          have h1 := mul_le_mul_of_nonneg_right s1
            (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (16 * 2 ^ l))
          linarith
      _ = 8 * (2 ^ k) ^ 3 * (θ ^ 2 * (16 * 2 ^ l)) := by rw [hθθ']; ring
      _ ≤ 8 * (2 ^ k) ^ 3 * (7 * π ^ 2) := mul_le_mul_of_nonneg_left hθb (by positivity)
  have s3 : 2 * (g : ℝ) ^ 2 * 2 ^ l ≤ 2 ^ k * π ^ 2 := by
    have h1 : (56 * ((2 : ℝ) ^ k) ^ 2) * (2 * (g : ℝ) ^ 2 * 2 ^ l) ≤
        (56 * ((2 : ℝ) ^ k) ^ 2) * (2 ^ k * π ^ 2) := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hG : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hG2 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
  have hT' : 4 * 2 ^ k ≤ (2 : ℝ) ^ l := by
    have e : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
    linarith
  have hGT : 4 * (4 * 2 ^ k) ≤ (g : ℝ) ^ 2 * 2 ^ l :=
    mul_le_mul hG2 hT' (by positivity) (by positivity)
  have hπ2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have h1 : (2 : ℝ) ^ k * π ^ 2 ≤ 2 ^ k * 16 := mul_le_mul_of_nonneg_left hπ2 (by positivity)
  have hX : (0 : ℝ) < 2 ^ k := by positivity
  linarith

/-- **p. 8** (§ 8), for `N = 2`, `n = 7` (**Proposition 2**): if `λ ≥ 7` and Euler's
`B_λ = ±½` (`2|B| = 2^λ` on the scale of `powPair`), and `i` is the integer nearest to `λΦ/π`
with `Φ = arctan √7`, then `λ/i` is a convergent of `π/Φ`, with numerator `λ` and
denominator `i`. -/
@[euler "E683, 8"]
theorem exists_convergent_eq {l : ℕ} (hl : 7 ≤ l) (hB : 2 * |(powPair 7 1 1 l).2| = 2 ^ l) :
    ∃ n, (π / Real.arctan √7).convergent n = (l : ℚ) / round (l * Real.arctan √7 / π) ∧
      ((π / Real.arctan √7).convergent n).num = l ∧
      ((π / Real.arctan √7).convergent n).den = round (l * Real.arctan √7 / π) := by
  obtain ⟨i, hidef⟩ : ∃ i : ℤ, i = round ((l : ℝ) * Real.arctan √7 / π) := ⟨_, rfl⟩
  rw [← hidef]
  have hπ := Real.pi_pos
  have hΦ3 := pi_div_three_lt_arctan
  have hΦ : 0 < Real.arctan √7 := by linarith
  have hlR : (7 : ℝ) ≤ l := by exact_mod_cast hl
  -- `i` is the integer nearest to `λΦ/π`
  have hr := abs_sub_round ((l : ℝ) * Real.arctan √7 / π)
  rw [← hidef] at hr
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hu : (l : ℝ) * Real.arctan √7 ≤ (1 / 2 + i) * π := by
    rw [← div_le_iff₀ hπ]
    linarith
  have hd : (i - 1 / 2) * π ≤ (l : ℝ) * Real.arctan √7 := by
    rw [← le_div_iff₀ hπ]
    linarith
  have h7Φ : 7 * Real.arctan √7 ≤ (l : ℝ) * Real.arctan √7 :=
    mul_le_mul_of_nonneg_right hlR hΦ.le
  have hi0 : (0 : ℝ) < i := by
    by_contra hneg
    have this : (i : ℝ) * π ≤ 0 * π := mul_le_mul_of_nonneg_right (not_lt.mp hneg) hπ.le
    linarith
  have hiZ : 0 < i := by exact_mod_cast hi0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.natAbs, Int.natAbs_of_nonneg hiZ.le⟩
  have hnR : (n : ℝ) = i := by rw [← hn, Int.cast_natCast]
  have hθ1 : -(π / 2) ≤ l * Real.arctan √7 - n * π := by rw [hnR]; linarith
  have hθ2 : l * Real.arctan √7 - n * π ≤ π / 2 := by rw [hnR]; linarith
  have hJ := four_mul_sq_le hθ1 hθ2
  have hsθ := four_mul_two_pow_mul_sin_sq hB n
  have h5 := two_mul_abs_lt hl hi0 hd hJ hsθ
  -- Legendre's criterion: `|π/Φ − λ/i| < 1/(2i²)`
  have hE : |π / Real.arctan √7 - l / i| * (i * Real.arctan √7) =
      |l * Real.arctan √7 - n * π| := by
    have e : (π / Real.arctan √7 - l / i) * (i * Real.arctan √7) =
        -(l * Real.arctan √7 - n * π) := by
      calc (π / Real.arctan √7 - l / i) * (i * Real.arctan √7)
          = π / Real.arctan √7 * Real.arctan √7 * i - l / i * i * Real.arctan √7 := by ring
        _ = π * i - l * Real.arctan √7 := by
          rw [div_mul_cancel₀ _ hΦ.ne', div_mul_cancel₀ _ hi0.ne']
        _ = -(l * Real.arctan √7 - n * π) := by rw [hnR]; ring
    rw [← abs_of_pos (mul_pos hi0 hΦ), ← abs_mul, e, abs_neg]
  have hleg : |π / Real.arctan √7 - l / i| < 1 / (2 * (i : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (mul_pos two_pos (pow_pos hi0 2))]
    have : |π / Real.arctan √7 - l / i| * (2 * i ^ 2) * Real.arctan √7 <
        1 * Real.arctan √7 := by
      calc |π / Real.arctan √7 - l / i| * (2 * i ^ 2) * Real.arctan √7
          = 2 * i * (|π / Real.arctan √7 - l / i| * (i * Real.arctan √7)) := by ring
        _ = 2 * i * |l * Real.arctan √7 - n * π| := by rw [hE]
        _ < Real.arctan √7 := h5
        _ = 1 * Real.arctan √7 := (one_mul _).symm
    exact lt_of_mul_lt_mul_right this hΦ.le
  -- the fraction `λ/i` is reduced
  have hcop : Nat.Coprime l n := by
    refine coprime_of_sq_le (by omega) ?_
    have h1 := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * 2 ^ l)
    have h2 : 4 * 2 ^ l * Real.sin (l * Real.arctan √7 - n * π) ^ 2 * π ^ 2 = 7 * π ^ 2 := by
      rw [hsθ]
    linarith
  have hcop' : (l : ℤ).natAbs.Coprime i.natAbs := by
    rw [← hn]
    simpa using hcop
  have hnum := Rat.num_div_eq_of_coprime hiZ hcop'
  have hden := Rat.den_div_eq_of_coprime hiZ hcop'
  have hdenR : ((((l : ℤ) : ℚ) / (i : ℚ)).den : ℝ) = i := by exact_mod_cast hden
  obtain ⟨N, hN⟩ := Real.exists_rat_eq_convergent (ξ := π / Real.arctan √7)
    (q := ((l : ℤ) : ℚ) / (i : ℚ)) (by rw [hdenR]; exact_mod_cast hleg)
  refine ⟨N, ?_, ?_, ?_⟩
  · rw [← hN, Int.cast_natCast]
  · rw [← hN]
    exact hnum
  · rw [← hN]
    exact hden

/-- Propositions 1 and 2 together: if `x² + 7 = 2^m` with `m ≥ 9`, then `m − 2` is the
numerator of a convergent of `π/arctan √7`. -/
@[euler "E683, 8"]
theorem exists_convergent_of_sq_add_seven {x m : ℕ} (h : x ^ 2 + 7 = 2 ^ m) (hm : 9 ≤ m) :
    ∃ n, ((π / Real.arctan √7).convergent n).num = ((m - 2 : ℕ) : ℤ) := by
  obtain ⟨-, -, hB⟩ := sq_add_seven_eq_two_pow h
  obtain ⟨n, -, hn, -⟩ := exists_convergent_eq (by omega : 7 ≤ m - 2) hB
  exact ⟨n, hn⟩

end Euler.E683
