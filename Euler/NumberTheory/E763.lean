/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Root
import Euler.Attr

@[expose] public section

/-!
# Euler, E763: numbers with a square sum and a biquadrate for the sum of squares (pp. 5–13)

Leonhard Euler, « De tribus pluribusve numeris inveniendis, quorum summa sit quadratum, quadratorum
vero summa biquadratum », Mémoires de l'Académie impériale des sciences de St. Pétersbourg 9
(1824), pp. 3–13.

**What the pages state.** P. 6: Fermat's two numbers. Pp. 7–11: rules and examples for three, four
and five numbers, and « the law is easily seen » for any number of them (§ 23): with
`p = t + (3/2)s − r − q − …` the problem is solved. P. 8, § 14: `49, 64, 8` « are without doubt the
simplest » three numbers. P. 12: three numbers prime to each other whose sum also is a biquadrate.

**What this file proves.** The law of § 23 for any number of numbers (`page_11`) and the examples
(`examples_three`, `examples_four`, `example_five`). The triple `8, 49, 64` is the simplest: every
other one has a sum of squares above `9⁴` (`page_8`). The rule of p. 12 (`page_12`), with the sign
of its denominator put right, and its examples (`examples_12`).

**The least of Fermat's problem.** Fermat's two numbers are the smallest, measured by the sum of
squares as Euler does on p. 8: every pair of positive integers whose sum is a square and the sum of
whose squares is a biquadrate `B⁴` has `B ≥ 2165017`, and Fermat's pair is the only one with
`B = 2165017` (`page_6_least`). The proof takes out the common divisor (it must be a square `k²`,
with `B = kM`), uses the two parametrisations of § 5 (`x = a² − b²`, `y = 2ab`, `a = p² − q²`,
`b = 2pq`), shows `a` odd and prime to `3` by congruences mod `4` and `3`, and searches `p, q` in
the kernel.

**Limits.** That Fermat's numbers are the smallest (p. 6) is proved for the measure `x² + y²`, the
one `page_8` uses for three numbers; minimality for other measures (the larger number, or the sum
`x + y`) is not proved. The search behind it (`usearch_0` to `usearch_3`) takes about a minute of
kernel time.
-/

namespace Euler.E763

open Finset

/-- **§ 7, p. 6**: Fermat's numbers. -/
@[euler "E763, 6"]
theorem page_6 : 4565486027761 + 1061652293520 = 2372159 ^ 2 ∧
    4565486027761 ^ 2 + 1061652293520 ^ 2 = 2165017 ^ 4 := by norm_num

/-- **§ 23, p. 11**: the law for any number of numbers. The numbers are `x`, `2ae`, `2be` and
`2(cᵢ)e`, one for each `i`; for an empty family this is the rule of p. 7 for three numbers. -/
@[euler "E763, 11"]
theorem page_11 {ι : Type*} (I : Finset ι) (q : ι → ℚ) (p s t a b e : ℚ) (c : ι → ℚ)
    (hp : p = t + 3 / 2 * s - ∑ i ∈ I, q i)
    (ha : a = p ^ 2 + ∑ i ∈ I, q i ^ 2 + s ^ 2 - t ^ 2) (hb : b = 2 * p * t)
    (hc : ∀ i, c i = 2 * q i * t) (he : e = 2 * s * t) :
    (a ^ 2 + b ^ 2 + ∑ i ∈ I, c i ^ 2 - e ^ 2) + 2 * a * e + 2 * b * e + ∑ i ∈ I, 2 * c i * e =
      (p ^ 2 + (∑ i ∈ I, q i ^ 2 + s ^ 2 - t ^ 2) + 2 * s * t + 2 * t ^ 2) ^ 2 ∧
    (a ^ 2 + b ^ 2 + ∑ i ∈ I, c i ^ 2 - e ^ 2) ^ 2 + (2 * a * e) ^ 2 + (2 * b * e) ^ 2 +
      ∑ i ∈ I, (2 * c i * e) ^ 2 = (p ^ 2 + ∑ i ∈ I, q i ^ 2 + s ^ 2 + t ^ 2) ^ 4 := by
  have h1 : ∑ i ∈ I, c i ^ 2 = 4 * t ^ 2 * ∑ i ∈ I, q i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc]; ring
  have h2 : ∑ i ∈ I, 2 * c i * e = 4 * t * e * ∑ i ∈ I, q i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc]; ring
  have h3 : ∑ i ∈ I, (2 * c i * e) ^ 2 = 16 * t ^ 2 * e ^ 2 * ∑ i ∈ I, q i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc]; ring
  have h4 : ∑ i ∈ I, q i = t + 3 / 2 * s - p := by rw [hp]; ring
  rw [h1, h2, h3, h4, ha, hb, he]
  constructor <;> ring

/-- **§§ 11, 12, 14, pp. 7–8**: the examples for three numbers. -/
@[euler "E763, 7"]
theorem examples_three : (409 + 152 + 64 = 25 ^ 2 ∧ 409 ^ 2 + 152 ^ 2 + 64 ^ 2 = 21 ^ 4) ∧
    (961 + 400 + 320 = 41 ^ 2 ∧ 961 ^ 2 + 400 ^ 2 + 320 ^ 2 = 33 ^ 4) ∧
    (49 + 64 + 8 = 11 ^ 2 ∧ 49 ^ 2 + 64 ^ 2 + 8 ^ 2 = 9 ^ 4) := by norm_num

/-- **§§ 17, 18, p. 9**: the examples for four numbers. -/
@[euler "E763, 9"]
theorem examples_four :
    (193 + 104 + 48 + 16 = 19 ^ 2 ∧ 193 ^ 2 + 104 ^ 2 + 48 ^ 2 + 16 ^ 2 = 15 ^ 4) ∧
    (137 + 88 + 32 + 32 = 17 ^ 2 ∧ 137 ^ 2 + 88 ^ 2 + 32 ^ 2 + 32 ^ 2 = 13 ^ 4) := by norm_num

/-- **§ 22, p. 11**: the example for five numbers. -/
@[euler "E763, 11"]
theorem example_five : 89 + 72 + 32 + 16 + 16 = 15 ^ 2 ∧
    89 ^ 2 + 72 ^ 2 + 32 ^ 2 + 16 ^ 2 + 16 ^ 2 = 11 ^ 4 := by norm_num

/-- The search: `z` is the greatest number, `x ≤ y` the others. -/
def test (B y x : ℕ) : Bool :=
  Nat.beq x 0 || Nat.blt (B ^ 4) (x * x + y * y) ||
    !Nat.beq (root (B ^ 4 - x * x - y * y) * root (B ^ 4 - x * x - y * y))
      (B ^ 4 - x * x - y * y) ||
    !Nat.beq (root (x + y + root (B ^ 4 - x * x - y * y)) *
      root (x + y + root (B ^ 4 - x * x - y * y))) (x + y + root (B ^ 4 - x * x - y * y)) ||
    Nat.blt (root (B ^ 4 - x * x - y * y)) y || (Nat.beq B 9 && Nat.beq x 8 && Nat.beq y 49)

theorem search : (below 10 fun B ↦ below 82 fun y ↦ below (y + 1) fun x ↦ test B y x) = true := by
  decide +kernel

/-- **§ 14, p. 8**: `8, 49, 64` are the simplest three numbers. -/
@[euler "E763, 8"]
theorem page_8 {x y z B : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h1 : IsSquare (x + y + z)) (h2 : x ^ 2 + y ^ 2 + z ^ 2 = B ^ 4) (hB : B ≤ 9) :
    B = 9 ∧ x = 8 ∧ y = 49 ∧ z = 64 := by
  obtain ⟨A, hA⟩ := h1
  have hB4 : B ^ 4 ≤ 9 ^ 4 := Nat.pow_le_pow_left hB 4
  have hz : B ^ 4 - x * x - y * y = z * z := by rw [← h2]; simp only [sq]; omega
  have hz' : z < 82 := by nlinarith
  have key := of_below (of_below (of_below search B (by omega)) y (by omega)) x (by omega)
  have hA' : A < 1024 := by nlinarith
  rw [test, hz, root_eq (by omega : z < 1024), hA, root_eq hA'] at key
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq,
    beq_false, Nat.blt_eq, ne_eq, not_true_eq_false, or_false] at key
  obtain ⟨rfl, rfl, rfl⟩ : B = 9 ∧ x = 8 ∧ y = 49 := by
    have : x * x + y * y ≤ B ^ 4 := by rw [← h2]; nlinarith
    omega
  refine ⟨rfl, rfl, rfl, ?_⟩
  nlinarith

/-- **§§ 25, 26, p. 12**: three numbers whose sum and sum of squares both are biquadrates. The
page prints `gg + 3fg − ff` for the value of `r`; read `gg − 3fg − ff`. -/
@[euler "E763, 12"]
theorem page_12 (f g p q r a b c : ℚ) (hq : q = f ^ 2 + 2 * f * g - g ^ 2)
    (hr : r = g ^ 2 - 3 * f * g - f ^ 2) (hp : p = f ^ 2 / 2 - g ^ 2 / 2)
    (ha : a = p ^ 2 + q ^ 2 - r ^ 2) (hb : b = 2 * p * r) (hc : c = 2 * q * r) :
    (a ^ 2 + b ^ 2 - c ^ 2) + 2 * a * c + 2 * b * c = ((f ^ 2 + g ^ 2) / 2) ^ 4 ∧
    (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 + (2 * a * c) ^ 2 + (2 * b * c) ^ 2 =
      (p ^ 2 + q ^ 2 + r ^ 2) ^ 4 := by
  subst ha hb hc hp hq hr
  constructor <;> ring

/-- **§§ 27, 28, pp. 12–13**: the examples, prime to each other. The page prints `63` for `64`. -/
@[euler "E763, 13"]
theorem examples_12 :
    (409 + 152 + 64 = 5 ^ 4 ∧ 409 ^ 2 + 152 ^ 2 + 64 ^ 2 = 21 ^ 4 ∧
      Nat.gcd (Nat.gcd 409 152) 64 = 1) ∧
    (580993 + 17424 + 108864 = 29 ^ 4 ∧ 580993 ^ 2 + 17424 ^ 2 + 108864 ^ 2 = 769 ^ 4 ∧
      Nat.gcd (Nat.gcd 580993 17424) 108864 = 1) := by norm_num

/-- A square leaves `0` or `1` to `4`. -/
theorem sq_mod_four (A : ℕ) : A * A % 4 = 0 ∨ A * A % 4 = 1 := by
  rw [Nat.mul_mod]; have := Nat.mod_lt A (by norm_num : 4 > 0)
  interval_cases A % 4 <;> simp

/-- An odd square leaves `1` to `4`. -/
theorem odd_sq_mod_four {A : ℕ} (h : A % 2 = 1) : A * A % 4 = 1 := by
  rw [Nat.mul_mod]
  rcases (by omega : A % 4 = 1 ∨ A % 4 = 3) with h | h <;> rw [h]

/-- A square leaves `1` to `3`, unless it is divisible by `3`. -/
theorem sq_mod_three (A : ℕ) : A % 3 = 0 ∧ A * A % 3 = 0 ∨ A * A % 3 = 1 := by
  rw [Nat.mul_mod]; have := Nat.mod_lt A (by norm_num : 3 > 0)
  interval_cases A % 3 <;> simp

/-- Two odd squares never add up to a square. -/
theorem not_odd_odd {x y z : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) : x ^ 2 + y ^ 2 ≠ z ^ 2 := by
  intro h
  have := odd_sq_mod_four hx; have := odd_sq_mod_four hy; have := sq_mod_four z
  simp only [sq] at h
  omega

/-- The primitive Pythagorean triples, in natural numbers. -/
theorem pyth_nat {x y z : ℕ} (h : x ^ 2 + y ^ 2 = z ^ 2) (hc : Nat.Coprime x y) (hx : 0 < x)
    (hy : 0 < y) :
    ∃ a b : ℕ, b < a ∧ 0 < b ∧ (a + b) % 2 = 1 ∧ Nat.Coprime a b ∧ z = a ^ 2 + b ^ 2 ∧
      (x = a ^ 2 - b ^ 2 ∧ y = 2 * a * b ∨ x = 2 * a * b ∧ y = a ^ 2 - b ^ 2) := by
  have ht : PythagoreanTriple (x : ℤ) y z := by
    unfold PythagoreanTriple; simp only [← sq]; exact_mod_cast h
  have hg : Int.gcd (x : ℤ) y = 1 := by rw [Int.gcd_natCast_natCast]; exact hc
  obtain ⟨m, n, hxy, hz, hmn, hpar⟩ := PythagoreanTriple.coprime_classification.mp ⟨ht, hg⟩
  have hm2 := Int.natAbs_sq m
  have hn2 := Int.natAbs_sq n
  have hab : 0 < m * n → ((m.natAbs * n.natAbs : ℕ) : ℤ) = m * n := fun h ↦ by
    rw [← Int.natAbs_mul]; exact Int.natAbs_of_nonneg h.le
  have ea : m.natAbs % 2 = 0 ↔ m % 2 = 0 := by
    rw [← Nat.even_iff, ← Int.even_iff]; exact Int.natAbs_even
  have eb : n.natAbs % 2 = 0 ↔ n % 2 = 0 := by
    rw [← Nat.even_iff, ← Int.even_iff]; exact Int.natAbs_even
  have hzpos : (0 : ℤ) < z := by
    have : 0 < z := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · subst h0; nlinarith
      · exact h0
    exact_mod_cast this
  have hz' : z = m.natAbs ^ 2 + n.natAbs ^ 2 := by
    rcases hz with hz | hz
    · have : (z : ℤ) = ((m.natAbs ^ 2 + n.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hz, hm2, hn2]
      exact_mod_cast this
    · nlinarith
  refine ⟨m.natAbs, n.natAbs, ?_, ?_, by omega, by rw [Int.gcd_eq_natAbs] at hmn; exact hmn,
    hz', ?_⟩
  all_goals rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := hab (by nlinarith)
    have h4 : (x : ℤ) + n.natAbs ^ 2 = m.natAbs ^ 2 := by rw [h1, hm2, hn2]; ring
    have h5 : x + n.natAbs ^ 2 = m.natAbs ^ 2 := by exact_mod_cast h4
    exact (Nat.pow_lt_pow_iff_left two_ne_zero).mp (by omega)
  · have h3 := hab (by nlinarith)
    have h4 : (y : ℤ) + n.natAbs ^ 2 = m.natAbs ^ 2 := by rw [h2, hm2, hn2]; ring
    have h5 : y + n.natAbs ^ 2 = m.natAbs ^ 2 := by exact_mod_cast h4
    exact (Nat.pow_lt_pow_iff_left two_ne_zero).mp (by omega)
  · have h3 := hab (by nlinarith)
    have : ((0 : ℕ) : ℤ) < ((m.natAbs * n.natAbs : ℕ) : ℤ) := by rw [h3]; push_cast; nlinarith
    have : 0 < m.natAbs * n.natAbs := by exact_mod_cast this
    exact Nat.pos_of_mul_pos_left this
  · have h3 := hab (by nlinarith)
    have : ((0 : ℕ) : ℤ) < ((m.natAbs * n.natAbs : ℕ) : ℤ) := by rw [h3]; push_cast; nlinarith
    have : 0 < m.natAbs * n.natAbs := by exact_mod_cast this
    exact Nat.pos_of_mul_pos_left this
  · have h3 := hab (by nlinarith)
    have h4 : (x : ℤ) + n.natAbs ^ 2 = m.natAbs ^ 2 := by rw [h1, hm2, hn2]; ring
    have h5 : x + n.natAbs ^ 2 = m.natAbs ^ 2 := by exact_mod_cast h4
    left
    refine ⟨by omega, ?_⟩
    have : (y : ℤ) = ((2 * (m.natAbs * n.natAbs) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, h3, h2]; push_cast; ring
    rw [mul_assoc]; exact_mod_cast this
  · have h3 := hab (by nlinarith)
    have h4 : (y : ℤ) + n.natAbs ^ 2 = m.natAbs ^ 2 := by rw [h2, hm2, hn2]; ring
    have h5 : y + n.natAbs ^ 2 = m.natAbs ^ 2 := by exact_mod_cast h4
    right
    refine ⟨?_, by omega⟩
    have : (x : ℤ) = ((2 * (m.natAbs * n.natAbs) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, h3, h1]; push_cast; ring
    rw [mul_assoc]; exact_mod_cast this

/-- Bit `n % M` of `mask` is set. -/
def modOk (M mask n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight mask (Nat.mod n M)) 2) 1

theorem modOk_sq {M mask : ℕ} (hM : 0 < M) (h : ∀ r < M, modOk M mask (r * r) = true)
    (t : ℕ) : modOk M mask (t * t) = true := by
  have := h (t % M) (Nat.mod_lt _ hM)
  unfold modOk at this ⊢
  rwa [show Nat.mod (t * t) M = Nat.mod (t % M * (t % M)) M from Nat.mul_mod t t M]

/-- A quick test: `n` may be a square, by its remainders to `64`, `63`, `65` and `11`. -/
def maybe4 (n : ℕ) : Bool :=
  modOk 64 144680414395695635 n && modOk 63 288872697407275667 n &&
    modOk 65 20863489977805260307 n && modOk 11 571 n

theorem maybe4_sq (t : ℕ) : maybe4 (t * t) = true := by
  rw [maybe4, modOk_sq (by norm_num) (by decide +kernel) t,
    modOk_sq (by norm_num) (by decide +kernel) t, modOk_sq (by norm_num) (by decide +kernel) t,
    modOk_sq (by norm_num) (by decide +kernel) t]
  rfl

/-- `n` is a square (a sound test for `n` below `2 ^ 44`). -/
def isSq22 (n : ℕ) : Bool :=
  maybe4 n && force (rootFrom 22 0 n) fun r ↦ Nat.beq (Nat.mul r r) n

theorem isSq22_sq {t : ℕ} (h : t < 2 ^ 22) : isSq22 (t * t) = true := by
  rw [isSq22, maybe4_sq, force_eq, rootFrom_eq rfl 22 0 (by omega) (by omega), Bool.true_and]
  exact Nat.beq_refl _

/-- The test of `u, v`, with `c = u² − v²` and `e = 2uv`: the sum `c² − e² + 2ce` is no square,
unless `u, v` are `1469, 84`. -/
def ftest (u v c e : ℕ) : Bool :=
  Nat.beq v 0 ||
    !isSq22 (Nat.add (Nat.sub (Nat.mul c c) (Nat.mul e e)) (Nat.mul 2 (Nat.mul c e))) ||
    (Nat.beq u 1469 && Nat.beq v 84)

/-- The test for `v, v + 6, v + 12, …` (`n` of them), until `u² + v² > 2165017` or
`u² − v² ≤ 2uv`. -/
def vloop (u n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun _ ih v ↦
    Nat.blt 2165017 (Nat.add (Nat.mul u u) (Nat.mul v v)) ||
      force (Nat.sub (Nat.mul u u) (Nat.mul v v)) fun c ↦ force (Nat.mul 2 (Nat.mul u v)) fun e ↦
        Nat.ble c e || (ftest u v c e && force (Nat.add v 6) ih)) n

/-- `v ≡ r (mod 6)` is allowed: `u + v` odd, and `3` divides one of `u, v`. -/
def adm (u r : ℕ) : Bool :=
  Nat.beq ((u + r) % 2) 1 && (Nat.beq (u % 3) 0 != Nat.beq (r % 3) 0)

/-- The search for `u` from `lo` on, `n` values of it. -/
def ublock (lo n : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun k ih ↦
    force (lo + k) (fun u ↦ below 6 fun r ↦ !adm u r || vloop u u r) && ih) n

/-- The search, in four parts. -/
theorem usearch_0 : ublock 0 600 = true := by
  decide +kernel

theorem usearch_1 : ublock 600 300 = true := by
  decide +kernel

theorem usearch_2 : ublock 900 300 = true := by
  decide +kernel

theorem usearch_3 : ublock 1200 300 = true := by
  decide +kernel

/-- What `vloop` checks. -/
theorem vloop_spec {u : ℕ} : ∀ n v, vloop u n v = true → ∀ k < n,
    u * u + (v + 6 * k) * (v + 6 * k) ≤ 2165017 →
    2 * u * (v + 6 * k) < u * u - (v + 6 * k) * (v + 6 * k) →
    ftest u (v + 6 * k) (u * u - (v + 6 * k) * (v + 6 * k)) (2 * u * (v + 6 * k)) = true
  | 0, _, _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, v, h, k, hk, h1, h2 => by
    have h' : (Nat.blt 2165017 (Nat.add (Nat.mul u u) (Nat.mul v v)) ||
        force (Nat.sub (Nat.mul u u) (Nat.mul v v)) fun c ↦ force (Nat.mul 2 (Nat.mul u v))
          fun e ↦ Nat.ble c e || (ftest u v c e && force (Nat.add v 6) (vloop u n))) = true := h
    simp only [force_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Bool.or_eq_true, Bool.and_eq_true,
      Nat.blt_eq, Nat.ble_eq, ← mul_assoc] at h'
    rcases k with _ | k
    · simp only [mul_zero, add_zero] at h1 h2 ⊢
      rcases h' with h' | h' | h'
      · omega
      · omega
      · exact h'.1
    · have hv : v * v ≤ (v + 6 * (k + 1)) * (v + 6 * (k + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have huv : 2 * u * v ≤ 2 * u * (v + 6 * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
      rcases h' with h' | h' | h'
      · omega
      · omega
      · have e : v + 6 * (k + 1) = v + 6 + 6 * k := by ring
        rw [e] at h1 h2 ⊢
        exact vloop_spec n (v + 6) h'.2 k (by omega) h1 h2

/-- What `ublock` checks. -/
theorem ublock_spec : ∀ {lo n : ℕ}, ublock lo n = true → ∀ u, lo ≤ u → u < lo + n →
    ∀ r < 6, adm u r = true → vloop u u r = true
  | _, 0, _, _, _, h2, _, _, _ => absurd h2 (by omega)
  | lo, n + 1, h, u, h1, h2, r, hr, ha => by
    have h' : ((below 6 fun r ↦ !adm (lo + n) r || vloop (lo + n) (lo + n) r) && ublock lo n) =
        true := by
      rw [← force_eq (lo + n) fun u ↦ below 6 fun r ↦ !adm u r || vloop u u r]; exact h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : u < lo + n + 1) with h3 | rfl
    · exact ublock_spec h'.2 u h1 h3 r hr ha
    · have := of_below h'.1 r hr
      rw [ha] at this
      simpa using this

/-- The search covers every `u < 1500`. -/
theorem ublock_all {u r : ℕ} (hu : u < 1500) (hr : r < 6) (ha : adm u r = true) :
    vloop u u r = true := by
  rcases (by omega : u < 600 ∨ 600 ≤ u ∧ u < 900 ∨ 900 ≤ u ∧ u < 1200 ∨ 1200 ≤ u) with
    h | h | h | h
  · exact ublock_spec usearch_0 u (by omega) (by omega) r hr ha
  · exact ublock_spec usearch_1 u h.1 (by omega) r hr ha
  · exact ublock_spec usearch_2 u h.1 (by omega) r hr ha
  · exact ublock_spec usearch_3 u h (by omega) r hr ha

/-- The outcome of the search: `u, v` with `v < (√2 − 1) u`, `u² + v² ≤ 2165017`, `u + v` odd and
`3 ∤ u² − v²` give a square `x + y` only for `1469, 84`. -/
theorem ftest_all {u v : ℕ} (hv : 0 < v) (hd : u * u + v * v ≤ 2165017)
    (hb : 2 * u * v < u * u - v * v) (hp : (u + v) % 2 = 1) (h3 : ¬ 3 ∣ u * u - v * v) :
    ftest u v (u * u - v * v) (2 * u * v) = true := by
  have hvu : v < u := by
    by_contra h
    have : u * u ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hu : u < 1500 := by nlinarith
  have h3' : (u % 3 = 0 ∧ v % 3 ≠ 0) ∨ (u % 3 ≠ 0 ∧ v % 3 = 0) := by
    have e : u * u - v * v = (u + v) * (u - v) := Nat.mul_self_sub_mul_self_eq u v
    rw [e] at h3
    by_contra hc
    apply h3
    have h4 : (u + v) % 3 = 0 ∨ (u - v) % 3 = 0 := by
      by_cases hu3 : u % 3 = 0 <;> by_cases hv3 : v % 3 = 0
      · omega
      · exact absurd (Or.inl ⟨hu3, hv3⟩) hc
      · exact absurd (Or.inr ⟨hu3, hv3⟩) hc
      · rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h5 | h5 <;>
          rcases (by omega : v % 3 = 1 ∨ v % 3 = 2) with h6 | h6 <;> omega
    rcases h4 with h | h
    · exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _
    · exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) _
  have ha : adm u (v % 6) = true := by
    have e1 : (u + v % 6) % 2 = 1 := by omega
    have e2 : v % 6 % 3 = v % 3 := by omega
    rw [adm, e1, e2]
    rcases h3' with h | h
    · rw [h.1, beq_false.2 h.2]; rfl
    · rw [h.2, beq_false.2 h.1]; rfl
  have := vloop_spec u (v % 6) (ublock_all hu (Nat.mod_lt _ (by norm_num)) ha) (v / 6)
    (by omega)
  rw [Nat.mod_add_div] at this
  exact this hd hb

/-- What the search gives: if `c² − e² + 2ce` is a square, then `u, v` are `1469, 84`. -/
theorem ftest_eq {u v c e A : ℕ} (h : ftest u v c e = true) (hv : 0 < v)
    (hs : c * c - e * e + 2 * c * e = A * A) (hA : A < 2 ^ 22) : u = 1469 ∧ v = 84 := by
  simp only [ftest, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ← mul_assoc, hs, isSq22_sq hA,
    beq_false.2 hv.ne', Bool.false_or, Bool.not_true, Bool.and_eq_true, Nat.beq_eq] at h
  exact h

/-- Two numbers prime to each other whose squares add up to `m²`: their sum is prime to `m`. -/
theorem coprime_sum {x y m : ℕ} (hc : Nat.Coprime x y) (h : x ^ 2 + y ^ 2 = m ^ 2) :
    Nat.Coprime m (x + y) := by
  apply Nat.coprime_of_dvd
  intro r hr hrm hrs
  have h1 : r ∣ m ^ 2 := dvd_pow hrm two_ne_zero
  have h2 : r ∣ (x + y) ^ 2 := dvd_pow hrs two_ne_zero
  have h3 : r ∣ 2 * x * y := by
    have e : (x + y) ^ 2 = m ^ 2 + 2 * x * y := by rw [← h]; ring
    rw [e] at h2; exact (Nat.dvd_add_right h1).mp h2
  have hno : ¬ (r ∣ x ∧ r ∣ y) := fun ⟨h6, h7⟩ ↦ by
    have := Nat.dvd_gcd h6 h7
    rw [hc] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  rcases (Nat.Prime.dvd_mul hr).mp h3 with h4 | h4
  · rcases (Nat.Prime.dvd_mul hr).mp h4 with h5 | h5
    · obtain rfl : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h5
      have hx : x % 2 = 1 := by
        by_contra hx
        exact hno ⟨by omega, by omega⟩
      exact not_odd_odd hx (by omega) h
    · exact hno ⟨h5, (Nat.dvd_add_right h5).mp hrs⟩
  · exact hno ⟨(Nat.dvd_add_left h4).mp hrs, h4⟩

/-- Fermat's problem for two numbers prime to each other. Euler's `x = a² − b²`, `y = 2ab`,
`a = p² − q²`, `b = 2pq` of § 5 are forced (with `a` odd, else `x + y ≡ 3 (mod 4)`, and
`3 ∤ a`, else `x + y ≡ 2 (mod 3)`); the search then finds only `p, q = 1469, 84`. -/
theorem fermat_prim {x y M A : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y)
    (hA : x + y = A * A) (h2 : x ^ 2 + y ^ 2 = M ^ 4) (hM : M ≤ 2165017) :
    M = 2165017 ∧ (x = 4565486027761 ∧ y = 1061652293520 ∨
      x = 1061652293520 ∧ y = 4565486027761) := by
  obtain ⟨a, b, hba, hb, -, hcab, hMab, hxy⟩ :=
    pyth_nat (z := M ^ 2) (by rw [h2]; ring) hc hx hy
  have hb2 : b * b ≤ a * a := Nat.mul_le_mul hba.le hba.le
  have hsum : A * A + b * b = a * a + 2 * a * b := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [sq] at hA <;> omega
  have hao : a % 2 = 1 := by
    by_contra hae
    have hb1 : b % 2 = 1 := by
      by_contra hbe
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : a % 2 = 0))
        (Nat.dvd_of_mod_eq_zero (by omega : b % 2 = 0))
      rw [hcab] at this
      omega
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have := odd_sq_mod_four hb1
    have := sq_mod_four A
    have e : 2 * k * (2 * k) + 2 * (2 * k) * b = 4 * (k * k + k * b) := by ring
    omega
  have ha3 : a % 3 ≠ 0 := by
    intro ha3
    obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k := ⟨a / 3, by omega⟩
    have e : 3 * k * (3 * k) + 2 * (3 * k) * b = 3 * (3 * k * k + 2 * k * b) := by ring
    rcases sq_mod_three A with h | h <;> rcases sq_mod_three b with h' | h'
    · have := Nat.dvd_gcd (dvd_mul_right 3 k) (Nat.dvd_of_mod_eq_zero h'.1)
      rw [hcab] at this
      omega
    all_goals omega
  obtain ⟨u, v, -, hv, hpuv, -, hMuv, hab⟩ := pyth_nat hMab.symm hcab (by omega) hb
  obtain ⟨rfl, rfl⟩ : a = u ^ 2 - v ^ 2 ∧ b = 2 * u * v := by
    rcases hab with h | h
    · exact h
    · rw [h.1, mul_assoc, Nat.mul_mod_right] at hao
      omega
  simp only [sq] at hMuv hba ha3 hsum hb2 ⊢
  have key := ftest_all hv (by nlinarith) hba hpuv (fun h ↦ ha3 (Nat.mod_eq_zero_of_dvd h))
  have hA' : A < 2 ^ 22 := by
    have hcN : u * u - v * v ≤ 2165017 := by omega
    generalize u * u - v * v = c at hsum hba hcN
    generalize 2 * u * v = e at hsum hba
    by_contra hA
    have h1 : 2 ^ 22 * 2 ^ 22 ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    have h2 := Nat.mul_le_mul hcN hcN
    have h3 := Nat.mul_le_mul_left c hba.le
    nlinarith
  obtain ⟨rfl, rfl⟩ := ftest_eq key hv (by omega) hA'
  norm_num at hMuv hxy ⊢
  exact ⟨hMuv, hxy⟩

/-- **§ 7, p. 6**: Fermat's numbers « are the smallest satisfying the problem ». Measured by the
sum of squares `x² + y² = B⁴`: every pair of positive integers whose sum is a square and the sum
of whose squares is a biquadrate `B⁴` has `B ≥ 2165017`, and Fermat's pair is the only one with
`B = 2165017`. -/
@[euler "E763, 6"]
theorem page_6_least {x y B : ℕ} (hy : 0 < y) (hxy : y ≤ x) (h1 : IsSquare (x + y))
    (h2 : x ^ 2 + y ^ 2 = B ^ 4) (hB : B ≤ 2165017) :
    B = 2165017 ∧ x = 4565486027761 ∧ y = 1061652293520 := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨x', y', hc, hx', hy'⟩ := Nat.exists_coprime x y
  have hd : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
  generalize Nat.gcd x y = d at hx' hy' hd
  subst hx' hy'
  have hx0 : 0 < x' := Nat.pos_of_mul_pos_right (by omega : 0 < x' * d)
  have hy0 : 0 < y' := Nat.pos_of_mul_pos_right (by omega : 0 < y' * d)
  have h2' : (B ^ 2) ^ 2 = d ^ 2 * (x' ^ 2 + y' ^ 2) := by rw [← pow_mul, ← h2]; ring
  obtain ⟨m, hm⟩ : d ∣ B ^ 2 := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨_, h2'⟩
  have hm2 : x' ^ 2 + y' ^ 2 = m ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2) (by rw [← h2', hm]; ring)
  have hs : d * (x' + y') = A * A := by rw [← hA]; ring
  have h4 : (B * A) ^ 2 = d ^ 2 * (m * (x' + y')) := by
    rw [mul_pow, hm, sq A, ← hs]; ring
  obtain ⟨w, hw⟩ : d ∣ B * A := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨_, h4⟩
  have h5 : m * (x' + y') = w ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2) (by rw [← h4, hw]; ring)
  obtain ⟨M, rfl⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (coprime_sum hc hm2)) h5
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; nlinarith
    · exact h
  obtain ⟨k, rfl⟩ : M ∣ B := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨d, by rw [hm]; ring⟩
  have hdk : d = k ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < M ^ 2) (by rw [mul_pow] at hm; linarith)
  subst hdk
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  obtain ⟨t, rfl⟩ : k ∣ A := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨x' + y', by rw [sq A, ← hs]⟩
  have hst : x' + y' = t * t :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k ^ 2) (by rw [hs]; ring)
  have hMB : M ≤ 2165017 := le_trans (Nat.le_mul_of_pos_right M hk0) hB
  obtain ⟨rfl, hxy'⟩ := fermat_prim hx0 hy0 hc hst (by rw [hm2]; ring) hMB
  obtain rfl : k = 1 := by omega
  rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num
  · norm_num at hxy

end Euler.E763
