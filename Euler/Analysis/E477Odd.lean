/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
public import Euler.Analysis.E477One

@[expose] public section
/-!
# Euler, E477: the double sums of every odd order (§§ 33–37, pp. 179–185)

Leonhard Euler, « Meditationes circa singulare serierum genus », Novi Commentarii academiae
scientiarum Petropolitanae 20 (1776), pp. 140–186.

**What the pages state.** `q m n` is the sum of `1/zᵐ(1 + 1/2ⁿ + … + 1/zⁿ)`, `p k` that of `1/zᵏ`.
When `λ = m + n` is odd, `q m n` is known by the simple sums. Euler finds the rule for the orders
`3, 5, …, 15` by comparing the numbers, and concludes from them to the general one (§§ 36, 37),
which « rests on induction ».

**What this file proves.** The rule, for every odd `λ` and all `m, n ≥ 2`: with the binomial
coefficients `λ(n)`,
`q m n = pᵐpⁿ + ½(1 + λ(n))p^λ − Σ [(j−1)(n−1) + (j−1)(m−1)] pʲ p^(λ−j)` for even `m`, and
`q m n = ½(1 − λ(n))p^λ + Σ [(j−1)(n−1) + (j−1)(m−1)] pʲ p^(λ−j)` for odd `m`, the sums over
`j = 3, 5, …, λ − 2` (`general_even`, `general_odd`). The page has these brackets with the opposite
sign, which is wrong (`E477.page_183`); the tables of pp. 179–182 have them as here. The case
`n = 1` is `E477.section_22`.

**The way.** Two relations are enough. A sum and the one with the exponents exchanged make the
product of the simple sums (p. 142). The product `pᵃpᵇ` is also a sum of double sums, if each
fraction `1/(xᵃyᵇ)` is resolved with `x + y` (`product`). The second, turned round with the
alternating binomial sums, gives `q m n − q n m` when `λ` is odd (`solve`).

**Already known.** That Euler's rule is right has long been proved. I have not consulted the
literature for this file.
-/

open Finset

namespace Euler.E477

/-! ### The product of two simple sums -/

/-- The resolution of `1/(x^(i+1) y^(j+1))`, with `X`, `Y`, `W` for `1/x`, `1/y`, `1/(x + y)`. -/
theorem resolve {X Y W : ℝ} (h : X * Y = W * (X + Y)) (i j : ℕ) :
    X ^ (i + 1) * Y ^ (j + 1) = ∑ m ∈ range (i + j + 1), W ^ (m + 1) *
      ((m.choose i : ℝ) * Y ^ (i + j + 1 - m) + (m.choose j : ℝ) * X ^ (i + j + 1 - m)) := by
  have zero {X Y W : ℝ} (h : X * Y = W * (X + Y)) (j : ℕ) :
      X * Y ^ (j + 1) = ∑ m ∈ range (j + 1), W ^ (m + 1) *
        (Y ^ (j + 1 - m) + (m.choose j : ℝ) * X ^ (j + 1 - m)) := by
    induction j with
    | zero => simp; linear_combination h
    | succ j ih =>
      rw [sum_range_succ']
      have e : ∀ m ∈ range (j + 1), W ^ (m + 1 + 1) *
          (Y ^ (j + 1 + 1 - (m + 1)) + ((m + 1).choose (j + 1) : ℝ) * X ^ (j + 1 + 1 - (m + 1))) =
          W * (W ^ (m + 1) * (Y ^ (j + 1 - m) + (m.choose j : ℝ) * X ^ (j + 1 - m))) := by
        intro m hm
        have hm' := mem_range.1 hm
        rw [Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt (show m < j + 1 by lia),
          show j + 1 + 1 - (m + 1) = j + 1 - m by lia]
        push_cast
        ring
      rw [sum_congr rfl e, ← mul_sum, ← ih]
      simp only [Nat.choose_zero_succ, Nat.cast_zero]
      rw [show j + 1 + 1 - 0 = j + 1 + 1 by lia]
      linear_combination Y ^ (j + 1) * h
  induction i generalizing j with
  | zero => simpa using zero h j
  | succ i ih =>
    induction j with
    | zero =>
      have h2 := zero (X := Y) (Y := X) (W := W) (by linear_combination h) (i + 1)
      simp only [zero_add, pow_one, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [mul_comm, h2]
      exact sum_congr rfl fun m _ ↦ by ring
    | succ j ihj =>
      have h1 := ih (j + 1)
      rw [show i + (j + 1) + 1 = i + j + 2 by ring] at h1
      rw [show i + 1 + j + 1 = i + j + 2 by ring] at ihj
      rw [show i + 1 + (j + 1) + 1 = i + j + 2 + 1 by ring, sum_range_succ']
      have e : ∀ m ∈ range (i + j + 2), W ^ (m + 1 + 1) *
          (((m + 1).choose (i + 1) : ℝ) * Y ^ (i + j + 2 + 1 - (m + 1)) +
            ((m + 1).choose (j + 1) : ℝ) * X ^ (i + j + 2 + 1 - (m + 1))) =
          W * (W ^ (m + 1) * ((m.choose i : ℝ) * Y ^ (i + j + 2 - m) +
            (m.choose (j + 1) : ℝ) * X ^ (i + j + 2 - m))) +
          W * (W ^ (m + 1) * ((m.choose (i + 1) : ℝ) * Y ^ (i + j + 2 - m) +
            (m.choose j : ℝ) * X ^ (i + j + 2 - m))) := by
        intro m _
        rw [Nat.choose_succ_succ, Nat.choose_succ_succ,
          show i + j + 2 + 1 - (m + 1) = i + j + 2 - m by lia]
        push_cast
        ring
      rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, ← h1, ← ihj]
      simp only [Nat.choose_zero_succ, Nat.cast_zero]
      linear_combination X ^ (i + 1) * Y ^ (j + 1) * h

/-- The double sum without the equal terms, `z > y`. -/
theorem hasSum_strict_all {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) : HasSum (fun n : ℕ ↦
    1 / ((n : ℝ) + 1 + 1) ^ k * ∑ i ∈ range (n + 1), 1 / ((i : ℝ) + 1) ^ l)
    (q k l - p (k + l)) := by
  rcases hl.eq_or_lt with rfl | h
  · simpa only [H, pow_one] using hasSum_strict_one hk
  · exact hasSum_strict hk h

/-- **The product of two simple sums**, by the resolution of fractions; the exponents are `i + 1`
and `j + 1`. -/
theorem product {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : p (i + 1) * p (j + 1) =
    ∑ m ∈ range (i + j + 1), ((m.choose i : ℝ) + m.choose j) *
      (q (m + 1) (i + j + 1 - m) - p (i + j + 2)) := by
  have s2 := summable_p (k := i + 1) (by lia)
  have s3 := summable_p (k := j + 1) (by lia)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = (fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ (i + 1)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = (fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ (j + 1)) := ⟨_, rfl⟩
  have h1 : HasSum (fun n ↦ ∑ x ∈ antidiagonal n, f x.1 * g x.2) (p (i + 1) * p (j + 1)) := by
    rw [← hf] at s2
    rw [← hg] at s3
    have hm := s2.mul_of_nonneg s3 (fun z ↦ by rw [hf]; positivity) (fun z ↦ by rw [hg]; positivity)
    have := (summable_sum_mul_antidiagonal_of_summable_mul hm).hasSum
    rw [← s2.tsum_mul_tsum_eq_tsum_sum_antidiagonal s3 hm] at this
    have e2 : ∑' z, f z = p (i + 1) := by rw [hf, p]
    have e3 : ∑' z, g z = p (j + 1) := by rw [hg, p]
    rwa [e2, e3] at this
  rw [hf, hg] at h1
  have h2 : HasSum (fun n : ℕ ↦ ∑ m ∈ range (i + j + 1), ((m.choose i : ℝ) + m.choose j) *
      (1 / ((n : ℝ) + 1 + 1) ^ (m + 1) * ∑ r ∈ range (n + 1), 1 / ((r : ℝ) + 1) ^ (i + j + 1 - m)))
      (∑ m ∈ range (i + j + 1), ((m.choose i : ℝ) + m.choose j) *
        (q (m + 1) (i + j + 1 - m) - p (i + j + 2))) := by
    refine hasSum_sum fun m hm ↦ ?_
    have hm' := mem_range.1 hm
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · rw [Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt hj]
      simp
    · have := (hasSum_strict_all (k := m + 1) (l := i + j + 1 - m) (by lia) (by lia)).mul_left
        ((m.choose i : ℝ) + m.choose j)
      rwa [show m + 1 + (i + j + 1 - m) = i + j + 2 by lia] at this
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  have a1 : ∀ f : ℕ → ℝ, ∑ i ∈ range (n + 1), f i = ∑ x ∈ antidiagonal n, f x.1 := fun f ↦
    (Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x ↦ f x.1) n).symm
  have a2 : ∀ f : ℕ → ℝ, ∑ i ∈ range (n + 1), f i = ∑ x ∈ antidiagonal n, f x.2 := fun f ↦ by
    rw [a1, ← Nat.sum_antidiagonal_swap]; rfl
  have h3 : ∀ x ∈ antidiagonal n, 1 / ((x.1 : ℝ) + 1) ^ (i + 1) * (1 / ((x.2 : ℝ) + 1) ^ (j + 1)) =
      ∑ m ∈ range (i + j + 1), 1 / ((n : ℝ) + 1 + 1) ^ (m + 1) *
        ((m.choose i : ℝ) * (1 / ((x.2 : ℝ) + 1) ^ (i + j + 1 - m)) +
          (m.choose j : ℝ) * (1 / ((x.1 : ℝ) + 1) ^ (i + j + 1 - m))) := by
    intro x hx
    have hn : (n : ℝ) + 1 + 1 = (x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1) := by
      rw [← mem_antidiagonal.1 hx]; push_cast; ring
    rw [hn]
    have h := resolve (X := 1 / ((x.1 : ℝ) + 1)) (Y := 1 / ((x.2 : ℝ) + 1))
      (W := 1 / ((x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1))) (by field_simp; ring) i j
    simpa only [one_div_pow] using h
  rw [sum_congr rfl h3, sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← a1 fun r ↦ 1 / ((r : ℝ) + 1) ^ _,
    ← a2 fun r ↦ 1 / ((r : ℝ) + 1) ^ _]
  ring

/-! ### The alternating sums of binomial coefficients -/

theorem alternating_one (N m i : ℕ) (hm : m ≤ N) :
    ∑ a ∈ range (N + 1), (-1 : ℝ) ^ a * a.choose i * m.choose a =
      if m = i then (-1) ^ i else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ ↦ (x.choose i : ℤ)) m 0
  rw [fwdDiff_iter_choose_zero] at h
  have h2 : ∑ a ∈ range (N + 1), (-1 : ℝ) ^ a * a.choose i * m.choose a =
      ∑ a ∈ range (m + 1), (-1 : ℝ) ^ a * a.choose i * m.choose a := by
    refine (sum_subset (range_mono (by lia)) fun a _ ha ↦ ?_).symm
    have ha' : m < a := by simpa [Nat.lt_succ_iff] using ha
    rw [Nat.choose_eq_zero_of_lt ha']
    simp
  have h3 : ∑ a ∈ range (m + 1), (-1 : ℝ) ^ a * a.choose i * m.choose a =
      (-1) ^ m * ((if m = i then 1 else 0 : ℤ) : ℝ) := by
    rw [h]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c, m = a + c := ⟨m - a, by have := mem_range.1 ha; lia⟩
    have e : ((-1 : ℝ) ^ c) * (-1) ^ c = 1 := by rw [← mul_pow]; simp
    simp only [Nat.add_sub_cancel_left, zero_add, smul_eq_mul, mul_one, pow_add]
    push_cast
    linear_combination (-(-1 : ℝ) ^ a * a.choose i * (a + c).choose a) * e
  rw [h2, h3]
  split_ifs with h4
  · rw [h4]; simp
  · simp

theorem alternating_two (r K t : ℕ) (h : r ≤ K + t) :
    ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * r.choose j * (K + t - j).choose K =
      (K + t - r).choose t := by
  induction r generalizing t with
  | zero =>
    simp only [zero_add, sum_range_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    rw [Nat.choose_symm_add]
  | succ r ih =>
    have e : ∑ j ∈ range (r + 1 + 1), (-1 : ℝ) ^ j * (r + 1).choose j * (K + t - j).choose K =
        ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * r.choose j * (K + t - j).choose K -
          ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * r.choose j * (K + t - (j + 1)).choose K := by
      rw [sum_range_succ']
      have e1 : ∀ j ∈ range (r + 1), (-1 : ℝ) ^ (j + 1) * (r + 1).choose (j + 1) *
          (K + t - (j + 1)).choose K =
          (-1 : ℝ) ^ (j + 1) * r.choose (j + 1) * (K + t - (j + 1)).choose K -
          (-1 : ℝ) ^ j * r.choose j * (K + t - (j + 1)).choose K := by
        intro j _
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      rw [sum_congr rfl e1, sum_sub_distrib]
      have e2 := sum_range_succ' (fun j ↦
        (-1 : ℝ) ^ j * r.choose j * (K + t - j).choose K) (r + 1)
      rw [sum_range_succ, Nat.choose_succ_self] at e2
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul] at e2 ⊢
      linarith
    rw [e, ih t (by lia)]
    cases t with
    | zero =>
      have e3 : ∀ j ∈ range (r + 1),
          (-1 : ℝ) ^ j * r.choose j * (K + 0 - (j + 1)).choose K = 0 := by
        intro j _
        rw [Nat.choose_eq_zero_of_lt (show K + 0 - (j + 1) < K by lia)]
        simp
      rw [sum_congr rfl e3]
      simp
    | succ t =>
      have e3 : ∀ j ∈ range (r + 1), (-1 : ℝ) ^ j * r.choose j *
          (K + (t + 1) - (j + 1)).choose K = (-1 : ℝ) ^ j * r.choose j * (K + t - j).choose K := by
        intro j _
        rw [show K + (t + 1) - (j + 1) = K + t - j by lia]
      rw [sum_congr rfl e3, ih t (by lia),
        show K + (t + 1) - r = K + (t + 1) - (r + 1) + 1 by lia, Nat.choose_succ_succ,
        show K + (t + 1) - (r + 1) = K + t - r by lia]
      push_cast
      ring

theorem stick (N k : ℕ) :
    ((N + 1).choose (k + 1) : ℝ) = ∑ a ∈ range (N + 1), (a.choose k : ℝ) := by
  induction N with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [Nat.choose_eq_zero_of_lt (by lia)]; simp
  | succ N ih => rw [sum_range_succ, ← ih, Nat.choose_succ_succ (N + 1)]; push_cast; ring

/-! ### The solution of the equations -/

/-- The two relations give the difference of the two sums with the exponents exchanged. The number
`Z i` stands for the double sum with the exponents `i + 1` and `M − i + 1`. -/
theorem solve {M : ℕ} (hM : Odd M) {Z P : ℕ → ℝ} {z : ℝ}
    (hP : ∀ i ≤ M, P i = Z i + Z (M - i) + z)
    (hS : ∀ i ≤ M, P i = ∑ m ∈ range (M + 1), ((m.choose i : ℝ) + m.choose (M - i)) * Z m)
    {i : ℕ} (hi : i ≤ M) :
    (-1) ^ (i + 1) * (Z i - Z (M - i)) = P i + (M + 2).choose (i + 1) * z -
      ∑ a ∈ range (M + 1), (1 + (-1) ^ a) * ((a.choose i : ℝ) + a.choose (M - i)) * P a := by
  have key : ∀ i ≤ M, (-1) ^ (i + 1) * Z i =
      ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * P a -
      ∑ a ∈ range (M + 1), (a.choose (M - i) : ℝ) * P a + (M + 1).choose (M - i + 1) * z +
      ∑ m ∈ range (M + 1), (m.choose (M - i) : ℝ) * Z m := by
    intro i hi
    have e1 : ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * P a =
        ∑ m ∈ range (M + 1), Z m * (-(∑ a ∈ range (M + 1), (-1 : ℝ) ^ a * a.choose i * m.choose a) +
          ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * m.choose (M - a)) := by
      have : ∀ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * P a =
          ∑ m ∈ range (M + 1), Z m * (-((-1 : ℝ) ^ a * a.choose i * m.choose a) +
            (-1 : ℝ) ^ (a + 1) * a.choose i * m.choose (M - a)) := by
        intro a ha
        rw [hS a (by have := mem_range.1 ha; lia), mul_sum]
        exact sum_congr rfl fun m _ ↦ by ring
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← mul_sum, sum_add_distrib, sum_neg_distrib]
    have e2 : ∀ m ∈ range (M + 1), ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i *
        m.choose (M - a) = (M - m).choose (M - i) := by
      intro m hm
      have hm' : m ≤ M := by have := mem_range.1 hm; lia
      have h := alternating_two m i (M - i) (by lia)
      rw [show i + (M - i) = M by lia] at h
      have h8 := (sum_subset (range_mono (show m + 1 ≤ M + 1 by lia))
        (f := fun j ↦ (-1 : ℝ) ^ j * m.choose j * (M - j).choose i) fun a _ ha ↦ by
          have ha' : m < a := by simpa [Nat.lt_succ_iff] using ha
          rw [Nat.choose_eq_zero_of_lt ha']; simp).symm.trans h
      rw [← sum_range_reflect]
      refine (sum_congr rfl fun j hj ↦ ?_).trans h8
      have hj' : j ≤ M := by have := mem_range.1 hj; lia
      rw [show M + 1 - 1 - j = M - j by lia, show M - (M - j) = j by lia]
      have e3 : (-1 : ℝ) ^ (M - j + 1) = (-1) ^ j := by
        obtain ⟨c, hc⟩ : ∃ c, M = j + c := ⟨M - j, by lia⟩
        obtain ⟨d, hd⟩ := hM
        have h4 : (-1 : ℝ) ^ (c + 1) * (-1) ^ j = 1 := by
          rw [← pow_add, show c + 1 + j = 2 * (d + 1) by lia, pow_mul]; simp
        have h5 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
        rw [show M - j = c by lia]
        linear_combination (-1 : ℝ) ^ j * h4 - (-1 : ℝ) ^ (c + 1) * h5
      rw [e3]
      ring
    have e4 : ∑ m ∈ range (M + 1), Z m * ((M - m).choose (M - i) : ℝ) =
        ∑ a ∈ range (M + 1), (a.choose (M - i) : ℝ) * P a - (M + 1).choose (M - i + 1) * z -
          ∑ m ∈ range (M + 1), (m.choose (M - i) : ℝ) * Z m := by
      have h6 : ((M + 1).choose (M - i + 1) : ℝ) = ∑ a ∈ range (M + 1), (a.choose (M - i) : ℝ) := by
        exact stick M (M - i)
      rw [← sum_range_reflect, h6, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha ↦ ?_
      have ha' : a ≤ M := by have := mem_range.1 ha; lia
      rw [show M + 1 - 1 - a = M - a by lia, show M - (M - a) = a by lia, hP a ha']
      ring
    have e5 : ∑ m ∈ range (M + 1), Z m * ((M - m).choose (M - i) : ℝ) - (-1) ^ i * Z i =
        ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * P a := by
      have e6 : ∀ m ∈ range (M + 1), Z m *
          (-(∑ a ∈ range (M + 1), (-1 : ℝ) ^ a * a.choose i * m.choose a) +
            ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * m.choose (M - a)) =
          Z m * (-(if m = i then (-1) ^ i else 0) + ((M - m).choose (M - i) : ℝ)) := by
        intro m hm
        rw [e2 m hm, alternating_one M m i (by have := mem_range.1 hm; lia)]
      rw [e1, sum_congr rfl e6]
      simp only [mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, mul_ite, mul_zero,
        sum_ite_eq', mem_range]
      rw [ite_eq_left (by lia)]
      ring
    rw [pow_succ]
    linarith
  have k1 := key i hi
  have k2 := key (M - i) (by lia)
  rw [show M - (M - i) = i by lia] at k2
  have s1 : (-1 : ℝ) ^ (M - i + 1) = -(-1) ^ (i + 1) := by
    obtain ⟨d, hd⟩ := hM
    have h4 : (-1 : ℝ) ^ (M - i + 1) * (-1) ^ (i + 1) = -1 := by
      rw [← pow_add, show M - i + 1 + (i + 1) = 2 * (d + 1) + 1 by lia, pow_succ, pow_mul]; simp
    have h5 : (-1 : ℝ) ^ (i + 1) * (-1) ^ (i + 1) = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℝ) ^ (i + 1) * h4 - (-1 : ℝ) ^ (M - i + 1) * h5
  rw [s1] at k2
  have hc : ((M + 2).choose (i + 1) : ℝ) = (M + 1).choose (M - i + 1) + (M + 1).choose (i + 1) := by
    rw [Nat.choose_succ_succ, ← Nat.choose_symm (show i ≤ M + 1 by lia),
      show M + 1 - i = M - i + 1 by lia]
    push_cast
    rfl
  have hT := hS i hi
  simp only [add_mul, sum_add_distrib] at hT
  have hR : ∑ a ∈ range (M + 1), (1 + (-1) ^ a) * ((a.choose i : ℝ) + a.choose (M - i)) * P a =
      ∑ a ∈ range (M + 1), (a.choose i : ℝ) * P a +
      ∑ a ∈ range (M + 1), (a.choose (M - i) : ℝ) * P a -
      ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose i * P a -
      ∑ a ∈ range (M + 1), (-1 : ℝ) ^ (a + 1) * a.choose (M - i) * P a := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [hR, hc]
  linarith

/-! ### The rule -/

/-- The double sum without the equal terms, the exponents being `i + 1` and `M − i + 1`; the one
that does not converge is replaced by `0`. -/
noncomputable def Z (M i : ℕ) : ℝ := if i = 0 then 0 else q (i + 1) (M - i + 1) - p (M + 2)

theorem Z_add {M i : ℕ} (h1 : 1 ≤ i) (h2 : i < M) :
    Z M i + Z M (M - i) + p (M + 2) = p (i + 1) * p (M - i + 1) := by
  have h := exchange (m := i + 1) (n := M - i + 1) (by lia) (by lia)
  rw [Z, Z, ite_eq_right (by lia), ite_eq_right (by lia), show M - (M - i) = i by lia]
  rw [show i + 1 + (M - i + 1) = M + 2 by lia] at h
  linarith

/-- The sum of all the double sums of an order, without the equal terms, is the simple sum. -/
theorem sum_Z {M : ℕ} (hM : 1 ≤ M) : ∑ m ∈ range (M + 1), Z M m = p (M + 2) := by
  have h := section_22 (m := M + 1) (by lia)
  have h1 : ∑ k ∈ Ico 2 (M + 1), p k * p (M + 1 + 1 - k) =
      ∑ i ∈ Ico 1 M, p (i + 1) * p (M - i + 1) := by
    rw [← sum_Ico_add' (fun k ↦ p k * p (M + 1 + 1 - k)) 1 M 1]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_Ico.1 hi
    rw [show M + 1 + 1 - (i + 1) = M - i + 1 by lia]
  have h2 : ∑ i ∈ Ico 1 M, p (i + 1) * p (M - i + 1) =
      ∑ i ∈ Ico 1 M, Z M i + ∑ i ∈ Ico 1 M, Z M (M - i) + (M - 1 : ℝ) * p (M + 2) := by
    have e : ((M : ℝ) - 1) * p (M + 2) = ∑ _i ∈ Ico 1 M, p (M + 2) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      push_cast [hM]
      ring
    rw [e, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_Ico.1 hi
    rw [Z_add this.1 this.2]
  have h3 : ∑ i ∈ Ico 1 M, Z M (M - i) = ∑ i ∈ Ico 1 M, Z M i := by
    refine sum_nbij' (fun i ↦ M - i) (fun i ↦ M - i) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      have := mem_Ico.1 hi
    · exact mem_Ico.2 (by lia)
    · exact mem_Ico.2 (by lia)
    · lia
    · lia
    · rfl
  have h4 : ∑ m ∈ range (M + 1), Z M m = ∑ i ∈ Ico 1 M, Z M i + Z M M := by
    rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by lia)]
    simp [Z]
  have h5 : Z M M = q (M + 1) 1 - p (M + 2) := by
    rw [Z, ite_eq_right (by lia), Nat.sub_self]
  rw [h1, h2, h3] at h
  push_cast at h
  rw [h4, h5]
  rw [show M + 1 + 1 = M + 2 by ring] at h
  linarith

/-- Only the even places count. -/
theorem sum_even (g : ℕ → ℝ) (L : ℕ) : ∑ a ∈ range (2 * L + 1 + 1), (1 + (-1) ^ a) * g a =
    2 * ∑ r ∈ range (L + 1), g (2 * r) := by
  induction L with
  | zero => norm_num [sum_range_succ]
  | succ L ih =>
    have h0 : (-1 : ℝ) ^ (2 * (L + 1)) = 1 := by rw [pow_mul]; simp
    have h1 : (-1 : ℝ) ^ (2 * (L + 1) + 1) = -1 := by rw [pow_succ, h0, one_mul]
    rw [show 2 * L + 1 + 1 = 2 * (L + 1) by ring] at ih
    rw [sum_range_succ, sum_range_succ, ih, sum_range_succ _ (L + 1), h0, h1]
    ring

/-- The difference of the two sums with the exponents exchanged, for an odd order `2L + 3`. -/
theorem difference {m n L : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m + n = 2 * L + 3) :
    (-1) ^ m * (q m n - q n m) = p m * p n + (m + n).choose n * p (m + n) -
      2 * ∑ r ∈ range L, (((2 * r + 2).choose (n - 1) : ℝ) + (2 * r + 2).choose (m - 1)) *
        (p (2 * r + 3) * p (2 * L - 2 * r)) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by lia⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by lia⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * L + 1 := ⟨_, rfl⟩
  have hj : j = M - i := by lia
  have hs := solve (M := M) ⟨L, hM⟩ (Z := Z M) (P := fun i ↦ Z M i + Z M (M - i) + p (M + 2))
    (z := p (M + 2)) (fun _ _ ↦ rfl) (fun a ha ↦ ?_) (i := i) (by lia)
  · rw [hM, sum_congr rfl fun a _ ↦ mul_assoc _ _ _, sum_even fun a ↦
      ((a.choose i : ℝ) + a.choose (2 * L + 1 - i)) *
        (Z (2 * L + 1) a + Z (2 * L + 1) (2 * L + 1 - a) + p (2 * L + 1 + 2)), sum_range_succ',
      ← hM, ← hj] at hs
    rw [mul_zero, Nat.choose_eq_zero_of_lt (show 0 < i by lia),
      Nat.choose_eq_zero_of_lt (show 0 < j by lia)] at hs
    have e1 : Z M i - Z M j = q (i + 1) (j + 1) - q (j + 1) (i + 1) := by
      rw [Z, Z, ite_eq_right (by lia), ite_eq_right (by lia), ← hj, show M - j = i by lia]
      ring
    have e0 : Z M i + Z M j + p (M + 2) = p (i + 1) * p (j + 1) := by
      rw [hj, Z_add (by lia) (by lia)]
    have e2 : ∀ r ∈ range L, (((2 * (r + 1)).choose i : ℝ) + (2 * (r + 1)).choose j) *
        (Z M (2 * (r + 1)) + Z M (M - 2 * (r + 1)) + p (M + 2)) =
        (((2 * r + 2).choose (j + 1 - 1) : ℝ) + (2 * r + 2).choose (i + 1 - 1)) *
          (p (2 * r + 3) * p (2 * L - 2 * r)) := by
      intro r hr
      have := mem_range.1 hr
      rw [Z_add (by lia) (by lia), show M - 2 * (r + 1) + 1 = 2 * L - 2 * r by lia,
        show 2 * (r + 1) = 2 * r + 2 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
    have e3 : (M + 2).choose (i + 1) = (M + 2).choose (j + 1) :=
      Nat.choose_symm_of_eq_add (by lia)
    rw [sum_congr rfl e2, e1, e3, e0] at hs
    rw [show i + 1 + (j + 1) = M + 2 by lia, hs]
    push_cast
    ring
  · -- the equations between the double sums
    rcases Nat.eq_zero_or_pos a with rfl | h1
    · have e : ∀ m ∈ range (M + 1), ((m.choose 0 : ℝ) + m.choose (M - 0)) * Z M m =
          Z M m + if m = M then Z M M else 0 := by
        intro m hm
        have := mem_range.1 hm
        rcases eq_or_ne m M with rfl | h2
        · simp; ring
        · rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (show m < M by lia)]
          simp [h2]
      rw [sum_congr rfl e, sum_add_distrib, sum_Z (by lia), sum_ite_eq' (range (M + 1)) M,
        ite_eq_left (mem_range.2 (by lia)), Nat.sub_zero, show Z M 0 = 0 by simp [Z]]
      ring
    · rcases ha.eq_or_lt with rfl | h2
      · have e : ∀ m ∈ range (a + 1), ((m.choose a : ℝ) + m.choose (a - a)) * Z a m =
            Z a m + if m = a then Z a a else 0 := by
          intro m hm
          have := mem_range.1 hm
          rcases eq_or_ne m a with rfl | h2
          · simp; ring
          · rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (show m < a by lia)]
            simp [h2]
        rw [sum_congr rfl e, sum_add_distrib, sum_Z (by lia), sum_ite_eq' (range (a + 1)) a,
          ite_eq_left (mem_range.2 (by lia)), Nat.sub_self, show Z a 0 = 0 by simp [Z]]
        ring
      · rw [Z_add h1 h2, product h1 (show 1 ≤ M - a by lia), show a + (M - a) = M by lia]
        refine sum_congr rfl fun m hm ↦ ?_
        have := mem_range.1 hm
        rcases Nat.eq_zero_or_pos m with rfl | h3
        · rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt (show 0 < M - a by lia)]
          simp
        · rw [Z, ite_eq_right (by lia), show M + 1 - m = M - m + 1 by lia]

/-- **§§ 36 and 37, case I**: `m` even, `m + n` odd. The brackets have the sign `−`. -/
@[euler "E477, 183, 184"]
theorem general_even {m n L : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m + n = 2 * L + 3) (he : Even m) :
    q m n = p m * p n + 1 / 2 * (1 + (m + n).choose n) * p (m + n) -
      ∑ r ∈ range L, (((2 * r + 2).choose (n - 1) : ℝ) + (2 * r + 2).choose (m - 1)) *
        (p (2 * r + 3) * p (2 * L - 2 * r)) := by
  have h1 := difference hm hn h
  have h2 := exchange (m := m) (n := n) (by lia) (by lia)
  rw [he.neg_one_pow] at h1
  linarith

/-- **§§ 36 and 37, case II**: `m` odd, `m + n` odd. The brackets have the sign `+`. -/
@[euler "E477, 183, 185"]
theorem general_odd {m n L : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m + n = 2 * L + 3) (ho : Odd m) :
    q m n = 1 / 2 * (1 - (m + n).choose n) * p (m + n) +
      ∑ r ∈ range L, (((2 * r + 2).choose (n - 1) : ℝ) + (2 * r + 2).choose (m - 1)) *
        (p (2 * r + 3) * p (2 * L - 2 * r)) := by
  have h1 := difference hm hn h
  have h2 := exchange (m := m) (n := n) (by lia) (by lia)
  rw [ho.neg_one_pow] at h1
  linarith

/-- **p. 179**, the order seven: `C = 18` and `D = 17`, for `m = 4` and `m = 3`. -/
@[euler "E477, 179"]
theorem order_seven : q 4 3 = 18 * p 7 - 10 * (p 2 * p 5) ∧
    q 3 4 = -17 * p 7 + 10 * (p 2 * p 5) + p 3 * p 4 := by
  have h1 := general_even (m := 4) (n := 3) (L := 2) (by lia) (by lia) rfl ⟨2, rfl⟩
  have h2 := general_odd (m := 3) (n := 4) (L := 2) (by lia) (by lia) rfl ⟨1, rfl⟩
  norm_num [sum_range_succ, Nat.choose] at h1 h2
  constructor <;> linarith

end Euler.E477
