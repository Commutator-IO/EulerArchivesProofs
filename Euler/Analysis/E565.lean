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
# Euler, E565: the sum `1 + 1/3 + 1/7 + 1/15 + …` is irrational (§ 2, p. 32)

Leonhard Euler, « De plurimis quantitatibus transcendentibus, quas nullo modo per formulas
integrales exprimere licet », Acta academiae scientiarum imperialis Petropolitanae 4, part II
(1784), pp. 31–37.

**What the page states.** Of the sum of the reciprocals of `2ᵏ − 1`: « facile autem intelligitur,
eam neque esse rationalem, neque ad numeros irrationales referri posse », it is easily understood to
be neither rational nor an irrational number of algebra. No proof is given.

**What this file proves.** The sum of `1/(Qᵏ − 1)` is irrational for every whole number `Q ≥ 2`
(`irrational_sum`), and so is Euler's (`section_2`). For `T = Q, Q², Q³, …` the function
`(T − Q)⋯(T − Qⁿ) / (Tⁿ (T − 1)(QT − 1)⋯(QⁿT − 1))` is summed in two ways. Its partial fractions
give `αS − β`,
where `α` and `β` become whole numbers on multiplication by the square of `(Q − 1)⋯(Qⁿ − 1)`; and
its size, with that factor, is less than `2/2ⁿ`, but it is not zero.

**Already known.** Erdős proved the irrationality for `Q = 2` in 1948, and Borwein for every `Q` in
1992. The proof here is of the second kind, by rational approximations.

**Limits.** That the sum is not algebraic, the other half of the sentence, is not treated; we know
of no proof.
-/

open Finset Polynomial

namespace Euler.E565

/-- The whole numbers among the real numbers. -/
abbrev Z : Subring ℝ := (Int.castRingHom ℝ).range

theorem int_mem (z : ℤ) : (z : ℝ) ∈ Z := ⟨z, rfl⟩

theorem nat_mem (z : ℕ) : (z : ℝ) ∈ Z := ⟨z, by simp⟩

/-- The product `(Q − 1)(Q² − 1)⋯(Qⁿ − 1)`. -/
def D (Q : ℤ) (n : ℕ) : ℤ := ∏ i ∈ range n, (Q ^ (i + 1) - 1)

theorem D_succ (Q : ℤ) (n : ℕ) : D Q (n + 1) = D Q n * (Q ^ (n + 1) - 1) := prod_range_succ _ _

/-- The binomial coefficients of Gauss are whole numbers. -/
theorem D_mul_dvd (Q : ℤ) (s : ℕ) : ∀ j m : ℕ, j + m = s → D Q j * D Q m ∣ D Q (j + m) := by
  induction s with
  | zero =>
    intro j m h
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ m = 0 := by lia
    simp [D]
  | succ s ih =>
    intro j m h
    rcases j with _ | j
    · simp [D]
    rcases m with _ | m
    · simp [D]
    obtain ⟨a, ha⟩ := ih j (m + 1) (by lia)
    obtain ⟨b, hb⟩ := ih (j + 1) m (by lia)
    rw [show j + 1 + (m + 1) = (j + m + 1) + 1 by ring, D_succ Q (j + m + 1)]
    rw [show j + (m + 1) = j + m + 1 by ring] at ha
    rw [show j + 1 + m = j + m + 1 by ring] at hb
    refine ⟨a + Q ^ (j + 1) * b, ?_⟩
    rw [show Q ^ (j + m + 1 + 1) - 1 = (Q ^ (j + 1) - 1) + Q ^ (j + 1) * (Q ^ (m + 1) - 1) by ring,
      mul_add]
    nth_rewrite 1 [ha]
    rw [hb, D_succ Q j, D_succ Q m]
    ring

/-- Each factor divides the product. -/
theorem dvd_D (Q : ℤ) {n s : ℕ} (h0 : 0 < s) (h : s ≤ n) : Q ^ s - 1 ∣ D Q n := by
  obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by lia⟩
  exact dvd_prod_of_mem (fun i ↦ Q ^ (i + 1) - 1) (mem_range.2 (by lia))

/-- Division of `P` by `E` according to the increasing powers. -/
theorem exists_div (P E : ℤ[X]) (hE : IsUnit (E.coeff 0)) (n : ℕ) :
    ∃ B W : ℤ[X], B.degree < n ∧ P = E * B + X ^ n * W := by
  obtain ⟨u, hu⟩ := hE
  induction n with
  | zero => exact ⟨0, P, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B, W, hB, h⟩ := ih
    set c : ℤ := (↑u⁻¹ : ℤ) * W.coeff 0 with hc
    have hd : X ∣ W - E * C c := by
      rw [X_dvd_iff, coeff_sub, coeff_mul_C, ← hu, hc, ← mul_assoc, Units.mul_inv, one_mul,
        sub_self]
    obtain ⟨V, hV⟩ := hd
    refine ⟨B + C c * X ^ n, V, ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt (hB.trans (by exact_mod_cast n.lt_succ_self)) ?_)
      exact (degree_C_mul_X_pow_le n c).trans_lt (by exact_mod_cast n.lt_succ_self)
    · rw [h, pow_succ]
      linear_combination X ^ n * hV

variable {Q : ℕ}

theorem one_lt_pow' (hQ : 2 ≤ Q) (i : ℕ) : (1 : ℝ) < (Q : ℝ) ^ (i + 1) :=
  one_lt_pow₀ (by exact_mod_cast hQ) (by lia)

/-- The sum of `1/(Qᵏ − 1)` for `k ≥ 1`. -/
noncomputable def S (Q : ℕ) : ℝ := ∑' k : ℕ, 1 / ((Q : ℝ) ^ (k + 1) - 1)

/-- `Qᵐ⁺¹ − 1 ≥ Qᵐ`. -/
theorem pow_le (hQ : 2 ≤ Q) (m : ℕ) : (Q : ℝ) ^ m ≤ (Q : ℝ) ^ (m + 1) - 1 := by
  have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ m := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

theorem summable_S (hQ : 2 ≤ Q) : Summable fun k : ℕ ↦ 1 / ((Q : ℝ) ^ (k + 1) - 1) := by
  have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (r := (Q : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith)))
  · exact one_div_nonneg.2 (by linarith [one_lt_pow' hQ k])
  · rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le hQ k)

/-- The numerator `(T − Q)⋯(T − Qⁿ)`. -/
noncomputable def P (Q n : ℕ) : ℤ[X] := ∏ i ∈ range n, (X - C ((Q : ℤ) ^ (i + 1)))

/-- The denominator `(T − 1)(QT − 1)⋯(QⁿT − 1)`. -/
noncomputable def E (Q n : ℕ) : ℤ[X] := ∏ j ∈ range (n + 1), (C ((Q : ℤ) ^ j) * X - 1)

/-- The value at a real number. -/
noncomputable abbrev ev (F : ℤ[X]) (T : ℝ) : ℝ := F.eval₂ (Int.castRingHom ℝ) T

theorem ev_P (n : ℕ) (T : ℝ) : ev (P Q n) T = ∏ i ∈ range n, (T - (Q : ℝ) ^ (i + 1)) := by
  simp [P, eval₂_finsetProd, eval₂_pow]

theorem ev_E (n : ℕ) (T : ℝ) : ev (E Q n) T = ∏ j ∈ range (n + 1), ((Q : ℝ) ^ j * T - 1) := by
  simp [E, eval₂_finsetProd, eval₂_pow]

theorem unit_E (n : ℕ) : IsUnit ((E Q n).coeff 0) := by
  rw [coeff_zero_eq_eval_zero, E, eval_prod]
  simp

/-- The coefficients of the partial fractions. -/
noncomputable def A (Q n : ℕ) (W : ℤ[X]) (j : ℕ) : ℝ :=
  ev W ((Q : ℝ) ^ j)⁻¹ / ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1)

/-- The partial fractions, by Lagrange's interpolation. -/
theorem partial_fractions (hQ : 2 ≤ Q) {n : ℕ} {W : ℤ[X]} (hW : W.natDegree ≤ n) {T : ℝ}
    (hT : 1 < T) : ev W T / ev (E Q n) T =
      ∑ j ∈ range (n + 1), A Q n W j * (1 / ((Q : ℝ) ^ j * T - 1)) := by
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQ0 : ∀ j : ℕ, (Q : ℝ) ^ j ≠ 0 := fun j ↦ by positivity
  have hne : ∀ j : ℕ, (Q : ℝ) ^ j * T - 1 ≠ 0 := fun j ↦ by
    have : (1 : ℝ) ≤ (Q : ℝ) ^ j := one_le_pow₀ hQ1.le
    nlinarith
  have hinj : Set.InjOn (fun j : ℕ ↦ ((Q : ℝ) ^ j)⁻¹) (range (n + 1)) := fun a _ b _ h ↦
    pow_right_injective₀ (by linarith) hQ1.ne' (inv_injective h)
  have hL := Lagrange.eq_interpolate (f := W.map (Int.castRingHom ℝ)) hinj (by
    rw [card_range]
    exact degree_map_le.trans_lt (degree_le_natDegree.trans_lt (by exact_mod_cast by lia)))
  have hL' := congrArg (eval T) hL
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_map] at hL'
  rw [ev, hL', sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [eval_mul, eval_C, eval_map, Lagrange.basis, eval_prod, ev_E, ← mul_prod_erase _ _ hj, A]
  have hd : ∏ l ∈ (range (n + 1)).erase j, eval T (Lagrange.basisDivisor ((Q : ℝ) ^ j)⁻¹
      ((Q : ℝ) ^ l)⁻¹) = (∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * T - 1)) /
        ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun l hl ↦ ?_
    have hlj : ((Q : ℝ) ^ j)⁻¹ - ((Q : ℝ) ^ l)⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦
      (mem_erase.1 hl).1 (hinj (mem_erase.1 hl).2 hj h.symm)
    have h2 : (Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1 =
        (Q : ℝ) ^ l * (((Q : ℝ) ^ j)⁻¹ - ((Q : ℝ) ^ l)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ (hQ0 l)]
    have h3 : (Q : ℝ) ^ l * T - 1 = (Q : ℝ) ^ l * (T - ((Q : ℝ) ^ l)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ (hQ0 l)]
    rw [h2, h3, mul_div_mul_left _ _ (hQ0 l), Lagrange.basisDivisor]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rw [div_eq_inv_mul]
  rw [hd]
  have hp : ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * T - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun l _ ↦ hne l
  have := hne j
  generalize ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * T - 1) = u at *
  generalize ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1) = v
  generalize (Q : ℝ) ^ j * T - 1 = w at *
  rw [ev, mul_div_assoc, div_div, show v * (w * u) = u * (v * w) by ring, div_mul_cancel_left₀ hp]
  ring

theorem cast_D (n : ℕ) : ((D Q n : ℤ) : ℝ) = ∏ i ∈ range n, ((Q : ℝ) ^ (i + 1) - 1) := by
  simp [D]

/-- The denominators of the coefficients divide `(Q − 1)⋯(Qⁿ − 1)`. -/
theorem den_dvd (hQ : 2 ≤ Q) {n j : ℕ} (hj : j ≤ n) : ∃ z ∈ Z,
    z * ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1) = D Q n := by
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨c, hc⟩ := D_mul_dvd Q _ j m rfl
  let g : ℕ → ℝ := fun l ↦ if l = j then 1 else (Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1
  have e1 : ∏ l ∈ (range (j + m + 1)).erase j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1) =
      ∏ l ∈ range (j + m + 1), g l := by
    rw [← prod_erase (range (j + m + 1)) (f := g) (a := j) (by simp [g])]
    exact prod_congr rfl fun l hl ↦ by simp [g, (mem_erase.1 hl).1]
  have e2 : ∏ l ∈ range (j + m + 1), g l =
      (∏ l ∈ range j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1)) * (D Q m : ℝ) := by
    rw [show j + m + 1 = (j + 1) + m by ring, prod_range_add, prod_range_succ, cast_D]
    have h1 : g j = 1 := by simp [g]
    rw [h1, mul_one]
    congr 1
    · exact prod_congr rfl fun l hl ↦ by simp [g, (mem_range.1 hl).ne]
    · refine prod_congr rfl fun l _ ↦ ?_
      simp only [g, show j + 1 + l ≠ j by lia, ite_false]
      rw [show j + 1 + l = j + (l + 1) by ring, pow_add]
      field_simp
  have e3 : (∏ l ∈ range j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1)) *
      ∏ i ∈ range j, (-(Q : ℝ) ^ (i + 1)) = D Q j := by
    rw [← prod_range_reflect, ← prod_mul_distrib, cast_D]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have h : (Q : ℝ) ^ j = (Q : ℝ) ^ (j - 1 - i) * (Q : ℝ) ^ (i + 1) := by
      rw [← pow_add]; congr 1; lia
    rw [h]
    field_simp
    ring
  refine ⟨c * ∏ i ∈ range j, (-(Q : ℝ) ^ (i + 1)), mul_mem (int_mem c)
    (prod_mem fun i _ ↦ neg_mem (pow_mem (nat_mem Q) _)), ?_⟩
  rw [e1, e2, hc]
  push_cast
  rw [← e3]
  ring

/-- `(Q − 1)⋯(Qⁿ − 1)` times a coefficient is a whole number. -/
theorem D_mul_A (hQ : 2 ≤ Q) {n j : ℕ} (hj : j ≤ n) {B W : ℤ[X]}
    (h : P Q n = E Q n * B + X ^ n * W) : (D Q n : ℝ) * A Q n W j ∈ Z := by
  have hQ0 : (Q : ℝ) ^ j ≠ 0 := by positivity
  have hE : ev (E Q n) ((Q : ℝ) ^ j)⁻¹ = 0 := by
    rw [ev_E]
    exact prod_eq_zero (mem_range.2 (by lia : j < n + 1)) (by rw [mul_inv_cancel₀ hQ0, sub_self])
  have h1 := congrArg (fun F ↦ ev F ((Q : ℝ) ^ j)⁻¹) h
  simp only [ev, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X] at h1
  rw [show eval₂ (Int.castRingHom ℝ) ((Q : ℝ) ^ j)⁻¹ (E Q n) = 0 from hE, zero_mul, zero_add,
    show eval₂ (Int.castRingHom ℝ) ((Q : ℝ) ^ j)⁻¹ (P Q n) = _ from ev_P n _] at h1
  have hW : ev W ((Q : ℝ) ^ j)⁻¹ = ∏ i ∈ range n, (1 - (Q : ℝ) ^ j * (Q : ℝ) ^ (i + 1)) := by
    have h2 : ∏ i ∈ range n, (1 - (Q : ℝ) ^ j * (Q : ℝ) ^ (i + 1)) =
        ((Q : ℝ) ^ j) ^ n * ∏ i ∈ range n, (((Q : ℝ) ^ j)⁻¹ - (Q : ℝ) ^ (i + 1)) := by
      rw [← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by rw [mul_sub, mul_inv_cancel₀ hQ0]
    rw [h2, h1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ0, one_pow, one_mul]
  obtain ⟨z, hz, e⟩ := den_dvd hQ hj
  have hd : ∏ l ∈ (range (n + 1)).erase j, ((Q : ℝ) ^ l * ((Q : ℝ) ^ j)⁻¹ - 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, cast_D] at e
    refine prod_ne_zero_iff.2 (fun i _ ↦ ?_) e.symm
    exact (sub_pos.2 (one_lt_pow' hQ i)).ne'
  rw [A, ← e, mul_div_assoc', mul_right_comm, mul_div_assoc, div_self hd, mul_one, hW]
  exact mul_mem hz (prod_mem fun i _ ↦ sub_mem (one_mem _)
    (mul_mem (pow_mem (nat_mem Q) _) (pow_mem (nat_mem Q) _)))

/-- `(Q − 1)⋯(Qⁿ − 1)` divided by a factor is a whole number. -/
theorem D_div (hQ : 2 ≤ Q) {n s : ℕ} (h0 : 0 < s) (h : s ≤ n) :
    (D Q n : ℝ) * (1 / ((Q : ℝ) ^ s - 1)) ∈ Z := by
  obtain ⟨c, hc⟩ := dvd_D Q h0 h
  have : (Q : ℝ) ^ s - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ (by exact_mod_cast hQ) h0.ne')).ne'
  rw [hc]
  push_cast
  rw [show ((Q : ℝ) ^ s - 1) * c * (1 / ((Q : ℝ) ^ s - 1)) = c by field_simp]
  exact int_mem c

theorem hasSum_pole (hQ : 2 ≤ Q) (j : ℕ) :
    HasSum (fun t : ℕ ↦ 1 / ((Q : ℝ) ^ j * (Q : ℝ) ^ (t + 1) - 1))
      (S Q - ∑ k ∈ range j, 1 / ((Q : ℝ) ^ (k + 1) - 1)) := by
  refine ((hasSum_nat_add_iff' j).2 (summable_S hQ).hasSum).congr_fun fun t ↦ ?_
  rw [← pow_add]
  congr 3
  ring

theorem hasSum_power (hQ : 2 ≤ Q) {s : ℕ} (h0 : 0 < s) :
    HasSum (fun t : ℕ ↦ (((Q : ℝ) ^ (t + 1)) ^ s)⁻¹) (1 / ((Q : ℝ) ^ s - 1)) := by
  have h1 : (1 : ℝ) < (Q : ℝ) ^ s := one_lt_pow₀ (by exact_mod_cast hQ) h0.ne'
  have h := (hasSum_geometric_of_lt_one (r := ((Q : ℝ) ^ s)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ h1)).mul_left ((Q : ℝ) ^ s)⁻¹
  have h2 : (Q : ℝ) ^ s - 1 ≠ 0 := (sub_pos.2 h1).ne'
  have h3 : (Q : ℝ) ^ s ≠ 0 := by positivity
  convert h using 1
  · ext t
    rw [← pow_succ', inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  · field_simp

/-- The function that is summed. -/
noncomputable def R (Q n : ℕ) (T : ℝ) : ℝ := ev (P Q n) T / (T ^ n * ev (E Q n) T)

/-- The sum of `R` at `Q, Q², Q³, …`, in terms of the sum sought. -/
theorem hasSum_R (hQ : 2 ≤ Q) {n : ℕ} (hn : 0 < n) : ∃ V : ℝ, ∃ a ∈ Z, ∃ b ∈ Z,
    HasSum (fun t : ℕ ↦ R Q n ((Q : ℝ) ^ (t + 1))) V ∧ (D Q n : ℝ) ^ 2 * V = a * S Q - b := by
  obtain ⟨B, W, hB, h⟩ := exists_div (P Q n) (E Q n) (unit_E n) n
  have hBn : B.natDegree < n := by
    by_cases h0 : B = 0
    · simpa [h0] using hn
    · exact (natDegree_lt_iff_degree_lt h0).2 hB
  have hW : W.natDegree ≤ n := by
    by_cases h0 : W = 0
    · simp [h0]
    have e : X ^ n * W = P Q n - E Q n * B := by rw [h]; ring
    have hP : (P Q n).natDegree ≤ n := by
      refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans (by simp))
      exact (natDegree_X_sub_C _).le
    have hE : (E Q n).natDegree ≤ n + 1 := by
      refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans (by simp))
      compute_degree
    have h1 := natDegree_X_pow_mul n h0
    have h2 := natDegree_sub_le (P Q n) (E Q n * B)
    have h3 := natDegree_mul_le (p := E Q n) (q := B)
    rw [← e, h1] at h2
    lia
  have hs := (hasSum_sum (s := range n) fun s hs ↦ (hasSum_power hQ (s := n - s)
      (by have := mem_range.1 hs; lia)).mul_left ((B.coeff s : ℤ) : ℝ)).add
    (hasSum_sum (s := range (n + 1)) fun j _ ↦ (hasSum_pole hQ j).mul_left (A Q n W j))
  refine ⟨_, (D Q n : ℝ) * ∑ j ∈ range (n + 1), (D Q n : ℝ) * A Q n W j, ?_,
    (∑ j ∈ range (n + 1), ((D Q n : ℝ) * A Q n W j) *
      ∑ k ∈ range j, (D Q n : ℝ) * (1 / ((Q : ℝ) ^ (k + 1) - 1))) -
    (D Q n : ℝ) * ∑ s ∈ range n, ((B.coeff s : ℤ) : ℝ) *
      ((D Q n : ℝ) * (1 / ((Q : ℝ) ^ (n - s) - 1))), ?_, hs.congr_fun fun t ↦ ?_, ?_⟩
  · exact mul_mem (int_mem _) (sum_mem fun j hj ↦ D_mul_A hQ (by have := mem_range.1 hj; lia) h)
  · refine sub_mem (sum_mem fun j hj ↦ ?_) (mul_mem (int_mem _) (sum_mem fun s hs ↦ ?_))
    · have := mem_range.1 hj
      refine mul_mem (D_mul_A hQ (by lia) h) (sum_mem fun k hk ↦ ?_)
      exact D_div hQ (by lia) (by have := mem_range.1 hk; lia)
    · have := mem_range.1 hs
      exact mul_mem (int_mem _) (D_div hQ (by lia) (by lia))
  · set T : ℝ := (Q : ℝ) ^ (t + 1) with hT
    have hT1 : 1 < T := one_lt_pow' hQ t
    have hT0 : T ≠ 0 := by positivity
    have hE : ev (E Q n) T ≠ 0 := by
      rw [ev_E]
      refine prod_ne_zero_iff.2 fun j _ ↦ ?_
      have : (1 : ℝ) ≤ (Q : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (by lia : 1 ≤ Q))
      nlinarith
    have h1 : ev (P Q n) T = ev (E Q n) T * ev B T + T ^ n * ev W T := by
      rw [h]; simp only [ev, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
    have h2 : ∑ s ∈ range n, ((B.coeff s : ℤ) : ℝ) * (T ^ (n - s))⁻¹ = ev B T / T ^ n := by
      rw [ev, eval₂_eq_sum_range' _ hBn, sum_div]
      refine sum_congr rfl fun s hs ↦ ?_
      have : T ^ n = T ^ s * T ^ (n - s) := by
        rw [← pow_add]; congr 1; have := mem_range.1 hs; lia
      rw [this]
      simp only [eq_intCast]
      field_simp
    rw [h2, ← partial_fractions hQ hW hT1, R, h1]
    field_simp
  · simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
    simp only [mul_add, mul_sum, sum_mul, mul_sub]
    ring_nf
    simp only [mul_right_comm _ (S Q)]
    ring

/-- `R` vanishes at the first `n` places. -/
theorem R_zero {n t : ℕ} (h : t < n) : R Q n ((Q : ℝ) ^ (t + 1)) = 0 := by
  rw [R, ev_P, prod_eq_zero (mem_range.2 h) (sub_self _), zero_div]

theorem R_pos (hQ : 2 ≤ Q) (n u : ℕ) : 0 < R Q n ((Q : ℝ) ^ (u + n + 1)) := by
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hT : 1 < (Q : ℝ) ^ (u + n + 1) := one_lt_pow' hQ _
  rw [R, ev_P, ev_E]
  refine div_pos (prod_pos fun i hi ↦ sub_pos.2 ?_)
    (mul_pos (by positivity) (prod_pos fun j _ ↦ ?_))
  · exact pow_lt_pow_right₀ hQ1 (by have := mem_range.1 hi; lia)
  · have : (1 : ℝ) ≤ (Q : ℝ) ^ j := one_le_pow₀ hQ1.le
    nlinarith

/-- The size of `R`. -/
theorem R_le (hQ : 2 ≤ Q) (n u : ℕ) :
    (D Q n : ℝ) ^ 2 * R Q n ((Q : ℝ) ^ (u + n + 1)) ≤ (1 / 2) ^ n * (1 / 2) ^ u := by
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) < Q := by linarith
  set T : ℝ := (Q : ℝ) ^ (u + n + 1) with hT
  have hT0 : 0 < T := by positivity
  set M : ℝ := ∏ i ∈ range n, (Q : ℝ) ^ (i + 1) with hM
  have hM0 : 0 < M := prod_pos fun i _ ↦ by positivity
  have hD0 : 0 ≤ (D Q n : ℝ) := by
    rw [cast_D]; exact prod_nonneg fun i _ ↦ (sub_pos.2 (one_lt_pow' hQ i)).le
  have hD : (D Q n : ℝ) ≤ M := by
    rw [cast_D]
    exact prod_le_prod₀ (fun i _ ↦ (sub_pos.2 (one_lt_pow' hQ i)).le) fun i _ ↦ by linarith
  have hMn : M ≤ (Q : ℝ) ^ (n * n) := by
    have : M ≤ ∏ _i ∈ range n, (Q : ℝ) ^ n := prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦
      pow_le_pow_right₀ hQ1.le (by have := mem_range.1 hi; lia)
    rwa [prod_const, card_range, ← pow_mul] at this
  have hP : ev (P Q n) T ≤ T ^ n := by
    rw [ev_P]
    have : ∏ i ∈ range n, (T - (Q : ℝ) ^ (i + 1)) ≤ ∏ _i ∈ range n, T :=
      prod_le_prod₀ (fun i hi ↦ sub_nonneg.2 (pow_le_pow_right₀ hQ1.le
        (by have := mem_range.1 hi; lia))) fun i _ ↦ by
          have : (0 : ℝ) < (Q : ℝ) ^ (i + 1) := by positivity
          linarith
    rwa [prod_const, card_range] at this
  have hE : (Q : ℝ) ^ ((u + n) * (n + 1)) * M ≤ ev (E Q n) T := by
    have e : (Q : ℝ) ^ ((u + n) * (n + 1)) * M =
        ∏ j ∈ range (n + 1), (Q : ℝ) ^ (j + (u + n)) := by
      simp_rw [pow_add _ _ (u + n)]
      rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, prod_range_succ', pow_zero, mul_one,
        mul_comm]
    rw [e, ev_E]
    refine prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [hT, ← pow_add, show j + (u + n + 1) = j + (u + n) + 1 by ring]
    exact pow_le hQ _
  have hq : (0 : ℝ) < (Q : ℝ) ^ ((u + n) * (n + 1)) := by positivity
  have hR : R Q n T ≤ 1 / ((Q : ℝ) ^ ((u + n) * (n + 1)) * M) := by
    have hE0 : 0 < ev (E Q n) T := (mul_pos hq hM0).trans_le hE
    rw [R]
    calc ev (P Q n) T / (T ^ n * ev (E Q n) T) ≤ T ^ n / (T ^ n * ev (E Q n) T) := by gcongr
      _ = 1 / ev (E Q n) T := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (mul_pos hq hM0) hE
  calc (D Q n : ℝ) ^ 2 * R Q n T ≤ M ^ 2 * (1 / ((Q : ℝ) ^ ((u + n) * (n + 1)) * M)) :=
        mul_le_mul (pow_le_pow_left₀ hD0 hD 2) hR (R_pos hQ n u).le (by positivity)
    _ = M / (Q : ℝ) ^ ((u + n) * (n + 1)) := by field_simp
    _ ≤ (Q : ℝ) ^ (n * n) / (Q : ℝ) ^ ((u + n) * (n + 1)) := by gcongr
    _ = (1 / (Q : ℝ)) ^ (n + u * (n + 1)) := by
        rw [show (u + n) * (n + 1) = n * n + (n + u * (n + 1)) by ring, pow_add, one_div_pow,
          ← div_div, div_self (by positivity)]
    _ ≤ (1 / (Q : ℝ)) ^ (n + u) := pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by linarith)).2 hQ1.le) (by nlinarith)
    _ ≤ (1 / 2) ^ (n + u) := by gcongr
    _ = _ := pow_add _ _ _

/-- For every whole number `Q ≥ 2` the sum of `1/(Qᵏ − 1)` is irrational. -/
@[euler "E565, 32"]
theorem irrational_sum (hQ : 2 ≤ Q) : Irrational (∑' k : ℕ, 1 / ((Q : ℝ) ^ (k + 1) - 1)) := by
  change Irrational (S Q)
  rintro ⟨r, hr⟩
  set n := r.den + 1 with hn
  obtain ⟨V, a, ha, b, hb, hV, e⟩ := hasSum_R hQ (n := n) (by lia)
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  -- the multiple of the sum that is a whole number
  have hZ : (r.den : ℝ) * ((D Q n : ℝ) ^ 2 * V) ∈ Z := by
    have h1 : (r.den : ℝ) * S Q = r.num := by
      rw [← hr]
      exact_mod_cast Rat.den_mul_eq_num r
    rw [e, mul_sub, mul_left_comm, h1]
    exact sub_mem (mul_mem ha (int_mem _)) (mul_mem (nat_mem _) hb)
  have hV' : HasSum (fun u : ℕ ↦ R Q n ((Q : ℝ) ^ (u + n + 1))) V := by
    have h := (hasSum_nat_add_iff' n).2 hV
    rwa [sum_eq_zero fun t ht ↦ R_zero (mem_range.1 ht), sub_zero] at h
  have hD0 : (D Q n : ℝ) ≠ 0 := by
    rw [cast_D]
    exact prod_ne_zero_iff.2 fun i _ ↦ (sub_pos.2 (one_lt_pow' hQ i)).ne'
  have hVpos : 0 < V := by
    rw [← hV'.tsum_eq]
    exact hV'.summable.tsum_pos (fun u ↦ (R_pos hQ n u).le) 0 (R_pos hQ n 0)
  have hVle : (D Q n : ℝ) ^ 2 * V ≤ (1 / 2) ^ n * 2 :=
    hasSum_le (R_le hQ n) (hV'.mul_left _) (hasSum_geometric_two.mul_left _)
  have hlt : (r.den : ℝ) * ((D Q n : ℝ) ^ 2 * V) < 1 := by
    have h2 : (r.den : ℝ) < 2 ^ r.den := by exact_mod_cast Nat.lt_two_pow_self
    calc (r.den : ℝ) * ((D Q n : ℝ) ^ 2 * V) ≤ r.den * ((1 / 2) ^ n * 2) := by gcongr
      _ = r.den / 2 ^ r.den := by rw [hn, pow_succ, one_div, inv_pow]; field_simp
      _ < 1 := (div_lt_one (by positivity)).2 h2
  have hpos : 0 < (r.den : ℝ) * ((D Q n : ℝ) ^ 2 * V) := by positivity
  obtain ⟨z, hz⟩ := hZ
  rw [← hz] at hlt hpos
  simp only [eq_intCast] at hlt hpos
  have h1 : z < 1 := by exact_mod_cast hlt
  have h2 : 0 < z := by exact_mod_cast hpos
  lia

/-- **§ 2, p. 32**: the sum `1 + 1/3 + 1/7 + 1/15 + 1/31 + …` is irrational. -/
@[euler "E565, 32"]
theorem section_2 : Irrational (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) := by
  exact_mod_cast irrational_sum (Q := 2) le_rfl

end Euler.E565
