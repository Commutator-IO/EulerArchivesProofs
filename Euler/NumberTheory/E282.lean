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
# Euler, E30 and E282: the conjecture on the resolvent (E30, § 8; E282, § 3)

Leonhard Euler, « De formis radicum aequationum cuiusque ordinis coniectatio », Commentarii
academiae scientiarum Petropolitanae 6 (1738), pp. 216–231, and « De resolutione aequationum
cuiusvis gradus », Novi Commentarii academiae scientiarum Petropolitanae 9 (1764), pp. 70–98.

**What the pages state.** An equation `xⁿ = a xⁿ⁻² + b xⁿ⁻³ + …` has a « resolvent » of degree
`n − 1`, and if `A, B, C, …` are the roots of the resolvent, `x = ⁿ√A + ⁿ√B + ⁿ√C + …`. For
`n = 5`, `x = ⁵√A + ⁵√B + ⁵√C + ⁵√D` with the roots of an equation of degree four. Euler gives it as
a conjecture in E30, and in E282 he does not even then doubt it: « neque etiam nunc dubito ».

**What this file proves.** It is false for `x⁵ = 4x − 2` (`conjecture_false`): no root of this
equation is a sum of four fifth roots of the roots of an equation of degree four with
rational coefficients, whatever that equation is. No root is expressible by radicals at all
(`not_solvableByRad`, by the theorem of Abel and Ruffini in Mathlib: the Galois group is that of all
permutations of the five roots), while the roots of equations of degree at most four are
(`root_quartic_mem`, by the methods of Cardano and Ferrari).

**Limits.** The coefficients of the resolvent are taken to be rational when those of the equation
are, as they are in Euler's resolvents for the degrees two, three and four. The degrees above five
are not treated.
-/

namespace Euler.E282

open Polynomial

/-- The equation `x⁵ = 4x − 2`. -/
noncomputable def P : ℚ[X] := X ^ 5 - C 4 * X + C 2

theorem natDegree_P : P.natDegree = 5 := by unfold P; compute_degree!

theorem irreducible_P : Irreducible P := by
  have h : P = (X ^ 5 - C 4 * X + C 2 : ℤ[X]).map (algebraMap ℤ ℚ) := by
    simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C]
    norm_num
  have hd : (X ^ 5 - C 4 * X + C 2 : ℤ[X]).natDegree = 5 := by compute_degree!
  have hm : (X ^ 5 - C 4 * X + C 2 : ℤ[X]).Monic := by monicity!
  rw [h, ← hm.irreducible_iff_irreducible_map_fraction_map]
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    ((Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two) ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [Ideal.mem_span_singleton]
    have hn' : n < 5 := by rw [← hd]; exact coe_lt_degree.1 hn
    interval_cases n <;> simp [coeff_X, coeff_X_pow]
  · rw [← natDegree_pos_iff_degree_pos, hd]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [coeff_X, coeff_X_pow]

theorem card_complex : Fintype.card (P.rootSet ℂ) = 5 := by
  rw [card_rootSet_eq_natDegree irreducible_P.separable (IsAlgClosed.splits _), natDegree_P]

theorem card_real_le : Fintype.card (P.rootSet ℝ) ≤ 3 := by
  have h1 := card_rootSet_le_derivative P
  have h2 := card_rootSet_le_derivative (derivative P)
  have e : derivative (derivative P) = C 20 * X ^ 3 := by
    have e1 : derivative P = C 5 * X ^ 4 - C 4 := by
      simp only [P, derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul,
        derivative_X, derivative_C]
      norm_num
    rw [e1, derivative_sub, derivative_C, derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul]
    norm_num
  have h3 : Fintype.card ((derivative (derivative P)).rootSet ℝ) ≤ 1 := by
    rw [e, Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have key : ∀ c : (C 20 * X ^ 3 : ℚ[X]).rootSet ℝ, (c : ℝ) = 0 := fun c ↦ by
      have := (mem_rootSet.1 c.2).2
      simpa using this
    rw [key a, key b]
  lia

theorem card_real_ge : 2 ≤ Fintype.card (P.rootSet ℝ) := by
  have hne : P ≠ 0 := irreducible_P.ne_zero
  let f : ℝ → ℝ := fun x ↦ x ^ 5 - 4 * x + 2
  have hf : ∀ x, aeval x P = f x := fun x ↦ by simp [P, f]
  have hc : Continuous f := by fun_prop
  obtain ⟨a, ha, ha'⟩ : (0 : ℝ) ∈ f '' Set.Icc 0 1 :=
    intermediate_value_Icc' zero_le_one hc.continuousOn (by norm_num [f])
  obtain ⟨b, hb, hb'⟩ : (0 : ℝ) ∈ f '' Set.Icc 1 2 :=
    intermediate_value_Icc one_le_two hc.continuousOn (by norm_num [f])
  have hab : a ≠ b := by
    rintro rfl
    have : a = 1 := le_antisymm ha.2 hb.1
    rw [this] at ha'
    norm_num [f] at ha'
  have hma : a ∈ P.rootSet ℝ := mem_rootSet.2 ⟨hne, by rw [hf, ha']⟩
  have hmb : b ∈ P.rootSet ℝ := mem_rootSet.2 ⟨hne, by rw [hf, hb']⟩
  exact Fintype.one_lt_card_iff.2 ⟨⟨a, hma⟩, ⟨b, hmb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩

theorem not_isSolvable_gal : ¬ Group.IsSolvable P.Gal := by
  intro h
  have hb := Gal.galActionHom_bijective_of_prime_degree' irreducible_P
    (by rw [natDegree_P]; norm_num)
    (by rw [card_complex]; have := card_real_le; lia)
    (by rw [card_complex]; have := card_real_ge; lia)
  refine Equiv.Perm.not_isSolvable (P.rootSet ℂ) ?_ (Group.isSolvable_of_surjective hb.2)
  rw [Cardinal.mk_fintype, card_complex]
  norm_num

/-- **E282, § 3**: no root of `x⁵ = 4x − 2` is expressible by radicals. -/
@[euler "E282, 71–72", euler "E030, 221"]
theorem not_solvableByRad {x : ℂ} (hx : x ^ 5 = 4 * x - 2) : x ∉ solvableByRad ℚ ℂ := fun h ↦
  not_isSolvable_gal (isSolvable_gal_of_irreducible h irreducible_P (by
    simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination hx))

/-- A number whose square is expressible by radicals is so too; and likewise for other powers. -/
theorem of_pow {x : ℂ} (n : ℕ) (hn : n ≠ 0) (h : x ^ n ∈ solvableByRad ℚ ℂ) :
    x ∈ solvableByRad ℚ ℂ := solvableByRad.rad_mem hn h

/-- Equations of the second degree. -/
theorem root_quadratic {b c x : ℂ} (hb : b ∈ solvableByRad ℚ ℂ) (hc : c ∈ solvableByRad ℚ ℂ)
    (h : x ^ 2 + b * x + c = 0) : x ∈ solvableByRad ℚ ℂ := by
  have h1 : 2 * x + b ∈ solvableByRad ℚ ℂ := of_pow 2 two_ne_zero (by
    rw [show (2 * x + b) ^ 2 = b ^ 2 - 4 * c by linear_combination 4 * h]
    exact sub_mem (pow_mem hb 2) (mul_mem (ofNat_mem _ 4) hc))
  rw [show x = (2 * x + b - b) / 2 by ring]
  exact div_mem (sub_mem h1 hb) (ofNat_mem _ 2)

/-- Equations of the third degree without second term, by the method of Cardano. -/
theorem root_cubic {p q t : ℂ} (hp : p ∈ solvableByRad ℚ ℂ) (hq : q ∈ solvableByRad ℚ ℂ)
    (h : t ^ 3 + p * t + q = 0) : t ∈ solvableByRad ℚ ℂ := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 + 4 * p / 3) two_pos
  set u := (t + d) / 2 with hu
  set v := (t - d) / 2 with hv
  have hs : u + v = t := by rw [hu, hv]; ring
  have hm : u * v = -p / 3 := by rw [hu, hv]; linear_combination (-1 / 4 : ℂ) * hd
  have h1 : u ^ 3 + v ^ 3 = -q := by
    linear_combination h +
      ((u + v) ^ 2 + (u + v) * t + t ^ 2 + p) * hs - 3 * (u + v) * hm
  have h2 : u ^ 3 * v ^ 3 = (-p / 3) ^ 3 := by rw [← mul_pow, hm]
  have hp3 : (-p / 3) ^ 3 ∈ solvableByRad ℚ ℂ :=
    pow_mem (div_mem (neg_mem hp) (ofNat_mem _ 3)) 3
  have hu3 : u ∈ solvableByRad ℚ ℂ := of_pow 3 three_ne_zero
    (root_quadratic hq hp3 (by linear_combination (u ^ 3) * h1 - h2))
  have hv3 : v ∈ solvableByRad ℚ ℂ := of_pow 3 three_ne_zero
    (root_quadratic hq hp3 (by linear_combination (v ^ 3) * h1 - h2))
  exact hs ▸ add_mem hu3 hv3

/-- Equations of the third degree. -/
theorem root_cubic' {a b c x : ℂ} (ha : a ∈ solvableByRad ℚ ℂ) (hb : b ∈ solvableByRad ℚ ℂ)
    (hc : c ∈ solvableByRad ℚ ℂ) (h : x ^ 3 + a * x ^ 2 + b * x + c = 0) :
    x ∈ solvableByRad ℚ ℂ := by
  have h3 := ofNat_mem (solvableByRad ℚ ℂ) 3
  have h2 := ofNat_mem (solvableByRad ℚ ℂ) 2
  have h27 := ofNat_mem (solvableByRad ℚ ℂ) 27
  have key : x + a / 3 ∈ solvableByRad ℚ ℂ :=
    root_cubic (p := b - a ^ 2 / 3) (q := 2 * a ^ 3 / 27 - a * b / 3 + c)
      (sub_mem hb (div_mem (pow_mem ha 2) h3))
      (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem ha 3)) h27) (div_mem (mul_mem ha hb) h3)) hc)
      (by linear_combination h)
  simpa using sub_mem key (div_mem ha h3)

/-- Equations of the fourth degree without second term, by the method of Ferrari. -/
theorem root_quartic {p q r x : ℂ} (hp : p ∈ solvableByRad ℚ ℂ) (hq : q ∈ solvableByRad ℚ ℂ)
    (hr : r ∈ solvableByRad ℚ ℂ) (h : x ^ 4 + p * x ^ 2 + q * x + r = 0) :
    x ∈ solvableByRad ℚ ℂ := by
  have h2 := ofNat_mem (solvableByRad ℚ ℂ) 2
  have h4 := ofNat_mem (solvableByRad ℚ ℂ) 4
  have h8 := ofNat_mem (solvableByRad ℚ ℂ) 8
  by_cases hq0 : q = 0
  · subst hq0
    exact of_pow 2 two_ne_zero (root_quadratic hp hr (by linear_combination h))
  -- the resolvent of the third degree, `d² = 2m`
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m ^ 3 + p * m ^ 2 + (p ^ 2 / 4 - r) * m + -q ^ 2 / 8 = 0 := by
    have hdeg :
        (X ^ 3 + C p * X ^ 2 + C (p ^ 2 / 4 - r) * X + C (-q ^ 2 / 8) : ℂ[X]).degree ≠ 0 := by
      have : (X ^ 3 + C p * X ^ 2 + C (p ^ 2 / 4 - r) * X + C (-q ^ 2 / 8) : ℂ[X]).degree = 3 := by
        compute_degree!
      rw [this]; decide
    obtain ⟨m, hm⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨m, by simpa [IsRoot] using hm⟩
  have hmS : m ∈ solvableByRad ℚ ℂ := root_cubic' hp
    (sub_mem (div_mem (pow_mem hp 2) h4) hr) (div_mem (neg_mem (pow_mem hq 2)) h8) hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hq0 (by simpa using hm)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (2 * m) two_pos
  have hdS : d ∈ solvableByRad ℚ ℂ := of_pow 2 two_ne_zero (hd ▸ mul_mem h2 hmS)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm0 (by simpa using hd.symm)
  set e := q / (2 * d) with he
  have hde : 2 * d * e = q := by rw [he]; field_simp
  have heS : e ∈ solvableByRad ℚ ℂ := div_mem hq (mul_mem h2 hdS)
  have hee : e ^ 2 = p ^ 2 / 4 + p * m + m ^ 2 - r := by
    have : 8 * m * e ^ 2 = 8 * m * (p ^ 2 / 4 + p * m + m ^ 2 - r) := by
      linear_combination (2 * d * e + q) * hde - 4 * e ^ 2 * hd - 8 * hm
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hm0) this
  have hc : p / 2 + m ∈ solvableByRad ℚ ℂ := add_mem (div_mem hp h2) hmS
  have hf : (x ^ 2 + -d * x + (p / 2 + m + e)) * (x ^ 2 + d * x + (p / 2 + m - e)) = 0 := by
    linear_combination h - x ^ 2 * hd + x * hde - hee
  rcases mul_eq_zero.1 hf with hf | hf
  · exact root_quadratic (neg_mem hdS) (add_mem hc heS) hf
  · exact root_quadratic hdS (sub_mem hc heS) hf

/-- The roots of an equation of degree four with rational coefficients are expressible by
radicals. -/
theorem root_quartic_mem (a b c d : ℚ) {x : ℂ} (h : x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d = 0) :
    x ∈ solvableByRad ℚ ℂ := by
  have hQ : ∀ q : ℚ, (q : ℂ) ∈ solvableByRad ℚ ℂ := fun q ↦ by
    exact (solvableByRad ℚ ℂ).algebraMap_mem q
  have key : x + ((a / 4 : ℚ) : ℂ) ∈ solvableByRad ℚ ℂ :=
    root_quartic (hQ (b - 3 * a ^ 2 / 8)) (hQ (a ^ 3 / 8 - a * b / 2 + c))
      (hQ (-3 * a ^ 4 / 256 + a ^ 2 * b / 16 - a * c / 4 + d))
      (by push_cast; linear_combination h)
  simpa using sub_mem key (hQ (a / 4))

/-- **E30, § 8, and E282, § 3**: the conjecture is false. A root of `x⁵ = 4x − 2` is not a sum of
four fifth roots of the roots `A 0, …, A 3` of an equation of degree four with rational
coefficients. -/
@[euler "E030, 221", euler "E282, 71–72"]
theorem conjecture_false {x : ℂ} (hx : x ^ 5 = 4 * x - 2) :
    ¬ ∃ (a b c d : ℚ) (A y : Fin 4 → ℂ),
      (∀ i, A i ^ 4 + a * A i ^ 3 + b * A i ^ 2 + c * A i + d = 0) ∧ (∀ i, y i ^ 5 = A i) ∧
      x = ∑ i, y i := by
  rintro ⟨a, b, c, d, A, y, hA, hy, rfl⟩
  exact not_solvableByRad hx (sum_mem fun i _ ↦
    of_pow 5 (by norm_num) (hy i ▸ root_quartic_mem a b c d (hA i)))

end Euler.E282
