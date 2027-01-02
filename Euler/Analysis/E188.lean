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
# Euler, E188: linear equations with a second member, the rule for a repeated factor (§§ 15–16, 22)

Leonhard Euler, « Methodus aequationes differentiales altiorum graduum integrandi ulterius
promota », Novi Commentarii academiae scientiarum Petropolitanae 3
(1750/51), printed 1753, pp. 3–35.

**What the pages state.** For the equation `X = A y + B y' + C y'' + D y''' + …` with constant
coefficients Euler forms `P = A + B z + C zz + D z³ + …` and gives one part of the integral for each
factor of `P`; the sum of the parts is `y`.

* Rule I (§ 22): a factor `z - k` gives `e^{kx}/K · ∫ e^{-kx} X dx`, with `K = B + 2Ck + 3Dkk + …`;
* Rule II (§§ 15–16, 22): a factor `(z - k)²` gives `e^{kx}/K · ∫ dx ∫ e^{-kx} X dx`, with
  `K = C + 3Dk + 6Ekk + …`, that is `K = Q(k)` if `P = (z - k)² Q`.

**What this file proves.** Rule II omits a term. For `P = (z - α)² Q`, where `Q` has distinct real
roots, all different from `α`:

* `corrected`: `y` is a solution if and only if it is the sum of the parts of Rules I and II and of
  `-Q'(α)/Q(α)² · e^{αx} ∫ e^{-αx} X dx`, for some values of the constants of integration;
* `euler_error`: the sum of Euler's parts gives, when put into the equation,
  `X + Q'(α)/Q(α)² · Q(d/dx)(X' - α X)`;
* `euler_iff`: so his rule is right exactly when `Q'(α) = 0` or `Q(d/dx)(X' - α X) = 0`;
* `example_euler`, `example_right`: for `y''' - 2y'' + y' = e^{2x}` his rules give `3/2 e^{2x}`,
  which is no solution; `1/2 e^{2x}` is one.

**Rule III (§ 17, p. 32).** A triple factor `(z - k)³` gives
`e^{kx}/K · ∫ dx ∫ dx ∫ e^{-kx} X dx` with `K = D + 4Ek + 10Fkk + …`; it omits terms in the same
way.
For `y'''' - 2y''' + 2y' - y = e^{2x}`, where `P = (z - 1)³ (z + 1)`, Rule I gives `K = -8` and the
part `-1/24 e^{2x}`, Rule III `K = 2` and the part `1/2 e^{2x}` (`rule_three_parts`); their sum
`11/24 e^{2x}` is no solution, and `1/3 e^{2x}` is one (`rule_three_example`).

**Rules IV, VI and VII (§ 22, pp. 32–33).** For `P = (z − 1)⁴(z + 1)` and `X = e^{2x}` Rules I
and IV give `K = 16` and `K = 2` and the parts `1/48 e^{2x}` and `1/2 e^{2x}` (`rule_four_parts`), whose
sum is no solution, while `1/3 e^{2x}` is (`rule_four_example`). For `P = (zz + 1)²(z + 1)` and
`X = e^{x}` Rule VI, with `M = N = −4`, gives `−e^{x}/8` and Rule I `e^{x}/8`; their sum `0` is no
solution, while `e^{x}/8` is (`rule_six_example`). For `P = (zz + 1)³(z + 1)` Rule VII, with
`M = 8`, `N = −8`, gives `−e^{x}/16` against the `e^{x}/16` of Rule I (`rule_seven_example`).

**Limits.** `X` is infinitely differentiable, and the integrals are taken from `0`, with free
constants. Rules III, IV, VI and VII are refuted by examples only. Rule V, which is right, is not
treated here.
-/

open Real Polynomial Finset
open scoped ContDiff
namespace Euler.E188

/-! ### The partial fractions -/

section Algebra

variable (Δ α : ℝ) (s : Finset ℝ)

/-- The factor `Q = Δ (z - γ)(z - δ)…` that is left when `(z - α)²` is taken out of `P`. -/
noncomputable def Q : ℝ[X] := C Δ * ∏ γ ∈ s, (X - C γ)

/-- `P = (z - α)² Q`. -/
noncomputable def P : ℝ[X] := (X - C α) ^ 2 * Q Δ s

/-- `Q` without its factor `z - γ`. -/
noncomputable def R (γ : ℝ) : ℝ[X] := C Δ * ∏ δ ∈ s.erase γ, (X - C δ)

variable {Δ α s}

theorem mul_R {γ : ℝ} (hγ : γ ∈ s) : (X - C γ) * R Δ s γ = Q Δ s := by
  rw [R, Q, ← mul_prod_erase s _ hγ]; ring

theorem eval_Q_ne (hΔ : Δ ≠ 0) (hα : α ∉ s) : (Q Δ s).eval α ≠ 0 := by
  simp only [Q, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_ne_zero hΔ (prod_ne_zero_iff.2 fun γ hγ h => hα (by rwa [sub_eq_zero.1 h]))

theorem eval_R_ne (hΔ : Δ ≠ 0) (γ : ℝ) : (R Δ s γ).eval γ ≠ 0 := by
  simp only [R, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_ne_zero hΔ (prod_ne_zero_iff.2 fun δ hδ h =>
    (mem_erase.1 hδ).1 (sub_eq_zero.1 h).symm)

theorem eval_R_of_ne {γ δ : ℝ} (hδ : δ ∈ s) (h : δ ≠ γ) : (R Δ s γ).eval δ = 0 := by
  simp only [R, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [prod_eq_zero (mem_erase.2 ⟨h, hδ⟩) (sub_self δ), mul_zero]

theorem eval_Q_root {γ : ℝ} (hγ : γ ∈ s) : (Q Δ s).eval γ = 0 := by
  rw [← mul_R hγ]; simp

/-- Euler's `K` of Rule I is `P'(γ)`. -/
theorem derivative_P {γ : ℝ} (hγ : γ ∈ s) :
    (derivative (P Δ α s)).eval γ = (γ - α) ^ 2 * (R Δ s γ).eval γ := by
  rw [P, ← mul_R hγ]
  simp [derivative_mul, derivative_pow]

/-- Euler's `K` of Rule II, `ddP/(2 dz²)` for `z = α`, is `Q(α)` (**§ 16**). -/
@[euler "E188, 24"]
theorem derivative2_P : (derivative (derivative (P Δ α s))).eval α = 2 * (Q Δ s).eval α := by
  rw [P]
  simp [derivative_mul, derivative_pow]

theorem natDegree_Q_le : (Q Δ s).natDegree ≤ #s := by
  rw [Q]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_of_monic _ _ fun γ _ => monic_X_sub_C γ]
  simp

theorem natDegree_R_le {γ : ℝ} (hγ : γ ∈ s) : (R Δ s γ).natDegree + 1 ≤ #s := by
  have h : (R Δ s γ).natDegree ≤ #(s.erase γ) := natDegree_Q_le (Δ := Δ) (s := s.erase γ)
  have := card_erase_add_one hγ
  omega

/-- The decomposition of `1/P` that Euler looks for in **§ 15**, multiplied by `P`. The second term
is the one that he loses. -/
theorem fractions (hΔ : Δ ≠ 0) (hα : α ∉ s) :
    C (1 / (Q Δ s).eval α) * Q Δ s
      - C ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) * ((X - C α) * Q Δ s)
      + ∑ γ ∈ s, C (1 / ((γ - α) ^ 2 * (R Δ s γ).eval γ)) * ((X - C α) ^ 2 * R Δ s γ) = 1 := by
  have ha := eval_Q_ne hΔ hα
  set a := (Q Δ s).eval α with hadef
  set b := (derivative (Q Δ s)).eval α with hbdef
  set S := ∑ γ ∈ s, C (1 / ((γ - α) ^ 2 * (R Δ s γ).eval γ)) * R Δ s γ with hS
  have hsum : ∑ γ ∈ s, C (1 / ((γ - α) ^ 2 * (R Δ s γ).eval γ)) * ((X - C α) ^ 2 * R Δ s γ)
      = (X - C α) ^ 2 * S := by
    rw [hS, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hsum]
  obtain ⟨H, hH⟩ : (X - C α) ∣ C (1 / a) * Q Δ s - C (b / a ^ 2) * ((X - C α) * Q Δ s) - 1 := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp [← hadef, ha]
  have hHα : H.eval α = 0 := by
    have h := congrArg (fun p => (derivative p).eval α) hH
    simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, derivative_one, eval_add,
      eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul, sub_zero,
      one_mul, zero_add, add_zero, ← hadef, ← hbdef] at h
    rw [← h]; field_simp; ring
  obtain ⟨T, hT⟩ : (X - C α) ∣ H := dvd_iff_isRoot.2 hHα
  have hG : C (1 / a) * Q Δ s - C (b / a ^ 2) * ((X - C α) * Q Δ s) + (X - C α) ^ 2 * S - 1
      = (X - C α) ^ 2 * (T + S) := by linear_combination hH + (X - C α) * hT
  suffices h : T + S = 0 by rw [h, mul_zero] at hG; linear_combination hG
  by_contra hne
  have hSdeg : S = 0 ∨ S.natDegree + 1 ≤ #s := by
    rcases s.eq_empty_or_nonempty with h | h
    · left; rw [hS, h, sum_empty]
    · right
      have : S.natDegree ≤ #s - 1 := natDegree_sum_le_of_forall_le _ _ fun γ hγ =>
        (natDegree_C_mul_le _ _).trans (by have := natDegree_R_le (Δ := Δ) hγ; omega)
      have := h.card_pos
      omega
  have hQ := natDegree_Q_le (Δ := Δ) (s := s)
  have hx2 : ((X - C α) ^ 2 : ℝ[X]).natDegree = 2 := by simp
  have hx1 : (X - C α : ℝ[X]).natDegree = 1 := natDegree_X_sub_C α
  have hdeg : ((X - C α) ^ 2 * (T + S)).natDegree ≤ #s + 1 := by
    rw [← hG]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)) (by simp))
    · exact (natDegree_C_mul_le _ _).trans (by omega)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      omega
    · rcases hSdeg with h | h
      · simp [h]
      · exact natDegree_mul_le.trans (by omega)
  rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero α)) hne, hx2] at hdeg
  refine hne (eq_zero_of_degree_lt_of_eval_finset_eq_zero s
    ((degree_eq_natDegree hne).trans_lt (by exact_mod_cast (by omega : (T + S).natDegree < #s)))
    fun γ hγ => ?_)
  have hγα : γ - α ≠ 0 := fun h => hα (by rwa [← sub_eq_zero.1 h])
  have h := congrArg (eval γ) hG
  have hSγ : S.eval γ = 1 / (γ - α) ^ 2 := by
    rw [hS, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom]
    rw [sum_eq_single_of_mem γ hγ fun δ _ hδ => by
      rw [eval_mul, eval_R_of_ne hγ hδ.symm, mul_zero], eval_mul, eval_C]
    have := eval_R_ne (s := s) hΔ γ
    field_simp
  have h0 : (γ - α) ^ 2 * (T + S).eval γ = 0 := by
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one, eval_Q_root hγ,
      hSγ] at h ⊢
    rw [← h]; field_simp; ring
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hγα)

end Algebra

/-! ### The functions, their derivatives and the integral parts -/

/-- The infinitely differentiable functions. -/
def Sm : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq] at *
    exact hf.add hg
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact contDiff_const
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq] at *
    exact hf.const_smul c

theorem mem_Sm {f : ℝ → ℝ} : f ∈ Sm ↔ ContDiff ℝ ∞ f := by
  rw [Sm, Submodule.mem_mk]
  exact Set.mem_ofPred_eq ▸ Iff.rfl

theorem smooth (f : Sm) : ContDiff ℝ ∞ (f : ℝ → ℝ) := mem_Sm.1 f.2

theorem diff (f : Sm) : Differentiable ℝ (f : ℝ → ℝ) :=
  (smooth f).differentiable (by simp)

/-- The derivative `d/dx`. -/
noncomputable def D : Sm →ₗ[ℝ] Sm where
  toFun f := ⟨deriv f, mem_Sm.2 (contDiff_infty_iff_deriv.1 (smooth f)).2⟩
  map_add' f g := Subtype.ext <| funext fun x =>
    deriv_add (diff f x) (diff g x)
  map_smul' c f := Subtype.ext <| funext fun x =>
    deriv_const_smul c (diff f x)

theorem D_apply (f : Sm) (x : ℝ) : (D f : ℝ → ℝ) x = deriv (f : ℝ → ℝ) x := rfl

theorem D_pow (n : ℕ) (f : Sm) : ((D ^ n) f : ℝ → ℝ) = iteratedDeriv n (f : ℝ → ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', iteratedDeriv_succ, ← ih]; rfl

/-- `aeval D p y` is the second member `A y + B y' + C y'' + …` of Euler's equation, `A`, `B`, `C`,
… being the coefficients of `p`. -/
@[euler "E188, 24"]
theorem aeval_D (p : ℝ[X]) (y : Sm) (x : ℝ) : (aeval D p y : ℝ → ℝ) x =
    ∑ n ∈ range (p.natDegree + 1), p.coeff n * iteratedDeriv n (y : ℝ → ℝ) x := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, D_pow, smul_eq_mul]

theorem hasDerivAt_integral (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => ∫ t in (0 : ℝ)..x, f t :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_integral f hf.continuous x).differentiableAt, by
    rwa [show deriv (fun x => ∫ t in (0 : ℝ)..x, f t) = f from
      funext fun x => (hasDerivAt_integral f hf.continuous x).deriv]⟩

/-- `e^{kx} ∫ e^{-kx} X dx`, with the constant `c` of the integration. -/
@[euler "E188, 32"]
noncomputable def part (k c : ℝ) (f : Sm) : Sm :=
  ⟨fun x => exp (k * x) * (c + ∫ t in (0 : ℝ)..x, exp (-(k * t)) * (f : ℝ → ℝ) t), by
    have h : ContDiff ℝ ∞ fun t => exp (-(k * t)) * (f : ℝ → ℝ) t :=
      (contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).mul (smooth f)
    exact mem_Sm.2 <| (contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_const.add (contDiff_integral h))⟩

theorem part_apply (k c : ℝ) (f : Sm) (x : ℝ) : (part k c f : ℝ → ℝ) x =
    exp (k * x) * (c + ∫ t in (0 : ℝ)..x, exp (-(k * t)) * (f : ℝ → ℝ) t) := rfl

/-- The part of Rule II, `e^{kx} ∫ dx ∫ e^{-kx} X dx`, is `part` taken twice. -/
@[euler "E188, 32"]
theorem part_part (k c c' : ℝ) (f : Sm) (x : ℝ) : (part k c' (part k c f) : ℝ → ℝ) x =
    exp (k * x) * (c' + ∫ u in (0 : ℝ)..x,
      (c + ∫ t in (0 : ℝ)..u, exp (-(k * t)) * (f : ℝ → ℝ) t)) := by
  rw [part_apply]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [part_apply]
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

theorem aeval_linear (k : ℝ) (y : Sm) : aeval D (X - C k) y = D y - k • y := by
  simp [aeval_C, Module.algebraMap_end_apply]

theorem part_spec (k c : ℝ) (f : Sm) : aeval D (X - C k) (part k c f) = f := by
  rw [aeval_linear]
  ext x
  have hc : Continuous fun t => exp (-(k * t)) * (f : ℝ → ℝ) t := by
    have := (smooth f).continuous
    fun_prop
  have h1 : HasDerivAt (fun x => exp (k * x)) (exp (k * x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).exp
  have h := h1.mul ((hasDerivAt_integral _ hc x).const_add c)
  have h2 : (D (part k c f) : ℝ → ℝ) x = _ := h.deriv
  have h3 : exp (k * x) * exp (-(k * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2,
    part_apply]
  linear_combination (f : ℝ → ℝ) x * h3

/-- Every solution of `y' - k y = X` is `e^{kx} ∫ e^{-kx} X dx`. -/
theorem eq_part {k : ℝ} {y f : Sm} (h : aeval D (X - C k) y = f) :
    y = part k ((y : ℝ → ℝ) 0) f := by
  set w := y - part k ((y : ℝ → ℝ) 0) f with hw
  have hw' : D w = k • w := by
    rw [← sub_eq_zero, ← aeval_linear, hw, map_sub, h, part_spec, sub_self]
  have hd (x : ℝ) : HasDerivAt (fun x => exp (-(k * x)) * (w : ℝ → ℝ) x) 0 x := by
    have h1 : HasDerivAt (fun x => exp (-(k * x))) (exp (-(k * x)) * -k) x := by
      simpa using ((hasDerivAt_id x).const_mul k).neg.exp
    have h2 : HasDerivAt (w : ℝ → ℝ) (k * (w : ℝ → ℝ) x) x := by
      have := (diff w x).hasDerivAt
      rwa [← D_apply, hw'] at this
    convert h1.mul h2 using 1
    ring
  have h0 : (w : ℝ → ℝ) 0 = 0 := by simp [hw, part_apply]
  have : w = 0 := by
    ext x
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    simp only [h0, mul_zero] at this
    simpa using this
  exact sub_eq_zero.1 this

/-! ### Rule II -/

variable {Δ α : ℝ} {s : Finset ℝ}

/-- The sum of the parts that Euler's Rules I and II give for `P = (z - α)² Q`; `c`, `c'` and `d γ`
are the constants of integration. -/
@[euler "E188, 32"]
noncomputable def eulerSum (Δ α : ℝ) (s : Finset ℝ) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) : Sm :=
  (1 / (Q Δ s).eval α) • part α c' (part α c f)
    + ∑ γ ∈ s, (1 / (derivative (P Δ α s)).eval γ) • part γ (d γ) f

/-- The term that is wanting. -/
noncomputable def missing (Δ α : ℝ) (s : Finset ℝ) (c : ℝ) (f : Sm) : Sm :=
  ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • part α c f

theorem aeval_mul' (p q : ℝ[X]) (y : Sm) : aeval D (p * q) y = aeval D p (aeval D q y) := by
  rw [map_mul]; rfl

theorem aeval_C_mul (a : ℝ) (p : ℝ[X]) (y : Sm) : aeval D (C a * p) y = a • aeval D p y := by
  rw [aeval_mul', aeval_C, Module.algebraMap_end_apply]

theorem fractions_apply (hΔ : Δ ≠ 0) (hα : α ∉ s) (y : Sm) :
    (1 / (Q Δ s).eval α) • aeval D (Q Δ s) y
      - ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • aeval D ((X - C α) * Q Δ s) y
      + ∑ γ ∈ s, (1 / (derivative (P Δ α s)).eval γ) • aeval D ((X - C α) ^ 2 * R Δ s γ) y
      = y := by
  have h := congrArg (fun p => aeval D p y) (fractions hΔ hα)
  simp only [map_add, map_sub, map_sum, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, aeval_C_mul, map_one, one_apply_eq_self] at h
  rw [sum_congr rfl fun γ hγ => by rw [derivative_P hγ]]
  exact h

theorem P_missing (c : ℝ) (f : Sm) : aeval D (P Δ α s) (missing Δ α s c f) =
    ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • aeval D ((X - C α) * Q Δ s) f := by
  rw [missing, map_smul, show P Δ α s = (X - C α) * Q Δ s * (X - C α) by rw [P]; ring,
    aeval_mul', part_spec]

/-- With the missing term the sum is a solution, whatever the constants. -/
theorem solution (hΔ : Δ ≠ 0) (hα : α ∉ s) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α s) (eulerSum Δ α s c c' d f - missing Δ α s c f) = f := by
  have h1 : aeval D (P Δ α s) (part α c' (part α c f)) = aeval D (Q Δ s) f := by
    rw [show P Δ α s = Q Δ s * (X - C α) * (X - C α) by rw [P]; ring, aeval_mul', part_spec,
      aeval_mul', part_spec]
  have h2 (γ : ℝ) (hγ : γ ∈ s) :
      aeval D (P Δ α s) (part γ (d γ) f) = aeval D ((X - C α) ^ 2 * R Δ s γ) f := by
    rw [show P Δ α s = (X - C α) ^ 2 * R Δ s γ * (X - C γ) by rw [P, ← mul_R hγ]; ring,
      aeval_mul', part_spec]
  rw [map_sub, P_missing, eulerSum, map_add, map_smul, h1, map_sum,
    sum_congr rfl fun γ hγ => by rw [map_smul, h2 γ hγ]]
  conv_rhs => rw [← fractions_apply hΔ hα f]
  abel

/-- **The rule corrected.** If `P = (z - α)² Q`, the integral of `X = A y + B y' + C y'' + …` is the
sum of Euler's parts less `Q'(α)/Q(α)² · e^{αx} ∫ e^{-αx} X dx`, and there is no other. The inner
integral has the same constant in the part of `(z - α)²` and in the new term. -/
@[euler "E188, 24"]
theorem corrected (hΔ : Δ ≠ 0) (hα : α ∉ s) (y f : Sm) : aeval D (P Δ α s) y = f ↔
    ∃ (c c' : ℝ) (d : ℝ → ℝ), y = eulerSum Δ α s c c' d f - missing Δ α s c f := by
  constructor
  · intro h
    have hu := eq_part (k := α) (y := aeval D ((X - C α) * Q Δ s) y) (f := f) (by
      rw [← aeval_mul', ← h, P]; congr 2; ring)
    have hv := eq_part (k := α) (y := aeval D (Q Δ s) y) (aeval_mul' _ _ _).symm
    have hw (γ : ℝ) (hγ : γ ∈ s) := eq_part (k := γ)
      (y := aeval D ((X - C α) ^ 2 * R Δ s γ) y) (f := f) (by
        rw [← aeval_mul', ← h, P, ← mul_R hγ]; congr 2; ring)
    refine ⟨(aeval D ((X - C α) * Q Δ s) y : ℝ → ℝ) 0, (aeval D (Q Δ s) y : ℝ → ℝ) 0,
      fun γ => (aeval D ((X - C α) ^ 2 * R Δ s γ) y : ℝ → ℝ) 0, ?_⟩
    rw [eulerSum, missing, ← hu, ← hv, sum_congr rfl fun γ hγ => by rw [← hw γ hγ]]
    conv_lhs => rw [← fractions_apply hΔ hα y]
    abel
  · rintro ⟨c, c', d, rfl⟩
    exact solution hΔ hα c c' d f

/-- **What Euler's sum gives**, put into the equation: `X + Q'(α)/Q(α)² · Q(d/dx)(X' - α X)`. -/
@[euler "E188, 24"]
theorem euler_error (hΔ : Δ ≠ 0) (hα : α ∉ s) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α s) (eulerSum Δ α s c c' d f) = f +
      ((derivative (Q Δ s)).eval α / (Q Δ s).eval α ^ 2) • aeval D (Q Δ s) (D f - α • f) := by
  have h := solution hΔ hα c c' d f
  rw [map_sub, P_missing, sub_eq_iff_eq_add] at h
  rw [h, mul_comm (X - C α), aeval_mul', aeval_linear]

/-- **When Euler's rule is right**: only if `Q'(α) = 0`, or if `X' - α X` is annulled by `Q`. -/
@[euler "E188, 24"]
theorem euler_iff (hΔ : Δ ≠ 0) (hα : α ∉ s) (c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α s) (eulerSum Δ α s c c' d f) = f ↔
      (derivative (Q Δ s)).eval α = 0 ∨ aeval D (Q Δ s) (D f - α • f) = 0 := by
  rw [euler_error hΔ hα, add_eq_left, smul_eq_zero, div_eq_zero_iff]
  simp [eval_Q_ne hΔ hα]

/-- If `P` has no factor but `(z - α)²`, the rule is right. -/
@[euler "E188, 24"]
theorem euler_square (hΔ : Δ ≠ 0) (α c c' : ℝ) (d : ℝ → ℝ) (f : Sm) :
    aeval D (P Δ α ∅) (eulerSum Δ α ∅ c c' d f) = f :=
  (euler_iff hΔ (notMem_empty α) c c' d f).2 (Or.inl (by simp [Q]))

/-! ### An example -/

theorem iteratedDeriv_exp2 (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => a * exp (2 * x)) = fun x => 2 ^ n * (a * exp (2 * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h : HasDerivAt (fun x : ℝ => exp (2 * x)) (exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).exp
    rw [((h.const_mul a).const_mul (2 ^ n)).deriv, pow_succ]
    ring

/-- `y = 1/2 e^{2x}` satisfies `y''' - 2y'' + y' = e^{2x}`. -/
@[euler "E188, 24"]
theorem example_right (x : ℝ) : let y : ℝ → ℝ := fun x => 1 / 2 * exp (2 * x)
    iteratedDeriv 3 y x - 2 * iteratedDeriv 2 y x + iteratedDeriv 1 y x = exp (2 * x) := by
  simp only [iteratedDeriv_exp2]; ring

/-- For `y''' - 2y'' + y' = e^{2x}`, where `P = z (z - 1)²`, the parts of Euler's rules are
`1/2 e^{2x}` for `z` and `e^x ∫ dx ∫ e^x dx = e^{2x}` for `(z - 1)²`. -/
@[euler "E188, 24"]
theorem example_parts (x : ℝ) :
    exp (0 * x) * (1 / 2 + ∫ t in (0 : ℝ)..x, exp (-(0 * t)) * exp (2 * t)) = 1 / 2 * exp (2 * x) ∧
    exp (1 * x) * (1 + ∫ u in (0 : ℝ)..x, (1 + ∫ t in (0 : ℝ)..u, exp (-(1 * t)) * exp (2 * t)))
      = exp (2 * x) := by
  have h1 (u : ℝ) : ∫ t in (0 : ℝ)..u, exp (-(1 * t)) * exp (2 * t) = exp u - 1 := by
    rw [intervalIntegral.integral_congr (g := exp) fun t _ => by
      simp only [← exp_add]; congr 1; ring, integral_exp, exp_zero]
  constructor
  · have h2 : ∫ t in (0 : ℝ)..x, exp (-(0 * t)) * exp (2 * t) = 1 / 2 * exp (2 * x) - 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun t => exp (2 * t)) fun t _ => by simp,
        intervalIntegral.integral_comp_mul_left (fun t => exp t) two_ne_zero, integral_exp]
      simp; ring
    rw [h2, zero_mul, exp_zero]; ring
  · rw [intervalIntegral.integral_congr (g := exp) fun u _ => by simp only [h1]; ring, integral_exp,
      exp_zero, add_sub_cancel, ← exp_add]
    congr 1; ring

/-- Their sum, `3/2 e^{2x}`, satisfies the equation for no `x`: it gives `3 e^{2x}`. -/
@[euler "E188, 24"]
theorem example_euler (x : ℝ) : let y : ℝ → ℝ := fun x => 3 / 2 * exp (2 * x)
    iteratedDeriv 3 y x - 2 * iteratedDeriv 2 y x + iteratedDeriv 1 y x = 3 * exp (2 * x) ∧
    3 * exp (2 * x) ≠ exp (2 * x) := by
  have := exp_pos (2 * x)
  constructor
  · simp only [iteratedDeriv_exp2]; ring
  · intro h; linarith

theorem iteratedDeriv_exp (a c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => a * exp (c * x)) = fun x => c ^ n * (a * exp (c * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h : HasDerivAt (fun x : ℝ => exp (c * x)) (exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    rw [((h.const_mul a).const_mul (c ^ n)).deriv, pow_succ]
    ring

/-- **Rule III**, for `y'''' - 2y''' + 2y' - y = e^{2x}`: `A = -1`, `B = 2`, `C = 0`, `D = -2`,
`E = 1`. The `K` of Rule I for `z + 1` is `B + 2Ck + 3Dkk + 4Ek³ = -8` at `k = -1`, the `K` of
Rule III for `(z - 1)³` is `D + 4Ek = 2` at `k = 1`. The parts: `e^{-x}/(-8) · e^{3x}/3` for the
first, and for the second `e^{x}/2 · u`, where `u = e^{x}` has `u''' = e^{-x} e^{2x}`, so that
`u` is one value of `∫ dx ∫ dx ∫ e^{-x} X dx`. -/
@[euler "E188, 32"]
theorem rule_three_parts (x : ℝ) :
    (2 + 2 * 0 * (-1) + 3 * (-2) * (-1) ^ 2 + 4 * 1 * (-1) ^ 3 : ℝ) = -8 ∧
    (-2 + 4 * 1 * 1 : ℝ) = 2 ∧
    iteratedDeriv 3 (fun x => 1 * exp (1 * x)) x = exp (-(1 * x)) * exp (2 * x) ∧
    exp ((-1) * x) / (-8) * (exp (3 * x) / 3) = -1 / 24 * exp (2 * x) ∧
    exp (1 * x) / 2 * (1 * exp (1 * x)) = 1 / 2 * exp (2 * x) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_exp, ← exp_add, show -(1 * x) + 2 * x = 1 * x by ring]; ring
  · have h : exp ((-1) * x) * exp (3 * x) = exp (2 * x) := by rw [← exp_add]; ring_nf
    rw [show exp ((-1) * x) / (-8) * (exp (3 * x) / 3) = exp ((-1) * x) * exp (3 * x) / (-24) by
      ring, h]
    ring
  · rw [show 2 * x = 1 * x + 1 * x by ring, exp_add]; ring

/-- **Rule III**: the sum of the parts, `11/24 e^{2x}`, gives `11/8 e^{2x}`, not `e^{2x}`; the
solution is `1/3 e^{2x}`. -/
@[euler "E188, 32"]
theorem rule_three_example (x : ℝ) :
    iteratedDeriv 4 (fun x => 11 / 24 * exp (2 * x)) x -
        2 * iteratedDeriv 3 (fun x => 11 / 24 * exp (2 * x)) x +
        2 * iteratedDeriv 1 (fun x => 11 / 24 * exp (2 * x)) x - 11 / 24 * exp (2 * x) =
      11 / 8 * exp (2 * x) ∧ 11 / 8 * exp (2 * x) ≠ exp (2 * x) ∧
    iteratedDeriv 4 (fun x => 1 / 3 * exp (2 * x)) x -
        2 * iteratedDeriv 3 (fun x => 1 / 3 * exp (2 * x)) x +
        2 * iteratedDeriv 1 (fun x => 1 / 3 * exp (2 * x)) x - 1 / 3 * exp (2 * x) =
      exp (2 * x) := by
  have := exp_pos (2 * x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [iteratedDeriv_exp2]; ring
  · intro h; linarith
  · simp only [iteratedDeriv_exp2]; ring

/-- **Rule IV**, for `P = (z − 1)⁴(z + 1) = z⁵ − 3z⁴ + 2z³ + 2zz − 3z + 1` and `X = e^{2x}`: the `K`
of Rule I for `z + 1` is `B + 2Ck + 3Dkk + 4Ek³ + 5Fk⁴ = 16` at `k = −1`, the `K` of Rule IV for
`(z − 1)⁴` is `E + 5Fk = 2` at `k = 1`. The parts: `e^{−x}/16 · e^{3x}/3` and `e^{x}/2 · u`, where
`u = e^{x}` has `u'''' = e^{−x} e^{2x}`. -/
@[euler "E188, 32"]
theorem rule_four_parts (x : ℝ) :
    (-3 + 2 * 2 * (-1) + 3 * 2 * (-1) ^ 2 + 4 * (-3) * (-1) ^ 3 + 5 * 1 * (-1) ^ 4 : ℝ) = 16 ∧
    (-3 + 5 * 1 * 1 : ℝ) = 2 ∧
    iteratedDeriv 4 (fun x => 1 * exp (1 * x)) x = exp (-(1 * x)) * exp (2 * x) ∧
    exp ((-1) * x) / 16 * (exp (3 * x) / 3) = 1 / 48 * exp (2 * x) ∧
    exp (1 * x) / 2 * (1 * exp (1 * x)) = 1 / 2 * exp (2 * x) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_exp, ← exp_add, show -(1 * x) + 2 * x = 1 * x by ring]; ring
  · have h : exp ((-1) * x) * exp (3 * x) = exp (2 * x) := by rw [← exp_add]; ring_nf
    rw [show exp ((-1) * x) / 16 * (exp (3 * x) / 3) = exp ((-1) * x) * exp (3 * x) / 48 by
      ring, h]
    ring
  · rw [show 2 * x = 1 * x + 1 * x by ring, exp_add]; ring

/-- **Rule IV**: the sum of the parts, `25/48 e^{2x}`, gives `25/16 e^{2x}`, not `e^{2x}`; the
solution is `1/3 e^{2x}`. -/
@[euler "E188, 32"]
theorem rule_four_example (x : ℝ) :
    let L : (ℝ → ℝ) → ℝ := fun y => iteratedDeriv 5 y x - 3 * iteratedDeriv 4 y x +
      2 * iteratedDeriv 3 y x + 2 * iteratedDeriv 2 y x - 3 * iteratedDeriv 1 y x + y x
    L (fun x => 25 / 48 * exp (2 * x)) = 25 / 16 * exp (2 * x) ∧
      25 / 16 * exp (2 * x) ≠ exp (2 * x) ∧ L (fun x => 1 / 3 * exp (2 * x)) = exp (2 * x) := by
  have := exp_pos (2 * x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [iteratedDeriv_exp2]; ring
  · intro h; linarith
  · simp only [iteratedDeriv_exp2]; ring

theorem hasDerivAt_exp_sin (x : ℝ) :
    HasDerivAt (fun x => exp x * sin x) (exp x * sin x + exp x * cos x) x :=
  (hasDerivAt_exp x).mul (hasDerivAt_sin x)

theorem hasDerivAt_exp_cos (x : ℝ) :
    HasDerivAt (fun x => exp x * cos x) (exp x * cos x - exp x * sin x) x := by
  refine ((hasDerivAt_exp x).mul (hasDerivAt_cos x)).congr_deriv ?_
  ring

theorem deriv_exp_sin : deriv (fun x => exp x * sin x) = fun x => exp x * sin x + exp x * cos x :=
  funext fun x => (hasDerivAt_exp_sin x).deriv

theorem deriv_exp_cos : deriv (fun x => exp x * cos x) = fun x => exp x * cos x - exp x * sin x :=
  funext fun x => (hasDerivAt_exp_cos x).deriv

/-- The two double integrals of Rule VI for `X = e^{x}`, `k = 1`, `Φ = 90°`: `e^{x} sin x / 2`
has the second derivative `e^{x} cos x`, and `−e^{x} cos x / 2` has `e^{x} sin x`. -/
theorem rule_six_integrals :
    iteratedDeriv 2 (fun x => exp x * sin x / 2) = (fun x => exp x * cos x) ∧
    iteratedDeriv 2 (fun x => -(exp x * cos x) / 2) = (fun x => exp x * sin x) := by
  have e1 : deriv (fun x => exp x * sin x / 2) = fun x => (exp x * sin x + exp x * cos x) / 2 :=
    funext fun x => ((hasDerivAt_exp_sin x).div_const 2).deriv
  have e2 : deriv (fun x => -(exp x * cos x) / 2) =
      fun x => -(exp x * cos x - exp x * sin x) / 2 :=
    funext fun x => ((hasDerivAt_exp_cos x).neg.div_const 2).deriv
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
    funext x
    have h : HasDerivAt (fun x => (exp x * sin x + exp x * cos x) / 2)
        ((exp x * sin x + exp x * cos x + (exp x * cos x - exp x * sin x)) / 2) x :=
      ((hasDerivAt_exp_sin x).add (hasDerivAt_exp_cos x)).div_const 2
    rw [h.deriv]
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e2]
    funext x
    have h : HasDerivAt (fun x => -(exp x * cos x - exp x * sin x) / 2)
        (-(exp x * cos x - exp x * sin x - (exp x * sin x + exp x * cos x)) / 2) x :=
      ((hasDerivAt_exp_cos x).sub (hasDerivAt_exp_sin x)).neg.div_const 2
    rw [h.deriv]
    ring

/-- **Rule VI**, for `P = (zz + 1)²(z + 1) = z⁵ + z⁴ + 2z³ + 2zz + z + 1` and `X = e^{x}`: `k = 1`,
`Φ = 90°`, so `M = C + 3Dk cos Φ + 6Ekk cos 2Φ + 10Fk³ cos 3Φ = −4` and
`N = 3Dk sin Φ + 6Ekk sin 2Φ + 10Fk³ sin 3Φ = −4`. With the double integrals of
`rule_six_integrals` the part of Rule VI is `−e^{x}/8`; that of Rule I for `z + 1`, with `K = 4`,
is `e^{−x}/4 · e^{2x}/2 = e^{x}/8`. Their sum is `0`, which is no solution; `e^{x}/8` is one. -/
@[euler "E188, 33"]
theorem rule_six_example (x : ℝ) :
    (2 + 3 * 2 * cos (π / 2) + 6 * 1 * cos π + 10 * 1 * cos (3 * π / 2) : ℝ) = -4 ∧
    (3 * 2 * sin (π / 2) + 6 * 1 * sin π + 10 * 1 * sin (3 * π / 2) : ℝ) = -4 ∧
    2 / ((-4) ^ 2 + (-4) ^ 2) * ((-4 * cos x + -4 * sin x) * (exp x * sin x / 2) +
      (-4 * sin x - -4 * cos x) * (-(exp x * cos x) / 2)) = -(exp x / 8) ∧
    (1 + 2 * 2 * (-1) + 3 * 2 * (-1) ^ 2 + 4 * 1 * (-1) ^ 3 + 5 * 1 * (-1) ^ 4 : ℝ) = 4 ∧
    exp (-x) / 4 * (exp (2 * x) / 2) = exp x / 8 ∧
    (let L : (ℝ → ℝ) → ℝ := fun y => iteratedDeriv 5 y x + iteratedDeriv 4 y x +
      2 * iteratedDeriv 3 y x + 2 * iteratedDeriv 2 y x + iteratedDeriv 1 y x + y x
    L (fun _ => 0) = 0 ∧ L (fun x => 1 / 8 * exp (1 * x)) = exp x) := by
  have c3 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have s3 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [cos_pi_div_two, cos_pi, c3]; norm_num
  · rw [sin_pi_div_two, sin_pi, s3]; norm_num
  · have := sin_sq_add_cos_sq x
    linear_combination (-(exp x) / 8) * this
  · rw [show exp (-x) / 4 * (exp (2 * x) / 2) = exp (-x) * exp (2 * x) / 8 by ring, ← exp_add]
    ring_nf
  · simp
  · simp only [iteratedDeriv_exp]
    ring_nf

theorem deriv_ab (a b : ℝ) :
    deriv (fun x => a * (exp x * sin x) + b * (exp x * cos x)) =
      fun x => (a - b) * (exp x * sin x) + (a + b) * (exp x * cos x) :=
  funext fun x => (((hasDerivAt_exp_sin x).const_mul a).add
    ((hasDerivAt_exp_cos x).const_mul b)).deriv.trans (by ring)

/-- The two triple integrals of Rule VII for `X = e^{x}`, `k = 1`, `Φ = 90°`:
`e^{x}(sin x − cos x)/4` has the third derivative `e^{x} cos x`, and `−e^{x}(sin x + cos x)/4` has
`e^{x} sin x`. -/
theorem rule_seven_integrals :
    iteratedDeriv 3 (fun x => 1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x)) =
      (fun x => exp x * cos x) ∧
    iteratedDeriv 3 (fun x => -1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x)) =
      (fun x => exp x * sin x) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, deriv_ab, deriv_ab, deriv_ab]
    funext x
    ring

/-- **Rule VII**, for `P = (zz + 1)³(z + 1) = z⁷ + z⁶ + 3z⁵ + 3z⁴ + 3z³ + 3zz + z + 1` and
`X = e^{x}`: `k = 1`, `Φ = 90°`, so `M = D + 4Ek cos Φ + 10Fkk cos 2Φ + 20Gk³ cos 3Φ +
35Hk⁴ cos 4Φ = 8` and `N = 4Ek sin Φ + 10Fkk sin 2Φ + 20Gk³ sin 3Φ + 35Hk⁴ sin 4Φ = −8`. With the
triple integrals of `rule_seven_integrals` the part of Rule VII is `−e^{x}/16`; that of Rule I for
`z + 1`, with `K = 8`, is `e^{x}/16`. Their sum is again `0`; `e^{x}/16` is the solution. -/
@[euler "E188, 33"]
theorem rule_seven_example (x : ℝ) :
    (3 + 4 * 3 * cos (π / 2) + 10 * 3 * cos π + 20 * 1 * cos (3 * π / 2) +
      35 * 1 * cos (2 * π) : ℝ) = 8 ∧
    (4 * 3 * sin (π / 2) + 10 * 3 * sin π + 20 * 1 * sin (3 * π / 2) +
      35 * 1 * sin (2 * π) : ℝ) = -8 ∧
    2 / (8 ^ 2 + (-8) ^ 2) * ((8 * cos x + -8 * sin x) *
        (1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x)) +
      (8 * sin x - -8 * cos x) * (-1 / 4 * (exp x * sin x) + -1 / 4 * (exp x * cos x))) =
        -(exp x / 16) ∧
    (1 + 2 * 3 * (-1) + 3 * 3 * (-1) ^ 2 + 4 * 3 * (-1) ^ 3 + 5 * 3 * (-1) ^ 4 +
      6 * 1 * (-1) ^ 5 + 7 * 1 * (-1) ^ 6 : ℝ) = 8 ∧
    exp (-x) / 8 * (exp (2 * x) / 2) = exp x / 16 ∧
    (let L : (ℝ → ℝ) → ℝ := fun y => iteratedDeriv 7 y x + iteratedDeriv 6 y x +
      3 * iteratedDeriv 5 y x + 3 * iteratedDeriv 4 y x + 3 * iteratedDeriv 3 y x +
      3 * iteratedDeriv 2 y x + iteratedDeriv 1 y x + y x
    L (fun x => 1 / 16 * exp (1 * x)) = exp x) := by
  have c3 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have s3 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [cos_pi_div_two, cos_pi, c3, cos_two_pi]; norm_num
  · rw [sin_pi_div_two, sin_pi, s3, sin_two_pi]; norm_num
  · have := sin_sq_add_cos_sq x
    linear_combination (-(exp x) / 16) * this
  · rw [show exp (-x) / 8 * (exp (2 * x) / 2) = exp (-x) * exp (2 * x) / 16 by ring, ← exp_add]
    ring_nf
  · simp only [iteratedDeriv_exp]
    ring_nf

end Euler.E188
