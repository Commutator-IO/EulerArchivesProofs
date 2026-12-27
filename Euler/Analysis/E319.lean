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
# Euler, E319: two forms of an integral that are not equivalent (§§ 29–35, pp. 78–84)

Leonhard Euler, « Recherches sur l'intégration de l'équation
`(ddz/dt²) = aa(ddz/dx²) + (b/x)(dz/dx) + (c/xx) z` », Mélanges de philosophie et de mathématique
de la société royale de Turin 3 (1766), pp. 60–91.

**What the pages state.** The equation `(1/aa)(ddz/dt²) = ddz/dx² − (n(n+1)/xx) z` has an integral
of a finite form, with two arbitrary functions `P` of `x + at` and `Q` of `x − at`, and one in the
form of an infinite series, which begins with `x^(n+1)`. The two are said to be equivalent, and the
second complete, « puisqu'elles renferment deux fonctions absolument indéterminées et arbitraires
». §§ 33 and 34 sum the series for `n = 1`.

**What this file proves.** For `n = 1` the finite form is an integral for all `P` and `Q`
(`finite_form`), and Euler's sum of the series is of this form (`section_34`), but with
`Q(q) = −P(−q)`: there is only one arbitrary function. So the integral `z = 1/x`, which the finite
form gives, is not given by the series (`not_equivalent`).

**The sum (§§ 32 and 33).** For `P` the third derivative of `S`, where `S` is the sum of its series of
Taylor, the series is `½S'(p − 2x) + S(p − 2x)/(2x) + ½S'(p) − S(p)/(2x)`, as Euler finds (`section_33`).

**Limits.** Only the case `n = 1` is treated. -/

namespace Euler.E319

open Real Filter Topology

/-- **§ 29**, the finite form for `n = 1`; `P'` and `Q'` are the derivatives. -/
@[euler "E319, 78"]
noncomputable def finite (a : ℝ) (P P' Q Q' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (P (x + a * t) + Q (x - a * t)) / x - (P' (x + a * t) + Q' (x - a * t))

/-- **§ 34**, the sum of the infinite form for `n = 1`; `Γ'` and `Δ'` are the derivatives. -/
@[euler "E319, 83"]
noncomputable def infinite (a : ℝ) (Γ Γ' Δ Δ' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Γ' (x + a * t) - Γ (x + a * t) / x + Γ' (-x + a * t) + Γ (-x + a * t) / x +
    (Δ' (x - a * t) - Δ (x - a * t) / x + Δ' (-x - a * t) + Δ (-x - a * t) / x)

/-- **§ 29**: the finite form satisfies the equation, whatever the functions `P` and `Q`, which are
to have three derivatives. -/
@[euler "E319, 77, 78"]
theorem finite_form (a : ℝ) {P P₁ P₂ P₃ Q Q₁ Q₂ Q₃ : ℝ → ℝ}
    (hP : ∀ s, HasDerivAt P (P₁ s) s) (hP₁ : ∀ s, HasDerivAt P₁ (P₂ s) s)
    (hP₂ : ∀ s, HasDerivAt P₂ (P₃ s) s) (hQ : ∀ s, HasDerivAt Q (Q₁ s) s)
    (hQ₁ : ∀ s, HasDerivAt Q₁ (Q₂ s) s) (hQ₂ : ∀ s, HasDerivAt Q₂ (Q₃ s) s) :
    ∃ zx zt : ℝ → ℝ → ℝ, ∀ x t, x ≠ 0 →
      HasDerivAt (fun x ↦ finite a P P₁ Q Q₁ x t) (zx x t) x ∧
      HasDerivAt (fun t ↦ finite a P P₁ Q Q₁ x t) (zt x t) t ∧
      ∃ zxx ztt, HasDerivAt (fun x ↦ zx x t) zxx x ∧ HasDerivAt (fun t ↦ zt x t) ztt t ∧
        ztt = a ^ 2 * (zxx - 1 * (1 + 1) / x ^ 2 * finite a P P₁ Q Q₁ x t) := by
  have lx {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (x t : ℝ) :
      HasDerivAt (fun x ↦ f (x + a * t)) (f' (x + a * t)) x := (hf _).comp_add_const x (a * t)
  have mx {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (x t : ℝ) :
      HasDerivAt (fun x ↦ f (x - a * t)) (f' (x - a * t)) x := (hf _).comp_sub_const x (a * t)
  have lt {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (x t : ℝ) :
      HasDerivAt (fun t ↦ f (x + a * t)) (f' (x + a * t) * a) t :=
    (hf _).comp t ((((hasDerivAt_id t).const_mul a).const_add x).congr_deriv (mul_one a))
  have mt {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (x t : ℝ) :
      HasDerivAt (fun t ↦ f (x - a * t)) (f' (x - a * t) * -a) t :=
    (hf _).comp t ((((hasDerivAt_id t).const_mul a).const_sub x).congr_deriv (by ring))
  refine ⟨fun x t ↦ (P₁ (x + a * t) + Q₁ (x - a * t)) / x -
      (P (x + a * t) + Q (x - a * t)) / x ^ 2 - (P₂ (x + a * t) + Q₂ (x - a * t)),
    fun x t ↦ a * ((P₁ (x + a * t) - Q₁ (x - a * t)) / x - (P₂ (x + a * t) - Q₂ (x - a * t))),
    fun x t hx ↦ ⟨?_, ?_, _, _, ((((lx hP₁ x t).add (mx hQ₁ x t)).div (hasDerivAt_id x) hx).sub
      (((lx hP x t).add (mx hQ x t)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx))).sub
        ((lx hP₂ x t).add (mx hQ₂ x t)),
      ((((lt hP₁ x t).sub (mt hQ₁ x t)).div_const x).sub
        ((lt hP₂ x t).sub (mt hQ₂ x t))).const_mul a, ?_⟩⟩
  · refine ((((lx hP x t).add (mx hQ x t)).div (hasDerivAt_id x) hx).sub
      ((lx hP₁ x t).add (mx hQ₁ x t))).congr_deriv ?_
    simp only [id, Pi.add_apply]
    field_simp
  · refine ((((lt hP x t).add (mt hQ x t)).div_const x).sub
      ((lt hP₁ x t).add (mt hQ₁ x t))).congr_deriv ?_
    field_simp
    ring
  · simp only [id, Pi.add_apply, finite]
    norm_num
    field_simp
    ring

/-- **§ 34**: Euler's sum of the series is the finite form for `P(p) = Δ(−p) − Γ(p)` and
`Q(q) = Γ(−q) − Δ(q)`, so that `Q(q) = −P(−q)`. -/
@[euler "E319, 83"]
theorem section_34 (a : ℝ) (Γ Γ' Δ Δ' : ℝ → ℝ) (x t : ℝ) :
    infinite a Γ Γ' Δ Δ' x t = finite a (fun p ↦ Δ (-p) - Γ p) (fun p ↦ -Δ' (-p) - Γ' p)
      (fun q ↦ Γ (-q) - Δ q) (fun q ↦ -Γ' (-q) - Δ' q) x t ∧
    ∀ q, Γ (-q) - Δ q = -(Δ (-(-q)) - Γ (-q)) := by
  refine ⟨?_, fun q ↦ by rw [neg_neg]; ring⟩
  rw [infinite, finite, show -x + a * t = -(x - a * t) by ring,
    show -x - a * t = -(x + a * t) by ring]
  ring

/-- **§§ 29 and 35**: the forms are not equivalent. The finite one gives `z = 1/x`, for `P = 1` and
`Q = 0`; the infinite one never does, even at the single time `t = 0`. -/
@[euler "E319, 78, 83, 84"]
theorem not_equivalent (a : ℝ) :
    (∀ x t, finite a (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x t = 1 / x) ∧
    ∀ Γ Γ' Δ Δ' : ℝ → ℝ, (∀ s, HasDerivAt Γ (Γ' s) s) → (∀ s, HasDerivAt Δ (Δ' s) s) →
      ¬ ∀ x > 0, infinite a Γ Γ' Δ Δ' x 0 = 1 / x := by
  refine ⟨fun x t ↦ by simp [finite], fun Γ Γ' Δ Δ' hΓ hΔ h ↦ ?_⟩
  -- the odd function `P + Q` at `t = 0`
  let g (x : ℝ) : ℝ := Δ (-x) - Γ x + (Γ (-x) - Δ x)
  have hg (x : ℝ) : HasDerivAt g (-Δ' (-x) - Γ' x + (-Γ' (-x) - Δ' x)) x := by
    have n {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) :
        HasDerivAt (fun x ↦ f (-x)) (-f' (-x)) x := by
      exact ((hf (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact ((n hΔ).sub (hΓ x)).add ((n hΓ).sub (hΔ x))
  have h0 : g 0 = 0 := by simp [g]
  have key (x : ℝ) (hx : 0 < x) : g x - x * (-Δ' (-x) - Γ' x + (-Γ' (-x) - Δ' x)) = 1 := by
    have h1 := h x hx
    simp only [infinite, mul_zero, add_zero, sub_zero] at h1
    have := hx.ne'
    field_simp at h1
    simp only [g]
    linear_combination h1
  -- `(g − 1)/x` is constant, so that `g = 1 + cx`
  have hc (x : ℝ) (hx : 0 < x) : g x = 1 + (g 1 - 1) * x := by
    have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x ↦ (g x - 1) / x) 0 x := by
      intro x hx
      have hx' : x ≠ 0 := ne_of_gt hx
      refine (((hg x).sub_const 1).div (hasDerivAt_id x) hx').congr_deriv ?_
      simp only [id]
      rw [div_eq_zero_iff]
      left
      linear_combination -key x hx
    have h2 := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun x ↦ (g x - 1) / x)
      (fun x hx ↦ (h1 x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
        rw [((h1 x hx).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hx)]
        ext
        simp) hx (Set.mem_Ioi.2 one_pos)
    simp only [div_one] at h2
    have := hx.ne'
    field_simp at h2
    linear_combination h2
  have l1 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have := (hg 0).continuousAt.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + (g 1 - 1) * x) (𝓝 0) (𝓝 (1 + (g 1 - 1) * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [mul_zero, add_zero] at h1
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hc x hx).symm
  exact zero_ne_one (tendsto_nhds_unique l1 l2)

/-- The coefficients of **§ 32**, the first being `A = 1/3`: the series is
`Ax²P + Bx³P' + Cx⁴P'' + ⋯`, with `B = −A`, `C = 3A/5`, `D = −(2·4)A/(5·6)`, …. -/
noncomputable def coeff (k : ℕ) : ℝ := (-1) ^ k * 2 ^ (k + 1) * (k + 1) / (k + 3).factorial

/-- **§ 32**: the first coefficients agree with those of the page. -/
@[euler "E319, 81"]
theorem coeff_values : coeff 0 = 1 / 3 ∧ coeff 1 = -coeff 0 ∧ coeff 2 = 3 / 5 * coeff 0 ∧
    coeff 3 = -(2 * 4 / (5 * 6)) * coeff 0 ∧ coeff 4 = 2 ^ 2 * 5 / (5 * 6 * 7) * coeff 0 ∧
    coeff 5 = -(2 ^ 3 * 6 / (5 * 6 * 7 * 8)) * coeff 0 := by
  norm_num [coeff, Nat.factorial]

/-- **§ 33**: the sum of the series. The numbers `d 0, d 1, d 2, …` are the values at `p` of `S` and
of its derivatives, so that `d 3` is that of `P`. -/
@[euler "E319, 82"]
theorem section_33 {d : ℕ → ℝ} {x s s' : ℝ} (hx : x ≠ 0)
    (h : HasSum (fun k ↦ (-2 * x) ^ k / k.factorial * d k) s)
    (h' : HasSum (fun k ↦ (-2 * x) ^ k / k.factorial * d (k + 1)) s') :
    HasSum (fun k ↦ coeff k * x ^ (k + 2) * d (k + 3))
      (1 / 2 * s' + s / (2 * x) + 1 / 2 * d 1 - d 0 / (2 * x)) := by
  have h1 := ((hasSum_nat_add_iff' 3).2 h).div_const (2 * x)
  have h2 := ((hasSum_nat_add_iff' 2).2 h').mul_left (1 / 2)
  have h3 := h2.add h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
  convert h3 using 1
  · funext k
    have e2 : ((k + 3).factorial : ℝ) = (k + 3) * (k + 2).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) + 3 ≠ 0 := by positivity
    rw [coeff, show k + 2 + 1 = k + 3 by ring]
    simp only [← Nat.factorial_succ, Nat.succ_eq_add_one]
    rw [e2, neg_mul, neg_pow (2 * x) (k + 2), neg_pow (2 * x) (k + 3), mul_pow, mul_pow]
    field_simp
    ring
  · norm_num
    field_simp
    ring

end Euler.E319
