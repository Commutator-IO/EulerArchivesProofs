/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E715
import Euler.Attr

@[expose] public section

/-!
# Euler, E708: Theorem X on the suitable numbers (§§ 46–47, p. 45)

Leonhard Euler, « De formulis speciei mxx + nyy ad numeros primos explorandos idoneis earumque
mirabilibus proprietatibus », Nova Acta academiae scientiarum imperialis Petropolitanae 12 (1801),
pp. 22–46.

**What the page states.** If `i` is a suitable number and `i + aa = pp` with `p` prime, `4i` is not
in the table of the suitable numbers, provided `pp < 4i`. The proof takes `x = 2a − p`, which is
prime to `4i`, and finds `4i + xx = p(5p − 4a)`.

**What this file proves.** The theorem fails for `p = 2`. Here `3 + 1² = 2²` and `4 + 0² = 2²`, with
`2² < 12` and `2² < 16`; and `3`, `4`, `12`, `16` all pass Euler's trial (`fails`). In the proof
`x` is even when `p = 2`, and is not prime to `4i`. The identity is right (`identity`).

**A second gap.** For an odd `p` too, `x` is not « certainly prime to `4i` »: `24 + 1² = 5²`, `24`
is suitable, and `x = 2 − 5` has the divisor `3` in common with `96` (`gap`). This happens only
when `3` divides `p + a`. Then `x = 3p − 2a` serves in place of `2a − p`, unless `5` divides `p +
a` as well. So the theorem holds for an odd `p` and `a` not nought, unless `15` divides `p + a`
(`theorem_ten`).

**Theorem VI (p. 42).** That the fourfold of a suitable number `4n + 1` is never suitable is drawn
from an argument of parity which holds for every such number. For `1` the theorem is false
(`page_42`).

**Limits.** « Suitable » is taken in the sense of the trial that Euler gives in E715, `Passes`. The
cases `a = 0`, and `15` a divisor of `p + a`, are left open for an odd `p`.
-/

namespace Euler.E708

/-- **p. 45, § 46**: Theorem X fails for `i = 3` and for `i = 4`. -/
@[euler "E708, 45"]
theorem fails : (E715.Passes 3 ∧ 3 + 1 ^ 2 = 2 ^ 2 ∧ 2 ^ 2 < 4 * 3 ∧ E715.Passes (4 * 3)) ∧
    E715.Passes 4 ∧ 4 + 0 ^ 2 = 2 ^ 2 ∧ 2 ^ 2 < 4 * 4 ∧ E715.Passes (4 * 4) := by
  refine ⟨⟨?_, by norm_num, by norm_num, ?_⟩, ?_, by norm_num, by norm_num, ?_⟩
  all_goals
    intro y hy hlt
    have h : y < 7 := by nlinarith
    interval_cases y
    all_goals first
      | exact absurd hy (by decide)
      | (refine .inl ?_; norm_num; done)
      | (refine .inr (.inr (.inl ⟨2, ?_, ?_⟩)) <;> norm_num; done)
      | (refine .inr (.inr (.inl ⟨5, ?_, ?_⟩)) <;> norm_num; done)
      | (exfalso; omega)

/-- **p. 45, § 47**: the identity of the proof. -/
@[euler "E708, 45"]
theorem identity {i a p : ℤ} (h : i + a ^ 2 = p ^ 2) :
    4 * i + (2 * a - p) ^ 2 = p * (5 * p - 4 * a) := by
  linear_combination 4 * h

/-- **Theorem VI, § 39, p. 42**: `1`, of the form `4n + 1`, and its fourfold `4` are both suitable,
though the parity argument of § 39 applies to `1` as to any other. So it is no proof. -/
@[euler "E708, 42"]
theorem page_42 : 1 = 4 * 0 + 1 ∧ E715.Passes 1 ∧ E715.Passes (4 * 1) := by
  refine ⟨rfl, fun y _ h ↦ ?_, fun y hy h ↦ ?_⟩
  · have : y < 2 := by nlinarith
    interval_cases y
    · exact .inr (.inr (.inr ⟨0, rfl⟩))
    · exact .inl (by norm_num)
  · have : y < 4 := by nlinarith
    interval_cases y
    · exact absurd hy (by decide)
    · exact .inl (by norm_num)
    · exact absurd hy (by decide)
    · exact .inl (by norm_num)

/-- **p. 45, § 47**: `p = 5`, `a = 1`, `i = 24`. The number `x = 2a − p` of the proof is not prime
to `4i`, though `24` is suitable. -/
@[euler "E708, 45"]
theorem gap : E715.Passes 24 ∧ 24 + 1 ^ 2 = 5 ^ 2 ∧ 5 ^ 2 < 4 * 24 ∧
    Int.gcd (2 * 1 - 5) (4 * 24) = 3 := by
  refine ⟨fun y hy h ↦ ?_, by norm_num, by norm_num, by decide⟩
  have hlt : y < 9 := by nlinarith
  interval_cases y
  all_goals first
    | exact absurd hy (by decide)
    | (refine .inl ?_; norm_num; done)
    | (refine .inr (.inr (.inl ⟨5, ?_, ?_⟩)) <;> norm_num; done)
    | (refine .inr (.inr (.inl ⟨7, ?_, ?_⟩)) <;> norm_num)

/-- The numbers `mp − 2a`, for `m = 1` and `m = 3`, make `4i + xx` a product of two factors. -/
theorem not_passes {i a p : ℕ} {m : ℤ} (hm : m = 1 ∨ m = 3) (h : i + a ^ 2 = p ^ 2) (hp : p.Prime)
    (h2 : p ≠ 2) (ha : 0 < a) (hlt : p ^ 2 < 4 * i) (h3 : ¬ m + 2 ∣ (p + a : ℤ)) :
    ¬ E715.Passes (4 * i) := by
  have hap : a < p := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hz : (i : ℤ) = p ^ 2 - a ^ 2 := by
    have : (i : ℤ) + a ^ 2 = p ^ 2 := by exact_mod_cast h
    linarith
  have hr : (4 * a ^ 2 : ℤ) < 3 * p ^ 2 := by
    have : (p ^ 2 : ℤ) < 4 * i := by exact_mod_cast hlt
    linarith
  have hap' : (a : ℤ) < p := by exact_mod_cast hap
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = (m * p - 2 * a).natAbs := ⟨_, rfl⟩
  have hy2 : (y : ℤ) ^ 2 = (m * p - 2 * a) ^ 2 := by rw [hy, Int.natAbs_sq]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (m ^ 2 + 4) * p - 4 * m * a :=
    ⟨((m ^ 2 + 4) * p - 4 * m * a).toNat, Int.toNat_of_nonneg (by
      rcases hm with rfl | rfl <;> norm_num <;> linarith)⟩
  have hkp : p < k := by
    have : (p : ℤ) < k := by rw [hk]; rcases hm with rfl | rfl <;> norm_num <;> linarith
    exact_mod_cast this
  have hko : k % 2 = 1 := by
    have : (k : ℤ) % 2 = 1 := by rw [hk]; rcases hm with rfl | rfl <;> norm_num <;> omega
    omega
  have e : 4 * i + y ^ 2 = p * k := by
    have : (4 * i + y ^ 2 : ℤ) = p * k := by rw [hy2, hz, hk]; ring
    exact_mod_cast this
  have hb : 4 * i + y ^ 2 < 4 * (4 * i) := by
    have : (4 * i + y ^ 2 : ℤ) < 4 * (4 * i) := by
      rw [hy2, hz]
      rcases hm with rfl | rfl <;> nlinarith
    exact_mod_cast this
  have hc : y.Coprime (4 * i) := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h4 hqy ↦ ?_)
    have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have d1 : (q : ℤ) ∣ m * p - 2 * a := by rw [← Int.dvd_natAbs, ← hy]; exact_mod_cast hqy
    have key : (q : ℤ) ∣ a → (q : ℤ) ∣ p → False := fun d d' ↦ by
      have d'' : q ∣ p := by exact_mod_cast d'
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 d''] at d
      exact absurd (Nat.le_of_dvd ha (by exact_mod_cast d)) (by omega)
    rcases (Nat.Prime.dvd_mul hq).1 h4 with h' | h'
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h'))
      subst this
      rcases hm with rfl | rfl <;> omega
    · have h5 : (q : ℤ) ∣ (p - a) * (p + a) := by
        rw [show ((p : ℤ) - a) * (p + a) = i by rw [hz]; ring]
        exact_mod_cast h'
      rcases hq'.dvd_or_dvd h5 with d | d
      · have da : (q : ℤ) ∣ a := by
          have := (d.mul_left m).sub d1
          rcases hm with rfl | rfl
          · rwa [show (1 : ℤ) * (p - a) - (1 * p - 2 * a) = a by ring] at this
          · rwa [show (3 : ℤ) * (p - a) - (3 * p - 2 * a) = -a by ring, dvd_neg] at this
        exact key da (by simpa using d.add da)
      · have h6 : (q : ℤ) ∣ (m + 2) * a := by
          have := (d.mul_left m).sub d1
          rwa [show m * ((p : ℤ) + a) - (m * p - 2 * a) = (m + 2) * a by ring] at this
        rcases hq'.dvd_or_dvd h6 with d' | da
        · refine h3 ?_
          have : (q : ℤ) = m + 2 := by
            rcases hm with rfl | rfl
            · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1
                (by exact_mod_cast d')
              rw [this]; norm_num
            · have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1
                (by exact_mod_cast d')
              rw [this]; norm_num
          rwa [this] at d
        · exact key da (by simpa using d.sub da)
  intro hpass
  have := hpass y hc hb
  rw [e] at this
  rcases this with h' | ⟨q, -, h'⟩ | ⟨q, hq, h'⟩ | ⟨j, h'⟩
  · exact Nat.not_prime_mul hp.ne_one (by omega) h'
  · have : p * k % 2 = 1 := by rw [Nat.mul_mod, hodd, hko]
    omega
  · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1
      (hp.dvd_of_dvd_pow (h' ▸ dvd_mul_right p k))
    rw [← hpq, sq] at h'
    exact hkp.ne' (Nat.eq_of_mul_eq_mul_left hp.pos h')
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (hp.dvd_of_dvd_pow (h' ▸ dvd_mul_right p k)))

/-- **Theorem X, § 46, p. 45**, for an odd `p`. -/
@[euler "E708, 45"]
theorem theorem_ten {i a p : ℕ} (h : i + a ^ 2 = p ^ 2) (hp : p.Prime) (h2 : p ≠ 2) (ha : 0 < a)
    (hlt : p ^ 2 < 4 * i) (h15 : ¬ 15 ∣ p + a) : ¬ E715.Passes (4 * i) := by
  by_cases h3 : 3 ∣ p + a
  · exact not_passes (.inr rfl) h hp h2 ha hlt (by omega)
  · exact not_passes (.inl rfl) h hp h2 ha hlt (by omega)

end Euler.E708
