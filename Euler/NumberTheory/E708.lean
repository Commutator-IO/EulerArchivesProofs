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
when `3` divides `p + a`. Then `x = 3p − 2a` serves in place of `2a − p`, unless `5` divides
`p + a` as well, and then `x = p + 2a`, if `2aa` is not greater than `pp`. For `a = 0`, where Euler
has `x = −p`, `x = p − 10` serves. So the theorem holds for every odd `p`, except perhaps when `15`
divides `p + a` and `2aa > pp` (`theorem_ten`).

**Theorem VI (p. 42).** That the fourfold of a suitable number `4n + 1` is never suitable is drawn
from an argument of parity which holds for every such number. For `1` the theorem is false
(`page_42`).

**Limits.** « Suitable » is taken in the sense of the trial that Euler gives in E715, `Passes`. The
case where `15` divides `p + a` and `2aa > pp` is left open.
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

/-- The numbers `mp − 2a`, for `m = 1`, `3` and `−1`, make `4i + xx` a product of two factors. -/
theorem not_passes {i a p : ℕ} {m : ℤ} (hm : m = 1 ∨ m = 3 ∨ m = -1 ∧ 2 * a ^ 2 ≤ p ^ 2)
    (h : i + a ^ 2 = p ^ 2) (hp : p.Prime) (h2 : p ≠ 2) (ha : 0 < a) (hlt : p ^ 2 < 4 * i)
    (h3 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m * p - 2 * a → (q : ℤ) ∣ p - a ∨ (q : ℤ) ∣ p + a →
      (q : ℤ) ∣ a) : ¬ E715.Passes (4 * i) := by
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
      rcases hm with rfl | rfl | ⟨rfl, -⟩ <;> norm_num <;> linarith)⟩
  have hkp : p < k := by
    have : (p : ℤ) < k := by
      rw [hk]
      rcases hm with rfl | rfl | ⟨rfl, -⟩ <;> norm_num <;> linarith
    exact_mod_cast this
  have hko : k % 2 = 1 := by
    have : (k : ℤ) % 2 = 1 := by
      rw [hk]
      rcases hm with rfl | rfl | ⟨rfl, -⟩ <;> norm_num <;> omega
    omega
  have e : 4 * i + y ^ 2 = p * k := by
    have : (4 * i + y ^ 2 : ℤ) = p * k := by rw [hy2, hz, hk]; ring
    exact_mod_cast this
  have hb : 4 * i + y ^ 2 < 4 * (4 * i) := by
    have : (4 * i + y ^ 2 : ℤ) < 4 * (4 * i) := by
      rw [hy2, hz]
      rcases hm with rfl | rfl | ⟨rfl, h5⟩
      · nlinarith
      · nlinarith
      · have h5' : (2 * a ^ 2 : ℤ) ≤ p ^ 2 := by exact_mod_cast h5
        nlinarith [sq_nonneg (3 * a - 2 * p : ℤ)]
    exact_mod_cast this
  have hc : y.Coprime (4 * i) := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h4 hqy ↦ ?_)
    have d1 : (q : ℤ) ∣ m * p - 2 * a := by rw [← Int.dvd_natAbs, ← hy]; exact_mod_cast hqy
    rcases (Nat.Prime.dvd_mul hq).1 h4 with h' | h'
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h'))
      subst this
      rcases hm with rfl | rfl | ⟨rfl, -⟩ <;> omega
    · have h5 : (q : ℤ) ∣ (p - a) * (p + a) := by
        rw [show ((p : ℤ) - a) * (p + a) = i by rw [hz]; ring]
        exact_mod_cast h'
      have h6 := (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h5
      have da := h3 q hq d1 h6
      have dp : (q : ℤ) ∣ p := by
        rcases h6 with d | d
        · simpa using d.add da
        · simpa using d.sub da
      have dp' : q ∣ p := by exact_mod_cast dp
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 dp'] at da
      exact absurd (Nat.le_of_dvd ha (by exact_mod_cast da)) (by omega)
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

/-- The case `a = 0`: `4pp` does not pass the trial, for an odd prime `p`. Here `x = p − 10`, and
`4pp + xx = 5(pp − 4p + 20)`; for `p = 5`, `100 + 11² = 13 · 17`. -/
theorem not_passes_sq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ¬ E715.Passes (4 * p ^ 2) := by
  intro hpass
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hp2 := hp.two_le
  by_cases h5 : p = 5
  · subst h5
    rcases hpass 11 (by decide) (by norm_num) with h | ⟨q, -, h⟩ | ⟨q, -, h⟩ | ⟨j, h⟩
    · norm_num at h
    · omega
    · have : q < 15 := by nlinarith
      interval_cases q <;> omega
    · have : (13 : ℕ) ∣ 2 ^ j := h ▸ (by norm_num)
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).1
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)) (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ((p : ℤ) - 10).natAbs := ⟨_, rfl⟩
  have hy2 : (y : ℤ) ^ 2 = ((p : ℤ) - 10) ^ 2 := by rw [hy, Int.natAbs_sq]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 4 * p = p ^ 2 + 20 := ⟨p ^ 2 + 20 - 4 * p, by
    have : 4 * p ≤ p ^ 2 + 20 := by nlinarith [sq_nonneg ((p : ℤ) - 2)]
    omega⟩
  have e : 4 * p ^ 2 + y ^ 2 = 5 * k := by
    have hk' : (k + 4 * p : ℤ) = p ^ 2 + 20 := by exact_mod_cast hk
    have : (4 * p ^ 2 + y ^ 2 : ℤ) = 5 * k := by rw [hy2]; linear_combination -5 * hk'
    exact_mod_cast this
  have hk5 : 5 < k := by nlinarith [sq_nonneg ((p : ℤ) - 2)]
  have hko : k % 2 = 1 := by
    have : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    omega
  have hp3 : 3 ≤ p := by omega
  have hb : 4 * p ^ 2 + y ^ 2 < 4 * (4 * p ^ 2) := by
    rw [e]
    nlinarith
  have hc : y.Coprime (4 * p ^ 2) := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h4 hqy ↦ ?_)
    have d1 : (q : ℤ) ∣ p - 10 := by rw [← Int.dvd_natAbs, ← hy]; exact_mod_cast hqy
    rcases (Nat.Prime.dvd_mul hq).1 h4 with h' | h'
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h'))
      subst this
      omega
    · have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h')
      subst hqp
      have : (q : ℤ) ∣ 10 := by simpa using (dvd_refl (q : ℤ)).sub d1
      have h10 : q ∣ 2 * 5 := by exact_mod_cast this
      rcases (Nat.Prime.dvd_mul hq).1 h10 with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
      · exact h5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 h)
  have := hpass y hc hb
  rw [e] at this
  rcases this with h' | ⟨q, -, h'⟩ | ⟨q, hq, h'⟩ | ⟨j, h'⟩
  · exact Nat.not_prime_mul (by norm_num) (by omega) h'
  · omega
  · have hpq : 5 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).1
      (Nat.prime_five.dvd_of_dvd_pow (h' ▸ dvd_mul_right 5 k))
    subst hpq
    omega
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).1
      (Nat.prime_five.dvd_of_dvd_pow (h' ▸ dvd_mul_right 5 k))) (by norm_num)

/-- **Theorem X, § 46, p. 45**, for an odd `p`. -/
@[euler "E708, 45"]
theorem theorem_ten {i a p : ℕ} (h : i + a ^ 2 = p ^ 2) (hp : p.Prime) (h2 : p ≠ 2)
    (hlt : p ^ 2 < 4 * i) (h15 : ¬ 15 ∣ p + a ∨ 2 * a ^ 2 ≤ p ^ 2) : ¬ E715.Passes (4 * i) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : i = p ^ 2 := by simpa using h
    exact not_passes_sq hp h2
  have pr : ∀ {q r : ℕ} {z : ℤ}, q.Prime → r.Prime → (q : ℤ) ∣ r * z → q = r ∨ (q : ℤ) ∣ z := by
    intro q r z hq hr hd
    refine ((Nat.prime_iff_prime_int.1 hq).dvd_or_dvd hd).imp (fun d ↦ ?_) id
    exact (Nat.prime_dvd_prime_iff_eq hq hr).1 (by exact_mod_cast d)
  by_cases h3 : 3 ∣ p + a
  · by_cases h5 : 5 ∣ p + a
    · refine not_passes (.inr (.inr ⟨rfl, h15.resolve_left (by omega)⟩)) h hp h2 ha hlt
        fun q hq d1 hd ↦ ?_
      rcases hd with d | d
      · have := (d.neg_right).sub d1
        rcases pr (r := 3) (z := a) hq Nat.prime_three (by convert this using 1; push_cast; ring)
          with rfl | d'
        · push_cast at d ⊢
          omega
        · exact d'
      · have := (d.neg_right).sub d1
        convert this using 1
        ring
    · refine not_passes (.inr (.inl rfl)) h hp h2 ha hlt fun q hq d1 hd ↦ ?_
      rcases hd with d | d
      · have := d1.sub (d.mul_left 3)
        convert this using 1
        ring
      · have := (d.mul_left 3).sub d1
        rcases pr (r := 5) (z := a) hq Nat.prime_five (by convert this using 1; push_cast; ring)
          with rfl | d'
        · exact absurd (by exact_mod_cast d) h5
        · exact d'
  · refine not_passes (.inl rfl) h hp h2 ha hlt fun q hq d1 hd ↦ ?_
    rcases hd with d | d
    · have := d.sub d1
      convert this using 1
      ring
    · have := d.sub d1
      rcases pr (r := 3) (z := a) hq Nat.prime_three (by convert this using 1; push_cast; ring)
        with rfl | d'
      · exact absurd (by exact_mod_cast d) h3
      · exact d'

end Euler.E708
