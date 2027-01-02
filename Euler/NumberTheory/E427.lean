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
# Euler, E427: the ratios a : c in a Diophantine problem (§§ 20–28, pp. 35–39)

Leonhard Euler, « Problematis cuiusdam Diophantei evolutio », Novi Commentarii academiae scientiarum
Petropolitanae 17 (1773), pp. 24–63.

**What the pages state.** For which ratios `a : c` can `ac(xx + yy) + xy(aa + cc) + 2acxy` be made
a square? Euler excludes (§ 24) those for which `aa + cc` has a prime divisor `8n + 5`, or
`aa + 4ac + cc` one of the form `24n + 13` or `24n + 23`. He lists 49 ratios that are left, says
that all others would be tried in vain, and hardly doubts that all these succeed.

**What this file proves.** The rule excludes too much: `4 : 3`, `8 : 3`, `12 : 5` and `24 : 7`,
all in the list, break it and succeed (`rule_too_strict`). The list lacks seven ratios that
succeed (`missing`), and has four that do not, `20 : 1`, `24 : 5`, `27 : 20` and `28 : 25`
(`in_vain`).

**The rule is exact.** The rule, corrected so that a prime of the excluded forms may divide to an
even power, is exact for ratios in lowest terms: a ratio succeeds if and only if the rule leaves it
(`succeeds_iff_rule`). Euler « hardly doubts » that every ratio the rule leaves succeeds
(`rule_suffices`). This follows from Legendre's theorem on `XX = BYY + AZZ` (`legendre`, proved here
by the box principle), applied with `A = ac` and `B` the squarefree part of
`(aa + cc)(aa + 4ac + cc)`. The rule is also necessary (`rule_necessary`, by descent modulo a prime
that divides to an odd power). The last fraction of the list is read `29 : 3` or `29 : 5`. The first
is tried in vain (`aa + 4ac + cc = 2 · 599`, `599 = 24n + 23`), and the second succeeds
(`last_fraction`).

**Limits.** Ratios are taken in lowest terms with `a, c > 0`. The proof that a ratio succeeds uses
the box principle and does not give `x` and `y` as a formula in the factors of `a` and `c`. Which
reading of the last fraction is right, `29 : 3` or `29 : 5`, is not settled here. Both are treated.
Euler's wish at the end of § 28, to find the « true character » of these fractions in some other
form, is not addressed.
-/

namespace Euler.E427

/-- The expression to be made a square. -/
@[euler "E427, 35"]
def E (a c x y : ℤ) : ℤ := a * c * (x ^ 2 + y ^ 2) + x * y * (a ^ 2 + c ^ 2) + 2 * a * c * x * y

/-- The ratio `a : c` succeeds: there are `x` and `y`, prime to each other, that give a square. -/
@[euler "E427, 35"]
def Succeeds (a c : ℤ) : Prop := ∃ x y z : ℤ, IsCoprime x y ∧ E a c x y = z ^ 2

/-- **§ 24**: four ratios that the rule excludes, by the divisors `5`, `13`, `13` and `5`, and that
succeed. They stand in Euler's list. -/
@[euler "E427, 36, 37"]
theorem rule_too_strict : (5 ∣ (4 : ℤ) ^ 2 + 3 ^ 2 ∧ Succeeds 4 3) ∧
    (13 ∣ (8 : ℤ) ^ 2 + 4 * 8 * 3 + 3 ^ 2 ∧ Succeeds 8 3) ∧
    (13 ∣ (12 : ℤ) ^ 2 + 5 ^ 2 ∧ Succeeds 12 5) ∧ (5 ∣ (24 : ℤ) ^ 2 + 7 ^ 2 ∧ Succeeds 24 7) := by
  refine ⟨⟨by norm_num, 1, 4, 20, ?_, by norm_num [E]⟩,
    ⟨by norm_num, 1, 1, 13, ?_, by norm_num [E]⟩,
    ⟨by norm_num, 5, 8, 130, ?_, by norm_num [E]⟩, ⟨by norm_num, 12, 13, 450, ?_, by norm_num [E]⟩⟩
  all_goals norm_num

/-- **§ 26**: seven ratios that are not in the list and succeed. -/
@[euler "E427, 37, 38"]
theorem missing : Succeeds 8 5 ∧ Succeeds 13 8 ∧ Succeeds 23 12 ∧ Succeeds 29 4 ∧
    Succeeds 29 16 ∧ Succeeds 29 20 ∧ Succeeds 29 21 := by
  refine ⟨⟨5, 12, 130, ?_, by norm_num [E]⟩, ⟨5, 8, 164, ?_, by norm_num [E]⟩,
    ⟨1, 25, 451, ?_, by norm_num [E]⟩, ⟨5, 16, 346, ?_, by norm_num [E]⟩,
    ⟨16, 175, 4472, ?_, by norm_num [E]⟩, ⟨1, 9, 263, ?_, by norm_num [E]⟩,
    ⟨20, 33, 1599, ?_, by norm_num [E]⟩⟩
  all_goals norm_num

/-- A ratio is tried in vain if `aa + 4ac + cc = pm`, where the prime `p` does not divide `6m` and
`6zz + (a − c)²ss` is not divisible by `p` unless `z` and `s` are. -/
theorem vain {p : ℕ} (hp : p.Prime) {a c m : ℤ} (hm : a ^ 2 + 4 * a * c + c ^ 2 = p * m)
    (h6 : ¬ (p : ℤ) ∣ m * 6)
    (h : ∀ z s : ZMod p, 6 * z ^ 2 + ((a - c : ℤ) : ZMod p) ^ 2 * s ^ 2 = 0 → z = 0 ∧ s = 0) :
    ¬ Succeeds a c := by
  rintro ⟨x, y, z, hxy, hz⟩
  have hp' := Nat.prime_iff_prime_int.1 hp
  have e : p * (m * (x ^ 2 + 4 * x * y + y ^ 2)) = 6 * z ^ 2 + (a - c) ^ 2 * (x - y) ^ 2 := by
    rw [E] at hz
    linear_combination 6 * hz - (x ^ 2 + 4 * x * y + y ^ 2) * hm
  have e' : (6 : ZMod p) * (z : ZMod p) ^ 2 +
      ((a - c : ℤ) : ZMod p) ^ 2 * ((x - y : ℤ) : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Dvd.intro _ e)
    push_cast at this ⊢
    exact this
  obtain ⟨h1, h2⟩ := h _ _ e'
  obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h2
  have e2 : m * (x ^ 2 + 4 * x * y + y ^ 2) = p * (6 * u ^ 2 + (a - c) ^ 2 * v ^ 2) := by
    refine mul_left_cancel₀ hp'.ne_zero ?_
    rw [e, hv]
    ring
  have h3 : (p : ℤ) ∣ m * 6 * y ^ 2 := by
    refine ⟨6 * u ^ 2 + (a - c) ^ 2 * v ^ 2 - m * v * (x + 5 * y), ?_⟩
    linear_combination e2 - m * (x + 5 * y) * hv
  have h4 : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow ((hp'.dvd_mul.1 h3).resolve_left h6)
  have h5 : (p : ℤ) ∣ x := by
    rw [show x = x - y + y by ring, hv]
    exact dvd_add (dvd_mul_right _ _) h4
  exact hp'.not_isUnit (hxy.isUnit_of_dvd' h5 h4)

/-- **§§ 26 and 28**: four ratios of the list that are tried in vain. -/
@[euler "E427, 37, 38"]
theorem in_vain : ¬ Succeeds 20 1 ∧ ¬ Succeeds 24 5 ∧ ¬ Succeeds 27 20 ∧ ¬ Succeeds 28 25 := by
  refine ⟨vain (p := 13) (m := 37) (by norm_num) (by norm_num) (by norm_num) ?_,
    vain (p := 23) (m := 47) (by norm_num) (by norm_num) (by norm_num) ?_,
    vain (p := 13) (m := 253) (by norm_num) (by norm_num) (by norm_num) ?_,
    vain (p := 23) (m := 183) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  all_goals decide +kernel

/-- Square roots modulo two coprime moduli combine. -/
theorem sqrt_mod_mul {m n r₁ r₂ X : ℤ} (hmn : IsCoprime m n) (h₁ : m ∣ r₁ ^ 2 - X)
    (h₂ : n ∣ r₂ ^ 2 - X) : ∃ r : ℤ, m * n ∣ r ^ 2 - X := by
  obtain ⟨u, v, huv⟩ := id hmn
  refine ⟨r₁ * v * n + r₂ * u * m, hmn.mul_dvd ?_ ?_⟩
  · have : m ∣ r₁ * v * n + r₂ * u * m - r₁ := ⟨u * (r₂ - r₁), by linear_combination r₁ * huv⟩
    have := dvd_add (dvd_mul_of_dvd_left this (r₁ * v * n + r₂ * u * m + r₁)) h₁
    convert this using 1; ring
  · have : n ∣ r₁ * v * n + r₂ * u * m - r₂ := ⟨v * (r₁ - r₂), by linear_combination r₂ * huv⟩
    have := dvd_add (dvd_mul_of_dvd_left this (r₁ * v * n + r₂ * u * m + r₂)) h₂
    convert this using 1; ring

/-- Legendre's theorem, in the form needed here: if `B` is a square modulo `A` and `A` modulo `B`,
`A` and `B` positive and prime to each other, then `XX = BYY + AZZ` has a solution other than
zero. It is proved here by the box principle. -/
theorem legendre {A B r s : ℤ} (hA : 0 < A) (hB : 0 < B) (hAB : IsCoprime A B)
    (hr : A ∣ r ^ 2 - B) (hs : B ∣ s ^ 2 - A) :
    ∃ X Y Z : ℤ, (Y ≠ 0 ∨ Z ≠ 0) ∧ X ^ 2 = B * Y ^ 2 + A * Z ^ 2 := by
  obtain ⟨u, v, huv⟩ := id hAB
  set R := r * v * B with hR
  set S := s * u * A with hS
  lift A to ℕ using hA.le
  lift B to ℕ using hB.le
  have hA0 : 0 < A := by exact_mod_cast hA
  have hB0 : 0 < B := by exact_mod_cast hB
  have : NeZero (A * B) := ⟨by positivity⟩
  set s₁ := Nat.sqrt (A * B)
  set s₂ := Nat.sqrt A
  set s₃ := Nat.sqrt B
  let f : Fin (s₁ + 1) × Fin (s₂ + 1) × Fin (s₃ + 1) → ZMod (A * B) := fun t =>
    ((t.1 : ℤ) - R * (t.2.1 : ℤ) - S * (t.2.2 : ℤ) : ℤ)
  have hcard : Fintype.card (ZMod (A * B)) <
      Fintype.card (Fin (s₁ + 1) × Fin (s₂ + 1) × Fin (s₃ + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    have h1 := Nat.lt_succ_sqrt (A * B)
    have h2 := Nat.lt_succ_sqrt A
    have h3 := Nat.lt_succ_sqrt B
    by_contra hc
    push Not at hc
    have : (s₁ + 1) * (s₁ + 1) * ((s₂ + 1) * (s₂ + 1)) * ((s₃ + 1) * (s₃ + 1)) ≤
        A * B * (A * B) := by
      calc _ = ((s₁ + 1) * ((s₂ + 1) * (s₃ + 1))) * ((s₁ + 1) * ((s₂ + 1) * (s₃ + 1))) := by ring
        _ ≤ A * B * (A * B) := Nat.mul_le_mul hc hc
    have : A * B * (A * B) < (s₁ + 1) * (s₁ + 1) * ((s₂ + 1) * (s₂ + 1)) *
        ((s₃ + 1) * (s₃ + 1)) := by
      calc A * B * (A * B) = (A * B) * (A * B) := rfl
        _ < (s₁ + 1) * (s₁ + 1) * (A * B) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (s₁ + 1) * (s₁ + 1) * (A * B) := rfl
        _ ≤ (s₁ + 1) * (s₁ + 1) * ((s₂ + 1) * (s₂ + 1) * ((s₃ + 1) * (s₃ + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2.le h3.le)
        _ = _ := by ring
    omega
  obtain ⟨⟨x₁, y₁, z₁⟩, ⟨x₂, y₂, z₂⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set x : ℤ := (x₁ : ℤ) - x₂ with hx
  set y : ℤ := (y₁ : ℤ) - y₂ with hy
  set z : ℤ := (z₁ : ℤ) - z₂ with hz
  obtain ⟨k, hk⟩ : ((A * B : ℕ) : ℤ) ∣ x - R * y - S * z := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 heq.symm
    convert this using 1; simp only [x, y, z]; ring
  push_cast at hk
  clear_value x y z R S
  have bnd : ∀ (n : ℕ) (i j : Fin (Nat.sqrt n + 1)), ((i : ℤ) - j) ^ 2 ≤ n := by
    intro n i j
    have hi := Nat.lt_succ_iff.1 i.2
    have hj := Nat.lt_succ_iff.1 j.2
    have h := Nat.sqrt_le' n
    have : ((i : ℤ) - j) ^ 2 ≤ (Nat.sqrt n : ℤ) ^ 2 := by
      apply sq_le_sq'
      · have : (j : ℤ) ≤ Nat.sqrt n := by exact_mod_cast hj
        linarith [(i : ℕ).cast_nonneg (α := ℤ)]
      · have : (i : ℤ) ≤ Nat.sqrt n := by exact_mod_cast hi
        linarith [(j : ℕ).cast_nonneg (α := ℤ)]
    exact this.trans (by exact_mod_cast h)
  have bx : x ^ 2 ≤ A * B := by
    have := bnd (A * B) x₁ x₂; push_cast at this; rw [hx]; exact this
  have by' : y ^ 2 ≤ A := by rw [hy]; exact bnd A y₁ y₂
  have bz : z ^ 2 ≤ B := by rw [hz]; exact bnd B z₁ z₂
  obtain ⟨m₁, hm₁⟩ := hr
  obtain ⟨m₂, hm₂⟩ := hs
  have dA : (A : ℤ) ∣ x ^ 2 - B * y ^ 2 - A * z ^ 2 := by
    have e : x - r * y = A * (B * k - r * u * y + s * u * z) := by
      rw [hR, hS] at hk; linear_combination hk + r * y * huv
    exact ⟨(B * k - r * u * y + s * u * z) * (x + r * y) + y ^ 2 * m₁ - z ^ 2, by
      linear_combination (x + r * y) * e + y ^ 2 * hm₁⟩
  have dB : (B : ℤ) ∣ x ^ 2 - B * y ^ 2 - A * z ^ 2 := by
    have e : x - s * z = B * (A * k + r * v * y - s * v * z) := by
      rw [hR, hS] at hk; linear_combination hk + s * z * huv
    exact ⟨(A * k + r * v * y - s * v * z) * (x + s * z) + z ^ 2 * m₂ - y ^ 2, by
      linear_combination (x + s * z) * e + z ^ 2 * hm₂⟩
  obtain ⟨n, hn⟩ := hAB.mul_dvd dA dB
  have hAB0 : (0 : ℤ) < A * B := by positivity
  have hy0 := sq_nonneg y
  have hz0 := sq_nonneg z
  have hx0 := sq_nonneg x
  have n1 : n ≤ 1 := by
    by_contra h; push Not at h
    nlinarith
  have n2 : -2 ≤ n := by
    by_contra h; push Not at h
    nlinarith
  interval_cases n
  · refine ⟨y, 0, 1, Or.inr one_ne_zero, ?_⟩
    have h1 : B * y ^ 2 = B * A := by nlinarith
    have h2 : y ^ 2 = A := by
      have := mul_left_cancel₀ (by positivity : (B : ℤ) ≠ 0) h1; linarith
    nlinarith
  · by_cases hzB : z ^ 2 = B
    · exact ⟨z, 1, 0, Or.inl one_ne_zero, by rw [hzB]; ring⟩
    refine ⟨x * z + B * y, x + y * z, z ^ 2 - B, Or.inr (sub_ne_zero.2 hzB), ?_⟩
    linear_combination (z ^ 2 - B) * hn
  · refine ⟨x, y, z, ?_, by linarith⟩
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, h2] at hn
    have : x = 0 := by simpa using hn
    apply hne
    simp only [Prod.ext_iff, Fin.ext_iff]
    omega
  · have : (0 : ℤ) ≤ B * y ^ 2 := by positivity
    have : (0 : ℤ) ≤ A * z ^ 2 := by positivity
    have hsq : (B : ℤ) * A = x ^ 2 := by linarith
    obtain ⟨b, hb | hb⟩ := Int.sq_of_isCoprime hAB.symm hsq
    · exact ⟨b, 1, 0, Or.inl one_ne_zero, by rw [hb]; ring⟩
    · have := sq_nonneg b
      exact absurd hB (by rw [hb]; linarith)
/-- A square root modulo each prime divisor of a squarefree number gives one modulo the number. -/
theorem sqrt_mod_squarefree {X : ℤ} (n : ℕ) (hn : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 - X) :
    ∃ s : ℤ, (n : ℤ) ∣ s ^ 2 - X := by
  induction n using Nat.recOnMul with
  | zero => exact absurd hn not_squarefree_zero
  | one => exact ⟨0, by simp⟩
  | prime p hp => exact h p hp dvd_rfl
  | mul m k ihm ihk =>
    obtain ⟨s₁, h₁⟩ := ihm hn.of_mul_left fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm k)
    obtain ⟨s₂, h₂⟩ := ihk hn.of_mul_right fun p hp hpk => h p hp (dvd_mul_of_dvd_right hpk m)
    have := sqrt_mod_mul (Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_squarefree_mul hn)) h₁ h₂
    simpa using this

/-- A prime that divides the squarefree part `B` of `tt · B = P · M`, and not `M`, divides `P` to
an odd power. -/
theorem odd_factorization {t B P M p : ℕ} (hp : p.Prime) (h : t ^ 2 * B = P * M)
    (hB : Squarefree B) (hpB : p ∣ B) (hM : ¬ p ∣ M) (hP : P ≠ 0) :
    ¬ Even (P.factorization p) := by
  have hM0 : M ≠ 0 := by rintro rfl; exact hM (dvd_zero p)
  have hB0 : B ≠ 0 := by rintro rfl; exact not_squarefree_zero hB
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h
    exact mul_ne_zero hP hM0 h.symm
  have e := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul (pow_ne_zero 2 ht0) hB0, Nat.factorization_mul hP hM0,
    Nat.factorization_pow, add_apply, smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hM, add_zero] at e
  have h1 := (hp.dvd_iff_one_le_factorization hB0).1 hpB
  have h2 := hB.natFactorization_le_one p
  rw [← e]
  rintro ⟨k, hk⟩
  omega

/-- From a square in `ZMod p` to an integer square root modulo `p`. -/
theorem sqrt_mod_of_square {p : ℕ} [NeZero p] {X : ℤ} (h : IsSquare (X : ZMod p)) :
    ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 - X := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(w.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, hw]
  ring

/-- The squares modulo `3`. -/
theorem squares_mod_three (n : ℕ) : IsSquare (n : ZMod 3) ↔ n % 3 ≠ 2 := by
  rw [← ZMod.natCast_mod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h] <;> decide

/-- A prime other than `2` does not divide both `aa + cc` and `aa + 4ac + cc`, and does not divide
`a` or `c` if it divides one of them. -/
theorem not_dvd_both {a c p : ℕ} (hac : Nat.Coprime a c) (hp : p.Prime) (h2 : p ≠ 2)
    (k : ZMod p) (hk : (a : ZMod p) ^ 2 + k * a * c + c ^ 2 = 0) :
    (a : ZMod p) ≠ 0 ∧ (c : ZMod p) ≠ 0 ∧
      ¬ (p ∣ a ^ 2 + c ^ 2 ∧ p ∣ a ^ 2 + 4 * a * c + c ^ 2) := by
  have := Fact.mk hp
  have hnz : ¬ ((a : ZMod p) = 0 ∧ (c : ZMod p) = 0) := by
    rintro ⟨h1, h2⟩
    rw [ZMod.natCast_eq_zero_iff] at h1 h2
    exact hp.not_dvd_one (by rw [← Nat.Coprime.gcd_eq_one hac]; exact Nat.dvd_gcd h1 h2)
  have key : ∀ k : ZMod p, (a : ZMod p) ^ 2 + k * a * c + c ^ 2 = 0 →
      (a : ZMod p) ≠ 0 ∧ (c : ZMod p) ≠ 0 := by
    intro k hk
    constructor
    · intro h; rw [h] at hk; exact hnz ⟨h, by simpa using hk⟩
    · intro h; rw [h] at hk; exact hnz ⟨by simpa using hk, h⟩
  refine ⟨(key k hk).1, (key k hk).2, ?_⟩
  rintro ⟨h1, h3⟩
  rw [← ZMod.natCast_eq_zero_iff] at h1 h3
  push_cast at h1 h3
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  obtain ⟨hA0, hC0⟩ := key 0 (by linear_combination h1)
  exact mul_ne_zero (mul_ne_zero h2' h2') (mul_ne_zero hA0 hC0) (by linear_combination h3 - h1)

/-- The rule of § 24, even powers being admitted, makes `ac` a square modulo every prime that
divides `(aa + cc)(aa + 4ac + cc)` to an odd power. -/
theorem square_mod_of_rule {a c t B p : ℕ} (ha : 0 < a) (hac : Nat.Coprime a c)
    (h5 : ∀ p : ℕ, p.Prime → p % 8 = 5 → Even ((a ^ 2 + c ^ 2).factorization p))
    (h13 : ∀ p : ℕ, p.Prime → (p % 24 = 13 ∨ p % 24 = 23) →
      Even ((a ^ 2 + 4 * a * c + c ^ 2).factorization p))
    (hD : t ^ 2 * B = (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2)) (hB : Squarefree B)
    (hp : p.Prime) (hpB : p ∣ B) : IsSquare ((a : ZMod p) * c) := by
  have := Fact.mk hp
  have hpD : p ∣ (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) := hD ▸ dvd_mul_of_dvd_right hpB _
  by_cases h2 : p = 2
  · subst h2
    exact ⟨(a : ZMod 2) * c, by generalize (a : ZMod 2) * c = w; revert w; decide⟩
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
  have hP0 : a ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hM0 : a ^ 2 + 4 * a * c + c ^ 2 ≠ 0 := by positivity
  rcases hp.dvd_mul.1 hpD with hpP | hpM
  · have hP := (ZMod.natCast_eq_zero_iff _ p).2 hpP
    push_cast at hP
    obtain ⟨hA0, hC0, hPM⟩ := not_dvd_both hac hp h2 0 (by linear_combination hP)
    have hM : ¬ p ∣ a ^ 2 + 4 * a * c + c ^ 2 := fun h => hPM ⟨hpP, h⟩
    have h4 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 ⟨(a : ZMod p) / c, by
      field_simp; linear_combination -hP⟩
    have h8 : p % 8 = 1 := by
      by_contra h8
      exact odd_factorization hp hD hB hpB hM hP0 (h5 p hp (by omega))
    obtain ⟨w, hw⟩ := (ZMod.exists_sq_eq_two_iff h2).2 (Or.inl h8)
    have hw0 : w ≠ 0 := by rintro rfl; exact h2' (by simpa using hw)
    exact ⟨((a : ZMod p) + c) / w, by field_simp; linear_combination (-(a : ZMod p) * c) * hw - hP⟩
  · have hM := (ZMod.natCast_eq_zero_iff _ p).2 hpM
    push_cast at hM
    obtain ⟨hA0, hC0, hPM⟩ := not_dvd_both hac hp h2 4 hM
    have hP : ¬ p ∣ a ^ 2 + c ^ 2 := fun h => hPM ⟨h, hpM⟩
    set A : ZMod p := (a : ZMod p)
    set C : ZMod p := (c : ZMod p)
    by_cases h3 : p = 3
    · subst h3
      have : (A - C) ^ 2 = 0 := by
        have h6 : (6 : ZMod 3) = 0 := rfl
        linear_combination hM - A * C * h6
      have : A = C := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      exact ⟨A, by rw [this]⟩
    by_cases h8 : p % 8 = 1 ∨ p % 8 = 3
    · obtain ⟨w, hw⟩ := (ZMod.exists_sq_eq_neg_two_iff h2).2 h8
      have hw0 : w ≠ 0 := by rintro rfl; exact h2' (by linear_combination -hw)
      exact ⟨(A + C) / w, by field_simp; linear_combination (-A * C) * hw - hM⟩
    exfalso
    have hsq : IsSquare ((3 : ℕ) : ZMod p) := ⟨(A + C) * (A - C) / (2 * (A * C)), by
      field_simp; push_cast; linear_combination (-A ^ 2 + 4 * A * C - C ^ 2) * hM⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hD' : t ^ 2 * B = (a ^ 2 + 4 * a * c + c ^ 2) * (a ^ 2 + c ^ 2) := by rw [hD, mul_comm]
    have hmod3 := squares_mod_three
    have hp3 : p % 3 ≠ 0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.dvd_of_mod_eq_zero h)).symm
    by_cases h85 : p % 8 = 5
    · have := (hmod3 p).1 ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega)
        (by norm_num)).1 hsq)
      exact odd_factorization hp hD' hB hpB hP hM0 (h13 p hp (by omega))
    · have := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num)
        h3).1 hsq
      rw [hmod3] at this
      exact odd_factorization hp hD' hB hpB hP hM0 (h13 p hp (by omega))

/-- A solution other than zero of `UU = (aa + cc)(aa + 4ac + cc) VV + ac WW` gives a solution of
the problem. -/
theorem succeeds_of_conic {a c U V W : ℤ} (ha : a ≠ 0) (hc : c ≠ 0) (hVW : V ≠ 0 ∨ W ≠ 0)
    (h : U ^ 2 = (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) * V ^ 2 + a * c * W ^ 2) :
    Succeeds a c := by
  set x' := U - (a + c) ^ 2 * V
  set y' := 2 * a * c * V
  have hE : E a c x' y' = (a * c * W) ^ 2 := by
    simp only [E, x', y']; linear_combination (a * c) * h
  have hne : x' ≠ 0 ∨ y' ≠ 0 := by
    by_contra hh
    push Not at hh
    have hV : V = 0 := by
      have := hh.2; simp only [y', mul_eq_zero, ha, hc, or_false] at this
      rcases this with h | h
      · norm_num at h
      · exact h
    have hU : U = 0 := by have := hh.1; simp only [x', hV] at this; linarith
    rw [hU, hV] at h
    have : W = 0 := by
      have : a * c * W ^ 2 = 0 := by linarith
      simpa [ha, hc] using this
    exact hVW.elim (· hV) (· this)
  obtain ⟨g, x, y, hg, hxy, hx, hy⟩ := Int.exists_gcd_one' (Int.gcd_pos_iff.2 hne)
  have e : (g : ℤ) ^ 2 * E a c x y = (a * c * W) ^ 2 := by
    rw [← hE, hx, hy]; simp only [E]; ring
  obtain ⟨z, hz⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro _ e)
  refine ⟨x, y, z, Int.isCoprime_iff_gcd_eq_one.2 hxy, ?_⟩
  have hg0 : (g : ℤ) ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hg0 ?_
  rw [e, hz]; ring

/-- **§§ 26 and 28**: every ratio `a : c` in lowest terms that the rule of § 24 leaves succeeds, a
prime `8n + 5` dividing `aa + cc`, or a prime `24n + 13` or `24n + 23` dividing `aa + 4ac + cc`,
being admitted when it divides it to an even power. Euler « hardly doubts » it; it follows from
Legendre's theorem on `XX = BYY + AZZ`, proved above by the box principle. -/
@[euler "E427, 38, 39"]
theorem rule_suffices {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : Nat.Coprime a c)
    (h5 : ∀ p : ℕ, p.Prime → p % 8 = 5 → Even ((a ^ 2 + c ^ 2).factorization p))
    (h13 : ∀ p : ℕ, p.Prime → (p % 24 = 13 ∨ p % 24 = 23) →
      Even ((a ^ 2 + 4 * a * c + c ^ 2).factorization p)) :
    Succeeds a c := by
  obtain ⟨t, B, hD, hB⟩ := exists_sq_mul_squarefree ((a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2))
  have hB0 : 0 < B := Nat.pos_of_ne_zero fun h => not_squarefree_zero (h ▸ hB)
  have hDZ : (t : ℤ) ^ 2 * B = ((a : ℤ) ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) := by
    exact_mod_cast hD
  have hac' : IsCoprime (a : ℤ) c := Nat.isCoprime_iff_coprime.2 hac
  have cop : ∀ {a c : ℤ}, IsCoprime a c →
      IsCoprime a ((a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2)) := by
    intro a c h
    refine IsCoprime.mul_right ?_ ?_
    · have := (h.pow_right (n := 2)).add_mul_left_right a
      convert this using 1; ring
    · have := (h.pow_right (n := 2)).add_mul_left_right (a + 4 * c)
      convert this using 1; ring
  have cA := cop hac'
  have cC := cop hac'.symm
  rw [show ((c : ℤ) ^ 2 + a ^ 2) * (c ^ 2 + 4 * c * a + a ^ 2) =
    (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) by ring] at cC
  rw [← hDZ] at cA cC
  have ht0 : (t : ℤ) ≠ 0 := by
    rintro h
    rw [h] at hDZ
    have : (0 : ℤ) < ((a : ℤ) ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) := by positivity
    have : (0 : ℤ) ^ 2 * B = 0 := by ring
    linarith
  obtain ⟨u, v, huv⟩ := ((IsCoprime.pow_right_iff two_pos).1 cA.of_mul_right_left).symm
  obtain ⟨u', v', huv'⟩ := ((IsCoprime.pow_right_iff two_pos).1 cC.of_mul_right_left).symm
  have h₁ : (a : ℤ) ∣ (u * c ^ 2) ^ 2 - B :=
    ⟨B * (v ^ 2 * a - 2 * v) - u ^ 2 * (a ^ 3 + 4 * a ^ 2 * c + 2 * a * c ^ 2 + 4 * c ^ 3), by
      linear_combination (-u ^ 2) * hDZ + B * (u * t + 1 - v * a) * huv⟩
  have h₂ : (c : ℤ) ∣ (u' * a ^ 2) ^ 2 - B :=
    ⟨B * (v' ^ 2 * c - 2 * v') - u' ^ 2 * (c ^ 3 + 4 * c ^ 2 * a + 2 * c * a ^ 2 + 4 * a ^ 3), by
      linear_combination (-u' ^ 2) * hDZ + B * (u' * t + 1 - v' * c) * huv'⟩
  obtain ⟨r, hr⟩ := sqrt_mod_mul hac' h₁ h₂
  obtain ⟨s, hs⟩ := sqrt_mod_squarefree (X := (a : ℤ) * c) B hB fun p hp hpB => by
    have : NeZero p := ⟨hp.ne_zero⟩
    refine sqrt_mod_of_square ?_
    push_cast
    exact square_mod_of_rule ha hac h5 h13 hD hB hp hpB
  obtain ⟨X, Y, Z, hYZ, hXYZ⟩ := legendre (by positivity) (by exact_mod_cast hB0)
    (cA.mul_left cC).of_mul_right_right hr hs
  refine succeeds_of_conic (U := t * X) (V := Y) (W := t * Z) (by positivity) (by positivity)
    (hYZ.imp id (mul_ne_zero ht0)) ?_
  linear_combination t ^ 2 * hXYZ + Y ^ 2 * hDZ

/-- Descent: if the prime `p` divides `D` once and `K` is not a square modulo `p`, then
`UU = DVV + KWW` has no solution other than zero. -/
theorem conic_descent {p : ℕ} (hp : p.Prime) {D K : ℤ} (hD : (p : ℤ) ∣ D)
    (hD2 : ¬ (p : ℤ) ^ 2 ∣ D) (hK : ¬ IsSquare (K : ZMod p)) (n : ℕ) :
    ∀ U V W : ℤ, V.natAbs + W.natAbs = n → U ^ 2 = D * V ^ 2 + K * W ^ 2 → V = 0 ∧ W = 0 := by
  have hp' := Nat.prime_iff_prime_int.1 hp
  have := Fact.mk hp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U V W hn h
  have hD0 : (D : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hD
  by_cases hW : (p : ℤ) ∣ W
  · obtain ⟨W', rfl⟩ := hW
    have hU : (p : ℤ) ∣ U := hp'.dvd_of_dvd_pow (n := 2) ⟨D / p * V ^ 2 + K * p * W' ^ 2, by
      rw [h]; obtain ⟨D', rfl⟩ := hD; rw [Int.mul_ediv_cancel_left _ hp'.ne_zero]; ring⟩
    obtain ⟨U', rfl⟩ := hU
    obtain ⟨D', rfl⟩ := hD
    have h' : (p : ℤ) * (p * (U' ^ 2 - K * W' ^ 2)) = p * (D' * V ^ 2) := by linear_combination h
    have h'' := mul_left_cancel₀ hp'.ne_zero h'
    have hV : (p : ℤ) ∣ V := by
      have hD' : ¬ (p : ℤ) ∣ D' := fun ⟨e, he⟩ => hD2 ⟨e, by rw [he]; ring⟩
      exact hp'.dvd_of_dvd_pow (n := 2) ((hp'.dvd_mul.1 ⟨_, h''.symm⟩).resolve_left hD')
    obtain ⟨V', rfl⟩ := hV
    have e : U' ^ 2 = p * D' * V' ^ 2 + K * W' ^ 2 := by
      have : (p : ℤ) * (p * (U' ^ 2 - (p * D' * V' ^ 2 + K * W' ^ 2))) = 0 := by
        linear_combination h
      have := mul_eq_zero.1 this
      rcases this with h0 | h0
      · exact absurd h0 hp'.ne_zero
      · rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 hp'.ne_zero
        · linarith
    by_cases h0 : V' = 0 ∧ W' = 0
    · simp [h0.1, h0.2]
    have hlt : V'.natAbs + W'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 0 < V'.natAbs + W'.natAbs := by
        rcases not_and_or.1 h0 with h0 | h0
        · have := Int.natAbs_pos.2 h0; omega
        · have := Int.natAbs_pos.2 h0; omega
      have := Nat.mul_le_mul_right (V'.natAbs + W'.natAbs) hp.two_le
      rw [← mul_add]
      omega
    obtain ⟨h1, h2⟩ := ih _ hlt U' V' W' rfl e
    simp [h1, h2]
  · exfalso
    apply hK
    have hW0 : (W : ZMod p) ≠ 0 := fun h0 => hW ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
    refine ⟨U / W, ?_⟩
    have := congrArg (fun x : ℤ => (x : ZMod p)) h
    push_cast at this
    rw [hD0] at this
    field_simp
    linear_combination -this

/-- If a ratio succeeds, a prime `p` for which `ac` is not a square modulo `p` divides the factor
`Q` of `(aa + cc)(aa + 4ac + cc) = QR`, `p` not dividing `R`, to an even power. -/
theorem even_of_succeeds {a c Q R p : ℕ} (ha : 0 < a) (hc : 0 < c) (hs : Succeeds a c)
    (hp : p.Prime) (hQR : Q * R = (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2))
    (hR : ¬ p ∣ R) (hK : ¬ IsSquare ((a : ZMod p) * c)) : Even (Q.factorization p) := by
  obtain ⟨x, y, z, hxy, hz⟩ := hs
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have : 0 < (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) := by positivity
    omega
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hodd
  have hQ := Nat.ordProj_mul_ordCompl_eq_self Q p
  have hQ' := Nat.not_dvd_ordCompl hp hQ0
  set Q' := Q / p ^ Q.factorization p
  rw [hk] at hQ
  have hp' := Nat.prime_iff_prime_int.1 hp
  have h := conic_descent hp (D := p * Q' * R) (K := a * c) ⟨Q' * R, by ring⟩ ?_ ?_ _
    (2 * a * c * x + (a + c) ^ 2 * y) (p ^ k * y) (2 * z) rfl ?_
  · obtain ⟨h1, h2⟩ := h
    have hy : y = 0 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hp'.ne_zero)
    have hz0 : z = 0 := by simpa using h2
    simp only [E, hy, hz0] at hz
    have : x = 0 := by
      have : (a : ℤ) * c * x ^ 2 = 0 := by linear_combination hz
      simpa [ha.ne', hc.ne'] using this
    rw [this, hy] at hxy
    exact not_isCoprime_zero_zero hxy
  · rintro ⟨e, he⟩
    have : (p : ℤ) ∣ Q' * R := ⟨e, by
      refine mul_left_cancel₀ hp'.ne_zero ?_; linear_combination he⟩
    rcases hp'.dvd_mul.1 this with h | h
    · exact hQ' (by exact_mod_cast h)
    · exact hR (by exact_mod_cast h)
  · simpa using hK
  · have e : ((p : ℤ) ^ (2 * k + 1) * Q') * R = (a ^ 2 + c ^ 2) * (a ^ 2 + 4 * a * c + c ^ 2) := by
      exact_mod_cast (show p ^ (2 * k + 1) * Q' * R = _ by rw [hQ]; exact hQR)
    simp only [E] at hz
    linear_combination 4 * a * c * hz - y ^ 2 * e

/-- **§ 24**: the rule is necessary. If a ratio in lowest terms succeeds, no prime `8n + 5`
divides `aa + cc`, and no prime `24n + 13` or `24n + 23` divides `aa + 4ac + cc`, to an odd
power. -/
@[euler "E427, 36, 37"]
theorem rule_necessary {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : Nat.Coprime a c)
    (hs : Succeeds a c) :
    (∀ p : ℕ, p.Prime → p % 8 = 5 → Even ((a ^ 2 + c ^ 2).factorization p)) ∧
    (∀ p : ℕ, p.Prime → (p % 24 = 13 ∨ p % 24 = 23) →
      Even ((a ^ 2 + 4 * a * c + c ^ 2).factorization p)) := by
  constructor
  · intro p hp h5
    have := Fact.mk hp
    by_cases hpP : p ∣ a ^ 2 + c ^ 2
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hpP]; exact Even.zero
    have h2 : p ≠ 2 := by rintro rfl; norm_num at h5
    have hP := (ZMod.natCast_eq_zero_iff _ p).2 hpP
    push_cast at hP
    obtain ⟨hA0, hC0, hPM⟩ := not_dvd_both hac hp h2 0 (by linear_combination hP)
    refine even_of_succeeds ha hc hs hp rfl (fun h => hPM ⟨hpP, h⟩) ?_
    rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by rintro rfl; exact mul_ne_zero hA0 hC0 (by simpa using hw)
    have := (ZMod.exists_sq_eq_two_iff h2).1 ⟨((a : ZMod p) + c) / w, by
      field_simp; linear_combination (-2) * hw - hP⟩
    omega
  · intro p hp h13
    have := Fact.mk hp
    by_cases hpM : p ∣ a ^ 2 + 4 * a * c + c ^ 2
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hpM]; exact Even.zero
    have h2 : p ≠ 2 := by rintro rfl; omega
    have hM := (ZMod.natCast_eq_zero_iff _ p).2 hpM
    push_cast at hM
    obtain ⟨hA0, hC0, hPM⟩ := not_dvd_both hac hp h2 4 hM
    refine even_of_succeeds ha hc hs hp (mul_comm _ _) (fun h => hPM ⟨h, hpM⟩) ?_
    rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by rintro rfl; exact mul_ne_zero hA0 hC0 (by simpa using hw)
    have := (ZMod.exists_sq_eq_neg_two_iff h2).1 ⟨((a : ZMod p) + c) / w, by
      field_simp; linear_combination 2 * hw - hM⟩
    omega

/-- **§§ 24–28**, decided: a ratio in lowest terms succeeds exactly when the rule of § 24 leaves
it, a prime in an even power being admitted. -/
@[euler "E427, 36, 37, 38, 39"]
theorem succeeds_iff_rule {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : Nat.Coprime a c) :
    Succeeds a c ↔ (∀ p : ℕ, p.Prime → p % 8 = 5 → Even ((a ^ 2 + c ^ 2).factorization p)) ∧
      (∀ p : ℕ, p.Prime → (p % 24 = 13 ∨ p % 24 = 23) →
        Even ((a ^ 2 + 4 * a * c + c ^ 2).factorization p)) :=
  ⟨rule_necessary ha hc hac, fun h => rule_suffices ha hc hac h.1 h.2⟩

/-- **§ 26**, the last fraction of the list, read `29 : 3` or `29 : 5`: the first is tried in
vain, `aa + 4ac + cc = 2 · 599` with `599 = 24 · 24 + 23`; the second succeeds. -/
@[euler "E427, 37"]
theorem last_fraction : ¬ Succeeds 29 3 ∧ Succeeds 29 5 := by
  refine ⟨fun h => ?_, ⟨1, -16, 137, by norm_num, by norm_num [E]⟩⟩
  have h599 : Nat.Prime 599 := by norm_num
  have := (rule_necessary (a := 29) (c := 3) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast h)).2 599 h599 (by norm_num)
  rw [show 29 ^ 2 + 4 * 29 * 3 + 3 ^ 2 = 2 * 599 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), h599.factorization_self] at this
  exact absurd this (by decide)

end Euler.E427
