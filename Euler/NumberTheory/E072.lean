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
# Euler, E72: various observations on infinite series (pp. 160–188)

Leonhard Euler, « Variae observationes circa series infinitas », Commentarii academiae scientiarum
Petropolitanae 9 (1744), pp. 160–188.

**What the pages state.** Nineteen theorems on series whose terms follow the perfect powers or
the primes. Th. 1 (Goldbach, pp. 161–162): `1/3 + 1/7 + 1/8 + 1/15 + 1/24 + 1/26 + ⋯ = 1`, the
denominators plus one running through the perfect powers `mⁿ` (`m, n ≥ 2`). Th. 2 (pp. 162–164):
over the even powers the sum is `l2`, over the odd ones `1 − l2`. Th. 3–5 (pp. 165–171): series
for `π/4`, `π/4 − 3/4` and `π/4 − l2` over the powers of odd numbers, with
`1/8 + 1/24 + 1/48 + ⋯ = 1/4` (p. 167). Th. 6 (pp. 171–172): over the squares that are also
higher powers the sum is `7/4 − π²/6`, using `1/3 + 1/8 + 1/15 + ⋯ = 3/4` (p. 172). Th. 7
(pp. 172–174): `2·3·5·7·11⋯/(1·2·4·6·10⋯) = 1 + 1/2 + 1/3 + ⋯`, infinite; Cor. 2 (p. 174):
`4·9·16·25⋯/(3·8·15·24⋯) = 2`. Th. 8 (pp. 174–176): `∏ pⁿ/(pⁿ − 1) = 1 + 1/2ⁿ + 1/3ⁿ + ⋯`;
Cor. 1–2 (p. 176): `π²/6 = ∏ p²/(p² − 1)`, `π⁴/90 = ∏ p⁴/(p⁴ − 1)`, `π²/15 = ∏ p²/(p² + 1)`.
Th. 9 (pp. 176–177): `5/2 = ∏ (p² + 1)/(p² − 1)` and, over the odd primes, `3/2`. Th. 10
(pp. 177–178): `π²/8 = ∏ p²/(p² − 1)` over the odd primes, and `π³/32` over the odd non-primes.
Th. 11–14 (pp. 178–182): `π/4 = 3·5·7·11⋯/(4·4·8·12⋯)` and its companions. Th. 15–18
(pp. 182–187): signed series over the odd numbers and over all numbers, the signs multiplicative
(Th. 18: `1 − 1/2 − 1/3 + 1/4 − 1/5 + 1/6 − ⋯ = 0`). Th. 19 (pp. 187–188): the sum of the
reciprocals of the primes is infinite, « the logarithm » of the harmonic series, `= l l∞`; on the
way, `A + B/2 + C/3 + ⋯ = l(2/1) + l(3/2) + l(5/4) + ⋯` with `A, B, C, …` the sums of `1/p`,
`1/p²`, `1/p³`, ….

**What this file proves.** Th. 1 in full: the sum over the set of perfect powers, each counted
once, is `1`. Its proof is not Euler's (which subtracts divergent series) but the standard one:
`∑_m 1/(m − 1) = ∑_m ∑_k m^(−k)`, and the pairs `(m, k)` (`m` a perfect power, `k ≥ 1`) are in
bijection with the pairs `(a, j)` (`a ≥ 2`, `j ≥ 2`) with `m^k = a^j`, through the writing of a
number as a power of a base that is not itself a perfect power; and
`∑_a ∑_j a^(−j) = ∑_a 1/(a(a − 1)) = 1`. The geometric sums `1/(m − 1) = 1/m + 1/m² + ⋯` used
throughout (pp. 161–171), `1/8 + 1/24 + 1/48 + ⋯ = 1/4` (p. 167) and
`1/3 + 1/8 + 1/15 + ⋯ = 3/4` (p. 172). Th. 7 as a finite statement (below), and the divergence
of the product; Cor. 2 of Th. 7. Th. 8 as a convergent product over the primes (`HasProd`) and as
the limit of the products over the primes below `N`, from Mathlib's Euler product; its two
corollaries and the quotient `π²/15`; Th. 9 (both `5/2` and `3/2`); the first half of Th. 10
(`π²/8` over the odd primes). Th. 19: the divergence of `∑ 1/p` (Mathlib's
`Nat.Primes.not_summable_one_div`), stated also as the partial sums over the primes below `N`
tending to infinity, and the series `l(p/(p − 1)) = 1/p + 1/(2p²) + 1/(3p³) + ⋯` behind
`A + B/2 + C/3 + ⋯`. The products over the primes are stated as limits over the primes below
`N`, the order in which Euler writes them.

**Where they differ.** Th. 7 equates a product and a series that are both infinite; it is stated
here honestly: for every `N`, the product of `p/(p − 1)` over the primes `p < N` is the sum of
`1/m` over the `m ≥ 1` whose prime factors are all `< N` (`hasSum_smoothNumbers`), which contains
`1 + 1/2 + ⋯ + 1/(N − 1)`; hence the product tends to infinity (`tendsto_prod_atTop`). Euler's
« `= l∞` » and « `= l l∞` » are stated as divergence; Mertens' asymptotics, which give them a
meaning, are not in Mathlib and are not proved. Th. 11–18 are left out: they rest on the Euler
product of `L(s, χ₄)` at `s = 1`, or on series such as `1 − 1/2 − 1/3 + 1/4 − ⋯` (the Liouville
function, Th. 18) whose convergence is as deep as the prime number theorem; Euler's values are
right (Th. 18 is equivalent to the prime number theorem, Th. 11 to `∑ χ₄(p)/p` converging), but
their proofs would take far more than this file. Th. 2–6, whose sums are true as stated, are left
out but for the geometric sums above: Th. 2 needs the bijection of Th. 1 restricted to the even
and odd powers, Th. 3–5 rearrange Leibniz's conditionally convergent series, and Th. 6 needs the
same bijection restricted to squares. The second half of Th. 10 (`π³/32` over the odd non-primes,
from Wallis' product) is not proved. The transcription marks eleven misprints; those in statements
formalised here are corrected: p. 172 (`1/16` for `1/15` in the series `3/4 − ⋯`), p. 171
(`1/24` for `1/25` in `π²/6`), p. 175 (a stray `1/3ⁿ` in `x/2ⁿ`, and `1/9ⁿ` omitted, in the
proof of Th. 8). The others touch only the parts left out: p. 164 (`+1/8` for `−1/8` in `l2`),
p. 166 (`+1/48` for `−1/48`), p. 168 (`9200` for `9260`, checked in `cor4_denominators`), p. 179
(`15` for `13`), pp. 182–183 (`+1/15` for `−1/15`), p. 186 (`1/13` for `1/11 − 1/13`).
-/

namespace Euler.E072

open Real Filter Topology Finset

/-! ### Geometric and telescoping sums -/

/-- A telescoping sum of nonnegative terms. -/
theorem hasSum_telescope {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i = g i - g (i + 1))
    (hg : Tendsto g atTop (𝓝 0)) : HasSum f (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf]
  have e : (fun n ↦ ∑ i ∈ range n, f i) = fun n ↦ g 0 - g n := by
    funext n
    rw [sum_congr rfl fun i _ ↦ h i, sum_range_sub']
  rw [e]
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ g 0) atTop (𝓝 (g 0))).sub hg

theorem tendsto_one_div_add_two :
    Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun i ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- **pp. 161–171**: `1/(m − 1) = 1/m + 1/m² + 1/m³ + ⋯`, as in `1 = 1/2 + 1/4 + 1/8 + ⋯`,
`1/2 = 1/3 + 1/9 + ⋯`, `1/3 = 1/4 + 1/16 + ⋯`. -/
@[euler "E72, 161–171"]
theorem hasSum_inv_pow_succ {x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ ↦ 1 / x ^ (k + 1)) (1 / (x - 1)) := by
  have hx0' : 0 < x := by linarith
  have hx0 : x ≠ 0 := hx0'.ne'
  have hx1 : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  have h := (hasSum_geometric_of_lt_one (r := 1 / x) (one_div_nonneg.mpr hx0'.le)
    ((div_lt_one hx0').mpr hx)).mul_left (1 / x)
  convert h using 1
  · funext k
    ring
  · field_simp

/-- `1/((a + 1)(a + 2))` summed over `a ≥ 0` (`1/2 + 1/6 + 1/12 + ⋯`) is `1`. -/
theorem hasSum_one_div_mul_succ :
    HasSum (fun a : ℕ ↦ 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1))) 1 := by
  have hf : ∀ a : ℕ, 0 ≤ 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1)) := fun a ↦ by positivity
  have he : ∀ a : ℕ, 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1)) =
      1 / ((a : ℝ) + 1) - 1 / (((a + 1 : ℕ) : ℝ) + 1) := fun a ↦ by
    push_cast
    field_simp
    ring
  have h := hasSum_telescope (f := fun a : ℕ ↦ 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1)))
    (g := fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) hf he tendsto_one_div_add_atTop_nhds_zero_nat
  convert h using 1
  norm_num

/-- **p. 167** (Th. 4): `1/8 + 1/24 + 1/48 + 1/80 + ⋯ = 1/4`, the squares of the odd numbers
minus one. -/
@[euler "E72, 167"]
theorem sum_odd_sq_sub_one :
    HasSum (fun k : ℕ ↦ 1 / (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) (1 / 4) := by
  have e : (fun k : ℕ ↦ 1 / (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) =
      fun k : ℕ ↦ 1 / 4 * (1 / ((k : ℝ) + 2) * (1 / ((k : ℝ) + 1))) := by
    funext k
    rw [show ((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1 = 4 * (((k : ℝ) + 2) * ((k : ℝ) + 1)) by
      push_cast
      ring]
    field_simp
  rw [e]
  convert hasSum_one_div_mul_succ.mul_left (1 / 4) using 1
  norm_num

/-- **p. 172** (Th. 6): `1/3 + 1/8 + 1/15 + 1/24 + ⋯ = 3/4`, the squares minus one (`1/16`
printed for `1/15`). -/
@[euler "E72, 172"]
theorem sum_sq_sub_one : HasSum (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1)) (3 / 4) := by
  have e : (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1)) =
      fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) := by
    funext k
    rw [show ((k + 2 : ℕ) : ℝ) ^ 2 - 1 = ((k : ℝ) + 1) * ((k : ℝ) + 3) by
      push_cast
      ring]
  rw [e]
  have hg : Tendsto (fun i : ℕ ↦ 1 / 2 * (1 / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 2))) atTop
      (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.add tendsto_one_div_add_two).const_mul
      (1 / 2 : ℝ)
  have hf : ∀ k : ℕ, 0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) := fun k ↦ by positivity
  have he : ∀ k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) =
      1 / 2 * (1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2)) -
        1 / 2 * (1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (((k + 1 : ℕ) : ℝ) + 2)) := fun k ↦ by
    push_cast
    field_simp
    ring
  have h := hasSum_telescope (f := fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)))
    (g := fun i : ℕ ↦ 1 / 2 * (1 / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 2))) hf he hg
  convert h using 1
  norm_num

/-! ### Theorem 1 -/

/-- A perfect power: `aᵇ` with `a, b ≥ 2`. -/
def IsPerfectPower (m : ℕ) : Prop :=
  ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a ^ b = m

theorem isPerfectPower_pow {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : IsPerfectPower (a ^ b) := by
  unfold IsPerfectPower
  exact ⟨a, b, ha, hb, rfl⟩

theorem IsPerfectPower.two_le {m : ℕ} (h : IsPerfectPower m) : 2 ≤ m := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ha.trans (le_self_pow (by omega) (by omega))

/-- Every `m ≥ 2` is a power `nᵉ` (`e ≥ 1`) of a base `n` that is not a perfect power. -/
theorem exists_root (m : ℕ) (hm : 2 ≤ m) :
    ∃ n e, 2 ≤ n ∧ ¬IsPerfectPower n ∧ 1 ≤ e ∧ n ^ e = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hp : IsPerfectPower m
    · obtain ⟨a, b, ha, hb, rfl⟩ := hp
      have hlt : a < a ^ b := by
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ b := pow_lt_pow_right₀ (by omega) (by omega)
      obtain ⟨n, e, hn, hnp, he, rfl⟩ := ih a hlt ha
      exact ⟨n, e * b, hn, hnp, Nat.mul_pos he (by omega), pow_mul n e b⟩
    · exact ⟨m, 1, hm, hp, le_rfl, pow_one m⟩

/-- The base that is not a perfect power is unique, and so is the exponent. -/
theorem root_unique {n n' e e' : ℕ} (hn : 2 ≤ n) (hp : ¬IsPerfectPower n)
    (hp' : ¬IsPerfectPower n') (he : 1 ≤ e) (he' : 1 ≤ e') (h : n ^ e = n' ^ e') :
    n = n' ∧ e = e' := by
  obtain ⟨c, hc, hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have hg : 0 < Nat.gcd e e' := Nat.gcd_pos_of_pos_left _ he
  have h1 : 1 ≤ e' / Nat.gcd e e' := Nat.div_pos (Nat.le_of_dvd he' (Nat.gcd_dvd_right e e')) hg
  have h2 : 1 ≤ e / Nat.gcd e e' := Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left e e')) hg
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have : c ^ (e' / Nat.gcd e e') ≤ 1 := pow_le_one₀ (Nat.zero_le c) (by omega)
    omega
  have k1 : e' / Nat.gcd e e' = 1 := by
    by_contra hk
    exact hp (by rw [hc]; exact isPerfectPower_pow hc2 (by omega))
  have k2 : e / Nat.gcd e e' = 1 := by
    by_contra hk
    exact hp' (by rw [hc']; exact isPerfectPower_pow hc2 (by omega))
  rw [k1, pow_one] at hc
  rw [k2, pow_one] at hc'
  have hnn : n = n' := hc.trans hc'.symm
  subst hnn
  exact ⟨rfl, Nat.pow_right_injective hn h⟩

/-- The base of `a + 2`. -/
noncomputable def rootOf (a : ℕ) : ℕ :=
  (exists_root (a + 2) (by omega)).choose

/-- The exponent of `a + 2` over its base. -/
noncomputable def expOf (a : ℕ) : ℕ :=
  (exists_root (a + 2) (by omega)).choose_spec.choose

theorem rootOf_spec (a : ℕ) :
    2 ≤ rootOf a ∧ ¬IsPerfectPower (rootOf a) ∧ 1 ≤ expOf a ∧ rootOf a ^ expOf a = a + 2 :=
  (exists_root (a + 2) (by omega)).choose_spec.choose_spec

/-- The perfect powers. -/
abbrev PerfectPowers : Type := {m : ℕ // IsPerfectPower m}

/-- `(a, j) ↦ (m, k)` with `m^(k+1) = (a + 2)^(j+2)`: if `a + 2 = nᵉ`, then `m = n^(j+2)` and
`k + 1 = e`. -/
noncomputable def pairMap (x : ℕ × ℕ) : PerfectPowers × ℕ :=
  (⟨rootOf x.1 ^ (x.2 + 2), isPerfectPower_pow (rootOf_spec x.1).1 (by omega)⟩, expOf x.1 - 1)

theorem pairMap_pow (x : ℕ × ℕ) :
    ((pairMap x).1 : ℕ) ^ ((pairMap x).2 + 1) = (x.1 + 2) ^ (x.2 + 2) := by
  obtain ⟨_, _, he, hpow⟩ := rootOf_spec x.1
  change (rootOf x.1 ^ (x.2 + 2)) ^ (expOf x.1 - 1 + 1) = (x.1 + 2) ^ (x.2 + 2)
  rw [Nat.sub_add_cancel he, ← pow_mul, mul_comm, pow_mul, hpow]

theorem pairMap_bijective : Function.Bijective pairMap := by
  constructor
  · rintro ⟨a, j⟩ ⟨a', j'⟩ hx
    obtain ⟨hn, hp, he, hpow⟩ := rootOf_spec a
    obtain ⟨_, hp', he', hpow'⟩ := rootOf_spec a'
    have h1 : rootOf a ^ (j + 2) = rootOf a' ^ (j' + 2) :=
      congrArg Subtype.val (congrArg Prod.fst hx)
    have h2 : expOf a - 1 = expOf a' - 1 := congrArg Prod.snd hx
    obtain ⟨hr, hj⟩ := root_unique hn hp hp' (by omega) (by omega) h1
    have hexp : expOf a = expOf a' := by omega
    have ha : a + 2 = a' + 2 := by rw [← hpow, ← hpow', hr, hexp]
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨⟨m, hm⟩, k⟩
    obtain ⟨n, t, hn, hnp, ht, hnt⟩ := exists_root m hm.two_le
    have ht2 : 2 ≤ t := by
      by_contra h
      have : t = 1 := by omega
      subst this
      rw [pow_one] at hnt
      exact hnp (by rw [hnt]; exact hm)
    have hnk : 2 ≤ n ^ (k + 1) := hn.trans (le_self_pow (by omega) (by omega))
    refine ⟨(n ^ (k + 1) - 2, t - 2), ?_⟩
    obtain ⟨hr, hp, he, hpow⟩ := rootOf_spec (n ^ (k + 1) - 2)
    rw [Nat.sub_add_cancel hnk] at hpow
    obtain ⟨hrn, hek⟩ := root_unique hr hp hnp he (by omega) hpow
    refine Prod.ext (Subtype.ext ?_) ?_
    · change rootOf (n ^ (k + 1) - 2) ^ (t - 2 + 2) = m
      rw [hrn, Nat.sub_add_cancel ht2, hnt]
    · change expOf (n ^ (k + 1) - 2) - 1 = k
      omega

/-- **Theorem 1 (Goldbach), pp. 161–162.** `1/3 + 1/7 + 1/8 + 1/15 + 1/24 + 1/26 + 1/31 + ⋯ = 1`:
the sum of `1/(m − 1)` over the perfect powers `m = aᵇ` (`a, b ≥ 2`), each counted once, is `1`. -/
@[euler "E72, 161–162"]
theorem goldbach :
    HasSum (fun m : {m : ℕ // IsPerfectPower m} ↦ 1 / (((m : ℕ) : ℝ) - 1)) 1 := by
  -- the double series `∑_{a ≥ 2} ∑_{j ≥ 2} a^(-j)`
  have hA : ∀ a : ℕ, HasSum (fun j : ℕ ↦ 1 / ((a + 2 : ℕ) : ℝ) ^ (j + 2))
      (1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1))) := by
    intro a
    have h := (hasSum_inv_pow_succ (x := ((a + 2 : ℕ) : ℝ)) (by norm_cast; omega)).mul_left
      (1 / ((a + 2 : ℕ) : ℝ))
    convert h using 1
    · funext j
      ring
    · push_cast
      ring
  have hG : Summable (fun x : ℕ × ℕ ↦ 1 / ((x.1 + 2 : ℕ) : ℝ) ^ (x.2 + 2)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨fun a ↦ (hA a).summable, ?_⟩
    convert hasSum_one_div_mul_succ.summable using 1
    funext a
    exact (hA a).tsum_eq
  have hG1 : HasSum (fun x : ℕ × ℕ ↦ 1 / ((x.1 + 2 : ℕ) : ℝ) ^ (x.2 + 2)) 1 := by
    have h := hG.hasSum.prod_fiberwise hA
    convert hG.hasSum using 1
    exact (h.unique hasSum_one_div_mul_succ).symm
  -- transported to the double series `∑_m ∑_{k ≥ 1} m^(-k)` over the perfect powers
  let e := Equiv.ofBijective pairMap pairMap_bijective
  have hH : HasSum (fun y : PerfectPowers × ℕ ↦ 1 / ((y.1 : ℕ) : ℝ) ^ (y.2 + 1)) 1 := by
    rw [← e.hasSum_iff]
    convert hG1 using 1
    funext x
    change 1 / (((pairMap x).1 : ℕ) : ℝ) ^ ((pairMap x).2 + 1) =
      1 / ((x.1 + 2 : ℕ) : ℝ) ^ (x.2 + 2)
    rw [← Nat.cast_pow, ← Nat.cast_pow, pairMap_pow]
  exact hH.prod_fiberwise fun m ↦ hasSum_inv_pow_succ (x := ((m : ℕ) : ℝ))
    (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two m.2.two_le)

/-! ### Theorem 7 -/

/-- `m ↦ 1/m`, completely multiplicative. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun m := (m : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [Nat.cast_mul, mul_inv]

/-- **Theorem 7, pp. 172–174**, for the primes below `N`: the product
`2·3·5·7⋯/(1·2·4·6⋯)` of `p/(p − 1)` over the primes `p < N` is the sum of `1/m` over the
`m ≥ 1` whose prime factors are all below `N` (the `N`-smooth numbers); Euler's demonstration
removes from `1 + 1/2 + 1/3 + ⋯` the multiples of `2`, then of `3`, … -/
@[euler "E72, 172–174"]
theorem hasSum_smoothNumbers (N : ℕ) :
    HasSum (fun m : N.smoothNumbers ↦ 1 / ((m : ℕ) : ℝ))
      (∏ p ∈ N.primesBelow, (p : ℝ) / (p - 1)) := by
  have hf : ∀ {p : ℕ}, p.Prime → ‖invHom p‖ < 1 := fun {p} hp ↦ by
    change ‖((p : ℝ))⁻¹‖ < 1
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf N).2
  convert h using 1
  · funext m
    exact one_div _
  · refine prod_congr rfl fun p hp ↦ ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
    have hp1' : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    change (p : ℝ) / (p - 1) = (1 - (p : ℝ)⁻¹)⁻¹
    field_simp

/-- **Theorem 7, pp. 173–174**, and Cor. 1: the product `2·3·5·7·11⋯/(1·2·4·6·10⋯)` is
infinite: over the primes below `N` it is at least `1 + 1/2 + ⋯ + 1/(N − 1)`, and tends to
infinity with `N`. -/
@[euler "E72, 173–174"]
theorem tendsto_prod_atTop :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) / (p - 1)) atTop atTop := by
  have key : ∀ N : ℕ, ∑ i ∈ range N, (1 / ((i : ℝ) + 1)) ≤
      ∏ p ∈ (N + 1).primesBelow, (p : ℝ) / (p - 1) := by
    intro N
    have h := (hasSum_subtype_iff_indicator (f := fun m : ℕ ↦ 1 / (m : ℝ))).mp
      (hasSum_smoothNumbers (N + 1))
    have hle := sum_le_hasSum (range (N + 1))
      (fun i _ ↦ Set.indicator_nonneg (fun m _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg m)) i) h
    rw [sum_range_succ'] at hle
    have h0 : ((N + 1).smoothNumbers).indicator (fun m : ℕ ↦ 1 / (m : ℝ)) 0 = 0 := by
      simp [Set.indicator_apply]
    rw [h0, add_zero] at hle
    refine le_trans (le_of_eq ?_) hle
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.succ_pos i) (by omega))]
    simp
  exact (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_atTop_mono key Real.tendsto_sum_range_one_div_nat_succ_atTop)

/-- **Theorem 7, Cor. 2, p. 174**: `4·9·16·25·36⋯/(3·8·15·24·35⋯) = 2`, the product of
`n²/(n² − 1)` over `n ≥ 2`, as the limit of its partial products. -/
@[euler "E72, 174"]
theorem tendsto_prod_sq_div_sq_sub_one :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ range N, ((k + 2 : ℕ) : ℝ) ^ 2 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1))
      atTop (𝓝 2) := by
  have hpart : ∀ N : ℕ, ∏ k ∈ range N, ((k + 2 : ℕ) : ℝ) ^ 2 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1) =
      2 * ((N : ℝ) + 1) / ((N : ℝ) + 2) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [prod_range_succ, ih, show ((N + 2 : ℕ) : ℝ) ^ 2 - 1 = ((N : ℝ) + 1) * ((N : ℝ) + 3) by
        push_cast
        ring]
      push_cast
      field_simp
      ring
  have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [mul_one] at h
  refine h.congr fun N ↦ ?_
  rw [hpart N]
  simp only [Function.comp_apply]
  push_cast
  ring

/-! ### Theorem 8 and its consequences -/

/-- `m ↦ 1/mⁿ`, completely multiplicative and zero at `0`. -/
noncomputable def powInvHom (n : ℕ) (hn : n ≠ 0) : ℕ →*₀ ℝ where
  toFun m := ((m : ℝ) ^ n)⁻¹
  map_zero' := by simp [hn]
  map_one' := by simp
  map_mul' a b := by simp only [Nat.cast_mul, mul_pow, mul_inv]

theorem summable_powInvHom {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k ↦ ‖powInvHom n (by omega) k‖) := by
  refine (Real.summable_nat_pow_inv.mpr (by omega : 1 < n)).congr fun k ↦ ?_
  change ((k : ℝ) ^ n)⁻¹ = ‖((k : ℝ) ^ n)⁻¹‖
  rw [Real.norm_of_nonneg (by positivity)]

theorem factor_eq {n : ℕ} (hn : 2 ≤ n) (p : ℕ) (hp : 2 ≤ p) :
    (p : ℝ) ^ n / ((p : ℝ) ^ n - 1) = (1 - powInvHom n (by omega) p)⁻¹ := by
  change (p : ℝ) ^ n / ((p : ℝ) ^ n - 1) = (1 - ((p : ℝ) ^ n)⁻¹)⁻¹
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpn : (1 : ℝ) < (p : ℝ) ^ n := one_lt_pow₀ hp1 (by omega)
  have h0 : (p : ℝ) ^ n ≠ 0 := (by linarith : (0 : ℝ) < (p : ℝ) ^ n).ne'
  have h1 : (p : ℝ) ^ n - 1 ≠ 0 := (sub_pos.mpr hpn).ne'
  field_simp

/-- **Theorem 8, pp. 174–176**: `2ⁿ·3ⁿ·5ⁿ·7ⁿ⋯/((2ⁿ − 1)(3ⁿ − 1)(5ⁿ − 1)⋯) = 1 + 1/2ⁿ + 1/3ⁿ + ⋯`
for `n ≥ 2`, the product converging over the primes. -/
@[euler "E72, 174–176"]
theorem euler_product {n : ℕ} (hn : 2 ≤ n) :
    HasProd (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ n / (((p : ℕ) : ℝ) ^ n - 1))
      (∑' k : ℕ, 1 / (k : ℝ) ^ n) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd (summable_powInvHom hn)
  convert h using 1
  · funext p
    exact factor_eq hn p p.2.two_le
  · exact tsum_congr fun k ↦ one_div _

/-- **Theorem 8, pp. 174–176**, as Euler writes it: the products over the primes below `N`
tend to `1 + 1/2ⁿ + 1/3ⁿ + ⋯`. -/
@[euler "E72, 174–176"]
theorem tendsto_euler_product {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) ^ n / ((p : ℝ) ^ n - 1)) atTop
      (𝓝 (∑' k : ℕ, 1 / (k : ℝ) ^ n)) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative (summable_powInvHom hn)
  convert h using 1
  · funext N
    exact prod_congr rfl fun p hp ↦ factor_eq hn p (Nat.prime_of_mem_primesBelow hp).two_le
  · congr 1
    exact tsum_congr fun k ↦ one_div _

/-- **Theorem 8, Cor. 1, p. 176**: `π²/6 = 4·9·25·49·121⋯/(3·8·24·48·120⋯)`. -/
@[euler "E72, 176"]
theorem tendsto_prod_two :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) atTop
      (𝓝 (π ^ 2 / 6)) := by
  rw [← hasSum_zeta_two.tsum_eq]
  exact tendsto_euler_product le_rfl

/-- **Theorem 8, Cor. 2, p. 176**: `π⁴/90 = 4·4·9·9·25·25⋯/(3·5·8·10·24·26⋯)`. -/
@[euler "E72, 176"]
theorem tendsto_prod_four :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) ^ 4 / ((p : ℝ) ^ 4 - 1)) atTop
      (𝓝 (π ^ 4 / 90)) := by
  rw [← hasSum_zeta_four.tsum_eq]
  exact tendsto_euler_product (by norm_num)

/-- **Theorem 8, Cor. 2, p. 176**: dividing, `π²/15 = 4·9·25·49·121⋯/(5·10·26·50·122⋯)`. -/
@[euler "E72, 176"]
theorem tendsto_prod_sq_div_sq_add_one :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 1)) atTop
      (𝓝 (π ^ 2 / 15)) := by
  have h := tendsto_prod_four.div tendsto_prod_two (by positivity)
  have e : π ^ 4 / 90 / (π ^ 2 / 6) = π ^ 2 / 15 := by
    field_simp
    ring
  rw [e] at h
  refine h.congr fun N ↦ ?_
  rw [Pi.div_apply, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hp1 (by norm_num))).ne'
  have h4 : (p : ℝ) ^ 4 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hp1 (by norm_num))).ne'
  have h0 : (p : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  field_simp
  ring

/-- **Theorem 9, pp. 176–177**: `5/2 = 5·10·26·50·122⋯/(3·8·24·48·120⋯)`, the product of
`(p² + 1)/(p² − 1)` over the primes. -/
@[euler "E72, 176–177"]
theorem tendsto_prod_five_halves :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, ((p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ 2 - 1)) atTop
      (𝓝 (5 / 2)) := by
  have h := tendsto_prod_two.div tendsto_prod_sq_div_sq_add_one (by positivity)
  have e : π ^ 2 / 6 / (π ^ 2 / 15) = 5 / 2 := by
    field_simp
    ring
  rw [e] at h
  refine h.congr fun N ↦ ?_
  rw [Pi.div_apply, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hp1 (by norm_num))).ne'
  have h0 : (p : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  field_simp

/-- Removing the factor of `p = 2` from a product over the primes below `N`. -/
theorem tendsto_prod_erase_two {f : ℕ → ℝ} {a : ℝ} (h2 : f 2 ≠ 0)
    (h : Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, f p) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow.erase 2, f p) atTop (𝓝 (a / f 2)) := by
  refine (h.div_const (f 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hmem : 2 ∈ N.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  rw [← mul_prod_erase _ _ hmem]
  exact mul_div_cancel_left₀ _ h2

/-- **Theorem 9, p. 177**: over the odd primes, `3/2 = 5·13·25·61·85·145⋯/(4·12·24·60·84·144⋯)`,
the product of `((p² + 1)/2)/((p² − 1)/2)`. -/
@[euler "E72, 177"]
theorem tendsto_prod_three_halves :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow.erase 2, ((p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ 2 - 1))
      atTop (𝓝 (3 / 2)) := by
  have h := tendsto_prod_erase_two (f := fun p : ℕ ↦ ((p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ 2 - 1))
    (by norm_num) tendsto_prod_five_halves
  convert h using 2
  norm_num

/-- **Theorem 10, p. 178**: over the odd primes, `π²/8 = 9·25·49·121·169⋯/(8·24·48·120·168⋯)`. -/
@[euler "E72, 178"]
theorem tendsto_prod_odd_primes :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow.erase 2, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))
      atTop (𝓝 (π ^ 2 / 8)) := by
  have h := tendsto_prod_erase_two (f := fun p : ℕ ↦ (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))
    (by norm_num) tendsto_prod_two
  convert h using 2
  norm_num
  ring

/-- **Theorem 4, Cor. 4, p. 168**: two denominators of the series for `π/4`: `21³ − 1 = 9260`
(printed `9200`) and `29³ − 1 = 24388` (a blurred digit on the scan). -/
@[euler "E72, 168"]
theorem cor4_denominators : 21 ^ 3 - 1 = 9260 ∧ 29 ^ 3 - 1 = 24388 := by
  norm_num

/-! ### Theorem 19 -/

/-- **Theorem 19, p. 187**: the sum `1/2 + 1/3 + 1/5 + 1/7 + 1/11 + ⋯` of the reciprocals of the
primes is infinite. -/
@[euler "E72, 187"]
theorem not_summable_inv_primes : ¬Summable (fun p : Nat.Primes ↦ (1 / p : ℝ)) :=
  Nat.Primes.not_summable_one_div

/-- **Theorem 19, pp. 187–188**: the sums of `1/p` over the primes `p < N` tend to infinity. -/
@[euler "E72, 187–188"]
theorem tendsto_sum_inv_primes :
    Tendsto (fun N : ℕ ↦ ∑ p ∈ N.primesBelow, 1 / (p : ℝ)) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n))
    (fun n ↦ Set.indicator_nonneg (fun m _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg m)) n)).mp
    not_summable_one_div_on_primes
  refine h.congr fun N ↦ ?_
  rw [Nat.primesBelow, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hp : i.Prime <;> simp [hp]

/-- **Theorem 19, p. 188**: `l(p/(p − 1)) = 1/p + 1/(2p²) + 1/(3p³) + ⋯`, for every `x > 1` in
place of the prime `p`; summed over the primes, `A + B/2 + C/3 + ⋯ = l(2/1) + l(3/2) + l(5/4) + ⋯`.
-/
@[euler "E72, 188"]
theorem hasSum_log_div_pred {x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ ↦ 1 / ((k + 1) * x ^ (k + 1))) (Real.log (x / (x - 1))) := by
  have hx0' : 0 < x := by linarith
  have hx0 : x ≠ 0 := hx0'.ne'
  have hx1 : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  have habs : |1 / x| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hx0'), div_lt_one hx0']
    exact hx
  have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
  convert h using 1
  · funext k
    field_simp
    rw [← mul_pow, mul_one_div_cancel hx0, one_pow]
  · rw [← Real.log_inv]
    congr 1
    field_simp

end Euler.E072
