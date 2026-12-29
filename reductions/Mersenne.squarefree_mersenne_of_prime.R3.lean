import FormalConjectures.Wikipedia.Mersenne
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Wieferich Criterion, Euler–Lagrange Congruence, and Mod-8 Quadratic-Residue Filter (`Mersenne.squarefree_mersenne_of_prime.R3`)

Reduces `Mersenne.squarefree_mersenne_of_prime` (`∀ q, q.Prime → Squarefree (mersenne q)`) by
proving unconditionally:

1. **Order identity (`orderOf_two_eq`)**: if primes `q, p` satisfy `p ∣ mersenne q`, then
   `orderOf (2 : ZMod p) = q`.
2. **Wieferich criterion (`isWieferichPrime_of_sq_dvd_mersenne`)**: completely discharges `R1.H1`.
   If primes `q, p` satisfy `p ^ 2 ∣ mersenne q`, then `q ∣ p - 1` and `(2 : ZMod (p ^ 2)) ^ q = 1`,
   hence `(2 : ZMod (p ^ 2)) ^ (p - 1) = 1`, so `IsWieferichPrime p`.
3. **Euler–Lagrange divisor constraint (`two_mul_dvd_sub_one`)**: for an odd prime `q` and a
   prime `p ∣ mersenne q`, `2 * q ∣ p - 1`.
4. **Quadratic-residue mod-8 filter (`mod_eight_eq_one_or_seven`)**: for an odd prime `q` and a
   prime `p ∣ mersenne q`, `(2 : ZMod p) = (2 ^ ((q + 1) / 2)) ^ 2`, so `IsSquare (2 : ZMod p)`.
   By `ZMod.exists_sq_eq_two_iff`, `p % 8 = 1 ∨ p % 8 = 7`. This eliminates all Wieferich primes
   `p ≡ 3, 5 (mod 8)` unconditionally — including `p = 1093 ≡ 5 (mod 8)`
   (`not_dvd_mersenne_1093`). When `p % 8 = 1`, `4 * q ∣ p - 1`
   (`four_mul_dvd_sub_one_of_mod_eight_eq_one`).
5. **Small exponents (`squarefree_mersenne_of_prime_le_eleven`)**: discharges `q ∈ {2, 3, 5, 7, 11}`
   unconditionally (reusing `Mersenne.squarefree_mersenne_small_primes` for `2, 3, 11` and primality
   of `M_5 = 31` and `M_7 = 127`).

This leaves two strictly sharpened Wieferich-prime hypotheses, split between the two surviving
residue classes mod 8:

- `H1`: no Wieferich prime `p ≡ 1 (mod 8)` has prime `q = orderOf (2 : ZMod p) ≥ 13` with
  `4 * q ∣ p - 1`.
- `H2`: no Wieferich prime `p ≡ 7 (mod 8)` has prime `q = orderOf (2 : ZMod p) ≥ 13` with
  `2 * q ∣ p - 1`.
-/

namespace OMA.R_Mersenne_squarefree_mersenne_of_prime_R3

/-- No Wieferich prime `p ≡ 1 (mod 8)` has prime multiplicative order `q = orderOf (2 : ZMod p) ≥ 13`
satisfying `4 * q ∣ p - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, IsWieferichPrime p → p % 8 = 1 →
    4 * orderOf (2 : ZMod p) ∣ p - 1 →
    13 ≤ orderOf (2 : ZMod p) →
    ¬ (orderOf (2 : ZMod p)).Prime

/-- No Wieferich prime `p ≡ 7 (mod 8)` has prime multiplicative order `q = orderOf (2 : ZMod p) ≥ 13`
satisfying `2 * q ∣ p - 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, IsWieferichPrime p → p % 8 = 7 →
    2 * orderOf (2 : ZMod p) ∣ p - 1 →
    13 ≤ orderOf (2 : ZMod p) →
    ¬ (orderOf (2 : ZMod p)).Prime

/-- Any prime divisor of a Mersenne number `M_q` (`q ≥ 1`) is odd. -/
lemma ne_two_of_dvd_mersenne {q p : ℕ} (hq : 1 ≤ q) (hdvd : p ∣ mersenne q) : p ≠ 2 := by
  rintro rfl
  have h2_pow : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
  have h_add : mersenne q + 1 = 2 ^ q := by
    unfold mersenne
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  have h2_add : 2 ∣ mersenne q + 1 := h_add ▸ h2_pow
  have h2_one : 2 ∣ 1 := (Nat.dvd_add_right hdvd).mp h2_add
  omega

/-- If a prime `p` divides `M_q` with `q` prime, then `2` has multiplicative order `q` modulo `p`. -/
lemma orderOf_two_eq {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hdvd : p ∣ mersenne q) :
    orderOf (2 : ZMod p) = q := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod p) ^ q = 1 := by
    have h0 : ((mersenne q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    unfold mersenne at h0
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at h0
    exact h0
  have hne : (2 : ZMod p) ≠ 1 := by
    intro h
    have h' : (1 : ZMod p) + 1 = 1 + 0 := by
      rw [add_zero]
      exact one_add_one_eq_two.trans h
    exact one_ne_zero (add_left_cancel h')
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne
  · exact h

/-- For primes `q, p` with `p ∣ M_q`, we have `q ∣ p - 1`. -/
lemma dvd_sub_one_of_dvd_mersenne {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hdvd : p ∣ mersenne q) : q ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := ne_two_of_dvd_mersenne hq.one_le hdvd
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    exact hp2 this
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hdvd_ord : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  rwa [orderOf_two_eq hq hp hdvd] at hdvd_ord

/-- Unconditionally discharges `R1.H1`: if `p ^ 2 ∣ M_q` for primes `q, p`, then `p` is a
base-2 Wieferich prime. -/
lemma isWieferichPrime_of_sq_dvd_mersenne {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hsq : p ^ 2 ∣ mersenne q) : IsWieferichPrime p := by
  have hdvd : p ∣ mersenne q := dvd_trans (dvd_pow_self p (by norm_num)) hsq
  have hq_dvd : q ∣ p - 1 := dvd_sub_one_of_dvd_mersenne hq hp hdvd
  obtain ⟨k, hk⟩ := hq_dvd
  have hmod_q : 2 ^ q ≡ 1 [MOD p ^ 2] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 hsq).symm
  have hmod_p1 : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    rw [hk, pow_mul]
    simpa using hmod_q.pow k
  exact IsWieferichPrimeBase.of_pow_modEq hp hmod_p1

/-- Euler–Lagrange congruence: for an odd prime `q` and a prime `p ∣ M_q`, `2 * q ∣ p - 1`. -/
lemma two_mul_dvd_sub_one {q p : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hp : p.Prime)
    (hdvd : p ∣ mersenne q) : 2 * q ∣ p - 1 := by
  have hp2 : p ≠ 2 := ne_two_of_dvd_mersenne hq.one_le hdvd
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h2_dvd : 2 ∣ p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m, by omega⟩
  have hq_dvd : q ∣ p - 1 := dvd_sub_one_of_dvd_mersenne hq hp hdvd
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
  exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd

/-- Quadratic-residue mod-8 filter: for an odd prime `q` and a prime `p ∣ M_q`,
`2` is a square modulo `p`, hence `p % 8 = 1 ∨ p % 8 = 7`. -/
lemma mod_eight_eq_one_or_seven {q p : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hp : p.Prime)
    (hdvd : p ∣ mersenne q) : p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := ne_two_of_dvd_mersenne hq.one_le hdvd
  have hpow : (2 : ZMod p) ^ q = 1 := by
    have h0 : ((mersenne q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    unfold mersenne at h0
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at h0
    exact h0
  have hsq2 : IsSquare (2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ ((q + 1) / 2), ?_⟩
    obtain ⟨t, ht⟩ := hq_odd
    have hdiv : (q + 1) / 2 = t + 1 := by omega
    rw [hdiv, ← pow_add]
    have hsum : t + 1 + (t + 1) = q + 1 := by omega
    rw [hsum, pow_succ, hpow, one_mul]
  exact (ZMod.exists_sq_eq_two_iff hp2).mp hsq2

/-- Corollary: the smaller known Wieferich prime `1093` (which satisfies `1093 ≡ 5 (mod 8)`)
never divides `M_q` for any odd prime `q`. -/
theorem not_dvd_mersenne_1093 {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    ¬ 1093 ∣ mersenne q := by
  intro hdvd
  have h1093 : Nat.Prime 1093 := by norm_num
  have hmod := mod_eight_eq_one_or_seven hq hq_odd h1093 hdvd
  omega

/-- When `p ≡ 1 (mod 8)` divides `M_q` for an odd prime `q`, we have `4 * q ∣ p - 1`. -/
lemma four_mul_dvd_sub_one_of_mod_eight_eq_one {q p : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hp : p.Prime) (hdvd : p ∣ mersenne q) (hmod8 : p % 8 = 1) : 4 * q ∣ p - 1 := by
  have h4 : 4 ∣ p - 1 := by
    have hp1 : 1 ≤ p := hp.one_le
    omega
  have hq_dvd : q ∣ p - 1 := dvd_sub_one_of_dvd_mersenne hq hp hdvd
  have hcop : Nat.Coprime 4 q := by
    have h2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  exact hcop.mul_dvd_of_dvd_of_dvd h4 hq_dvd

/-- `M_q` is squarefree for all primes `q ≤ 11`. -/
lemma squarefree_mersenne_of_prime_le_eleven {q : ℕ} (hq : q.Prime) (hle : q ≤ 11) :
    Squarefree (mersenne q) := by
  have h2 := hq.two_le
  interval_cases q
  · exact Mersenne.squarefree_mersenne_small_primes.1
  · exact Mersenne.squarefree_mersenne_small_primes.2.1
  · norm_num at hq
  · have hm5 : Nat.Prime (mersenne 5) := by norm_num [mersenne]
    exact hm5.squarefree
  · norm_num at hq
  · have hm7 : Nat.Prime (mersenne 7) := by norm_num [mersenne]
    exact hm7.squarefree
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact Mersenne.squarefree_mersenne_small_primes.2.2

theorem main : H1 → H2 → type_of% @Mersenne.squarefree_mersenne_of_prime := by
  intro h1 h2 q hq
  by_cases hle : q ≤ 11
  · exact squarefree_mersenne_of_prime_le_eleven hq hle
  have hge13 : 13 ≤ q := by
    by_contra hlt
    have : q = 12 := by omega
    subst this
    norm_num at hq
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hsq : p ^ 2 ∣ mersenne q := by rwa [sq]
  have hdvd : p ∣ mersenne q := dvd_trans (dvd_pow_self p (by norm_num)) hsq
  have hwief : IsWieferichPrime p := isWieferichPrime_of_sq_dvd_mersenne hq hp hsq
  have hord : orderOf (2 : ZMod p) = q := orderOf_two_eq hq hp hdvd
  have h2q : 2 * q ∣ p - 1 := two_mul_dvd_sub_one hq hq_odd hp hdvd
  rcases mod_eight_eq_one_or_seven hq hq_odd hp hdvd with hm1 | hm7
  · have h4q : 4 * q ∣ p - 1 := four_mul_dvd_sub_one_of_mod_eight_eq_one hq hq_odd hp hdvd hm1
    apply h1 p hwief hm1 (by rwa [hord]) (by rwa [hord])
    rwa [hord]
  · apply h2 p hwief hm7 (by rwa [hord]) (by rwa [hord])
    rwa [hord]

end OMA.R_Mersenne_squarefree_mersenne_of_prime_R3
