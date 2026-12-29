import OMAReductions.R_oeis_a287591_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
Proof of `oeis-a287591.R1.H1`: Chernick's 1939 3-prime Carmichael number criterion.

For every `k ≥ 1`, if `p = 6k + 1`, `q = 12k + 1`, and `r = 18k + 1` are all prime, then
`n = p * q * r` is a Carmichael number: `1 < n`, `n` is composite, and for every `a` coprime to `n`,
`n - 1 = 36k(36k^2 + 11k + 1)` is divisible by `p - 1`, `q - 1`, and `r - 1`, so Fermat's Little
Theorem and the Chinese Remainder Theorem yield `a ^ (n - 1) ≡ 1 [MOD n]`.
-/

namespace OMA.P_oeis_a287591_R1_H1

open OMA.S_oeis_a287591

private lemma pow_modEq_one_of_dvd {a p m : ℕ} (hp : p.Prime) (hcop : a.Coprime p)
    (hdvd : p - 1 ∣ m) : Nat.ModEq p (a ^ m) 1 := by
  obtain ⟨t, rfl⟩ := hdvd
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hpd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hpd (dvd_refl p)
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hflt : ((a : ZMod p) ^ (p - 1)) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hpow : ((a ^ ((p - 1) * t) : ℕ) : ZMod p) = (1 : ZMod p) := by
    rw [Nat.cast_pow, pow_mul, hflt, one_pow]
  rw [← Nat.cast_one (R := ZMod p)] at hpow
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hpow

theorem main_proof : OMA.R_oeis_a287591_R1.H1 := by
  intro k hk hp hq hr
  set p := 6 * k + 1
  set q := 12 * k + 1
  set r := 18 * k + 1
  set n := p * q * r
  have hp_gt : 1 < p := hp.one_lt
  have hq_gt : 1 < q := hq.one_lt
  have hr_gt : 1 < r := hr.one_lt
  have hpq_ne : p ≠ q := by omega
  have hpr_ne : p ≠ r := by omega
  have hqr_ne : q ≠ r := by omega
  have hqr_gt1 : 1 < q * r := by nlinarith
  have hn_gt1 : 1 < n := by
    have : n = p * (q * r) := by dsimp only [n]; ring
    nlinarith
  have hn_not_prime : ¬ n.Prime := by
    intro hnP
    have hpdvd : p ∣ n := ⟨q * r, by dsimp only [n]; ring⟩
    rcases hnP.eq_one_or_self_of_dvd p hpdvd with h1 | h2
    · omega
    · have heq : n = p * (q * r) := by dsimp only [n]; ring
      nlinarith
  refine ⟨hn_gt1, hn_not_prime, ?_⟩
  intro a hcop
  have hcop_p : a.Coprime p := hcop.coprime_dvd_right ⟨q * r, by dsimp only [n]; ring⟩
  have hcop_q : a.Coprime q := hcop.coprime_dvd_right ⟨p * r, by dsimp only [n]; ring⟩
  have hcop_r : a.Coprime r := hcop.coprime_dvd_right ⟨p * q, by dsimp only [n]; ring⟩
  have hn_sub : n - 1 = 36 * k * (36 * k ^ 2 + 11 * k + 1) := by
    have h1 : n = 36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by
      dsimp only [n, p, q, r]; ring
    omega
  have hdvd_p : p - 1 ∣ n - 1 := by
    refine ⟨6 * (36 * k ^ 2 + 11 * k + 1), ?_⟩
    rw [hn_sub]; have : p - 1 = 6 * k := by omega
    rw [this]; ring
  have hdvd_q : q - 1 ∣ n - 1 := by
    refine ⟨3 * (36 * k ^ 2 + 11 * k + 1), ?_⟩
    rw [hn_sub]; have : q - 1 = 12 * k := by omega
    rw [this]; ring
  have hdvd_r : r - 1 ∣ n - 1 := by
    refine ⟨2 * (36 * k ^ 2 + 11 * k + 1), ?_⟩
    rw [hn_sub]; have : r - 1 = 18 * k := by omega
    rw [this]; ring
  have hmod_p : Nat.ModEq p (a ^ (n - 1)) 1 := pow_modEq_one_of_dvd hp hcop_p hdvd_p
  have hmod_q : Nat.ModEq q (a ^ (n - 1)) 1 := pow_modEq_one_of_dvd hq hcop_q hdvd_q
  have hmod_r : Nat.ModEq r (a ^ (n - 1)) 1 := pow_modEq_one_of_dvd hr hcop_r hdvd_r
  have hcp_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq_ne
  have hcp_pr : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr_ne
  have hcp_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr_ne
  have hmod_pq : Nat.ModEq (p * q) (a ^ (n - 1)) 1 :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcp_pq).mp ⟨hmod_p, hmod_q⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (hcp_pr.mul_left hcp_qr)).mp ⟨hmod_pq, hmod_r⟩

end OMA.P_oeis_a287591_R1_H1

theorem OMA.solution : OMA.R_oeis_a287591_R1.H1 :=
  OMA.P_oeis_a287591_R1_H1.main_proof
