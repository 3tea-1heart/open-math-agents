import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @para1lel

-- Source: https://arxiv.org/abs/2207.12906 (background on the parent bound)
/-!
The divisor 3·5³·7² times seven further distinct primes cannot be deficient
if their product is at most 213⁷. Bernoulli's inequality at 213 proves
the needed bound without extracting roots. This adapts the divisor-sum
argument from the companion case with exponents 2 and 4 at 5 and 7.
-/

namespace SevenPrimes
open Finset

private lemma tangent (p : ℚ) (hp : 0 < p) :
    213 * (214/213)^214 ≤ p * ((p+1)/p)^214 := by
  let a := (213/p - 1) / 214
  have ha : -2 ≤ a := by unfold a; linarith [show 0 ≤ 213 / p by positivity]
  have h := one_add_mul_le_pow ha 214
  have he : 1 + (↑(214:ℕ) : ℚ) * a = 213/p := by unfold a; push_cast; ring
  have hf : 1 + a = ((p+1)/p) / (214/213) := by unfold a; field_simp; ring
  rw [he,hf,div_pow,div_le_div_iff₀ hp (by positivity),mul_comm _ p] at h
  exact h

private lemma tail_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hc : s.card = 7)
    (hk : (∏ p ∈ s, p) ≤ 213^7) :
    (∏ p ∈ s, p) * 6125 ≤ (∏ p ∈ s, (p+1)) * 5928 := by
  have hprod :
      (∏ _p ∈ s, ((213:ℚ) * (214/213)^214)) ≤
      ∏ p ∈ s, (p:ℚ) * (((p:ℚ)+1)/p)^214 := by
    apply prod_le_prod (fun _ _ => by positivity)
    exact fun p hp => tangent p (by exact_mod_cast (hs p hp).pos)
  rw [prod_const,hc,prod_mul_distrib,prod_pow,prod_div_distrib] at hprod
  have hp0 : 0 < (∏ p ∈ s, (p:ℚ)) :=
    prod_pos fun p hp => by exact_mod_cast (hs p hp).pos
  have hlo : (6125:ℚ) / 5928 ≤ (∏ p ∈ s, ((p:ℚ)+1)) / ∏ p ∈ s, (p:ℚ) := by
    by_contra! hlt
    have hnum : ((213^7:ℚ) * (6125 / 5928)^214) < (213*(214/213)^214)^7 := by
      decide +kernel
    apply hnum.not_ge
    apply le_trans hprod
    exact mul_le_mul (by rw [← Nat.cast_prod (fun p : ℕ => p)]; exact_mod_cast hk)
      (pow_le_pow_left₀ (by positivity) hlt.le _) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by decide) hp0, mul_comm (6125:ℚ)] at hlo
  rw [← Nat.cast_prod (fun p : ℕ => p)] at hlo
  exact_mod_cast hlo

private lemma tail_sum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (∏ p ∈ s, p).divisors, d) = ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    have hp := hs p (mem_insert_self p s)
    have ht : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr)).mpr fun he => hnot (he ▸ hr)
    rw [prod_insert hnot,prod_insert hnot,hc.sum_divisors_mul,ih ht,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm 1 p]

private lemma core_sum : (∑ d ∈ (3*5^3*7^2 : ℕ).divisors, d) = 35568 := by
  rw [(by decide : Nat.Coprime (3*5^3) (7^2)).sum_divisors_mul,
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
  decide +kernel

theorem obstruction (n : ℕ) (h0 : 0 < n) (hn : n ≤ 3*5^4*7^2*213^7)
    (hc : 10 ≤ n.primeFactors.card) (core : 3*5^4*7^2 ∣ n) :
    ∃ d ∈ n.properDivisors, ¬ d.Deficient := by
  have plenty : 7 ≤ (n.primeFactors \ {3,5,7}).card := by
    have h := Finset.le_card_sdiff ({3,5,7} : Finset ℕ) n.primeFactors
    have card : ({3,5,7} : Finset ℕ).card = 3 := by decide
    omega
  obtain ⟨s,sub,hcard⟩ := Finset.exists_subset_card_eq plenty
  let k := ∏ p ∈ s, p
  have hs : ∀ p ∈ s, p.Prime := fun p h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (sub h)).1
  have hk0 : 0 < k := prod_pos fun p h => (hs p h).pos
  have hk : k ∣ n := (prod_dvd_prod_of_subset _ n.primeFactors (fun p => p)
      (sub.trans sdiff_subset)).trans (Nat.prod_primeFactors_dvd n)
  have hcp (e : ℕ) : Nat.Coprime (3*5^e*7^2) k := by
    apply Nat.Coprime.prod_right
    intro p h
    have hne := (mem_sdiff.mp (sub h)).2
    simp only [mem_insert,mem_singleton,not_or] at hne
    exact ((Nat.coprime_primes (by decide : Nat.Prime 3) (hs p h) |>.mpr
      (Ne.symm hne.1)).mul_left
      (((Nat.coprime_primes (by decide : Nat.Prime 5) (hs p h)).mpr (Ne.symm hne.2.1)).pow_left e)).mul_left
      (((Nat.coprime_primes (by decide : Nat.Prime 7) (hs p h)).mpr (Ne.symm hne.2.2)).pow_left 2)
  have hbig := (hcp 4).mul_dvd_of_dvd_of_dvd core hk
  have hle := Nat.le_of_dvd h0 hbig
  have hsmall : 3*5^3*7^2*k ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (Nat.mul_dvd_mul_right (by decide : (3*5^3*7^2:ℕ) ∣ 3*5^4*7^2) k) hbig, ?_⟩
    omega
  refine ⟨_,hsmall,?_⟩
  intro hlt
  unfold Nat.Deficient at hlt
  have hsum : (∑ d ∈ (3*5^3*7^2*k).divisors, d) < 2*(3*5^3*7^2*k) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  rw [(hcp 3).sum_divisors_mul,core_sum,tail_sum s hs] at hsum
  have htail := tail_bound s hs hcard (show k ≤ 213^7 by omega)
  unfold k at hsum
  omega

end SevenPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro n hn ho _ hd h3 hc _ _ _ _ he5 he7
  have h0 := ho.pos
  have core : 3*5^4*7^2 ∣ n := by
    apply (by decide : Nat.Coprime (3*5^4) (7^2)).mul_dvd_of_dvd_of_dvd
    · exact (by decide : Nat.Coprime 3 (5^4)).mul_dvd_of_dvd_of_dvd h3
        (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h0.ne').mpr he5.ge)
    exact ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization h0.ne').mpr he7.ge
  obtain ⟨d,h,nd⟩ := SevenPrimes.obstruction n h0 (by omega) hc.ge core
  exact (nd (hd d h)).elim
