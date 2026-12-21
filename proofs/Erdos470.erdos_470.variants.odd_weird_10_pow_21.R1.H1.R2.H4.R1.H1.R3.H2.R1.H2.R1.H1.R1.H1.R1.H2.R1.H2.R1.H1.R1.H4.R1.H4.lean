import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1

-- Credit: @para1lel
-- Source: https://arxiv.org/abs/2207.12906 (background on the parent bound)

/-! With seven remaining primes, the size cutoff alone rules out an
exponent of seven at 7. Keep the squarefree product of the remaining
primes and reduce that exponent by one. Bernoulli's inequality gives
a multiplicative lower bound on the divisor sum of this proper divisor,
contradicting its assumed deficiency. -/

open Finset

private lemma tangent (p : ℚ) (hp : 0 < p) :
    97 * (98/97)^98 ≤ p * ((p+1)/p)^98 := by
  let a := (97/p - 1) / 98
  have ha : -2 ≤ a := by unfold a; linarith [show 0 ≤ 97 / p by positivity]
  have h := one_add_mul_le_pow ha 98
  have he : 1 + (↑(98:ℕ) : ℚ) * a = 97/p := by unfold a; push_cast; ring
  have hf : 1 + a = ((p+1)/p) / (98/97) := by unfold a; field_simp; ring
  rw [he,hf,div_pow,div_le_div_iff₀ hp (by positivity),mul_comm _ p] at h
  exact h

private lemma tail_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hc : s.card = 7)
    (hk : (∏ p ∈ s, p) ≤ 81000000000000) :
    (∏ p ∈ s, p) * 1072 ≤ (∏ p ∈ s, (p+1)) * 1000 := by
  have hprod :
      (∏ _p ∈ s, ((97:ℚ) * (98/97)^98)) ≤
      ∏ p ∈ s, (p:ℚ) * (((p:ℚ)+1)/p)^98 := by
    apply prod_le_prod (fun _ _ => by positivity)
    exact fun p hp => tangent p (by exact_mod_cast (hs p hp).pos)
  rw [prod_const,hc,prod_mul_distrib,prod_pow,prod_div_distrib] at hprod
  have hp0 : 0 < (∏ p ∈ s, (p:ℚ)) :=
    prod_pos fun p hp => by exact_mod_cast (hs p hp).pos
  have hlo : (1072:ℚ) / 1000 ≤ (∏ p ∈ s, ((p:ℚ)+1)) / ∏ p ∈ s, (p:ℚ) := by
    by_contra! hlt
    have hnum : ((81000000000000:ℚ) * (1072 / 1000)^98) < (97*(98/97)^98)^7 := by
      decide +kernel
    apply hnum.not_ge
    apply le_trans hprod
    exact mul_le_mul (by rw [← Nat.cast_prod (fun p : ℕ => p)]; exact_mod_cast hk)
      (pow_le_pow_left₀ (by positivity) hlt.le _) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by decide) hp0, mul_comm (1072:ℚ)] at hlo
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

private lemma core_sum : (∑ d ∈ (3*5*7^6 : ℕ).divisors, d) = 3294168 := by
  rw [(by decide : Nat.Coprime (3*5) (7^6)).sum_divisors_mul,
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
  decide +kernel

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro n hn ho _ hd h3 hc _ h5 h7 _ _ he
  exfalso
  have h0 := ho.pos
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  let s := n.primeFactors \ {3,5,7}
  let k := ∏ p ∈ s, p
  have hsub : ({3,5,7} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨p3,h3,h0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨p5,h5,h0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨p7,h7,h0.ne'⟩
  have hs : ∀ p ∈ s, p.Prime := fun p h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have hcard : s.card = 7 := by
    unfold s
    rw [card_sdiff_of_subset hsub,hc]
    decide
  have hk0 : 0 < k := prod_pos fun p h => (hs p h).pos
  have hk : k ∣ n := (prod_dvd_prod_of_subset _ n.primeFactors (fun p => p) sdiff_subset).trans
    (Nat.prod_primeFactors_dvd n)
  have hcp (e : ℕ) : Nat.Coprime (3*5*7^e) k := by
    apply Nat.Coprime.prod_right
    intro p h
    have hne := (mem_sdiff.mp h).2
    simp only [mem_insert,mem_singleton,not_or] at hne
    exact ((Nat.coprime_primes p3 (hs p h) |>.mpr (Ne.symm hne.1)).mul_left
      ((Nat.coprime_primes p5 (hs p h)).mpr (Ne.symm hne.2.1))).mul_left
      (((Nat.coprime_primes p7 (hs p h)).mpr (Ne.symm hne.2.2)).pow_left e)
  have hbig : 3*5*7^7*k ∣ n := by
    apply (hcp 7).mul_dvd_of_dvd_of_dvd _ hk
    apply (by decide : Nat.Coprime (3*5) (7^7)).mul_dvd_of_dvd_of_dvd
    · exact (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
    exact (p7.pow_dvd_iff_le_factorization h0.ne').mpr he.ge
  have hle := Nat.le_of_dvd h0 hbig
  have hsmall : 3*5*7^6*k ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (Nat.mul_dvd_mul_right (by decide : (3*5*7^6:ℕ) ∣ 3*5*7^7) k) hbig, ?_⟩
    omega
  have hlt := hd _ hsmall
  unfold Nat.Deficient at hlt
  have hsum : (∑ d ∈ (3*5*7^6*k).divisors, d) < 2*(3*5*7^6*k) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  rw [(hcp 6).sum_divisors_mul,core_sum,tail_sum s hs] at hsum
  have htail := tail_bound s hs hcard (show k ≤ 81000000000000 by omega)
  unfold k at hsum
  omega
