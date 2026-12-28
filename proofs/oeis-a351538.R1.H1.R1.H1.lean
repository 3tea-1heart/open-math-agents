import OMAReductions.R_oeis_a351538_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma


/-- Prime-predecessor witness criterion (after kumagi's note on this step):
an odd prime `p ∣ sigma k` whose preceding prime `q` does not divide `k`,
with `p ∤ k`, is counted by `A351555 k`. -/
theorem OMA.a351538_witness {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : p ≠ 2)
    (rank : Nat.count Nat.Prime p = Nat.count Nat.Prime q + 1)
    (hs : OMA.S_oeis_a351538.sigma k ≠ 0) (hd : p ∣ OMA.S_oeis_a351538.sigma k)
    (hprev : ¬ q ∣ k) (hself : ¬ p ∣ k) :
    OMA.S_oeis_a351538.A351555 k ≠ 0 := by
  have hshift : ¬ p ∣ OMA.S_oeis_a351538.A003961 k := by
    intro h
    obtain ⟨t, ht, he⟩ := OMA.R_oeis_a351538_R1.dvd_A003961 hp h
    have hidx : Nat.count Nat.Prime p = Nat.count Nat.Prime t + 1 :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
        ((Nat.nth_count hp).trans he)
    have eq : Nat.count Nat.Prime q = Nat.count Nat.Prime t := by omega
    have same : q = t :=
      (Nat.nth_count hq).symm.trans ((congrArg (Nat.nth Nat.Prime) eq).trans
        (Nat.nth_count (Nat.prime_of_mem_primeFactors ht)))
    exact hprev (same ▸ Nat.dvd_of_mem_primeFactors ht)
  have hdiff : k.factorization p ≠ (OMA.S_oeis_a351538.sigma k).factorization p := by
    rw [Nat.factorization_eq_zero_of_not_dvd hself]
    exact (hp.factorization_pos_of_dvd hs hd).ne
  unfold OMA.S_oeis_a351538.A351555
  exact card_ne_zero.mpr ⟨p, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hs⟩, odd, hshift, hdiff⟩⟩

set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_oeis_a351538_R1_H1_R1.H1 := by
  intro k hk hIn hcard _hsq _hsf
  have hk234 : k = 234 := by
    interval_cases k <;> solve
      | exact absurd hIn (by unfold OMA.S_oeis_a351538.InSeq; decide)
      | norm_num at hcard
      | (obtain ⟨-, -, hv⟩ := hIn
         have hσ : OMA.S_oeis_a351538.sigma 90 = 234 := by decide
         rw [hσ] at hv
         have h2 : (234 : ℕ).factorization 3 = 2 := by
           have h : (234 : ℕ) = 3 ^ 2 * 26 := by norm_num
           rw [h, Nat.factorization_mul (by norm_num) (by norm_num)]
           simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 26),
             add_zero]
           exact Nat.factorization_pow_self (by norm_num)
         omega)
      | rfl
  subst hk234
  apply OMA.a351538_witness (p := 7) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  · decide
  · decide
  · decide
  · norm_num
  · norm_num

