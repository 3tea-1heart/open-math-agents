import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1

-- Credit: @ivillar. If every prime factor of an odd n is >= 5 and there are at most 5 of them, sigma(n)/n < prod p/(p-1) <= (5/4)(7/6)(9/8)(11/10)(13/12) < 2, so n is not perfect. Abundancy lemmas adapted from our (P7) OeisA17666 step.
-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12797
-- Credit: @para1lel

/-! Bound the local abundancy by x times the excess of p/(p−1) over x,
expressed as a ratio at least 1. Only primes below the cutoff contribute
that extra factor, so one finite product bounds every admissible support. -/

open Finset

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1.H1 := by
  intro n h _ hc hm'
  have hm : 5 ≤ n.minFac := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
    omega
  let x : ℚ := 17/16
  let g (p : ℕ) := max 1 ((p:ℚ)/(p-1)/x)
  let t := (Icc 5 17).filter Nat.Prime
  have bound : x^5 * (∏ p ∈ t, g p) < 2 := by decide +kernel
  have pos : 0 < x := by norm_num [x]
  have h0 : n ≠ 0 := h.2.ne'
  have ha (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((↑(∑ i ∈ range (n.factorization p+1),p^i)):ℚ) ≤
        (↑(p^n.factorization p):ℚ) * (x*g p) := by
    have hp' : 1 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' pos).mp (le_max_right 1 ((p:ℚ)/(p-1)/x))) (by positivity))
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ (by linarith),geom_sum_mul,pow_succ]
    linarith
  have he := prod_le_prod (fun p hp => Nat.cast_nonneg _) ha
  rw [← Nat.cast_prod,← Nat.sum_divisors h0,
    (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h,
    prod_mul_distrib,prod_mul_distrib,prod_const,← Nat.cast_prod] at he
  have hp : (∏ p ∈ n.primeFactors,p^n.factorization p) = n := Nat.prod_factorization_pow_eq_self h0
  rw [hp,Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℚ)] at he
  have hn (p : ℕ) : 0 ≤ g p := zero_le_one.trans (le_max_left _ _)
  have hl : (∏ p ∈ n.primeFactors,g p) ≤ ∏ p ∈ t,g p := by
    rw [← prod_inter_mul_prod_sdiff _ t, prod_eq_one (s:=n.primeFactors \ t),mul_one]
    · exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => hn p) (fun _ _ _ => le_max_left _ _)
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hs
    have hlo := hm.trans (Nat.minFac_le_of_dvd hpr.two_le hd)
    have hg : 17 ≤ (p:ℚ) := by
      exact_mod_cast le_of_not_ge (fun h => ht (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,h⟩,hpr⟩))
    apply max_eq_left
    rw [div_le_iff₀ pos,one_mul,div_le_iff₀ (by linarith)]
    unfold x
    linarith
  have hi := le_of_mul_le_mul_left he (by positivity)
  exact (hi.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num [x]) hc) hl
    (prod_nonneg fun p _ => hn p) (by positivity))).not_gt bound
