import OMAReductions.R_arxiv_1906_05798_R1_H2_R3_H2_R1

-- Credit: @yi908478-oss
-- Source: https://arxiv.org/abs/1906.05798
-- This is the nonintegral branch, with the divisibility hypothesis
-- furnished by the parent reduction R1.H2.R3.
namespace OddSquareSupport

open Finset ArithmeticFunction OMA.R_arxiv_1906_05798_R1_H2_R3

private lemma cost {a k : ℕ} (ha : 5 ≤ a) (hd : 2 ^ k ∣ a) : k + 5 ≤ a := by
  by_cases small : k < 3
  · interval_cases k <;> norm_num at hd ⊢ <;> omega
  have h (m : ℕ) (hm : 3 ≤ m) : m + 5 ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  exact (h k (by omega)).trans (Nat.le_of_dvd (by omega) hd)

private lemma odd_prime {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    p ≠ 2 := by
  rintro rfl
  have hd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨k,hk⟩ := ho
  omega

private lemma five_primes (s : Finset ℕ) (hc : 5 ≤ s.card)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) : 15015 ≤ ∏ p ∈ s, p := by
  let t : Finset ℕ := {3,5,7,11,13}
  have tc : t.card = 5 := by decide
  have ct : (t \ s).card ≤ (s \ t).card := by
    have l := card_sdiff_add_card t s
    have r := card_sdiff_add_card s t
    rw [union_comm] at l
    omega
  have h : (∏ p ∈ t \ s, p) ≤ ∏ p ∈ s \ t, p := by
    calc
      _ ≤ ∏ _p ∈ t \ s, (13 : ℕ) := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have ht := (mem_sdiff.mp hp).1
        simp [t] at ht
        omega
      _ = 13 ^ (t \ s).card := by rw [prod_const]
      _ ≤ 13 ^ (s \ t).card := Nat.pow_le_pow_right (by decide) ct
      _ = ∏ _p ∈ s \ t, (13 : ℕ) := by rw [prod_const]
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        obtain ⟨hps,hpt⟩ := mem_sdiff.mp hp
        obtain ⟨pr,ne⟩ := hs p hps
        have test : ∀ i < 13, Nat.Prime i → i ≠ 2 → i ∈ t := by decide +kernel
        exact Nat.le_of_not_lt (fun hlt => hpt (test p hlt pr ne))
  have low : (∏ p ∈ t, p) = 15015 := by decide +kernel
  rw [← low, ← prod_inter_mul_prod_sdiff t s (fun p => p),
    ← prod_inter_mul_prod_sdiff s t (fun p => p), inter_comm t s]
  exact Nat.mul_le_mul_left _ h

/-- Five distinct odd primes occur to positive even exponents. -/
theorem lower {n a : ℕ} (ho : Odd n) (ha : 5 ≤ a) (hc : a ≤ cardDistinctFactors n)
    (hd : 2 ^ (∑ p ∈ n.primeFactors,
      if Odd (n.factorization p) then (p+1).factorization 2 else 0) ∣ a) :
    225450225 ≤ n := by
  have hn : n ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  let s := n.primeFactors
  let u := fun p => Odd (n.factorization p)
  let T := s.filter (fun p => ¬ u p)
  have bound : (s.filter u).card ≤
      ∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p+1).factorization 2 else 0 := by
    change _ ≤ ∑ p ∈ s, if u p then (p+1).factorization 2 else 0
    rw [← sum_filter]
    calc
      _ = ∑ _p ∈ s.filter u, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have hps := (mem_filter.mp hp).1
        have pr := Nat.prime_of_mem_primeFactors hps
        have odd : Odd p := Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left (odd_prime ho hps))
        have h2 : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := odd; omega
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2
  have big : 5 ≤ T.card := by
    have h := cost ha hd
    have sum := Finset.card_filter_add_card_filter_not (s:=s) u
    rw [omega_eq_card] at hc
    change a ≤ s.card at hc
    unfold T
    omega
  have subset : T ⊆ n.primeFactors := filter_subset _ _
  have lb := five_primes T big fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (subset hp),odd_prime ho (subset hp)⟩
  have hdvd : (∏ p ∈ T, p)^2 ∣ n := by
    rw [← Finset.prod_pow]
    refine dvd_trans ?_ ((prod_dvd_prod_of_subset T n.primeFactors
      (fun p => p ^ n.factorization p) subset).trans ?_)
    · apply prod_dvd_prod_of_dvd
      intro p hp
      have ht := subset hp
      have pos := (Nat.prime_of_mem_primeFactors ht).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors ht)
      have even : ¬ Odd (n.factorization p) := (mem_filter.mp hp).2
      apply pow_dvd_pow
      by_contra! small
      have one : n.factorization p = 1 := by omega
      exact even ⟨0,one⟩
    · exact dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn).symm
  exact (Nat.pow_le_pow_left lb 2).trans (Nat.le_of_dvd (by omega) hdvd)

/-- A nonintegral reduced ratio with numerator bounded by the number of distinct
prime factors has this lower bound, without a search cutoff. -/
theorem nonintegral {n a b : ℕ} (hn : 1 < n) (ho : Odd n) (hb : 1 < b)
    (hc : a.Coprime b) (ha : a ≤ cardDistinctFactors n)
    (he : b * sigma 1 n = a * n) : 225450225 ≤ n := by
  obtain ⟨hbd, hσb⟩ := denominator_strict hn ha (by omega) hc he
  have hbo : Odd b := Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_right hbd ho.coprime_two_left)
  have hs := sigma_gt hb
  obtain ⟨u,hu⟩ := hbo
  exact lower ho (by omega : 5 ≤ a) ha (alpha_parity (by omega) ho he)

end OddSquareSupport

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1_H2_R3_H2_R1.H1 := by
  intro n a b hn ho hb hbo _ _ hba hac _ hd
  have hs := OMA.R_arxiv_1906_05798_R1_H2_R3.sigma_gt hb
  obtain ⟨u,hu⟩ := hbo
  have hl := OddSquareSupport.lower ho (by omega : 5 ≤ a) hac hd
  omega
