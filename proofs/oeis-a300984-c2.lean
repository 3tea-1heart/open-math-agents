import OMAStatements.S_oeis_a300984_c2

open OMA.S_oeis_a300984_c2
open Finset

namespace OMA.P_oeis_a300984_c2

lemma sum_eq_product {n : ℕ} (hn : n ≠ 0) :
    squarefreeSum n = ∏ p ∈ n.primeFactors, (p + 1) := by
  unfold squarefreeSum
  rw [Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  change (∑ s ∈ n.primeFactors.powerset, s.val.prod) = _
  simp only [Finset.prod_val]
  exact (Finset.prod_add_one (f := id) n.primeFactors).symm

lemma two_dvd_succ_of_prime {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : 2 ∣ p + 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne
  exact ⟨k + 1, by omega⟩

lemma odd_prime_factors_eq {n p q : ℕ} (hn : n ≠ 0)
    (hs : Squarefree (squarefreeSum n)) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hp2 : p ≠ 2) (hq2 : q ≠ 2) : p = q := by
  by_contra hne
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp
    · obtain rfl := Finset.mem_singleton.mp hr
      exact hq
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r + 1) hsub
  rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at hd
  have hp' := two_dvd_succ_of_prime (Nat.prime_of_mem_primeFactors hp) hp2
  have hq' := two_dvd_succ_of_prime (Nat.prime_of_mem_primeFactors hq) hq2
  apply Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  rw [sum_eq_product hn]
  exact (mul_dvd_mul hp' hq').trans hd

lemma shape_of_subset {n p : ℕ} (hn : n ≠ 0) (hp2 : p ≠ 2)
    (hsub : n.primeFactors ⊆ {2, p}) :
    n = 2 ^ n.factorization 2 * p ^ n.factorization p := by
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ q ∈ ({2, p} : Finset ℕ), q ^ n.factorization q := by
      apply Finset.prod_subset hsub
      intro q _ hq
      have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      simp [hz]
    _ = _ := by simp [Ne.symm hp2]

end OMA.P_oeis_a300984_c2

open OMA.P_oeis_a300984_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a300984_c2.main := by
  intro n hn hs _
  have hn0 := Nat.ne_of_gt hn
  by_cases h : ∃ p ∈ n.primeFactors, p ≠ 2
  · obtain ⟨p, hp, hp2⟩ := h
    refine ⟨p, _, _, Nat.prime_of_mem_primeFactors hp, shape_of_subset hn0 hp2 ?_⟩
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    · simp [odd_prime_factors_eq hn0 hs hq hp hq2 hp2]
  · refine ⟨3, _, _, Nat.prime_three, shape_of_subset hn0 (by decide) ?_⟩
    intro q hq
    have hq2 : q = 2 := by
      by_contra hne
      exact h ⟨q, hq, hne⟩
    simp [hq2]
