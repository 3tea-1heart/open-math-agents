import OMAStatements.S_oeis_a300984_c2

open OMA.S_oeis_a300984_c2

namespace OMA_Helpers

lemma sum_eq_prod {n : ℕ} (hn : n ≠ 0) :
    squarefreeSum n = ∏ p ∈ n.primeFactors, (p + 1) := by
  unfold squarefreeSum
  rw [Nat.sum_divisors_filter_squarefree hn (f := fun d => d), Nat.factors_eq,
    Finset.prod_add_one (f := fun p => p)]
  simp only [Finset.prod_val, id_eq, List.toFinset_coe, Nat.primeFactors]

lemma primeFactors_subset {n : ℕ} (hn : n ≠ 0) (hs : Squarefree (squarefreeSum n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ n.primeFactors ⊆ {2, p} := by
  by_cases h : ∃ p ∈ n.primeFactors, p ≠ 2
  · obtain ⟨p, hp, hp2⟩ := h
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨p, hpp, hp2, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hne
    have hsub : ({q, p} : Finset ℕ) ⊆ n.primeFactors := by
      simp [Finset.insert_subset_iff, hp, hq]
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r + 1) hsub
    rw [Finset.prod_pair hne.2, ← sum_eq_prod hn] at hd
    apply Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    apply dvd_trans _ hd
    exact mul_dvd_mul (even_iff_two_dvd.mp
      ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hne.1).add_one)
      (even_iff_two_dvd.mp (hpp.odd_of_ne_two hp2).add_one)
  · refine ⟨3, Nat.prime_three, by decide, ?_⟩
    intro q hq
    have he : q = 2 := by_contra fun hne => h ⟨q, hq, hne⟩
    simp [he]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a300984_c2.main := by
  intro n hn hs _
  obtain ⟨p, hp, hp2, hsub⟩ := OMA_Helpers.primeFactors_subset hn.ne' hs
  refine ⟨p, n.factorization 2, n.factorization p, hp, ?_⟩
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = ∏ q ∈ ({2, p} : Finset ℕ), q ^ n.factorization q := by
      apply Finset.prod_subset hsub
      intro q _ hq
      have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [hz, pow_zero]
    _ = _ := Finset.prod_pair (Ne.symm hp2)
