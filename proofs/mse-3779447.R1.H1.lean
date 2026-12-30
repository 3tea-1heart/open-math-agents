import OMAReductions.R_mse_3779447_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_mse_3779447_R1.H1 := by
  intro x hodd
  have hne : x ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  have hsq_odd : Odd (x ^ 2) := hodd.pow
  rw [sigma_one_apply]
  have hall_odd : ∀ d ∈ (x ^ 2).divisors, d % 2 = 1 := by
    intro d hd
    have hdvd : d ∣ x ^ 2 := Nat.dvd_of_mem_divisors hd
    by_contra h
    have h2d : 2 ∣ d := by omega
    have h2x : 2 ∣ x ^ 2 := h2d.trans hdvd
    have := Nat.odd_iff.mp hsq_odd
    omega
  have hcard_odd : (x ^ 2).divisors.card % 2 = 1 := by
    have hne2 : x ^ 2 ≠ 0 := by positivity
    rw [Nat.card_divisors hne2]
    have hprod_odd : ∀ s : Finset ℕ,
        (∏ p ∈ s, (2 * x.factorization p + 1)) % 2 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod, ih]
        omega
    have hfac : ∀ p : ℕ, (x ^ 2).factorization p = 2 * x.factorization p := by
      intro p
      simp [Nat.factorization_pow]
    have hrewrite : ∏ p ∈ (x ^ 2).primeFactors, ((x ^ 2).factorization p + 1) =
        ∏ p ∈ (x ^ 2).primeFactors, (2 * x.factorization p + 1) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [hfac p]
    rw [hrewrite]
    exact hprod_odd _
  have hsum_mod : ∀ s : Finset ℕ, (∀ d ∈ s, d % 2 = 1) → (∑ d ∈ s, d) % 2 = s.card % 2 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have ha_odd : a % 2 = 1 := hs a (Finset.mem_insert_self a t)
      have ht := ih (fun d hd => hs d (Finset.mem_insert_of_mem hd))
      omega
  rw [Nat.odd_iff]
  exact (hsum_mod (x ^ 2).divisors hall_odd).trans hcard_odd
