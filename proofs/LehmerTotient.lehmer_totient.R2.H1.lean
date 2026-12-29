import OMAReductions.R_LehmerTotient_lehmer_totient_R2

-- Step LehmerTotient.lehmer_totient.R2.H1: hypothesis H1 of reduction LehmerTotient.lehmer_totient.R2
-- Credit: @jgsuresh
-- H1 := ∀ n : ℕ, 1 < n → Squarefree n → (∏ p ∈ n.primeFactors, (p - 1)) ∣ n - 1 →     Nat.totient n ∣ n - 1

theorem OMA.solution : OMA.R_LehmerTotient_lehmer_totient_R2.H1 := by
  intro n hn hsq h
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (by omega : 0 < n), one_mul]
  exact h
