import OMAReductions.R_wp_de_polignac_s_conjecture_R3

-- Step wp-de-polignac-s-conjecture.R3.H2: hypothesis H2 of reduction wp-de-polignac-s-conjecture.R3
-- Credit: @Whiteoak789
-- H2 := ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → Even n →     {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}.Infinite

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R3.H2 := by
  intro n hodd _ heven
  exact absurd (Nat.even_iff.mp heven) hodd
