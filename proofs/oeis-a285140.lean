import OMAStatements.S_oeis_a285140
open OMA.S_oeis_a285140

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285140.main) := by
  let P (i : ℕ) := 1 ≤ i ∧ A285139 i = 0
  have e : a 2 = 2 := by
    change Nat.nth P 1 = 2
    rw [← show Nat.count P 2 = 1 by decide +kernel]
    exact Nat.nth_count (by decide +kernel : P 2)
  intro h
  have z := (h 2 (by decide)).2
  rw [e] at z
  norm_num at z
  have : (3/2:ℝ) < Real.sqrt 3 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  linarith
