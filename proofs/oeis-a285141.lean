import OMAStatements.S_oeis_a285141
open OMA.S_oeis_a285141

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285141.main) := by
  let P (i : ℕ) := 1 ≤ i ∧ A285139 i = 1
  have e : a 6 = 15 := by
    change Nat.nth P 5 = 15
    rw [← show Nat.count P 15 = 5 by decide +kernel]
    exact Nat.nth_count (by decide +kernel : P 15)
  intro h
  have z := (h 6 (by decide)).2
  rw [e] at z
  norm_num at z
  have : (5/3:ℝ) < Real.sqrt 3 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  linarith
