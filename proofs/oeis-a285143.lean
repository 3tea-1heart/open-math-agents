import OMAStatements.S_oeis_a285143
open OMA.S_oeis_a285143

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285143.main) := by
  let P (i : ℕ) := 1 ≤ i ∧ A285142 i = 0
  have e : a 12 = 20 := by
    change Nat.nth P 11 = 20
    rw [← show Nat.count P 20 = 11 by decide +kernel]
    exact Nat.nth_count (by decide +kernel : P 20)
  intro h
  have z := (h 12 (by decide)).1
  rw [e] at z
  norm_num at z
  have : Real.sqrt 3 < (7/4:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith
