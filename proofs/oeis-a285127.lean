import OMAStatements.S_oeis_a285127
open OMA.S_oeis_a285127

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285127.main) := by
  let P (i : ℕ) := 1 ≤ i ∧ A285125 i = 1
  have e : a 2 = 11 := by
    change Nat.nth P 1 = 11
    rw [← show Nat.count P 11 = 1 by decide +kernel]
    exact Nat.nth_count (by decide +kernel : P 11)
  rintro ⟨r,_,b,h⟩
  have z := (h 2 (by decide)).1
  rw [e] at z
  norm_num at z
  linarith
