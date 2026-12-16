import OMAStatements.S_oeis_a212958

open OMA.S_oeis_a212958

lemma OMA.pairCount_three : pairCount 3 = 3 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a212958.main) := by
  intro h
  have he := (h 3 (by decide)).2
  rw [OMA.pairCount_three] at he
  exact (by decide : ¬ (3 = (3 - 1 : ℕ).totient + 1)) he
