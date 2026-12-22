import OMAStatements.S_oeis_a396527

namespace OMA.R_oeis_a396527_R1

open OMA.S_oeis_a396527

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∃ m : ℕ, ways m = n

def H2 : Prop := ∀ n : ℕ, 2 < n → ∃ m : ℕ, ways m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396527.main := by
  intro h1 h2 n hn
  by_cases h2n : n ≤ 2
  · exact h1 n hn h2n
  · exact h2 n (by omega)

end OMA.R_oeis_a396527_R1
