import OMAStatements.S_oeis_a361629

-- Reduction oeis-a361629.R1 of A361629: For n <= 2, a(n) = n. Thereafter let p be the greatest prime which divides the least number of terms in U = {a(n-2), a(n-1)}, then
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a361629_R1

open OMA.S_oeis_a361629

/-- The sequence is a permutation of the positive integers: every positive integer appears exactly once. -/
def H1 : Prop :=
  Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The primes occur in increasing order along the sequence. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361629.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a361629_R1
