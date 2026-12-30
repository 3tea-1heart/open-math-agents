import FormalConjectures.Wikipedia.Euclid

-- Reduction EuclidNumbers.euclid_numbers_are_square_free.R3
-- Credit: @adavidzh

namespace OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R3

/-- Square-freeness for even-indexed Euclid numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → Squarefree (EuclidNumbers.Euclid n)

/-- Square-freeness for odd-indexed Euclid numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree (EuclidNumbers.Euclid n)

theorem main : H1 → H2 →
    type_of% @EuclidNumbers.euclid_numbers_are_square_free := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R3
