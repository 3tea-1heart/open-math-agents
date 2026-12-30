import FormalConjectures.ErdosProblems.«681»

-- Reduction Erdos681.erdos_681.R3 of Erdős Problem 681
-- Credit: @adavidzh

namespace OMA.R_Erdos681_erdos_681_R3

/-- Even n branch. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, n % 2 = 0 →
    ∃ k > 0, (n + k).Composite ∧ ∀ p, Erdos681.IsLPF p (n + k) → p > k ^ 2

/-- Odd n branch. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, n % 2 ≠ 0 →
    ∃ k > 0, (n + k).Composite ∧ ∀ p, Erdos681.IsLPF p (n + k) → p > k ^ 2

theorem main : H1 → H2 → type_of% @Erdos681.erdos_681 := by
  intro h1 h2
  filter_upwards [h1, h2] with n h1n h2n
  by_cases hc : n % 2 = 0
  · exact h1n hc
  · exact h2n hc

end OMA.R_Erdos681_erdos_681_R3
