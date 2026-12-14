import FormalConjectures.ErdosProblems.«681»

/-!
# Even-vs-Odd Starting Point Split of Erdos Problem 681

Splits the eventual existence of a composite `n + k` (`k > 0`) whose least prime factor
exceeds `k ^ 2` into even `n` and odd `n`.
-/

namespace OMA.R_Erdos681_erdos_681_R3

open Filter Erdos681

/-- Even starting integers `n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    ∃ k > 0, (n + k).Composite ∧ ∀ p, IsLPF p (n + k) → p > k ^ 2

/-- Odd starting integers `n`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ k > 0, (n + k).Composite ∧ ∀ p, IsLPF p (n + k) → p > k ^ 2

theorem main : H1 → H2 → type_of% @Erdos681.erdos_681 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  rcases Nat.even_or_odd n with hev | hodd
  · exact hn1 hev
  · exact hn2 hodd

end OMA.R_Erdos681_erdos_681_R3
