import OMAReductions.R_oeis_a254337_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a254337_R1_H2_R1

open OMA.S_oeis_a254337 Filter
open scoped BigOperators Classical
open OMA.S_oeis_a254337 ParallelA254337

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexEarliest a → ∀ m : ℕ, 2 < m → Even m →
      (∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime) → m ∈ Set.range a

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsLexEarliest a → ∀ m : ℕ, 2 < m → Even m →
      (∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime) → m ∈ Set.range a

theorem main : H1 → H2 → OMA.R_oeis_a254337_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a254337_R1_H2_R1
