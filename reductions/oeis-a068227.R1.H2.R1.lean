import OMAReductions.R_oeis_a068227_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a068227_R1_H2_R1

open OMA.S_oeis_a068227

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (f : Fin k → ℕ), 3 ≤ k → (∀ i : Fin k, f i = 1 ∨ f i = 2 ∨ f i = 3 ∨ f i = 4) →
    Set.Infinite {m : ℕ | 1 ≤ m ∧ ∀ i : Fin k, genity (nthPrime (m + i.val)) = f i}

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (f : Fin k → ℕ), 3 ≤ k → (∀ i : Fin k, f i = 1 ∨ f i = 2 ∨ f i = 3 ∨ f i = 4) →
    Set.Infinite {m : ℕ | 1 ≤ m ∧ ∀ i : Fin k, genity (nthPrime (m + i.val)) = f i}

theorem main : H1 → H2 → OMA.R_oeis_a068227_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a068227_R1_H2_R1
