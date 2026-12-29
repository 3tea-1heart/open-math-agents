import OMAReductions.R_Erdos436_erdos_436_parts_ii_R1

/-!
Split H2 at k = 305.
-/

namespace OMA.R_Erdos436_erdos_436_parts_ii_R1_H2_R1

open Filter Erdos436

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → Odd k → ∃ N : ℕ, ∀ w : ℕ → ZMod k, ∃ n ∈ Finset.Icc 1 N,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
      ((n+2).primeFactorsList.map w).sum = 0

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → Odd k → ∃ N : ℕ, ∀ w : ℕ → ZMod k, ∃ n ∈ Finset.Icc 1 N,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
      ((n+2).primeFactorsList.map w).sum = 0

theorem main : H1 → H2 → OMA.R_Erdos436_erdos_436_parts_ii_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 305
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos436_erdos_436_parts_ii_R1_H2_R1
