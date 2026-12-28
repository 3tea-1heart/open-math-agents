import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H3_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (k q a : ℕ), k ≤ 300 → q.Prime → 0 < a → Nat.partitionNumber k = q ^ a →
    a.primeFactors ⊆ ({2, 3} : Finset ℕ)

def H2 : Prop :=
  ∀ (k q a : ℕ), 300 < k → q.Prime → 0 < a → Nat.partitionNumber k = q ^ a →
    a.primeFactors ⊆ ({2, 3} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R1.H1 := by
  intro h1 h2 k q a
  by_cases h : k ≤ 300
  · exact h1 k q a h
  · exact h2 k q a (Nat.lt_of_not_ge h)

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R1_H1_R1
