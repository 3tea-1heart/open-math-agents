import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1

/-!
Bisect H1 band (1, 301] at D = 151.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ D : ℕ, 1 < D → D ≤ 151 → Squarefree D → D % 24 = 23 → ∃ m : ℕ, m.Coprime 6 ∧
    m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
    Odd (Nat.partitionNumber ((D*m^2+1)/24))

def H2 : Prop :=
  ∀ D : ℕ, 151 < D → D ≤ 301 → Squarefree D → D % 24 = 23 → ∃ m : ℕ, m.Coprime 6 ∧
    m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
    Odd (Nat.partitionNumber ((D*m^2+1)/24))

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 D hlo hhi
  by_cases h : D ≤ 151
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h) hhi

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1_H1_R1
