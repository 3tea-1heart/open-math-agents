import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Split H2 at Nat.card A = 100.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [IsSimpleGroup A], Nat.card A ≤ 100 → Odd (Nat.card A) →
    (∀ H : Subgroup A, H ≠ ⊤ → Group.IsSolvable H) →
    ¬ 3 ∣ Nat.card A → (Nat.card A).Prime

def H2 : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [IsSimpleGroup A], 100 < Nat.card A → Odd (Nat.card A) →
    (∀ H : Subgroup A, H ≠ ⊤ → Group.IsSolvable H) →
    ¬ 3 ∣ Nat.card A → (Nat.card A).Prime

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 A _ _ _
  by_cases h : Nat.card A ≤ 100
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
