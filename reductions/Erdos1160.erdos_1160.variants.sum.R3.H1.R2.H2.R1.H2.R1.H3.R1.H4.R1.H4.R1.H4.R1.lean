import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1

/-!
Split H4 at Nat.card S = 100.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    60000 ≤ Nat.card S →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    60000 ≤ Nat.card S →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
