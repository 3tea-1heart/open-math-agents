import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj], Fintype.card V ≤ 10 → Nonempty V → (∀ v, Q.degree v = 4) →
    ¬ (cycleGraph 4 ⊑ Q) → ¬ (cycleGraph 3 ⊑ Q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj], 10 < Fintype.card V → Nonempty V → (∀ v, Q.degree v = 4) →
    ¬ (cycleGraph 4 ⊑ Q) → ¬ (cycleGraph 3 ⊑ Q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 V _ Q _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V Q h
  · exact h2 V Q (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1
