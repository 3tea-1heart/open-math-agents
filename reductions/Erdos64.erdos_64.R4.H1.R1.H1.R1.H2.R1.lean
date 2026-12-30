import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1

/-!
Split H2 at Fintype.card W = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj], Fintype.card W ≤ 10 → H.Connected → (∀ v, H.degree v = 4) → (¬ cycleGraph 4 ⊑ H) → (¬ cycleGraph 8 ⊑ H) →
    21 ≤ Fintype.card W → ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj], 10 < Fintype.card W → H.Connected → (∀ v, H.degree v = 4) → (¬ cycleGraph 4 ⊑ H) → (¬ cycleGraph 8 ⊑ H) →
    21 ≤ Fintype.card W → ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H2 := by
  intro h1 h2 W H _ _
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W H h
  · exact h2 W H (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1_H2_R1
