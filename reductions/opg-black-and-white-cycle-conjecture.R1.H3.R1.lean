import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1

/-!
Split H3 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_black_and_white_cycle_conjecture_R1_H3_R1

open OMA.S_opg_black_and_white_cycle_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Fintype.card V ≤ 10 → Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ →
    ∀ B : Finset E, B.Nonempty → (∀ v, Even (degIn src tgt B v)) →
      ∃ e ∈ B, P (Finset.univ.erase e)

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), 10 < Fintype.card V → Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ →
    ∀ B : Finset E, B.Nonempty → (∀ v, Even (degIn src tgt B v)) →
      ∃ e ∈ B, P (Finset.univ.erase e)

theorem main : H1 → H2 → OMA.R_opg_black_and_white_cycle_conjecture_R1.H3 := by
  intro h1 h2 V E _ _ _ _ src tgt
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E src tgt h
  · exact h2 V E src tgt (Nat.lt_of_not_ge h)

end OMA.R_opg_black_and_white_cycle_conjecture_R1_H3_R1
