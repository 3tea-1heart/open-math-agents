import OMAReductions.R_opg_3_flow_conjecture_R1_H1_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_3_flow_conjecture_R1_H1_R1_H2_R1

open OMA.S_opg_3_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), Fintype.card V ≤ 10 → 4 ≤ Fintype.card V →
    EdgeConnected tail head 5 → ¬ EdgeConnected tail head 6 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), 10 < Fintype.card V → 4 ≤ Fintype.card V →
    EdgeConnected tail head 5 → ¬ EdgeConnected tail head 6 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 V E _ _ _ tail head
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E tail head h
  · exact h2 V E tail head (Nat.lt_of_not_ge h)

end OMA.R_opg_3_flow_conjecture_R1_H1_R1_H2_R1
