import OMAReductions.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H2_R1

open Finset
open OMA.S_opg_3_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), Fintype.card V ≤ 10 → 4 ≤ Fintype.card V →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ∀ (K : Finset V → ℤ) (O : Finset V),
    (∀ S, K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ)) →
    (∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ K {v}) → 10 ≤ O.card →
      ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 2 ≤ (S ∩ O).card → 2 * (S ∩ O).card ≤ O.card →
        K S < 3 * ((S ∩ O).card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), 10 < Fintype.card V → 4 ≤ Fintype.card V →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ∀ (K : Finset V → ℤ) (O : Finset V),
    (∀ S, K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ)) →
    (∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ K {v}) → 10 ≤ O.card →
      ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 2 ≤ (S ∩ O).card → 2 * (S ∩ O).card ≤ O.card →
        K S < 3 * ((S ∩ O).card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V E _ _ _ tail head
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E tail head h
  · exact h2 V E tail head (Nat.lt_of_not_ge h)

end OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H2_R1
