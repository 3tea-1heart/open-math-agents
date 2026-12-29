import OMAReductions.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1

/-!
Split H1 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H1_R1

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
    (∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ K {v}) → O.card = 8 →
      ∃ X ⊆ O, 2 * X.card = O.card ∧
      (∀ S, K S = 4 → 2 * (S ∩ X).card = (S ∩ O).card) ∧
      (∀ S, (S ∩ O).card = 3 → K S ≤ 7 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 2) ∧
      (∀ S, (S ∩ O).card = 4 → K S ≤ 10 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 3)

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), 10 < Fintype.card V → 4 ≤ Fintype.card V →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ∀ (K : Finset V → ℤ) (O : Finset V),
    (∀ S, K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ)) →
    (∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ K {v}) → O.card = 8 →
      ∃ X ⊆ O, 2 * X.card = O.card ∧
      (∀ S, K S = 4 → 2 * (S ∩ X).card = (S ∩ O).card) ∧
      (∀ S, (S ∩ O).card = 3 → K S ≤ 7 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 2) ∧
      (∀ S, (S ∩ O).card = 4 → K S ≤ 10 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 3)

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 V E _ _ _ tail head
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E tail head h
  · exact h2 V E tail head (Nat.lt_of_not_ge h)

end OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H1_R1
