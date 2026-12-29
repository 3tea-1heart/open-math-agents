import OMAReductions.R_opg_4_flow_conjecture_R3_H1_R1

/-!
Split H1 by Fintype.card W ≤ 10 vs 10 < Fintype.card W.
-/

namespace OMA.R_opg_4_flow_conjecture_R3_H1_R1_H1_R1

open Finset OMA.S_opg_4_flow_conjecture
open private orient cons_iff from OMAReductions.R_opg_4_flow_conjecture_R3

def H1 : Prop :=
  ∀ (W G : Type) [Fintype W] [Fintype G] [DecidableEq W] (s t : G → W), Fintype.card W ≤ 10 → Bridgeless s t → ¬ HasMinor s t petersen →
    (∀ e, s e ≠ t e) →
    (∀ e d, ((s e = s d ∧ t e = t d) ∨ (s e = t d ∧ t e = s d)) → e = d) →
    (∀ v, (univ.filter (fun e => s e = v)).card +
      (univ.filter (fun e => t e = v)).card = 3) →
    ∃ A B : Finset G, Disjoint A B ∧
      (∀ v, (A.filter (fun e => s e = v)).card + (A.filter (fun e => t e = v)).card = 1) ∧
      (∀ v, (B.filter (fun e => s e = v)).card + (B.filter (fun e => t e = v)).card = 1)

def H2 : Prop :=
  ∀ (W G : Type) [Fintype W] [Fintype G] [DecidableEq W] (s t : G → W), 10 < Fintype.card W → Bridgeless s t → ¬ HasMinor s t petersen →
    (∀ e, s e ≠ t e) →
    (∀ e d, ((s e = s d ∧ t e = t d) ∨ (s e = t d ∧ t e = s d)) → e = d) →
    (∀ v, (univ.filter (fun e => s e = v)).card +
      (univ.filter (fun e => t e = v)).card = 3) →
    ∃ A B : Finset G, Disjoint A B ∧
      (∀ v, (A.filter (fun e => s e = v)).card + (A.filter (fun e => t e = v)).card = 1) ∧
      (∀ v, (B.filter (fun e => s e = v)).card + (B.filter (fun e => t e = v)).card = 1)

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R3_H1_R1.H1 := by
  intro h1 h2 W G _ _ _ s t
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W G s t h
  · exact h2 W G s t (Nat.lt_of_not_ge h)

end OMA.R_opg_4_flow_conjecture_R3_H1_R1_H1_R1
