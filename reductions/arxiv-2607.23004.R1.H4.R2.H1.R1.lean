import OMAReductions.R_arxiv_2607_23004_R1_H4_R2

/-!
Split H1 by A.card ≤ 10 vs 10 < A.card.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R2_H1_R1

open Finset OMA.S_arxiv_2607_23004
open Finset OMA.S_arxiv_2607_23004
open Finset OMA.S_arxiv_2607_23004
open Finset OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ (A : Finset (Finset ℕ)), A.card ≤ 10 → IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    7 ≤ (A.filter (fun S => S.card < 4)).card →
    5 ≤ (A.filter (fun S => 4 ≤ S.card)).card → A.card ≤ 82

def H2 : Prop :=
  ∀ (A : Finset (Finset ℕ)), 10 < A.card → IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    7 ≤ (A.filter (fun S => S.card < 4)).card →
    5 ≤ (A.filter (fun S => 4 ≤ S.card)).card → A.card ≤ 82

theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1_H4_R2.H1 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2607_23004_R1_H4_R2_H1_R1
