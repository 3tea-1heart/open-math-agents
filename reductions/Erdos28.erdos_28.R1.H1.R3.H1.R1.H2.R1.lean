import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1

/-!
Split H2 by 4 ∈ S vs 4 ∉ S.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H2_R1

open Finset AdditiveCombinatorics

def H1 : Prop :=
  ∀ (S : Finset ℕ), 4 ∈ S → S ⊆ Finset.Iic 657 →
    (∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S → 1 ∈ S → (2 ∈ S ∨ 3 ∈ S) →
    18 ≤ (S.filter (· ≤ 164)).card →
    36 ≤ S.card →
    1 ≤ (S.filter (328 < ·)).card →
    1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) →
    (S.filter (· ≤ 328)).card ∈ Finset.Icc 35 43 →
    ∃ n ≤ 657, 7 < sumRep (S : Set ℕ) n

def H2 : Prop :=
  ∀ (S : Finset ℕ), 4 ∉ S → S ⊆ Finset.Iic 657 →
    (∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S → 1 ∈ S → (2 ∈ S ∨ 3 ∈ S) →
    18 ≤ (S.filter (· ≤ 164)).card →
    36 ≤ S.card →
    1 ≤ (S.filter (328 < ·)).card →
    1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) →
    (S.filter (· ≤ 328)).card ∈ Finset.Icc 35 43 →
    ∃ n ≤ 657, 7 < sumRep (S : Set ℕ) n

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 S
  by_cases h : 4 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H2_R1
