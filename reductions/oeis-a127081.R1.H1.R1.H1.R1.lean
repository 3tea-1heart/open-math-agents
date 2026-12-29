import OMAReductions.R_oeis_a127081_R1_H1_R1

/-!
Split H1 at Fintype.card I = 10.
-/

namespace OMA.R_oeis_a127081_R1_H1_R1_H1_R1

open OMA.S_oeis_a127081
open Finset

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → Fin 4 → ℝ) (z : I → ℝ), Fintype.card I ≤ 10 → (∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1) →
    (∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2) →
    Fintype.card I ≤ 43

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → Fin 4 → ℝ) (z : I → ℝ), 10 < Fintype.card I → (∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1) →
    (∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2) →
    Fintype.card I ≤ 43

theorem main : H1 → H2 → OMA.R_oeis_a127081_R1_H1_R1.H1 := by
  intro h1 h2 I _ x z
  by_cases h : Fintype.card I ≤ 10
  · exact h1 I x z h
  · exact h2 I x z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a127081_R1_H1_R1_H1_R1
