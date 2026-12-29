import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Split H2 at Nat.card S = 100.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Subgroup
open OMA.Erdos1162SolvableGeneration

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → ¬ IsMulCommutative S →
    (¬ ∃ d : ℕ, 3 ≤ d ∧ Nonempty (S ≃* alternatingGroup (Fin d))) →
    ∃ p : ℕ, p.Prime ∧ ∃ (P : Sylow p S) (x : S),
      (P : Subgroup S) ⊔ (P : Subgroup S).map (MulAut.conj x).toMonoidHom = ⊤

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → ¬ IsMulCommutative S →
    (¬ ∃ d : ℕ, 3 ≤ d ∧ Nonempty (S ≃* alternatingGroup (Fin d))) →
    ∃ p : ℕ, p.Prime ∧ ∃ (P : Sylow p S) (x : S),
      (P : Subgroup S) ⊔ (P : Subgroup S).map (MulAut.conj x).toMonoidHom = ⊤

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
