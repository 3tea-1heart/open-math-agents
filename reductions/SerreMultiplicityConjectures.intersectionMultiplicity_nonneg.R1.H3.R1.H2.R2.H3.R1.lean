import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R2

/-!
Split H3 by Finite S vs ¬ Finite S.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R2_H3_R1

open IsLocalRing
open scoped TensorProduct

def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S], Finite S → (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S], ¬ Finite S → (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R2.H3 := by
  intro h1 h2 S _ _ _
  by_cases h : Finite S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R2_H3_R1
