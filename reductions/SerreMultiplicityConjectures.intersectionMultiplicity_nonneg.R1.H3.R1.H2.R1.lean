import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1

/-!
Split H2 by Finite S vs ¬ Finite S.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], Finite S → IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    (ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0)

def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], ¬ Finite S → IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    (ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0)

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2 := by
  intro h1 h2 S _ _ _ P Q _ _
  by_cases h : Finite S
  · exact h1 S P Q h
  · exact h2 S P Q (h)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R1
