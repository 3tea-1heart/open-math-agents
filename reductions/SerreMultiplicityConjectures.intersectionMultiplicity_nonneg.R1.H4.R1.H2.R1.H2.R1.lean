import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1

/-!
Split H2 by Finite S vs ¬ Finite S.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1_H2_R1

open IsLocalRing

def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], Finite S → ¬ P.IsPrincipal → ¬ Q.IsPrincipal → ¬ P ≤ Q → ¬ Q ≤ P →
    (∀ rs : List S, RingTheory.Sequence.IsRegular S rs → P ≠ Ideal.ofList rs) →
    (∀ rs : List S, RingTheory.Sequence.IsRegular S rs → Q ≠ Ideal.ofList rs) →
    (P ⊔ Q).radical = maximalIdeal S →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], ¬ Finite S → ¬ P.IsPrincipal → ¬ Q.IsPrincipal → ¬ P ≤ Q → ¬ Q ≤ P →
    (∀ rs : List S, RingTheory.Sequence.IsRegular S rs → P ≠ Ideal.ofList rs) →
    (∀ rs : List S, RingTheory.Sequence.IsRegular S rs → Q ≠ Ideal.ofList rs) →
    (P ⊔ Q).radical = maximalIdeal S →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 S _ _ _ P Q _ _
  by_cases h : Finite S
  · exact h1 S P Q h
  · exact h2 S P Q (h)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1_H2_R1
