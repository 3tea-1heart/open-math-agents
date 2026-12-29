import OMAReductions.R_mo_439646_R1

/-!
Split H1 by Finite L vs ¬ Finite L.
-/

namespace OMA.R_mo_439646_R1_H1_R1

open OMA.S_mo_439646

def H1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L], Finite L → IsPExtension 2 L → IsTamelyRamified L → IsUnramifiedOutsideFiniteSet L →
    ¬ FiniteDimensional ℚ L →
      ∃ (F : IntermediateField ℚ L) (_ : NumberField F) (K : IntermediateField ℚ L)
        (h : F ≤ K), IsInfinitePExtension 2 h ∧ IsEverywhereUnramified F K

def H2 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L], ¬ Finite L → IsPExtension 2 L → IsTamelyRamified L → IsUnramifiedOutsideFiniteSet L →
    ¬ FiniteDimensional ℚ L →
      ∃ (F : IntermediateField ℚ L) (_ : NumberField F) (K : IntermediateField ℚ L)
        (h : F ≤ K), IsInfinitePExtension 2 h ∧ IsEverywhereUnramified F K

theorem main : H1 → H2 → OMA.R_mo_439646_R1.H1 := by
  intro h1 h2 L _ _
  by_cases h : Finite L
  · exact h1 L h
  · exact h2 L (h)

end OMA.R_mo_439646_R1_H1_R1
