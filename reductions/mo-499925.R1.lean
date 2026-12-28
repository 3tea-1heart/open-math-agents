import OMAStatements.S_mo_499925

-- Reduction mo-499925.R1 of Chromatic number of the Erdős-Hajnal graph at a real-valued measurable cardinal
-- Credit: @adavidzh

namespace OMA.R_mo_499925_R1
open OMA.S_mo_499925

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], Nonempty X → Ordinal.type (α := X) (· < ·) = (Cardinal.mk X).ord → IsRealValuedMeasurable X →
        Nonempty ((EH X).Coloring ℕ) ∧ (EH X).chromaticNumber = ⊤

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], ¬ Nonempty X → Ordinal.type (α := X) (· < ·) = (Cardinal.mk X).ord → IsRealValuedMeasurable X →
        Nonempty ((EH X).Coloring ℕ) ∧ (EH X).chromaticNumber = ⊤

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_499925.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 hc
  · exact @h2 X _inst1 _inst2 hc

end OMA.R_mo_499925_R1
