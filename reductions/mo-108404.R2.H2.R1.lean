import OMAReductions.R_mo_108404_R2

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_mo_108404_R2_H2_R1

def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (W₁ W₂ : Type) [AddCommGroup W₁] [Module H W₁] [Module k W₁] [IsScalarTower k H W₁]
    [AddCommGroup W₂] [Module H W₂] [Module k W₂] [IsScalarTower k H W₂], Finite k → IsSimpleModule H W₁ → IsSimpleModule H W₂ →
    1 < Module.finrank k W₁ → 1 < Module.finrank k W₂ →
    Module.finrank k W₁ ≠ Module.finrank k W₂ →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
      IsSimpleModule H V → 1 < Module.finrank k V →
      Module.finrank k V ∣ Module.finrank k H

def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (W₁ W₂ : Type) [AddCommGroup W₁] [Module H W₁] [Module k W₁] [IsScalarTower k H W₁]
    [AddCommGroup W₂] [Module H W₂] [Module k W₂] [IsScalarTower k H W₂], ¬ Finite k → IsSimpleModule H W₁ → IsSimpleModule H W₂ →
    1 < Module.finrank k W₁ → 1 < Module.finrank k W₂ →
    Module.finrank k W₁ ≠ Module.finrank k W₂ →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
      IsSimpleModule H V → 1 < Module.finrank k V →
      Module.finrank k V ∣ Module.finrank k H

theorem main : H1 → H2 → OMA.R_mo_108404_R2.H2 := by
  intro h1 h2 k _ _ _ H _ _ _ _ W₁ W₂ _ _ _ _ _ _ _ _
  by_cases h : Finite k
  · exact h1 k H W₁ W₂ h
  · exact h2 k H W₁ W₂ (h)

end OMA.R_mo_108404_R2_H2_R1
