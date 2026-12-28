import OMAReductions.R_mo_108404_R2_H2_R1

-- Step mo-108404.R2.H2.R1.H1: hypothesis H1 of reduction mo-108404.R2.H2.R1
-- Credit: @gabrielezed
-- H1 := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]     [FiniteDimensional k H] [IsSemisimpleRing H]     (W₁ W₂ : Type) [AddCommGroup W₁] [Module H W₁] [Module k W₁] [IsScalarTower k H W₁]     [AddCommGroup W₂] [Module H W₂] [Module k W₂] [IsScalarTower k H W₂], Finite k → IsSimpleModule H W₁ → IsSimpleModule H W₂ →     1 < Module.finrank k W₁ → 1 < Module.finrank k W₂ →     Module.finrank k W₁ ≠ Module.finrank k W₂ →     ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],       IsSimpleModule H V → 1 < Module.finrank k V →       Module.finrank k V ∣ Module.finrank k H

theorem OMA.solution : OMA.R_mo_108404_R2_H2_R1.H1 := by
  intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk
  exact (not_finite k).elim

