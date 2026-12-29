import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R2

/-!
Split H1 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R2_H1_R1

open IsLocalRing ValuationSubring
open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors
open Polynomial Module
open scoped Polynomial nonZeroDivisors
open IsLocalRing Polynomial
open scoped TensorProduct Pointwise

def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Countable k] [Countable F]
    (O : ValuationSubring F) [Algebra k O] [IsScalarTower k O F], Finite k → O ≠ ⊤ → Algebra.IsAlgebraic k (ResidueField O) →
    Algebra.trdeg k F = 2 → O.HasLocalUniformization k

def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Countable k] [Countable F]
    (O : ValuationSubring F) [Algebra k O] [IsScalarTower k O F], ¬ Finite k → O ≠ ⊤ → Algebra.IsAlgebraic k (ResidueField O) →
    Algebra.trdeg k F = 2 → O.HasLocalUniformization k

theorem main : H1 → H2 → OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R2.H1 := by
  intro h1 h2 k F _ _ _ _ _ _ O _ _
  by_cases h : Finite k
  · exact h1 k F O h
  · exact h2 k F O (h)

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R2_H1_R1
