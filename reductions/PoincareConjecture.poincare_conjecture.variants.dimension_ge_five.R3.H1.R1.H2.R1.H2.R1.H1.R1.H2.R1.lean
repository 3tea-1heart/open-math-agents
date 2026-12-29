import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Set Topology
open scoped ContinuousMap

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → ∀ (V : Set (Fin d → ℝ)), IsOpen V →
    ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, V)) (r : C(V, Y)),
      Function.LeftInverse r i →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
        Nonempty (ContinuousMap.HomotopyEquiv Y ↥C)

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → ∀ (V : Set (Fin d → ℝ)), IsOpen V →
    ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, V)) (r : C(V, Y)),
      Function.LeftInverse r i →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
        Nonempty (ContinuousMap.HomotopyEquiv Y ↥C)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d
  by_cases h : d ≤ 300
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
