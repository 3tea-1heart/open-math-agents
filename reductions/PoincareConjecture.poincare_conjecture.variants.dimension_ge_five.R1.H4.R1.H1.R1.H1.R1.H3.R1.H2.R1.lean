import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1

/-!
Split H2 by CompactSpace X vs ¬ CompactSpace X.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C], CompactSpace X → SimplyConnectedSpace ↥C →
    (∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥C))) →
    ContractibleSpace ↥C

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C], ¬ CompactSpace X → SimplyConnectedSpace ↥C →
    (∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥C))) →
    ContractibleSpace ↥C

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 X _ _ C _
  by_cases h : CompactSpace X
  · exact h1 X C h
  · exact h2 X C (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
