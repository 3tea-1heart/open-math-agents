import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R2

/-!
Split H4 by P.card ≤ 20 vs 20 < P.card.
-/

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H4_R1

open Filter EuclideanGeometry

def H1 : Prop :=
  ∀ (P : Finset ℝ²), P.card ≤ 20 → Even P.card → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 3 / 2 - 3 * (P.card : ℝ) ^ 2 / 4

def H2 : Prop :=
  ∀ (P : Finset ℝ²), 20 < P.card → Even P.card → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 3 / 2 - 3 * (P.card : ℝ) ^ 2 / 4

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2.H4 := by
  intro h1 h2 P
  by_cases h : P.card ≤ 20
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H4_R1
