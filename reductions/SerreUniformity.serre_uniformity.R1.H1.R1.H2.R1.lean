import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H1_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1

open scoped Classical
open CategoryTheory

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → Nonempty (DivisibleBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point ℤ)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → Nonempty (DivisibleBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point ℤ)

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1
