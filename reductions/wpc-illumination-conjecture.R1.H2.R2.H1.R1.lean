import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R2

/-!
Split H1 by 0 ∈ K vs 0 ∉ K.
-/

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R2_H1_R1

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

def H1 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 3))), 0 ∈ K → Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ 3 - 1)

def H2 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 3))), 0 ∉ K → Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ 3 - 1)

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 K
  by_cases h : 0 ∈ K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_wpc_illumination_conjecture_R1_H2_R2_H1_R1
