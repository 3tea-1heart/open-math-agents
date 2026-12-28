import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ∃ G : ℂ → ℂ, ∀ s : ℂ, 1 / 2 < s.re →
      Tendsto
        (fun n : ℕ ↦ ∑ m ∈ Finset.range n,
          Complex.exp (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        atTop (𝓝 (G s))

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → ∃ G : ℂ → ℂ, ∀ s : ℂ, 1 / 2 < s.re →
      Tendsto
        (fun n : ℕ ↦ ∑ m ∈ Finset.range n,
          Complex.exp (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        atTop (𝓝 (G s))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H1_R1
