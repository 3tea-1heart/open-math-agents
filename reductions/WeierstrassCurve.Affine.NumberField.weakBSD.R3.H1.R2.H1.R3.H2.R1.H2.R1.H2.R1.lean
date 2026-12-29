import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (C : Set ℂ), Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 2 →
 C ⊆ {s : ℂ | 1 / 2 < s.re} → IsCompact C →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ s ∈ C,
        ‖(∑ j ∈ Finset.range n,
            Complex.exp (-(j : ℂ) / ((n : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j) -
          (∑ j ∈ Finset.range m,
            Complex.exp (-(j : ℂ) / ((m : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j)‖ ≤ ε

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (C : Set ℂ), 2 < Module.finrank ℚ K → Module.finrank ℚ K = 2 →
 C ⊆ {s : ℂ | 1 / 2 < s.re} → IsCompact C →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ s ∈ C,
        ‖(∑ j ∈ Finset.range n,
            Complex.exp (-(j : ℂ) / ((n : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j) -
          (∑ j ∈ Finset.range m,
            Complex.exp (-(j : ℂ) / ((m : ℂ) + 1)) *
              LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s j)‖ ≤ ε

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ C
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E C h
  · exact h2 K E C (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1_H2_R1
