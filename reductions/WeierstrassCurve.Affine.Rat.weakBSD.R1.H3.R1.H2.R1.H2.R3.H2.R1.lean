import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3_H2_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1 hiding H1 H2 main
open Complex Filter Set MeasureTheory Function CongruenceSubgroup Matrix
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm Manifold
open Asymptotics in

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B) ∧
        (∀ s : ℂ, 3 / 2 < s.re → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
          (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)) ∧
        ∀ s : ℂ, Λ s = ε * Λ (2 - s)) ∧
      ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
        ∃ Λ : DirichletCharacter ℂ m → ℂ → ℂ, ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          Differentiable ℂ (Λ χ) ∧
          (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
          (∀ s : ℂ, 3 / 2 < s.re → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) s)) ∧
          ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
            ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1 hiding H1 H2 main
open Complex Filter Set MeasureTheory Function CongruenceSubgroup Matrix
  Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm Manifold

/- ## 1. Explicit slash formulas (tag SL) -/

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B) ∧
        (∀ s : ℂ, 3 / 2 < s.re → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
          (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)) ∧
        ∀ s : ℂ, Λ s = ε * Λ (2 - s)) ∧
      ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
        ∃ Λ : DirichletCharacter ℂ m → ℂ → ℂ, ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          Differentiable ℂ (Λ χ) ∧
          (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
          (∀ s : ℂ, 3 / 2 < s.re → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) s)) ∧
          ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
            ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1 hiding H1 H2 main
open Complex Filter Set MeasureTheory Function CongruenceSubgroup Matrix
  Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm Manifold

/- ## 1. Explicit slash formulas (tag SL) -/

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3_H2_R1
