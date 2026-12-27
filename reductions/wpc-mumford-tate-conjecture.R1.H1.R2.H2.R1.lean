import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H1_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R2_H2_R1

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1), Module.finrank ℚ K ≤ 2 → ¬ (∀ M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ,
        (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
          ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1), 2 < Module.finrank ℚ K → ¬ (∀ M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ,
        (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
          ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 K _ _ _ A _ _ _ _ ℓ _ P
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K A ℓ P h
  · exact h2 K A ℓ P (Nat.lt_of_not_ge h)

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R2_H2_R1
