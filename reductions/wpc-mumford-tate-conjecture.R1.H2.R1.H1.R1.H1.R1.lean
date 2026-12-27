import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H2_R1_H1_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1_H1_R1_H1_R1

open AlgebraicGeometry CategoryTheory
open OMA.S_wpc_mumford_tate_conjecture

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ), Module.finrank ℚ K ≤ 2 → 2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      (∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
        M ≠ 0 ∧ M.trace = 0 ∧
        ∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
      inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
        ∀ M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]),
          inPotentialClosure ℓ (2 * g)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M →
          isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ), 2 < Module.finrank ℚ K → 2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      (∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
        M ≠ 0 ∧ M.trace = 0 ∧
        ∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
      inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
        ∀ M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]),
          inPotentialClosure ℓ (2 * g)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M →
          isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ A _ _ _ _ ℓ _ g
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K A ℓ g h
  · exact h2 K A ℓ g (Nat.lt_of_not_ge h)

end OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1_H1_R1_H1_R1
