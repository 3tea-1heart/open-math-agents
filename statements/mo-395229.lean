import Mathlib

namespace OMA.S_mo_395229

open scoped lp

/-- The completed primary space of the circle theory, indexed by momentum and winding. -/
noncomputable abbrev States := ℓ²(ℤ × ℤ, ℂ)

/-- The square of this frequency is twice the Hamiltonian eigenvalue
in Roggenkamp and Wendland, Example 1.2.2, equation (1.2.10). -/
noncomputable def frequency (R : ℝ) (p : ℤ × ℤ) : ℝ :=
  ‖(⟨p.1 / R, p.2 * R⟩ : ℂ)‖

/-- Specifying the graph fixes the maximal square-summable domain as well as the action. -/
def IsDiagonal (T : States →ₗ.[ℂ] States) (d : ℤ × ℤ → ℝ) : Prop :=
  ∀ x y : States, (x, y) ∈ T.graph ↔ ∀ p, y p = (d p : ℂ) * x p

/-- The bounded operator A preserves the domain of T and [T,A] extends boundedly. -/
def BoundedCommutator (T : States →ₗ.[ℂ] States) (A : States →L[ℂ] States) : Prop :=
  ∃ B : States →L[ℂ] States, ∀ x y : States, (x, y) ∈ T.graph →
    (A x, A y + B x) ∈ T.graph

/-- For every positive radius, the positive square root of twice the circle Hamiltonian
has compact resolvent and bounded commutators on the twisted zero-mode star algebra.
The Hamiltonian itself fails the commutator test already for the unit winding shift. -/
theorem main :
    ∀ R : ℝ, 0 < R →
    ∃ (D H : States →ₗ.[ℂ] States) (U : ℤ × ℤ → States →L[ℂ] States),
      IsDiagonal D (frequency R) ∧ IsSelfAdjoint D ∧
      IsDiagonal H (fun p => frequency R p ^ 2 / 2) ∧ IsSelfAdjoint H ∧
      (∀ k p : ℤ × ℤ, ∀ x : States, U k x (k + p) = (-1 : ℂ) ^ (k.1 * p.2) * x p) ∧
      (∃ K : States →L[ℂ] States, IsCompactOperator K ∧
        (∀ x : States, (K x, x - K x) ∈ D.graph) ∧
        (∀ x y : States, (x, y) ∈ D.graph → K (x + y) = x)) ∧
      (∀ A ∈ StarAlgebra.adjoin ℂ (Set.range U), BoundedCommutator D A) ∧
      ¬ BoundedCommutator H (U (0, 1)) := by sorry

end OMA.S_mo_395229
