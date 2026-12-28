import OMAStatements.S_quantum_zhang_yeung_inequality_von_neumann_entropy
import Mathlib

/-!
Group the parties as A, B, CD. Every entropy in the inequality
is supported on a proper subfamily of these three blocks.
The proposed descent uses the dimension of the space of Hermitian
operators traceless in each block. Above the cutoff this space should
meet the space of Hermitian perturbations on the support nontrivially.
Moving to the PSD boundary is the geometric obligation H1.
For four qubits the cutoff is r² + 135 ≤ 256, hence r ≤ 11.
-/

namespace OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R2
open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
open scoped ComplexOrder

/-- One rank drop preserving all marginals that omit at least one block. -/
def H1 : Prop :=
  ∀ (d : Fin 4 → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ), ρ.PosSemidef → ρ.trace = 1 →
    (d 0 * d 1 * d 2 * d 3) ^ 2 < ρ.rank ^ 2 + (d 0 ^ 2 - 1) * (d 1 ^ 2 - 1) * ((d 2 * d 3) ^ 2 - 1) →
    ∃ σ : Matrix (Idx d) (Idx d) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ σ.rank < ρ.rank ∧
      ∀ X : Finset (Fin 4), (0 ∉ X ∨ 1 ∉ X ∨ (2 ∉ X ∧ 3 ∉ X)) →
        marginal X σ = marginal X ρ

/-- Test only states below the three-block dimension cutoff. -/
def H2 : Prop :=
  ∀ (d : Fin 4 → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ), ρ.PosSemidef → ρ.trace = 1 →
    ρ.rank ^ 2 + (d 0 ^ 2 - 1) * (d 1 ^ 2 - 1) * ((d 2 * d 3) ^ 2 - 1) ≤ (d 0 * d 1 * d 2 * d 3) ^ 2 →
    2 * mutualInfo ρ {2} {3} ≤
      mutualInfo ρ {0} {1} + mutualInfo ρ {0} {2, 3} + 3 * condMutualInfo ρ {2} {3} {0} +
        condMutualInfo ρ {2} {3} {1}

theorem main : H1 → H2 → type_of% @OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy.main := by
  intro dropRank low d
  suffices aux : ∀ n : ℕ, ∀ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.rank ≤ n →
      ρ.PosSemidef → ρ.trace = 1 →
      2 * mutualInfo ρ {2} {3} ≤
        mutualInfo ρ {0} {1} + mutualInfo ρ {0} {2, 3} + 3 * condMutualInfo ρ {2} {3} {0} +
          condMutualInfo ρ {2} {3} {1} from
    fun ρ => aux ρ.rank ρ le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ρ hn hp ht
    by_cases small : ρ.rank ^ 2 + (d 0 ^ 2 - 1) * (d 1 ^ 2 - 1) * ((d 2 * d 3) ^ 2 - 1) ≤ (d 0 * d 1 * d 2 * d 3) ^ 2
    · exact low d ρ hp ht small
    obtain ⟨σ,ps,ts,rs,keep⟩ := dropRank d ρ hp ht (lt_of_not_ge small)
    have prev := ih σ.rank (lt_of_lt_of_le rs hn) σ le_rfl ps ts
    have fixed (X : Finset (Fin 4)) (hx : 0 ∉ X ∨ 1 ∉ X ∨ (2 ∉ X ∧ 3 ∉ X)) :
        S σ X = S ρ X := by
      unfold S
      rw [keep X hx]
    unfold mutualInfo condMutualInfo at prev ⊢
    simp only [fixed {0} (by decide), fixed {1} (by decide),
      fixed {2} (by decide), fixed {3} (by decide), fixed {2,3} (by decide),
      fixed ({0} ∪ {1}) (by decide), fixed ({0} ∪ {2,3}) (by decide),
      fixed ({2} ∪ {3} ∪ {0}) (by decide), fixed ({2} ∪ {3} ∪ {1}) (by decide),
      fixed ({2} ∪ {3}) (by decide), fixed ({2} ∪ {0}) (by decide),
      fixed ({3} ∪ {0}) (by decide), fixed ({2} ∪ {1}) (by decide),
      fixed ({3} ∪ {1}) (by decide)] at prev
    exact prev

end OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R2
