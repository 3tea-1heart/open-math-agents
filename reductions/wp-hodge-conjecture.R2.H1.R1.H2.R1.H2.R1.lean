import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped ENNReal BigOperators
open MvPolynomial Cardinal
open Topology Filter
open MvPolynomial

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → ∀ (F : Subfield ℂ), Countable F →
    dimH {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
      ≤ ((2*k : ℕ) : ℝ≥0∞)

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → ∀ (F : Subfield ℂ), Countable F →
    dimH {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
      ≤ ((2*k : ℕ) : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H2_R1
