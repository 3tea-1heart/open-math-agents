import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 by g.natDegree ≤ 3 vs 3 < g.natDegree.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial Filter

def H1 : Prop :=
  ∀ (g : ℤ[X]), g.natDegree ≤ 3 → 2 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, 2 * g.coeff (i + 1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    ∃ m q : ℕ, q.Prime ∧ g.eval (m : ℤ) = (q : ℤ)

def H2 : Prop :=
  ∀ (g : ℤ[X]), 3 < g.natDegree → 2 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, 2 * g.coeff (i + 1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    ∃ m q : ℕ, q.Prime ∧ g.eval (m : ℤ) = (q : ℤ)

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 g
  by_cases h : g.natDegree ≤ 3
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
