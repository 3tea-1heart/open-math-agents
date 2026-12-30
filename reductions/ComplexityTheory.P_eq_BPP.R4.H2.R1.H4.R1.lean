import OMAReductions.R_ComplexityTheory_P_eq_BPP_R4_H2_R1

/-!
Split H4 by p.natDegree ≤ 3 vs 3 < p.natDegree.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R4_H2_R1_H4_R1

open ComplexityTheory BitstringEncoding

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), p.natDegree ≤ 3 → IsPolyTime Q →
    ∃ D : DecisionProblem, IsPolyTime D ∧
      ∀ z : List Bool,
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) → D z = true) ∧
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 → D z = false)

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), 3 < p.natDegree → IsPolyTime Q →
    ∃ D : DecisionProblem, IsPolyTime D ∧
      ∀ z : List Bool,
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) → D z = true) ∧
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 → D z = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R4_H2_R1.H4 := by
  intro h1 h2 p Q
  by_cases h : p.natDegree ≤ 3
  · exact h1 p Q h
  · exact h2 p Q (Nat.lt_of_not_ge h)

end OMA.R_ComplexityTheory_P_eq_BPP_R4_H2_R1_H4_R1
