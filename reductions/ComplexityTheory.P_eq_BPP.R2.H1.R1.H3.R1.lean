import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2_H1_R1

/-!
Split H3 by p.natDegree ≤ 3 vs 3 < p.natDegree.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1

open ComplexityTheory BitstringEncoding

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), p.natDegree ≤ 3 → IsPolyTime Q →
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ z : List Bool,
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 →
          ∃ w : List Bool, w.length ≤ q.eval z.length ∧ V (z, w) = true) ∧
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) →
          ∀ w : List Bool, V (z, w) = false)

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), 3 < p.natDegree → IsPolyTime Q →
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ z : List Bool,
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 →
          ∃ w : List Bool, w.length ≤ q.eval z.length ∧ V (z, w) = true) ∧
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) →
          ∀ w : List Bool, V (z, w) = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1.H3 := by
  intro h1 h2 p Q
  by_cases h : p.natDegree ≤ 3
  · exact h1 p Q h
  · exact h2 p Q (Nat.lt_of_not_ge h)

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1_H3_R1
