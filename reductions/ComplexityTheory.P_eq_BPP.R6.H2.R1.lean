import OMAReductions.R_ComplexityTheory_P_eq_BPP_R6

/-!
Split H2 by p.natDegree ≤ 3 vs 3 < p.natDegree.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R6_H2_R1

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (T : (List Bool × List Bool) → Bool), p.natDegree ≤ 3 → ComplexityTheory.IsPolyTime T →
    ∃ (q : Polynomial ℕ) (H : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime H ∧
      ∀ x : List Bool,
        (∀ i < q.eval x.length, (H (List.replicate x.length false, i)).length = p.eval x.length) ∧
        (2 ^ p.eval x.length ≤ 2 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          T (x, List.ofFn r) = true).card →
          ∃ i < q.eval x.length, T (x, H (List.replicate x.length false, i)) = true)

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (T : (List Bool × List Bool) → Bool), 3 < p.natDegree → ComplexityTheory.IsPolyTime T →
    ∃ (q : Polynomial ℕ) (H : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime H ∧
      ∀ x : List Bool,
        (∀ i < q.eval x.length, (H (List.replicate x.length false, i)).length = p.eval x.length) ∧
        (2 ^ p.eval x.length ≤ 2 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          T (x, List.ofFn r) = true).card →
          ∃ i < q.eval x.length, T (x, H (List.replicate x.length false, i)) = true)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R6.H2 := by
  intro h1 h2 p T
  by_cases h : p.natDegree ≤ 3
  · exact h1 p T h
  · exact h2 p T (Nat.lt_of_not_ge h)

end OMA.R_ComplexityTheory_P_eq_BPP_R6_H2_R1
