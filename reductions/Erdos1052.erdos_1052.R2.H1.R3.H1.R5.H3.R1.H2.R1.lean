import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1

/-!
Split H2 at J = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1

open Finset Polynomial
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (root_of_factor double_cyclo_dvd cyclo_order indexedSupport)

def H1 : Prop :=
  ∀ J : ℕ, J ≤ 300 → ∃ M K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime → r ≠ 2 → r^(J+1) ∣ n →
    ∀ D : Finset ℕ, (∀ e ∈ D, 2*e ∣ r-1 ∧ (∃ q ∈ e.primeFactors, M+2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = e ∧
        orderOf (p : ZMod r) = 2*e ∧
        (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆
          E ∪ (2*e).primeFactors) → D.card ≤ K

def H2 : Prop :=
  ∀ J : ℕ, 300 < J → ∃ M K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime → r ≠ 2 → r^(J+1) ∣ n →
    ∀ D : Finset ℕ, (∀ e ∈ D, 2*e ∣ r-1 ∧ (∃ q ∈ e.primeFactors, M+2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = e ∧
        orderOf (p : ZMod r) = 2*e ∧
        (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆
          E ∪ (2*e).primeFactors) → D.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1.H2 := by
  intro h1 h2 J
  by_cases h : J ≤ 300
  · exact h1 J h
  · exact h2 J (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1
