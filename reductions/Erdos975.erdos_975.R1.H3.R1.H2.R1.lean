import OMAReductions.R_Erdos975_erdos_975_R1_H3_R1

/-!
Split H2 by f.natDegree ≤ 3 vs 3 < f.natDegree.
-/

namespace OMA.R_Erdos975_erdos_975_R1_H3_R1_H2_R1

open Finset Polynomial Real Filter
open scoped Topology

def H1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree ≤ 3 → 2 < f.natDegree → Irreducible f → (∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n) →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) *
        |(∑ n ∈ range (j + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ j < p.1 ∧ j < p.2)).card : ℝ)) * ((k : ℝ) * log k) -
         (∑ n ∈ range (k + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ k < p.1 ∧ k < p.2)).card : ℝ)) * ((j : ℝ) * log j)| ≤
        ((j : ℝ) * log j) * ((k : ℝ) * log k)

def H2 : Prop :=
  ∀ (f : ℤ[X]), 3 < f.natDegree → 2 < f.natDegree → Irreducible f → (∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n) →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) *
        |(∑ n ∈ range (j + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ j < p.1 ∧ j < p.2)).card : ℝ)) * ((k : ℝ) * log k) -
         (∑ n ∈ range (k + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ k < p.1 ∧ k < p.2)).card : ℝ)) * ((j : ℝ) * log j)| ≤
        ((j : ℝ) * log j) * ((k : ℝ) * log k)

theorem main : H1 → H2 → OMA.R_Erdos975_erdos_975_R1_H3_R1.H2 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 3
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_Erdos975_erdos_975_R1_H3_R1_H2_R1
