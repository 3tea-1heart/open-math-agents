import OMAReductions.R_Erdos955_erdos_955_R1_H2_R1_H2_R1

/-!
Split H2 on 0 ∈ A.
-/

namespace OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∀ C m : ℕ, 1 ≤ C → 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => ¬ n.Prime ∧ N < (∑ d ∈ n.properDivisors, d) ^ 3 ∧
        (∑ d ∈ n.properDivisors, d) ∈ A ∧ (∑ d ∈ n.properDivisors, d) ≤ C * N ∧ n % 2 = 1 ∧ (∑ d ∈ n.properDivisors, d) % 2 = 1)).card ≤ N

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∀ C m : ℕ, 1 ≤ C → 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => ¬ n.Prime ∧ N < (∑ d ∈ n.properDivisors, d) ^ 3 ∧
        (∑ d ∈ n.properDivisors, d) ∈ A ∧ (∑ d ∈ n.properDivisors, d) ≤ C * N ∧ n % 2 = 1 ∧ (∑ d ∈ n.properDivisors, d) % 2 = 1)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R1_H2_R1
