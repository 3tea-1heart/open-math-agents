import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2

/-!
Split H2 at x 0 = 300.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
open Finset

def H1 : Prop :=
  ∀ x : ℕ → ℕ, x 0 ≤ 300 → StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ k : ℕ, ∀ L E N : ℕ, 0 < E → ∃ n ≥ N, ∃ P : Finset ℕ, P.card = k ∧
      (∀ p ∈ P, Nat.Prime p) ∧ ∀ j ∈ Finset.Icc n (n+L),
        ∀ p ∈ (x j).primeFactors \ P, (p ^ (x j).factorization p) ^ E ≤ x j

def H2 : Prop :=
  ∀ x : ℕ → ℕ, 300 < x 0 → StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ k : ℕ, ∀ L E N : ℕ, 0 < E → ∃ n ≥ N, ∃ P : Finset ℕ, P.card = k ∧
      (∀ p ∈ P, Nat.Prime p) ∧ ∀ j ∈ Finset.Icc n (n+L),
        ∀ p ∈ (x j).primeFactors \ P, (p ^ (x j).factorization p) ^ E ≤ x j

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2.H2 := by
  intro h1 h2 x
  by_cases h : x 0 ≤ 300
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1
