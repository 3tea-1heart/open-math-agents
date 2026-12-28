import OMAReductions.R_wp_rota_s_basis_conjecture_R2

/-!
Split H2 by n ≤ 10 vs 10 < n.
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), n ≤ 10 → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (∀ d L : ℕ, d + L + 2 ≤ n →
      n^2 * d^(L+1) < (n - (d+1)/2)*(n-d-1)*(n-3).descFactorial L →
      ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ n - 1 + d < (F ∩ ⋃ i, B i).ncard) →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)

open Finset

variable {α : Type*} [DecidableEq α]

def H2 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), 10 < n → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (∀ d L : ℕ, d + L + 2 ≤ n →
      n^2 * d^(L+1) < (n - (d+1)/2)*(n-d-1)*(n-3).descFactorial L →
      ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ n - 1 + d < (F ∩ ⋃ i, B i).ncard) →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)

open Finset

variable {α : Type*} [DecidableEq α]

theorem main : H1 → H2 → OMA.R_wp_rota_s_basis_conjecture_R2.H2 := by
  intro h1 h2 M n
  by_cases h : n ≤ 10
  · exact h1 M n h
  · exact h2 M n (Nat.lt_of_not_ge h)

end OMA.R_wp_rota_s_basis_conjecture_R2_H2_R1
