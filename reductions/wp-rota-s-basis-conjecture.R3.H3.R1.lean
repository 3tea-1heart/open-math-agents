import OMAReductions.R_wp_rota_s_basis_conjecture_R3

/-!
Split H3 by n ≤ 10 vs 10 < n.
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R3_H3_R1

def H1 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), n ≤ 10 → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (n < 10000 ∨ ∃ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n ∧ n^2 < 1000*T.ncard) →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)

def H2 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), 10 < n → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (n < 10000 ∨ ∃ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n ∧ n^2 < 1000*T.ncard) →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)

theorem main : H1 → H2 → OMA.R_wp_rota_s_basis_conjecture_R3.H3 := by
  intro h1 h2 M n
  by_cases h : n ≤ 10
  · exact h1 M n h
  · exact h2 M n (Nat.lt_of_not_ge h)

end OMA.R_wp_rota_s_basis_conjecture_R3_H3_R1
