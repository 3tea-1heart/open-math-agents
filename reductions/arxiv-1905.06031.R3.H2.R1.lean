import OMAReductions.R_arxiv_1905_06031_R3

/-!
Split H2 at k = 304.
-/

namespace OMA.R_arxiv_1905_06031_R3_H2_R1

open OMA.S_arxiv_1905_06031 Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < 2 ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2 - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*2/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < 2 ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2 - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*2/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

theorem main : H1 → H2 → OMA.R_arxiv_1905_06031_R3.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 304
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1905_06031_R3_H2_R1
