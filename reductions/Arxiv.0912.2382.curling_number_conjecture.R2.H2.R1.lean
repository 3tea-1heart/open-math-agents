import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R2

/-!
Split H2 at L.length = 10.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H2_R1

open Arxiv.«0912.2382»

def H1 : Prop :=
  ∀ L : List ℤ, L.length ≤ 10 → L ≠ [] → (∀ m, k (S L m) ≠ 1) →
    ∃ N : ℕ, ∀ m ≥ N, k (S L m) ≤ 3

def H2 : Prop :=
  ∀ L : List ℤ, 10 < L.length → L ≠ [] → (∀ m, k (S L m) ≠ 1) →
    ∃ N : ℕ, ∀ m ≥ N, k (S L m) ≤ 3

theorem main : H1 → H2 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2.H2 := by
  intro h1 h2 L
  by_cases h : L.length ≤ 10
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H2_R1
