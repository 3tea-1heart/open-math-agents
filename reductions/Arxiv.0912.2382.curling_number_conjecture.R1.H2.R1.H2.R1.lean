import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1

/-!
Split H2 at L.length = 10.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1_H2_R1

open Arxiv.«0912.2382»

def H1 : Prop :=
  ∀ L : List ℤ, L.length ≤ 10 → L ≠ [] → (∀ n, (k (S L n) : ℤ) ∈ S L n) →
    (∀ n, 2 ≤ k (S L n)) → ∃ w : ℕ, ∀ n, 4 ≤ k (S L n) →
      ∃ Y : List ℤ, Y ≠ [] ∧ k (S L n) * Y.length ≤ w ∧
        (List.replicate (k (S L n)) Y).flatten <:+ S L n

def H2 : Prop :=
  ∀ L : List ℤ, 10 < L.length → L ≠ [] → (∀ n, (k (S L n) : ℤ) ∈ S L n) →
    (∀ n, 2 ≤ k (S L n)) → ∃ w : ℕ, ∀ n, 4 ≤ k (S L n) →
      ∃ Y : List ℤ, Y ≠ [] ∧ k (S L n) * Y.length ≤ w ∧
        (List.replicate (k (S L n)) Y).flatten <:+ S L n

theorem main : H1 → H2 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 L
  by_cases h : L.length ≤ 10
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1_H2_R1
