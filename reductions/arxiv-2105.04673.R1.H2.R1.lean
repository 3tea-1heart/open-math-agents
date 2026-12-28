import OMAReductions.R_arxiv_2105_04673_R1

/-!
Split H2 at p.length = 10.
-/

namespace OMA.R_arxiv_2105_04673_R1_H2_R1

def H1 : Prop :=
  ∀ p : List ℕ, p.length ≤ 10 → p ≠ [] → OMA.S_arxiv_2105_04673.IsDoubled p →
    OMA.S_arxiv_2105_04673.SquareFree p → 3 ≤ p.dedup.length →
    ¬ (∃ s t u v : List ℕ, p = s ++ u ++ v ++ u ++ t ∧
        9 ≤ u.length ∧ v.length < u.length ∧ ∀ x : ℕ, v.count x ≤ u.count x) →
    ¬ (∃ s t : List ℕ, ∃ a b c : ℕ, p = s ++ [a, b, c, b, a, b, c] ++ t) →
    ∃ w : ℕ → Fin 2, OMA.S_arxiv_2105_04673.Avoids w p

def H2 : Prop :=
  ∀ p : List ℕ, 10 < p.length → p ≠ [] → OMA.S_arxiv_2105_04673.IsDoubled p →
    OMA.S_arxiv_2105_04673.SquareFree p → 3 ≤ p.dedup.length →
    ¬ (∃ s t u v : List ℕ, p = s ++ u ++ v ++ u ++ t ∧
        9 ≤ u.length ∧ v.length < u.length ∧ ∀ x : ℕ, v.count x ≤ u.count x) →
    ¬ (∃ s t : List ℕ, ∃ a b c : ℕ, p = s ++ [a, b, c, b, a, b, c] ++ t) →
    ∃ w : ℕ → Fin 2, OMA.S_arxiv_2105_04673.Avoids w p

theorem main : H1 → H2 → OMA.R_arxiv_2105_04673_R1.H2 := by
  intro h1 h2 p
  by_cases h : p.length ≤ 10
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2105_04673_R1_H2_R1
