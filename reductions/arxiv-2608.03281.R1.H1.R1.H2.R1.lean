import OMAReductions.R_arxiv_2608_03281_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2608_03281_R1_H1_R1_H2_R1

open OMA.S_arxiv_2608_03281

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c → a ≠ ⊥ → a < b →
    RemovesOnlyCorners a b

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c → a ≠ ⊥ → a < b →
    RemovesOnlyCorners a b

theorem main : H1 → H2 → OMA.R_arxiv_2608_03281_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2608_03281_R1_H1_R1_H2_R1
