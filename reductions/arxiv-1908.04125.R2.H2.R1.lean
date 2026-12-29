import OMAReductions.R_arxiv_1908_04125_R2

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_arxiv_1908_04125_R2_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → ¬ IsSolvable G →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → ¬ IsSolvable G →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

theorem main : H1 → H2 → OMA.R_arxiv_1908_04125_R2.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1908_04125_R2_H2_R1
