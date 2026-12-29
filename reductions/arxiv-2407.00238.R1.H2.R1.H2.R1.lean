import OMAReductions.R_arxiv_2407_00238_R1_H2_R1

/-!
Split H2 at a.length = 10.
-/

namespace OMA.R_arxiv_2407_00238_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a : List ℕ, a.length ≤ 10 → (∀ k ∈ a, 2 ≤ k) →
    OMA.S_arxiv_2407_00238.AllBraidIndex
      (OMA.S_arxiv_2407_00238.mirrorStrips (OMA.S_arxiv_2407_00238.exceptionalFamily a))
      (1 + (a ++ [2, 1]).sum)

def H2 : Prop :=
  ∀ a : List ℕ, 10 < a.length → (∀ k ∈ a, 2 ≤ k) →
    OMA.S_arxiv_2407_00238.AllBraidIndex
      (OMA.S_arxiv_2407_00238.mirrorStrips (OMA.S_arxiv_2407_00238.exceptionalFamily a))
      (1 + (a ++ [2, 1]).sum)

theorem main : H1 → H2 → OMA.R_arxiv_2407_00238_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a.length ≤ 10
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2407_00238_R1_H2_R1_H2_R1
