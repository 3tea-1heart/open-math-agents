import OMAReductions.R_arxiv_2405_09134_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2405_09134_R1_H2_R1

open scoped BigOperators
open OMA.S_arxiv_2405_09134

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (r : ℝ), 3 ≤ n → (n : ℝ) ≤ r →
    @ContractibleSpace (Realization n r) (weakTopology n r)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (r : ℝ), 3 ≤ n → (n : ℝ) ≤ r →
    @ContractibleSpace (Realization n r) (weakTopology n r)

theorem main : H1 → H2 → OMA.R_arxiv_2405_09134_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2405_09134_R1_H2_R1
