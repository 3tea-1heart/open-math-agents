import OMAReductions.R_arxiv_2008_00573_R1

/-!
Split H1 at e = 300.
-/

namespace OMA.R_arxiv_2008_00573_R1_H1_R1

open OMA.S_arxiv_2008_00573

def H1 : Prop :=
  ∀ (e n m : ℕ), e ≤ 300 → 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∃ M : FlagMap e, HasDegrees M d t

def H2 : Prop :=
  ∀ (e n m : ℕ), 300 < e → 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∃ M : FlagMap e, HasDegrees M d t

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1.H1 := by
  intro h1 h2 e n m
  by_cases h : e ≤ 300
  · exact h1 e n m h
  · exact h2 e n m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2008_00573_R1_H1_R1
