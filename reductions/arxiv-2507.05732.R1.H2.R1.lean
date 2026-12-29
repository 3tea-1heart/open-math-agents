import OMAReductions.R_arxiv_2507_05732_R1

/-!
Split H2 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_arxiv_2507_05732_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ), Finite K → 2 ≤ d → 2 ≤ m → m ≤ r → r < Nat.choose (d + m) m →
    ∃ a : OMA.S_arxiv_2507_05732.Exponents d m,
      OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = r - (m - 1) ∧
      (∃ forms : Fin r → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms ∧
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard =
          OMA.S_arxiv_2507_05732.predicted a) ∧
      (∀ forms : Fin r → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms →
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤
          OMA.S_arxiv_2507_05732.predicted a)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ), ¬ Finite K → 2 ≤ d → 2 ≤ m → m ≤ r → r < Nat.choose (d + m) m →
    ∃ a : OMA.S_arxiv_2507_05732.Exponents d m,
      OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = r - (m - 1) ∧
      (∃ forms : Fin r → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms ∧
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard =
          OMA.S_arxiv_2507_05732.predicted a) ∧
      (∀ forms : Fin r → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms →
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤
          OMA.S_arxiv_2507_05732.predicted a)

theorem main : H1 → H2 → OMA.R_arxiv_2507_05732_R1.H2 := by
  intro h1 h2 K _ _ d m r
  by_cases h : Finite K
  · exact h1 K d m r h
  · exact h2 K d m r (h)

end OMA.R_arxiv_2507_05732_R1_H2_R1
