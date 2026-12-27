import OMAReductions.R_arxiv_2501_02639_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2501_02639_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → 3 ≤ n → ∀ (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ),
    OMA.S_arxiv_2501_02639.IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), OMA.S_arxiv_2501_02639.IsHessenberg h →
      (∃ a : Fin n, (a.val = 0 ∧ (h a).val + 3 ≤ n) ∨ (a.val = 1 ∧ (h a).val + 2 ≤ n)) →
      Module.Flat ℂ[X]
        (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸
          OMA.S_arxiv_2501_02639.saturation
            (OMA.S_arxiv_2501_02639.hessIdeal (OMA.S_arxiv_2501_02639.sheetLine n μ c) h))

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → 3 ≤ n → ∀ (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ),
    OMA.S_arxiv_2501_02639.IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), OMA.S_arxiv_2501_02639.IsHessenberg h →
      (∃ a : Fin n, (a.val = 0 ∧ (h a).val + 3 ≤ n) ∨ (a.val = 1 ∧ (h a).val + 2 ≤ n)) →
      Module.Flat ℂ[X]
        (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸
          OMA.S_arxiv_2501_02639.saturation
            (OMA.S_arxiv_2501_02639.hessIdeal (OMA.S_arxiv_2501_02639.sheetLine n μ c) h))

theorem main : H1 → H2 → OMA.R_arxiv_2501_02639_R1.H2 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2501_02639_R1_H2_R1
