import OMAReductions.R_arxiv_2412_16150_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_arxiv_2412_16150_R1_H1_R1

open OMA.S_arxiv_2412_16150

def H1 : Prop :=
  ∀ (r s : ℕ), r ≤ 300 → 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ → ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

def H2 : Prop :=
  ∀ (r s : ℕ), 300 < r → 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ → ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

theorem main : H1 → H2 → OMA.R_arxiv_2412_16150_R1.H1 := by
  intro h1 h2 r s
  by_cases h : r ≤ 300
  · exact h1 r s h
  · exact h2 r s (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2412_16150_R1_H1_R1
