import OMAReductions.R_arxiv_1810_06660_R2_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_1810_06660_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n k ℓ μ d f g : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 16 ≤ n → 6 ≤ k → 2 * k < n → 2 ≤ μ → μ < k →
    0 < d → ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2 →
    f + g = n - 1 → 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) + ((f : ℤ) - g) * d = 0 →
    G.Connected → Even n → G.lineGraph.Colorable k

def H2 : Prop :=
  ∀ (n k ℓ μ d f g : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 16 ≤ n → 6 ≤ k → 2 * k < n → 2 ≤ μ → μ < k →
    0 < d → ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2 →
    f + g = n - 1 → 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) + ((f : ℤ) - g) * d = 0 →
    G.Connected → Even n → G.lineGraph.Colorable k

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2_H2_R1.H2 := by
  intro h1 h2 n k ℓ μ d f g
  by_cases h : n ≤ 300
  · exact h1 n k ℓ μ d f g h
  · exact h2 n k ℓ μ d f g (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1810_06660_R2_H2_R1_H2_R1
