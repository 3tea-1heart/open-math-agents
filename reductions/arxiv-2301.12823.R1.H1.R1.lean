import OMAReductions.R_arxiv_2301_12823_R1

/-!
Split H1 at A = 0.
-/

namespace OMA.R_arxiv_2301_12823_R1_H1_R1

open scoped BigOperators Topology Polynomial

def H1 : Prop :=
  ∀ A B : ℤ, A ≤ 0 → OMA.S_arxiv_2301_12823.discriminant A B ≠ 0 →
    OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants →
    ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B k))) / (K : ℝ))
        Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ A B : ℤ, 0 < A → OMA.S_arxiv_2301_12823.discriminant A B ≠ 0 →
    OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants →
    ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B k))) / (K : ℝ))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_arxiv_2301_12823_R1.H1 := by
  intro h1 h2 A B
  rcases le_or_gt A 0 with hle | hgt
  · exact h1 A B hle
  · exact h2 A B hgt

end OMA.R_arxiv_2301_12823_R1_H1_R1
