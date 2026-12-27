import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

/-!
Split H4 at Fintype.card K = 10.
-/

namespace OMA.R_arxiv_1804_09847_R1_H2_R1_H4_R1

open OMA.S_arxiv_1804_09847 Polynomial
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K ≤ 10 → Fintype.card K % 4 = 1 →
    (∃ A : ℝ, ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k) →
    (∃ B : ℝ, ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M) →
    (∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A) →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      L1 D ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * (logPlusLogLog K n - C)⁻¹

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], 10 < Fintype.card K → Fintype.card K % 4 = 1 →
    (∃ A : ℝ, ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k) →
    (∃ B : ℝ, ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M) →
    (∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A) →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      L1 D ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * (logPlusLogLog K n - C)⁻¹

theorem main : H1 → H2 → OMA.R_arxiv_1804_09847_R1_H2_R1.H4 := by
  intro h1 h2 K _ _
  by_cases h : Fintype.card K ≤ 10
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1804_09847_R1_H2_R1_H4_R1
