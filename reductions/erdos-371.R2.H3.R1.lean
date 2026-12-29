import OMAReductions.R_erdos_371_R2

/-!
Split H3 at a = 0.
-/

namespace OMA.R_erdos_371_R2_H3_R1

open Filter Topology

def H1 : Prop :=
  ∀ a b : ℝ, a ≤ 0 → 0 < a → a < 1 → 0 < b → b < 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 1 N).filter (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∧
          (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N ≤
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a)).card : ℝ) / N) *
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N) + ε

def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < a → a < 1 → 0 < b → b < 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 1 N).filter (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∧
          (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N ≤
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a)).card : ℝ) / N) *
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N) + ε

theorem main : H1 → H2 → OMA.R_erdos_371_R2.H3 := by
  intro h1 h2 a b
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b hle
  · exact h2 a b hgt

end OMA.R_erdos_371_R2_H3_R1
