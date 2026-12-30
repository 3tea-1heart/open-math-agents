import OMAReductions.R_arxiv_2408_10447_R1

/-!
Split H2 at upper = 0.
-/

namespace OMA.R_arxiv_2408_10447_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ upper : ℝ, upper ≤ 0 → 1 < upper → upper < Real.exp 1 → upper * (1 - Real.log upper) = 1 / 2 →
    ∀ x : ℝ, Real.exp 1 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊)

def H2 : Prop :=
  ∀ upper : ℝ, 0 < upper → 1 < upper → upper < Real.exp 1 → upper * (1 - Real.log upper) = 1 / 2 →
    ∀ x : ℝ, Real.exp 1 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊upper * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (upper * Real.log x - (⌊upper * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊upper * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊upper * Real.log x⌋₊)

theorem main : H1 → H2 → OMA.R_arxiv_2408_10447_R1.H2 := by
  intro h1 h2 upper
  rcases le_or_gt upper 0 with hle | hgt
  · exact h1 upper hle
  · exact h2 upper hgt

end OMA.R_arxiv_2408_10447_R1_H2_R1
