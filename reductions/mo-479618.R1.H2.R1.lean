import OMAReductions.R_mo_479618_R1

/-!
Split H2 at p = 0.
-/

namespace OMA.R_mo_479618_R1_H2_R1

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479618
open scoped BigOperators

def H1 : Prop :=
  ∀ p : ℝ, p ≤ 0 → 0 < p → p < (29 : ℝ) / 125 →
    Tendsto (fun n : ℕ =>
      (∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
          ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)) / ((n : ℝ) + 1))
      atTop atTop

def H2 : Prop :=
  ∀ p : ℝ, 0 < p → 0 < p → p < (29 : ℝ) / 125 →
    Tendsto (fun n : ℕ =>
      (∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
          ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)) / ((n : ℝ) + 1))
      atTop atTop

theorem main : H1 → H2 → OMA.R_mo_479618_R1.H2 := by
  intro h1 h2 p
  rcases le_or_gt p 0 with hle | hgt
  · exact h1 p hle
  · exact h2 p hgt

end OMA.R_mo_479618_R1_H2_R1
