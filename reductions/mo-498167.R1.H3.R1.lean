import OMAReductions.R_mo_498167_R1

/-!
Split H3 at r = 0.
-/

namespace OMA.R_mo_498167_R1_H3_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ (r d : ℚ), r ≤ 0 → 0 < r → 0 < d → d < r ^ 2 → (∀ t : ℚ, t ^ 2 ≠ d) →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2 - d)⁻¹) (q : ℝ)

def H2 : Prop :=
  ∀ (r d : ℚ), 0 < r → 0 < r → 0 < d → d < r ^ 2 → (∀ t : ℚ, t ^ 2 ≠ d) →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) ^ 2 - d)⁻¹) (q : ℝ)

theorem main : H1 → H2 → OMA.R_mo_498167_R1.H3 := by
  intro h1 h2 r d
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r d hle
  · exact h2 r d hgt

end OMA.R_mo_498167_R1_H3_R1
