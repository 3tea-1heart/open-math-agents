import OMAReductions.R_mo_498167_R1

/-!
Split H1 at r = 0.
-/

namespace OMA.R_mo_498167_R1_H1_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ (r s : ℚ), r ≤ 0 → 0 < r → r < s → (∀ k : ℕ, s - r ≠ k) →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) * ((n : ℝ) + s))⁻¹) (q : ℝ)

def H2 : Prop :=
  ∀ (r s : ℚ), 0 < r → 0 < r → r < s → (∀ k : ℕ, s - r ≠ k) →
    ∀ q : ℚ, ¬ HasSum (fun n : ℕ => (((n : ℝ) + r) * ((n : ℝ) + s))⁻¹) (q : ℝ)

theorem main : H1 → H2 → OMA.R_mo_498167_R1.H1 := by
  intro h1 h2 r s
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r s hle
  · exact h2 r s hgt

end OMA.R_mo_498167_R1_H1_R1
