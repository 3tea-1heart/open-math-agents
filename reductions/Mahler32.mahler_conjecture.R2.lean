import FormalConjectures.Wikipedia.Mahler32

/-!
# Flatto–Lagarias–Pollington Oscillation Threshold Reduction (`Ω(3/2) > 1/2`) for Mahler's `3/2` Conjecture (`R1`)

Reduces Mahler's `3/2` conjecture (`Mahler32.mahler_conjecture`) to:
- `H1`: the strict oscillation lower bound `1 / 2 < Ω (3 / 2)`,
- `H2`: every Z-number forces `Ω (3 / 2) ≤ 1 / 2`.
-/

open Mahler32

namespace OMA.R_Mahler32_mahler_conjecture_R2

/-- Strict Mahler oscillation bound `1 / 2 < Ω (3 / 2)`. -/
def H1 : Prop :=
  (1 / 2 : ℝ) < Ω (3 / 2)

/-- Every Z-number witnesses `Ω (3 / 2) ≤ 1 / 2`. -/
def H2 : Prop :=
  ∀ x : ℝ, IsZNumber x → Ω (3 / 2) ≤ (1 / 2 : ℝ)

theorem main : H1 → H2 → type_of% @Mahler32.mahler_conjecture := by
  intro h1 h2 x hx
  dsimp only [H1, H2] at h1 h2
  linarith [h2 x hx]

end OMA.R_Mahler32_mahler_conjecture_R2
