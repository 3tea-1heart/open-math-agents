import OMAReductions.R_Erdos70_erdos_70_R2

namespace OMA.R_Erdos70_erdos_70_R2_H2_R1

open Ordinal Cardinal

/-- Ordinal case for even blue size `n`. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 + 1 < β →
    β.card ≤ Cardinal.aleph0 → 4 ≤ n → Even n →
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

/-- Ordinal case for odd blue size `n`. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), Ordinal.omega0 * 2 + 1 < β →
    β.card ≤ Cardinal.aleph0 → 4 ≤ n → Odd n →
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

theorem main : H1 → H2 → OMA.R_Erdos70_erdos_70_R2.H2 := by
  intro h1 h2 β n hβ hcard h4
  rcases Nat.even_or_odd n with he | ho
  · exact h1 β n hβ hcard h4 he
  · exact h2 β n hβ hcard h4 ho

end OMA.R_Erdos70_erdos_70_R2_H2_R1
