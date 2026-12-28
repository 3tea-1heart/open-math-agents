import OMAReductions.R_Erdos70_erdos_70_R3

namespace OMA.R_Erdos70_erdos_70_R3_H3_R1

open Ordinal Cardinal

/-- Real-line Ramsey case for even blue size `n`. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}), β.card ≤ Cardinal.aleph0 → Ordinal.omega0 * 2 < β →
    ∀ (n : ℕ), 4 ≤ n → Even n → Erdos70.RealCardinalRamsey3 β n

/-- Real-line Ramsey case for odd blue size `n`. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}), β.card ≤ Cardinal.aleph0 → Ordinal.omega0 * 2 < β →
    ∀ (n : ℕ), 4 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 β n

theorem main : H1 → H2 → OMA.R_Erdos70_erdos_70_R3.H3 := by
  intro h1 h2 β hβ hω n h4
  rcases Nat.even_or_odd n with he | ho
  · exact h1 β hβ hω n h4 he
  · exact h2 β hβ hω n h4 ho

end OMA.R_Erdos70_erdos_70_R3_H3_R1
