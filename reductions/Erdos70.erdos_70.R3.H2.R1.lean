import OMAReductions.R_Erdos70_erdos_70_R3

/-!
# Parity split of the Erdős Problem 70 order-type `ω·2` case

Splits `Erdos70.erdos_70.R3.H2`, the assertion
`RealCardinalRamsey3 (ω * 2) n` for every `n ≥ 2`, into even and odd blue sizes.
-/

namespace OMA.R_Erdos70_erdos_70_R3_H2_R1

open Ordinal

/-- The `ω·2` Ramsey statement for even blue sizes. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → Even n → Erdos70.RealCardinalRamsey3 (ω * 2) n

/-- The `ω·2` Ramsey statement for odd blue sizes. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 (ω * 2) n

theorem main : H1 → H2 → OMA.R_Erdos70_erdos_70_R3.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_Erdos70_erdos_70_R3_H2_R1
