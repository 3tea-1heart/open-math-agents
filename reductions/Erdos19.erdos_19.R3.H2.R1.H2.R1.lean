import OMAReductions.R_Erdos19_erdos_19_R3_H2_R1

/-!
# Split of `Erdos19.erdos_19.R3.H2.R1.H2` (`11 ≤ n ≤ 12`) into `n = 11` and `n = 12`

The two orders are separated because the certificate search for the
Hindman dual branching framework (as used in the merged `n = 10` proof)
must be run independently for each: `2^11 = 2048` rows for `n = 11`
versus `2^12 = 4096` rows for `n = 12`, with different score bounds and
different branching trees.
-/

open Erdos19

namespace OMA.R_Erdos19_erdos_19_R3_H2_R1_H2_R1

/-- The `n = 11` case of Erdős–Faber–Lovász. -/
def H1 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n = 11 → C.graph.chromaticNumber = n

/-- The `n = 12` case of Erdős–Faber–Lovász. -/
def H2 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n = 12 → C.graph.chromaticNumber = n

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R3_H2_R1.H2 := by
  intro h11 h12 V n C h11le h12le
  interval_cases n
  · exact h11 V 11 C rfl
  · exact h12 V 12 C rfl

end OMA.R_Erdos19_erdos_19_R3_H2_R1_H2_R1
