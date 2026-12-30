import OMAReductions.R_mo_301662_R1_H1_R1

/-!
Refine H2 at d = 600.
-/

namespace OMA.R_mo_301662_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ d v : ℕ, 300 < d → d ≤ 600 → 2 ≤ d → 2 ≤ v →
    Nat.primeCounting ((d * v) ^ 2) ≠ Nat.primeCounting (d ^ 2) * v ^ 2

def H2 : Prop :=
  ∀ d v : ℕ, 600 < d → 2 ≤ d → 2 ≤ v →
    Nat.primeCounting ((d * v) ^ 2) ≠ Nat.primeCounting (d ^ 2) * v ^ 2

theorem main : H1 → H2 → OMA.R_mo_301662_R1_H1_R1.H2 := by
  intro h1 h2 d v hlo
  by_cases h : d ≤ 600
  · exact h1 d v hlo h
  · exact h2 d v (Nat.lt_of_not_ge h)

end OMA.R_mo_301662_R1_H1_R1_H2_R1
