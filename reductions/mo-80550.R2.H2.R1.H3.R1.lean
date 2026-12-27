import OMAReductions.R_mo_80550_R2_H2_R1

/-!
Split H3 at Y = 5300.
-/

namespace OMA.R_mo_80550_R2_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ Y : ℕ, 5000 ≤ Y → Y ≤ 5300 → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476

/- Common arithmetic identities for consecutive products. -/

def H2 : Prop :=
  ∀ Y : ℕ, 5300 < Y → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476

/- Common arithmetic identities for consecutive products. -/

theorem main : H1 → H2 → OMA.R_mo_80550_R2_H2_R1.H3 := by
  intro h1 h2 Y hn
  by_cases h : Y ≤ 5300
  · exact h1 Y hn h
  · exact h2 Y (Nat.lt_of_not_ge h)

end OMA.R_mo_80550_R2_H2_R1_H3_R1
