import OMAReductions.R_oeis_a057655_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a057655_R1_H2_R1

open Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε →
    (fun n : ℕ =>
      ∑ a ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
          (Int.fract ((n : ℝ) / a) - 1 / 2) +
      ∑ b ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
        (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
          Int.fract ((n : ℝ) / (4 * b) + 1 / 4))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε →
    (fun n : ℕ =>
      ∑ a ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
          (Int.fract ((n : ℝ) / a) - 1 / 2) +
      ∑ b ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
        (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
          Int.fract ((n : ℝ) / (4 * b) + 1 / 4))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε))

theorem main : H1 → H2 → OMA.R_oeis_a057655_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a057655_R1_H2_R1
