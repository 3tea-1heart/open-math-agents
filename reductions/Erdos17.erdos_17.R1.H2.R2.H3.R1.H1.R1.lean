import OMAReductions.R_Erdos17_erdos_17_R1_H2_R2_H3_R1

/-!
Refine H1 at m = 16386.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H2_R2_H3_R1_H1_R1

open Finset
open Classical in
open Classical in
open Filter
open scoped Topology

def H1 : Prop :=
  ∀ m : ℕ, 8193 < m → m ≤ 16386 → Odd m → ¬ m.Prime →
    (∃ x : ℕ, (m - 2*x^2).Prime) ∨ ∃ x : ℕ, (m - (48+2*x^2)).Prime

def H2 : Prop :=
  ∀ m : ℕ, 16386 < m → Odd m → ¬ m.Prime →
    (∃ x : ℕ, (m - 2*x^2).Prime) ∨ ∃ x : ℕ, (m - (48+2*x^2)).Prime

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 16386
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos17_erdos_17_R1_H2_R2_H3_R1_H1_R1
