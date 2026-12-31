import OMAReductions.R_Erdos423_erdos_423_R1_H3_R2

/-!
Split H1 at seq 0 = 300.
-/

namespace OMA.R_Erdos423_erdos_423_R1_H3_R2_H1_R1

open Finset Filter Topology Erdos423
open Classical

def H1 : Prop :=
  ∀ seq : ℕ → ℕ, seq 0 ≤ 300 → IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 2 ∈ Set.range (fun idx : ℕ => seq (idx + 1)) then 0 else 1) ≤ 2 ^ level

def H2 : Prop :=
  ∀ seq : ℕ → ℕ, 300 < seq 0 → IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 2 ∈ Set.range (fun idx : ℕ => seq (idx + 1)) then 0 else 1) ≤ 2 ^ level

theorem main : H1 → H2 → OMA.R_Erdos423_erdos_423_R1_H3_R2.H1 := by
  intro h1 h2 seq
  by_cases h : seq 0 ≤ 300
  · exact h1 seq h
  · exact h2 seq (Nat.lt_of_not_ge h)

end OMA.R_Erdos423_erdos_423_R1_H3_R2_H1_R1
