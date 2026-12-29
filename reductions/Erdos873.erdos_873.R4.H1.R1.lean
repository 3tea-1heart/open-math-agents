import OMAReductions.R_Erdos873_erdos_873_R4

/-!
Split H1 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_Erdos873_erdos_873_R4_H1_R1

open Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (ε : ℝ), a 1 ≤ 1 → 0 < ε → 0 < a 0 → StrictMono a →
    (∀ D : ℕ, ∃ t : ℕ, a t + D < a (t + 1)) →
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (ε : ℝ), 1 < a 1 → 0 < ε → 0 < a 0 → StrictMono a →
    (∀ D : ℕ, ∃ t : ℕ, a t + D < a (t + 1)) →
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R4.H1 := by
  intro h1 h2 a ε
  by_cases h : a 1 ≤ 1
  · exact h1 a ε h
  · exact h2 a ε (Nat.lt_of_not_ge h)

end OMA.R_Erdos873_erdos_873_R4_H1_R1
