import OMAReductions.R_mo_393113_R1

/-!
Split H2 at s 0 = 300.
-/

namespace OMA.R_mo_393113_R1_H2_R1

open Finset OMA.S_mo_393113

def H1 : Prop :=
  ∀ s : ℕ → ℕ, s 0 ≤ 300 → IsKolakoski s →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      ∑ j ∈ Finset.range m, s (2 * j) ≤ ∑ j ∈ Finset.range m, s (2 * j + 1)

def H2 : Prop :=
  ∀ s : ℕ → ℕ, 300 < s 0 → IsKolakoski s →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      ∑ j ∈ Finset.range m, s (2 * j) ≤ ∑ j ∈ Finset.range m, s (2 * j + 1)

theorem main : H1 → H2 → OMA.R_mo_393113_R1.H2 := by
  intro h1 h2 s
  by_cases h : s 0 ≤ 300
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_mo_393113_R1_H2_R1
