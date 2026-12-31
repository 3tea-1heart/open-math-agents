import OMAReductions.R_mo_357848_R1
import Mathlib

open OMA.S_mo_357848 (Rep)

/-! Split at the least admissible value. -/

namespace OMA.R_mo_357848_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 2 → p = 5 → (Rep 1 6 p ↔ Rep 2 3 p)
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 2 → p ≠ 5 → (Rep 1 6 p ↔ Rep 2 3 p)
theorem main : H1 → H2 → OMA.R_mo_357848_R1.H2 := by
  intro hA hB p
  intro h1
  intro h2
  intro h3
  by_cases h : p = 5
  · exact hA p h1 h2 h3 h
  · exact hB p h1 h2 h3 h
end OMA.R_mo_357848_R1_H2_R1
