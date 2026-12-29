import OMAReductions.R_mo_398280_R1

/-!
Split H2 at N = 303.
-/

namespace OMA.R_mo_398280_R1_H2_R1

open OMA.S_mo_398280 (level eis degreeProducts)

def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → N ≤ 303 → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

def H2 : Prop :=
  ∀ N : ℕ, 303 < N → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

theorem main : H1 → H2 → OMA.R_mo_398280_R1.H2 := by
  intro h1 h2 N hn
  by_cases h : N ≤ 303
  · exact h1 N hn h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_mo_398280_R1_H2_R1
