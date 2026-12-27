import OMAReductions.R_Green74_green_74_variants_large_R1

/-!
Split H2 at d = 595.
-/

namespace OMA.R_Green74_green_74_variants_large_R1_H2_R1

open Finset Filter Green74

def H1 : Prop :=
  ∀ d : ℕ, 295 ≤ d → d ≤ 595 → (∀ᶠ N : ℕ in atTop, N ^ (d - 100) ≤ maxNoFiveCoplanar d N) →
    ∃ m > d, ∀ᶠ N : ℕ in atTop, N ^ (m - 100) ≤ maxNoFiveCoplanar m N

def H2 : Prop :=
  ∀ d : ℕ, 595 < d → (∀ᶠ N : ℕ in atTop, N ^ (d - 100) ≤ maxNoFiveCoplanar d N) →
    ∃ m > d, ∀ᶠ N : ℕ in atTop, N ^ (m - 100) ≤ maxNoFiveCoplanar m N

theorem main : H1 → H2 → OMA.R_Green74_green_74_variants_large_R1.H2 := by
  intro h1 h2 d hn
  by_cases h : d ≤ 595
  · exact h1 d hn h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Green74_green_74_variants_large_R1_H2_R1
