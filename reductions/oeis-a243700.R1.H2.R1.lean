import OMAReductions.R_oeis_a243700_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a243700_R1_H2_R1

open OMA.S_oeis_a243700 Filter
open scoped Topology

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA243700 a → ∀ᶠ n : ℕ in atTop,
    (n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) ∨
    (n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA243700 a → ∀ᶠ n : ℕ in atTop,
    (n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) ∨
    (n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k)

theorem main : H1 → H2 → OMA.R_oeis_a243700_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a243700_R1_H2_R1
