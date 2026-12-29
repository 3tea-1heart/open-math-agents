import OMAReductions.R_oeis_a036845_R1

/-!
Split H1 at g 0 = 300.
-/

namespace OMA.R_oeis_a036845_R1_H1_R1

open OMA.S_oeis_a036845 Filter Finset

def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 ≤ 300 → Function.Injective g → (∀ k, 0<g k ∧ Even (g k)) →
    (∀ k, Nat.totient (sigma (g (k+1)))=g k) →
    ∃ N : ℕ, ∀ k≥N, g k<g (k+1)

def H2 : Prop :=
  ∀ g : ℕ → ℕ, 300 < g 0 → Function.Injective g → (∀ k, 0<g k ∧ Even (g k)) →
    (∀ k, Nat.totient (sigma (g (k+1)))=g k) →
    ∃ N : ℕ, ∀ k≥N, g k<g (k+1)

theorem main : H1 → H2 → OMA.R_oeis_a036845_R1.H1 := by
  intro h1 h2 g
  by_cases h : g 0 ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_oeis_a036845_R1_H1_R1
