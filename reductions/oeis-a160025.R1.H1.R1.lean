import OMAReductions.R_oeis_a160025_R1

/-!
Split H1 by fs.card ≤ 2 vs 2 < fs.card.
-/

namespace OMA.R_oeis_a160025_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.card ≤ 2 → (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬(p : ℤ) ∣ f.eval (n : ℤ)) →
      Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), 2 < fs.card → (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬(p : ℤ) ∣ f.eval (n : ℤ)) →
      Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

theorem main : H1 → H2 → OMA.R_oeis_a160025_R1.H1 := by
  intro h1 h2 fs
  by_cases h : fs.card ≤ 2
  · exact h1 fs h
  · exact h2 fs (Nat.lt_of_not_ge h)

end OMA.R_oeis_a160025_R1_H1_R1
