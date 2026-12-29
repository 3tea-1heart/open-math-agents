import OMAReductions.R_mo_60684_R1_H2_R1

/-!
Split H2 by w 0 = 0 vs w 0 ≠ 0.
-/

namespace OMA.R_mo_60684_R1_H2_R1_H2_R1

open Finset Filter
open Polynomial

def H1 : Prop :=
  ∀ (w : ℕ → ℤ) (t : ℕ), w 0 = 0 → 2 < t → Function.Periodic w t → (∃ i, w i ≠ 0) →
    ¬ (∀ i, Odd (w i)) → ∀ s : ℕ, 2 ≤ s → (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) ≠ 0 → ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2^D ∧
        ∀ p : ℕ, p.Prime → t < p → (∃ j ∈ Ioc 0 s, w (p*j) ≠ 0) →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 →
          ∀ n : ℕ, n ≤ 2^D → n/p = s →
            p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V

def H2 : Prop :=
  ∀ (w : ℕ → ℤ) (t : ℕ), w 0 ≠ 0 → 2 < t → Function.Periodic w t → (∃ i, w i ≠ 0) →
    ¬ (∀ i, Odd (w i)) → ∀ s : ℕ, 2 ≤ s → (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) ≠ 0 → ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2^D ∧
        ∀ p : ℕ, p.Prime → t < p → (∃ j ∈ Ioc 0 s, w (p*j) ≠ 0) →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 →
          ∀ n : ℕ, n ≤ 2^D → n/p = s →
            p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V

theorem main : H1 → H2 → OMA.R_mo_60684_R1_H2_R1.H2 := by
  intro h1 h2 w t
  by_cases h : w 0 = 0
  · exact h1 w t h
  · exact h2 w t (h)

end OMA.R_mo_60684_R1_H2_R1_H2_R1
