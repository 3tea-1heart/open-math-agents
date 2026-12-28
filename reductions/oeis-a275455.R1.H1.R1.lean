import OMAReductions.R_oeis_a275455_R1

/-!
Split H1 by c 0 = 0 vs c 0 ≠ 0.
-/

namespace OMA.R_oeis_a275455_R1_H1_R1

open OMA.S_oeis_a275455

def H1 : Prop :=
  ∀ (c : ℕ → ℤ) (P Q : Polynomial ℤ), c 0 = 0 → (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) →
    (∀ n : ℕ, Q.eval (n : ℤ) * c (n + 1) = P.eval (n : ℤ) * c n) →
    (∃ C : ℕ, ∀ n : ℕ, |c n| ≤ (C : ℤ) ^ n) →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ Q.leadingCoeff) →
      ∃ (D : ℕ) (R : Fin (D + 1) → Polynomial (ZMod p)),
        (∃ i : Fin (D + 1), R i ≠ 0) ∧
        ∑ i : Fin (D + 1),
          (R i : PowerSeries (ZMod p)) *
            (PowerSeries.mk fun n => (c n : ZMod p)) ^ (i : ℕ) = 0

def H2 : Prop :=
  ∀ (c : ℕ → ℤ) (P Q : Polynomial ℤ), c 0 ≠ 0 → (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) →
    (∀ n : ℕ, Q.eval (n : ℤ) * c (n + 1) = P.eval (n : ℤ) * c n) →
    (∃ C : ℕ, ∀ n : ℕ, |c n| ≤ (C : ℤ) ^ n) →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ Q.leadingCoeff) →
      ∃ (D : ℕ) (R : Fin (D + 1) → Polynomial (ZMod p)),
        (∃ i : Fin (D + 1), R i ≠ 0) ∧
        ∑ i : Fin (D + 1),
          (R i : PowerSeries (ZMod p)) *
            (PowerSeries.mk fun n => (c n : ZMod p)) ^ (i : ℕ) = 0

theorem main : H1 → H2 → OMA.R_oeis_a275455_R1.H1 := by
  intro h1 h2 c P Q
  by_cases h : c 0 = 0
  · exact h1 c P Q h
  · exact h2 c P Q (h)

end OMA.R_oeis_a275455_R1_H1_R1
