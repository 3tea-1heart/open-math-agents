import OMAReductions.R_oeis_a352627_R2

/-!
Split H3 at n = 1000300.
-/

namespace OMA.R_oeis_a352627_R2_H3_R1

open Nat

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1000300 → n % 4 = 3 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

open Nat

def H2 : Prop :=
  ∀ n : ℕ, 1000300 < n → n % 4 = 3 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

open Nat

theorem main : H1 → H2 → OMA.R_oeis_a352627_R2.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352627_R2_H3_R1
