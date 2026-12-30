import OMAReductions.R_oeis_a291123_R1_H4_R1_H2_R2

/-!
Refine H1 at n = 40600.
-/

namespace OMA.R_oeis_a291123_R1_H4_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 20300 < n → n ≤ 40600 → n % 3 = 1 →
    (∀ t : ℕ, t ≤ 5 → (4*t+3).Prime →
      let m := 4*(n - 2*t*(t+1)) + 1
      ∃ q ∈ m.primeFactors, q % 4 = 3 ∧ q*(q+4) ≤ m ∧ ¬ Even (padicValNat q m)) →
    ∃ t : ℕ, 5 < t ∧ 2*t*(t+1) ≤ n ∧ (4*t+3).Prime ∧
      let m := 4*(n - 2*t*(t+1)) + 1
      ∀ q ∈ m.primeFactors, 7 ≤ q → q % 4 = 3 → q*(q+4) ≤ m → Even (padicValNat q m)

def H2 : Prop :=
  ∀ n : ℕ, 40600 < n → n % 3 = 1 →
    (∀ t : ℕ, t ≤ 5 → (4*t+3).Prime →
      let m := 4*(n - 2*t*(t+1)) + 1
      ∃ q ∈ m.primeFactors, q % 4 = 3 ∧ q*(q+4) ≤ m ∧ ¬ Even (padicValNat q m)) →
    ∃ t : ℕ, 5 < t ∧ 2*t*(t+1) ≤ n ∧ (4*t+3).Prime ∧
      let m := 4*(n - 2*t*(t+1)) + 1
      ∀ q ∈ m.primeFactors, 7 ≤ q → q % 4 = 3 → q*(q+4) ≤ m → Even (padicValNat q m)

theorem main : H1 → H2 → OMA.R_oeis_a291123_R1_H4_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 40600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a291123_R1_H4_R1_H2_R2_H1_R1
