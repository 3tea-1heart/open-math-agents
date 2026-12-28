import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R3

namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1

open Finset EuclidNumbers

/-- Arbitrarily large splits with even lower bound `L`. -/
def H1 : Prop :=
  ∀ L : ℕ, Even L → ∃ n k : ℕ, L ≤ n ∧ k ≤ n ∧
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G ∧ G < F ^ 2 ∧
    ∀ i < k, ∃ x : ZMod (Euclid n), x ^ Nat.nth Nat.Prime i = 1 ∧ IsUnit (x - 1)

/-- Arbitrarily large splits with odd lower bound `L`. -/
def H2 : Prop :=
  ∀ L : ℕ, Odd L → ∃ n k : ℕ, L ≤ n ∧ k ≤ n ∧
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G ∧ G < F ^ 2 ∧
    ∀ i < k, ∃ x : ZMod (Euclid n), x ^ Nat.nth Nat.Prime i = 1 ∧ IsUnit (x - 1)

theorem main : H1 → H2 →
    OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3.H1 := by
  intro h1 h2 L
  rcases Nat.even_or_odd L with he | ho
  · exact h1 L he
  · exact h2 L ho

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1
