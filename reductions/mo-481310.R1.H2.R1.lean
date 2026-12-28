import OMAReductions.R_mo_481310_R1

/-!
Split H2 at m = 50300.
-/

namespace OMA.R_mo_481310_R1_H2_R1

open Finset
open OMA.S_mo_481310 (Eligible)

def H1 : Prop :=
  ∀ m : ℕ, 50000 < m → m ≤ 50300 → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Z E Q : Finset ℕ,
    26000 * Z.card ≤ N → E.card ≤ m → 10000000 * Nat.log 2 N * Q.card ≤ N →
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 (N/30000), x ∉ Z ∧ y ∉ E ∧
      (y*x+1).Prime ∧ 3*N < 2*(y*x+1) ∧ y*x+1 ∉ Q ∧
      (m*y+1).Prime ∧ 3*N < 2*(m*y+1) ∧ m*y+1 ∉ Q

def H2 : Prop :=
  ∀ m : ℕ, 50300 < m → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Z E Q : Finset ℕ,
    26000 * Z.card ≤ N → E.card ≤ m → 10000000 * Nat.log 2 N * Q.card ≤ N →
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 (N/30000), x ∉ Z ∧ y ∉ E ∧
      (y*x+1).Prime ∧ 3*N < 2*(y*x+1) ∧ y*x+1 ∉ Q ∧
      (m*y+1).Prime ∧ 3*N < 2*(m*y+1) ∧ m*y+1 ∉ Q

theorem main : H1 → H2 → OMA.R_mo_481310_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 50300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_481310_R1_H2_R1
