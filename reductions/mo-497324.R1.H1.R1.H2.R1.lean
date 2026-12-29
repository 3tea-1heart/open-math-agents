import OMAReductions.R_mo_497324_R1_H1_R1

/-!
Split H2 at P = 300.
-/

namespace OMA.R_mo_497324_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ P : ℕ, 0 < P → P ≤ 300 → ∃ n : ℕ, 0 < n ∧
    Nat.gcd (2^n-1) (3^(n+1)-1) ≠ Nat.gcd (2^(n+P)-1) (3^(n+P+1)-1)

def H2 : Prop :=
  ∀ P : ℕ, 300 < P → ∃ n : ℕ, 0 < n ∧
    Nat.gcd (2^n-1) (3^(n+1)-1) ≠ Nat.gcd (2^(n+P)-1) (3^(n+P+1)-1)

theorem main : H1 → H2 → OMA.R_mo_497324_R1_H1_R1.H2 := by
  intro h1 h2 P hn
  by_cases h : P ≤ 300
  · exact h1 P hn h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_mo_497324_R1_H1_R1_H2_R1
