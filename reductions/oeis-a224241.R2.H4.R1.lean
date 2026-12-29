import OMAReductions.R_oeis_a224241_R2

/-!
Split H4 at N = 300.
-/

namespace OMA.R_oeis_a224241_R2_H4_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ k : ℕ, N < k ∧ ∃ x y : ℕ, k^2 ^^^ (k+1)^2 = x^2 ∧ k^2 ^^^ (k+2)^2 = y^2 ∧
      ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k=B*q →
        B^3 ≤ x^2 ∧ B^3 < 4*(k+1) ∧ ∃ a b : ℤ, (x:ℤ)^2 = (1+B*a)^2 ∧ (y:ℤ)^2 = (2+B*b)^2 ∧
      (∃ d : ℤ, 4*(b-a) = B*(2*d+1)) ∧ ∃ t : ℤ, a+b=2*(2*t+1)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ k : ℕ, N < k ∧ ∃ x y : ℕ, k^2 ^^^ (k+1)^2 = x^2 ∧ k^2 ^^^ (k+2)^2 = y^2 ∧
      ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k=B*q →
        B^3 ≤ x^2 ∧ B^3 < 4*(k+1) ∧ ∃ a b : ℤ, (x:ℤ)^2 = (1+B*a)^2 ∧ (y:ℤ)^2 = (2+B*b)^2 ∧
      (∃ d : ℤ, 4*(b-a) = B*(2*d+1)) ∧ ∃ t : ℤ, a+b=2*(2*t+1)

theorem main : H1 → H2 → OMA.R_oeis_a224241_R2.H4 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a224241_R2_H4_R1
