import OMAReductions.R_oeis_a085044_R3_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R3_H2_R1

def H1 : Prop :=
  ∀ n u v w i j l : ℕ, n ≤ 300 → 0 < n → 8 ∣ n →
    ((∃ h m : ℕ, n = 3^(2*h)*m ∧ ¬3 ∣ m ∧ u = 2*h ∧ v = 3*h ∧ w = 2*h) ∨
     (∃ m : ℕ, n = 3*m ∧ ¬3 ∣ m ∧ u = 2 ∧ v = 0 ∧ w = 0)) →
    0 < i → 0 < j → 0 < l →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      (6:ℕ).Coprime x ∧ (6:ℕ).Coprime y ∧ (6:ℕ).Coprime z ∧
      4*(3^u*x)+n = 4*(3^(v+1)*y) ∧ 4*(3^(v+1)*y)+3*n = 4*(3^(w+1)*z) ∧
      ((x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
       (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
       (x.divisors.card = 4*i ∧ z.divisors.card = 4*l))

def H2 : Prop :=
  ∀ n u v w i j l : ℕ, 300 < n → 0 < n → 8 ∣ n →
    ((∃ h m : ℕ, n = 3^(2*h)*m ∧ ¬3 ∣ m ∧ u = 2*h ∧ v = 3*h ∧ w = 2*h) ∨
     (∃ m : ℕ, n = 3*m ∧ ¬3 ∣ m ∧ u = 2 ∧ v = 0 ∧ w = 0)) →
    0 < i → 0 < j → 0 < l →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      (6:ℕ).Coprime x ∧ (6:ℕ).Coprime y ∧ (6:ℕ).Coprime z ∧
      4*(3^u*x)+n = 4*(3^(v+1)*y) ∧ 4*(3^(v+1)*y)+3*n = 4*(3^(w+1)*z) ∧
      ((x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
       (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
       (x.divisors.card = 4*i ∧ z.divisors.card = 4*l))

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R3.H2 := by
  intro h1 h2 n u v w i j l
  by_cases h : n ≤ 300
  · exact h1 n u v w i j l h
  · exact h2 n u v w i j l (Nat.lt_of_not_ge h)

end OMA.R_oeis_a085044_R3_H2_R3_H2_R1
