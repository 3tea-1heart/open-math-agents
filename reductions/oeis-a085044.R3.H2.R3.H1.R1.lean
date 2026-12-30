import OMAReductions.R_oeis_a085044_R3_H2_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R3_H1_R1

def H1 : Prop :=
  ∀ n r E a b c i j l : ℕ, n ≤ 300 → 0 < n → 2 ∣ n → Odd a → Odd b → Odd c →
    a.Coprime b → (a*b*c).Coprime n → a+b = 2^r*c →
    ((E = r ∧ 2^(r+1) ∣ n) ∨ (E < r ∧ 2^E ∣ n ∧ ¬2^(E+1) ∣ n)) →
    0 < i → 0 < j → 2 ≤ l →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      (2*(a*b*c)).Coprime x ∧ (2*(a*b*c)).Coprime y ∧ (2*(a*b*c)).Coprime z ∧
      2^r*(c*x)+n = 2^E*(b*y) ∧ 2^E*(a*y)+n = 2^r*(c*z) ∧
      ((x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
       (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
       (x.divisors.card = 4*i ∧ z.divisors.card = 4*l))

def H2 : Prop :=
  ∀ n r E a b c i j l : ℕ, 300 < n → 0 < n → 2 ∣ n → Odd a → Odd b → Odd c →
    a.Coprime b → (a*b*c).Coprime n → a+b = 2^r*c →
    ((E = r ∧ 2^(r+1) ∣ n) ∨ (E < r ∧ 2^E ∣ n ∧ ¬2^(E+1) ∣ n)) →
    0 < i → 0 < j → 2 ≤ l →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      (2*(a*b*c)).Coprime x ∧ (2*(a*b*c)).Coprime y ∧ (2*(a*b*c)).Coprime z ∧
      2^r*(c*x)+n = 2^E*(b*y) ∧ 2^E*(a*y)+n = 2^r*(c*z) ∧
      ((x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
       (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
       (x.divisors.card = 4*i ∧ z.divisors.card = 4*l))

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R3.H1 := by
  intro h1 h2 n r E a b c i j l
  by_cases h : n ≤ 300
  · exact h1 n r E a b c i j l h
  · exact h2 n r E a b c i j l (Nat.lt_of_not_ge h)

end OMA.R_oeis_a085044_R3_H2_R3_H1_R1
