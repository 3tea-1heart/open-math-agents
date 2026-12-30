import OMAReductions.R_oeis_a266231_R1_H2_R1_H2_R2

/-!
Refine H1 at n = 132094.
-/

namespace OMA.R_oeis_a266231_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 66047 < n → n ≤ 132094 → n%2 = 1 → n%42 ≠ 37 →
    (∀ k : ℕ, 1 < k → ¬ k^6 ∣ n) → n%9 = 4 →
    (¬ ∃ a b u t : ℤ, 0 < t^2+2*u ∧ b < 2*a*t ∧
      (n:ℤ) = 3*(4*a^2*b-u^2)*t^2+6*a*(4*a^2*u-b^2)*t+16*a^6-8*u^3+b^3) →
    ∃ x : ℕ, n < x^2 ∧ (x%9 = 2 ∨ x%9 = 7) ∧
      let m := (x^2-n)/9
      0 < ∑ k ∈ m.divisors, if 3*k^2 ≤ 4*(m/k) ∧ m/k < 3*k^2 ∧
        (4*(m/k)-3*k^2).sqrt^2 = 4*(m/k)-3*k^2 then 1 else (0:ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 132094 < n → n%2 = 1 → n%42 ≠ 37 →
    (∀ k : ℕ, 1 < k → ¬ k^6 ∣ n) → n%9 = 4 →
    (¬ ∃ a b u t : ℤ, 0 < t^2+2*u ∧ b < 2*a*t ∧
      (n:ℤ) = 3*(4*a^2*b-u^2)*t^2+6*a*(4*a^2*u-b^2)*t+16*a^6-8*u^3+b^3) →
    ∃ x : ℕ, n < x^2 ∧ (x%9 = 2 ∨ x%9 = 7) ∧
      let m := (x^2-n)/9
      0 < ∑ k ∈ m.divisors, if 3*k^2 ≤ 4*(m/k) ∧ m/k < 3*k^2 ∧
        (4*(m/k)-3*k^2).sqrt^2 = 4*(m/k)-3*k^2 then 1 else (0:ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a266231_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 132094
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a266231_R1_H2_R1_H2_R2_H1_R1
