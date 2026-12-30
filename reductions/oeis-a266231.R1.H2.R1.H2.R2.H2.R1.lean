import OMAReductions.R_oeis_a266231_R1_H2_R1_H2_R2

/-!
Refine H2 at n = 132094.
-/

namespace OMA.R_oeis_a266231_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 66047 < n → n ≤ 132094 → n%2 = 1 → n%42 ≠ 37 →
    (∀ k : ℕ, 1 < k → ¬ k^6 ∣ n) → n%9 ≠ 4 →
    (¬ ∃ a b u t : ℤ, 0 < t^2+2*u ∧ b < 2*a*t ∧
      (n:ℤ) = 3*(4*a^2*b-u^2)*t^2+6*a*(4*a^2*u-b^2)*t+16*a^6-8*u^3+b^3) →
    (¬ ∃ a c u t : ℤ, 0 < 2*t^2+6*a*t+c ∧ 0 < t^2+2*u ∧
      let C := 12*a^2 + 2*c + u
      let D := 4*a*(c-u-3*a^2)
      (n:ℤ) = (C^2+24*a*D-6*c^2-108*a^2*c-12*u^2)*t^2 +
        (2*C*D-18*a*c^2)*t + D^2-c^3-8*u^3) →
    ∃ x : ℕ, n < x^2 ∧
      let m := x^2-n
      0 < ∑ s ∈ m.divisors, if s^2 ≤ 4*(m/s) ∧ m/s < s^2 ∧
        (3*(4*(m/s)-s^2)).sqrt^2 = 3*(4*(m/s)-s^2) then 1 else (0:ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 132094 < n → n%2 = 1 → n%42 ≠ 37 →
    (∀ k : ℕ, 1 < k → ¬ k^6 ∣ n) → n%9 ≠ 4 →
    (¬ ∃ a b u t : ℤ, 0 < t^2+2*u ∧ b < 2*a*t ∧
      (n:ℤ) = 3*(4*a^2*b-u^2)*t^2+6*a*(4*a^2*u-b^2)*t+16*a^6-8*u^3+b^3) →
    (¬ ∃ a c u t : ℤ, 0 < 2*t^2+6*a*t+c ∧ 0 < t^2+2*u ∧
      let C := 12*a^2 + 2*c + u
      let D := 4*a*(c-u-3*a^2)
      (n:ℤ) = (C^2+24*a*D-6*c^2-108*a^2*c-12*u^2)*t^2 +
        (2*C*D-18*a*c^2)*t + D^2-c^3-8*u^3) →
    ∃ x : ℕ, n < x^2 ∧
      let m := x^2-n
      0 < ∑ s ∈ m.divisors, if s^2 ≤ 4*(m/s) ∧ m/s < s^2 ∧
        (3*(4*(m/s)-s^2)).sqrt^2 = 3*(4*(m/s)-s^2) then 1 else (0:ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a266231_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 132094
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a266231_R1_H2_R1_H2_R2_H2_R1
