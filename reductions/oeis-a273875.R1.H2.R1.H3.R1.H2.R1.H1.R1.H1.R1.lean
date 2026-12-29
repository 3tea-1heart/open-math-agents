import OMAReductions.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Refine H1 at n = 500000.
-/

namespace OMA.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 250000 < n → n ≤ 500000 → n%3≠1 →
    (∀ d : ℕ, d^6 ∣ 8*n+1 → d≤1) →
    ∃ (b : ℕ) (l q r a : ℤ),
      let s := 2*(b:ℤ)+1
      let t := s*l-2*q^2
      let z := s*(2*r+1)-2*q^3
      let N := (s-2*z)^2+16*((t^3+2*z^2)/s-z)^2+z^2
      2*|q|<s ∧ 0<t ∧ t%3=2 ∧ t^4 ≤ 24*(n:ℤ)+3 ∧
      (n:ℤ)=a*(3*a-1)/2+(N-2)/24

def H2 : Prop :=
  ∀ n : ℕ, 500000 < n → n%3≠1 →
    (∀ d : ℕ, d^6 ∣ 8*n+1 → d≤1) →
    ∃ (b : ℕ) (l q r a : ℤ),
      let s := 2*(b:ℤ)+1
      let t := s*l-2*q^2
      let z := s*(2*r+1)-2*q^3
      let N := (s-2*z)^2+16*((t^3+2*z^2)/s-z)^2+z^2
      2*|q|<s ∧ 0<t ∧ t%3=2 ∧ t^4 ≤ 24*(n:ℤ)+3 ∧
      (n:ℤ)=a*(3*a-1)/2+(N-2)/24

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 500000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
