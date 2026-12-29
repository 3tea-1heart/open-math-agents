import OMAReductions.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 166666.
-/

namespace OMA.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 83333 < n → n ≤ 166666 → (∀ d : ℕ, d^6 ∣ 3*(8*n+3) → d≤1) →
    ∃ (b : ℕ) (l q r a : ℤ),
      let s := 2*(b:ℤ)+1
      let t := s*l-2*q^2
      let z := s*(2*r+1)-2*q^3
      let N := (s-2*z)^2+16*((t^3+2*z^2)/s-z)^2+z^2
      2*|q|<s ∧ 0<t ∧ t%3=1 ∧ t^4 ≤ 72*(n:ℤ)+27 ∧ 9 ∣ N ∧
      (n:ℤ)=a*(a+1)/2+(N-18)/72

def H2 : Prop :=
  ∀ n : ℕ, 166666 < n → (∀ d : ℕ, d^6 ∣ 3*(8*n+3) → d≤1) →
    ∃ (b : ℕ) (l q r a : ℤ),
      let s := 2*(b:ℤ)+1
      let t := s*l-2*q^2
      let z := s*(2*r+1)-2*q^3
      let N := (s-2*z)^2+16*((t^3+2*z^2)/s-z)^2+z^2
      2*|q|<s ∧ 0<t ∧ t%3=1 ∧ t^4 ≤ 72*(n:ℤ)+27 ∧ 9 ∣ N ∧
      (n:ℤ)=a*(a+1)/2+(N-18)/72

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 166666
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a273875_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
