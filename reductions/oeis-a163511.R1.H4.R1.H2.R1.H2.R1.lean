import OMAReductions.R_oeis_a163511_R1_H4_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a163511_R1_H4_R1_H2_R1_H2_R1

open Relation

def H1 : Prop :=
  ∀ p m : ℕ, 300 < p → p ≤ 600 → p.Prime → 7 ≤ p →
    p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] → Odd m →
    1 < Nat.gcd (m^p) (2^p-1) → Nat.gcd (m^p) (2^p-1) < 2^p-1 →
    Nat.gcd (m^p) (2^p-1) ∣ 3^p-1 →
    (((m : ZMod (2^p-1))^p+1)^p = 3^p) →
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p)

def H2 : Prop :=
  ∀ p m : ℕ, 600 < p → p.Prime → 7 ≤ p →
    p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] → Odd m →
    1 < Nat.gcd (m^p) (2^p-1) → Nat.gcd (m^p) (2^p-1) < 2^p-1 →
    Nat.gcd (m^p) (2^p-1) ∣ 3^p-1 →
    (((m : ZMod (2^p-1))^p+1)^p = 3^p) →
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p)

theorem main : H1 → H2 → OMA.R_oeis_a163511_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 p m hlo
  by_cases h : p ≤ 600
  · exact h1 p m hlo h
  · exact h2 p m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a163511_R1_H4_R1_H2_R1_H2_R1
