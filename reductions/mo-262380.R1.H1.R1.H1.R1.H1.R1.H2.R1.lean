import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at u = 600.
-/

namespace OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ u t : ℕ, 300 < u → u ≤ 600 → Odd u → 7≤u → ¬u.Prime → 5≤t → t+2≤u → 2*u.totient≤t^2-1 →
    ¬(cyclotomic u (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

def H2 : Prop :=
  ∀ u t : ℕ, 600 < u → Odd u → 7≤u → ¬u.Prime → 5≤t → t+2≤u → 2*u.totient≤t^2-1 →
    ¬(cyclotomic u (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

theorem main : H1 → H2 → OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u t hlo
  by_cases h : u ≤ 600
  · exact h1 u t hlo h
  · exact h2 u t (Nat.lt_of_not_ge h)

end OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1_H2_R1
