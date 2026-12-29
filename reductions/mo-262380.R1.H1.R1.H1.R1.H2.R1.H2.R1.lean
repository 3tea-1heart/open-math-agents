import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ p t : ℕ, 300 < p → p ≤ 600 → p.Prime → 7≤p → 5≤t → t+4≤p → 2*p.totient≤t^2-1 →
    p ≤ 12*((p-1-t).factorial*2^(p-t))+40 →
    ¬(cyclotomic p (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

def H2 : Prop :=
  ∀ p t : ℕ, 600 < p → p.Prime → 7≤p → 5≤t → t+4≤p → 2*p.totient≤t^2-1 →
    p ≤ 12*((p-1-t).factorial*2^(p-t))+40 →
    ¬(cyclotomic p (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

theorem main : H1 → H2 → OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p t hlo
  by_cases h : p ≤ 600
  · exact h1 p t hlo h
  · exact h2 p t (Nat.lt_of_not_ge h)

end OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1_H2_R1
