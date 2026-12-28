import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p e t : ℕ, p ≤ 300 → 1000 < p → p.Prime → p-1 = 6*e → e=2^t → 15 ≤ t →
    p ≤ 5^e →
    (∃ u : ZMod p, u^e = -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/3) ≠ 1

def H2 : Prop :=
  ∀ p e t : ℕ, 300 < p → 1000 < p → p.Prime → p-1 = 6*e → e=2^t → 15 ≤ t →
    p ≤ 5^e →
    (∃ u : ZMod p, u^e = -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/3) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p e t
  by_cases h : p ≤ 300
  · exact h1 p e t h
  · exact h2 p e t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H1_R1
