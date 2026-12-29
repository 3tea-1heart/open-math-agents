import OMAReductions.R_oeis_a308394_R2_H2_R1_H4_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a308394_R2_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ p q k n s : ℕ, 300 < p → p ≤ 600 → p.Prime → q.Prime → 2 < p → p < q → 5 ≤ s →
    k = orderOf ((p : ZMod q)^2) → 2*k ∣ q-1 → 0 < n → n < s →
    s < k*n → ¬ s ∣ k*n → Nat.Coprime (s+1) (k*n+1) →
    p^(k*n+1)+q = q^(s+1)+p → False

def H2 : Prop :=
  ∀ p q k n s : ℕ, 600 < p → p.Prime → q.Prime → 2 < p → p < q → 5 ≤ s →
    k = orderOf ((p : ZMod q)^2) → 2*k ∣ q-1 → 0 < n → n < s →
    s < k*n → ¬ s ∣ k*n → Nat.Coprime (s+1) (k*n+1) →
    p^(k*n+1)+q = q^(s+1)+p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 p q k n s hlo
  by_cases h : p ≤ 600
  · exact h1 p q k n s hlo h
  · exact h2 p q k n s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a308394_R2_H2_R1_H4_R1_H2_R1
