import OMAReductions.R_mse_3587363_R2_H4_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mse_3587363_R2_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p m e : ℕ, 300 < n → n ≤ 600 → 15000 < n → 5 ≤ e → e.Prime → e + e ≤ n →
    p.Prime → 3 < p → p < n → n < 2 * p →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m) →
    p ^ 5 ∣ n.factorial + p → Nat.ModEq (e ^ 2) (p ^ e) p → n.factorial + p ≠ m ^ e

def H2 : Prop :=
  ∀ n p m e : ℕ, 600 < n → 15000 < n → 5 ≤ e → e.Prime → e + e ≤ n →
    p.Prime → 3 < p → p < n → n < 2 * p →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m) →
    p ^ 5 ∣ n.factorial + p → Nat.ModEq (e ^ 2) (p ^ e) p → n.factorial + p ≠ m ^ e

theorem main : H1 → H2 → OMA.R_mse_3587363_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 n p m e hlo
  by_cases h : n ≤ 600
  · exact h1 n p m e hlo h
  · exact h2 n p m e (Nat.lt_of_not_ge h)

end OMA.R_mse_3587363_R2_H4_R1_H2_R1_H2_R1
