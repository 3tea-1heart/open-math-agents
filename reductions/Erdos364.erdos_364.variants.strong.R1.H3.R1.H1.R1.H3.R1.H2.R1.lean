import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1

/-!
Split H2 by x ≤ 10000 vs 10000 < x.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ¬ ∃ x d z : ℕ, x ≤ 10000 ∧ (1024 < x ∧ x % 2 = 0 ∧ ¬ x.Powerful ∧ Squarefree d ∧ d ∣ z ∧
    x ^ 4 = d * z ^ 2 + 1 ∧
    ((x % 6 = 0 ∧ d % 24 = 23) ∨ ((x % 9 = 1 ∨ x % 9 = 8) ∧ d % 8 = 7)) ∧
    1 < d.gcd (x - 1) ∧ 1 < d.gcd (x + 1) ∧ 1 < d.gcd (x ^ 2 + 1) ∧
    (∀ r s : ℕ, 0 < s → r ^ 2 = d * s ^ 2 + 1 → x ^ 2 ≤ r))

def H2 : Prop :=
  ¬ ∃ x d z : ℕ, 10000 < x ∧ (1024 < x ∧ x % 2 = 0 ∧ ¬ x.Powerful ∧ Squarefree d ∧ d ∣ z ∧
    x ^ 4 = d * z ^ 2 + 1 ∧
    ((x % 6 = 0 ∧ d % 24 = 23) ∨ ((x % 9 = 1 ∨ x % 9 = 8) ∧ d % 8 = 7)) ∧
    1 < d.gcd (x - 1) ∧ 1 < d.gcd (x + 1) ∧ 1 < d.gcd (x ^ 2 + 1) ∧
    (∀ r s : ℕ, 0 < s → r ^ 2 = d * s ^ 2 + 1 → x ^ 2 ≤ r))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 ⟨x, d, z, hS⟩
  by_cases hd : x ≤ 10000
  · exact h1 ⟨x, d, z, hd, hS⟩
  · exact h2 ⟨x, d, z, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H2_R1
