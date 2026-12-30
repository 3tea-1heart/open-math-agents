import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1

/-!
Split H2 by x ≤ 10000 vs 10000 < x.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ¬ ∃ x a b c u w : ℕ, x ≤ 10000 ∧ (1024 < x ∧ x%8 = 0 ∧ ¬ x.Powerful ∧
    x-1 = a^2*u^3 ∧ x+1 = b^2 ∧ x^2+1 = c^2*w^3 ∧
    1 < u ∧ Squarefree u ∧ u%8 = 7 ∧
    1 < w ∧ Squarefree w ∧ w%8 = 1 ∧ u.Coprime w ∧
    (∀ p : ℕ, p.Prime → p ∣ w → p%4 = 1))

def H2 : Prop :=
  ¬ ∃ x a b c u w : ℕ, 10000 < x ∧ (1024 < x ∧ x%8 = 0 ∧ ¬ x.Powerful ∧
    x-1 = a^2*u^3 ∧ x+1 = b^2 ∧ x^2+1 = c^2*w^3 ∧
    1 < u ∧ Squarefree u ∧ u%8 = 7 ∧
    1 < w ∧ Squarefree w ∧ w%8 = 1 ∧ u.Coprime w ∧
    (∀ p : ℕ, p.Prime → p ∣ w → p%4 = 1))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 ⟨x, a, b, c, u, w, hS⟩
  by_cases hd : x ≤ 10000
  · exact h1 ⟨x, a, b, c, u, w, hd, hS⟩
  · exact h2 ⟨x, a, b, c, u, w, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H2_R1
