import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1

/-!
Split H3 by x ≤ 10000 vs 10000 < x.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H3_R1

def H1 : Prop :=
  ¬ ∃ x y z u v w : ℕ, x ≤ 10000 ∧ (1 < u ∧ 1 < v ∧ 1 < w ∧
    Squarefree u ∧ Squarefree v ∧ Squarefree w ∧
    u.Coprime v ∧ u.Coprime w ∧ v.Coprime w ∧
    ((x ^ 2 * u ^ 3) % 36 = 7 ∨ (x ^ 2 * u ^ 3) % 36 = 27 ∨
      (x ^ 2 * u ^ 3) % 36 = 35) ∧
    x ^ 2 * u ^ 3 + 1 = y ^ 2 * v ^ 3 ∧
    y ^ 2 * v ^ 3 + 1 = z ^ 2 * w ^ 3)

def H2 : Prop :=
  ¬ ∃ x y z u v w : ℕ, 10000 < x ∧ (1 < u ∧ 1 < v ∧ 1 < w ∧
    Squarefree u ∧ Squarefree v ∧ Squarefree w ∧
    u.Coprime v ∧ u.Coprime w ∧ v.Coprime w ∧
    ((x ^ 2 * u ^ 3) % 36 = 7 ∨ (x ^ 2 * u ^ 3) % 36 = 27 ∨
      (x ^ 2 * u ^ 3) % 36 = 35) ∧
    x ^ 2 * u ^ 3 + 1 = y ^ 2 * v ^ 3 ∧
    y ^ 2 * v ^ 3 + 1 = z ^ 2 * w ^ 3)

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1.H3 := by
  intro h1 h2 ⟨x, y, z, u, v, w, hS⟩
  by_cases hd : x ≤ 10000
  · exact h1 ⟨x, y, z, u, v, w, hd, hS⟩
  · exact h2 ⟨x, y, z, u, v, w, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H3_R1
