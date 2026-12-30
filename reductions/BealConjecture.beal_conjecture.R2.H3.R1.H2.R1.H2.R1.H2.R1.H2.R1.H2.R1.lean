import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {v s t : ℕ}, v ≤ 300 → 0 < v → 0 < s → 11 ≤ t → ¬ 3 ∣ s →
    s.Coprime v → t.Coprime s → t.Coprime v → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (v % 9 = 3 * s ^ 3 % 9 ∨ (v + s ^ 3) % 9 = 0) →
    t ^ 3 % 125 = (v ^ 4 + 50 * s ^ 3 * v ^ 3) % 125 →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 30 = 11 →
    v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12 ≠ t ^ 3

def H2 : Prop :=
  ∀ {v s t : ℕ}, 300 < v → 0 < v → 0 < s → 11 ≤ t → ¬ 3 ∣ s →
    s.Coprime v → t.Coprime s → t.Coprime v → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (v % 9 = 3 * s ^ 3 % 9 ∨ (v + s ^ 3) % 9 = 0) →
    t ^ 3 % 125 = (v ^ 4 + 50 * s ^ 3 * v ^ 3) % 125 →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 30 = 11 →
    v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12 ≠ t ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 v s t
  by_cases h : v ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
