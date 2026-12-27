import OMAReductions.R_erdos_201_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_erdos_201_R1_H2_R1

open OMA.S_erdos_201 Filter Topology Finset

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ A : Finset ℤ, A.card = N →
      N * (N - 1) * (N - 2) <
        8 * (R3 N) ^ 2 *
          (((A ×ˢ A) ×ˢ A).filter
            (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card →
      ((((A ×ˢ A) ×ˢ A).filter
        (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card : ℝ) <
        δ * (N : ℝ) ^ 2 →
      (1 - ε) * (R3 N : ℝ) ≤ (addRothNumber A : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ A : Finset ℤ, A.card = N →
      N * (N - 1) * (N - 2) <
        8 * (R3 N) ^ 2 *
          (((A ×ˢ A) ×ˢ A).filter
            (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card →
      ((((A ×ˢ A) ×ˢ A).filter
        (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card : ℝ) <
        δ * (N : ℝ) ^ 2 →
      (1 - ε) * (R3 N : ℝ) ≤ (addRothNumber A : ℝ)

theorem main : H1 → H2 → OMA.R_erdos_201_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_erdos_201_R1_H2_R1
