import OMAReductions.R_Erdos773_erdos_773_R3

/-!
Split H2 at ε = 1.
-/

namespace OMA.R_Erdos773_erdos_773_R3_H2_R1

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ᶠ N : ℕ in Filter.atTop,
    ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ (N : ℝ) ^ (ε / 2) ∧
      ∃ col₀ : ℕ → Fin K, ∀ j : Fin K,
        IsSidon ((((Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6 ∧ col₀ n = j)).image
          (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ (N : ℝ) ^ (ε / 2) ∧
      ∃ col₀ : ℕ → Fin K, ∀ j : Fin K,
        IsSidon ((((Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6 ∧ col₀ n = j)).image
          (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ)

theorem main : H1 → H2 → OMA.R_Erdos773_erdos_773_R3.H2 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos773_erdos_773_R3_H2_R1
