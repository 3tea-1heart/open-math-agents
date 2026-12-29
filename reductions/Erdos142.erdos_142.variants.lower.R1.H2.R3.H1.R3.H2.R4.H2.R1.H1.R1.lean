import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (k p : ℕ), k ≤ 300 → ∀ [Fact p.Prime], 5 ≤ k → k < p → ∀ B : Finset (ZMod p),
    (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    (8 * k) ^ 3 < p ∧ ∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

def H2 : Prop :=
  ∀ (k p : ℕ), 300 < k → ∀ [Fact p.Prime], 5 ≤ k → k < p → ∀ B : Finset (ZMod p),
    (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    (8 * k) ^ 3 < p ∧ ∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1.H1 := by
  intro h1 h2 k p
  by_cases h : k ≤ 300
  · exact h1 k p h
  · exact h2 k p (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1
