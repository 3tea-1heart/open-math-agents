import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime], 5 ≤ p → ∀ B : Finset (ZMod p),
    64 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    67 ≤ p ∧ ∃ h₂ : ZMod p, h₂ ≠ 0 ∧ h₂ ≠ 1 ∧ h₂ ≠ -1 ∧ h₂ ≠ 2 ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime], 5 ≤ p → ∀ B : Finset (ZMod p),
    64 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    67 ≤ p ∧ ∃ h₂ : ZMod p, h₂ ≠ 0 ∧ h₂ ≠ 1 ∧ h₂ ≠ -1 ∧ h₂ ≠ 2 ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1
