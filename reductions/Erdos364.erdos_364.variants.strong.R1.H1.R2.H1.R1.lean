import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H1_R2

/-!
Split H1 at r = 0.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ r : ℚ, r ≤ 0 → ∃ E : ℕ, ∀ a h w : ℕ, 0 < h → h < w → w ≠ 2 * h →
    Nat.Powerful a → Nat.Powerful (a + h) → Nat.Powerful (a + w) →
    (h : ℚ) / w = r → a ≤ w ^ E

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ E : ℕ, ∀ a h w : ℕ, 0 < h → h < w → w ≠ 2 * h →
    Nat.Powerful a → Nat.Powerful (a + h) → Nat.Powerful (a + w) →
    (h : ℚ) / w = r → a ≤ w ^ E

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2.H1 := by
  intro h1 h2 r
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r hle
  · exact h2 r hgt

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2_H1_R1
