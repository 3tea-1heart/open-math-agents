import OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ), Fintype.card G ≤ 10 → (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
      (∀ (p k : ℕ), p.Prime → 1 ≤ k →
        (∃ φ : (Fin (2 * k) → ZMod p) →+ G, Function.Injective φ) →
        10000 * p ^ (2 * k) < Fintype.card G) →
      80 ^ 6 < Fintype.card G →
        ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
          0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ), 10 < Fintype.card G → (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
      (∀ (p k : ℕ), p.Prime → 1 ≤ k →
        (∃ φ : (Fin (2 * k) → ZMod p) →+ G, Function.Injective φ) →
        10000 * p ^ (2 * k) < Fintype.card G) →
      80 ^ 6 < Fintype.card G →
        ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
          0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.H2 := by
  intro h1 h2 G _ _ r d
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G r d h
  · exact h2 G r d (Nat.lt_of_not_ge h)

end OMA.R_Green31_green_31_variants_abelian_R2_H2_R1_H2_R1
