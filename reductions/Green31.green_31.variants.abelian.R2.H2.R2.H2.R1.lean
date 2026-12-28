import OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R2

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ), Fintype.card G ≤ 10 → (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
    2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
    2 ≤ (Fintype.card G).primeFactors.card →
    (¬ ∃ (H : AddSubgroup G) (K : Type) (_ : Field K) (_ : Fintype K)
      (s : ℕ) (e : Fin s → ℕ) (π : H →+ ((i : Fin s) → ZMod (e i))) (j : K →+ H),
      (∀ i, 2 ≤ e i) ∧ Function.Surjective π ∧ Function.Injective j ∧
      (∀ x, π (j x) = 0) ∧
      Fintype.card G ≤ 10000 * (min (Fintype.card K - 1) (∏ i, (e i + 1) / 2)) ^ 2) →
    (¬ ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : (K × K) →+ G),
      Function.Injective f ∧ Fintype.card G ≤ 10000 * (Fintype.card K) ^ 2) →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ), 10 < Fintype.card G → (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
    2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
    2 ≤ (Fintype.card G).primeFactors.card →
    (¬ ∃ (H : AddSubgroup G) (K : Type) (_ : Field K) (_ : Fintype K)
      (s : ℕ) (e : Fin s → ℕ) (π : H →+ ((i : Fin s) → ZMod (e i))) (j : K →+ H),
      (∀ i, 2 ≤ e i) ∧ Function.Surjective π ∧ Function.Injective j ∧
      (∀ x, π (j x) = 0) ∧
      Fintype.card G ≤ 10000 * (min (Fintype.card K - 1) (∏ i, (e i + 1) / 2)) ^ 2) →
    (¬ ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : (K × K) →+ G),
      Function.Injective f ∧ Fintype.card G ≤ 10000 * (Fintype.card K) ^ 2) →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R2_H2_R2.H2 := by
  intro h1 h2 G _ _ r d
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G r d h
  · exact h2 G r d (Nat.lt_of_not_ge h)

end OMA.R_Green31_green_31_variants_abelian_R2_H2_R2_H2_R1
