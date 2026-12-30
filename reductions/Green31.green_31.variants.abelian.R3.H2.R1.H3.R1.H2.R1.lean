import OMAReductions.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1_H2_R1

open Finset
open SimpleGraph

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], Fintype.card G ≤ 10 → ¬ IsAddCyclic G →
    (∀ (n : ℕ), 0 < n → ∀ f : ZMod n →+ G,
      Function.Injective f → 625 * n < Fintype.card G) →
    (∀ (K : Type) [Field K] [Fintype K] (f : (K × K) →+ G),
      Function.Injective f → 10000 * (Fintype.card K) ^ 2 < Fintype.card G) →
    (∀ (p C d : ℕ), (p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14) → 0 < d →
      ∀ f : (Fin d → ZMod (p^2)) → G,
      (∀ a b c e, f a + f b = f c + f e → a + b = c + e) →
      (C * p^d)^2 < Fintype.card G) →
    ¬ Function.Injective (fun a : G => a+a) →
    ∃ A : Finset G, A.Nonempty ∧ Fintype.card G *
      (A.card^2 - 2*(A.offDiag.image fun p => ({p.1-p.2,p.2-p.1} : Finset G)).card)^2
      ≤ 10000 * (A.card^2)^2

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], 10 < Fintype.card G → ¬ IsAddCyclic G →
    (∀ (n : ℕ), 0 < n → ∀ f : ZMod n →+ G,
      Function.Injective f → 625 * n < Fintype.card G) →
    (∀ (K : Type) [Field K] [Fintype K] (f : (K × K) →+ G),
      Function.Injective f → 10000 * (Fintype.card K) ^ 2 < Fintype.card G) →
    (∀ (p C d : ℕ), (p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14) → 0 < d →
      ∀ f : (Fin d → ZMod (p^2)) → G,
      (∀ a b c e, f a + f b = f c + f e → a + b = c + e) →
      (C * p^d)^2 < Fintype.card G) →
    ¬ Function.Injective (fun a : G => a+a) →
    ∃ A : Finset G, A.Nonempty ∧ Fintype.card G *
      (A.card^2 - 2*(A.offDiag.image fun p => ({p.1-p.2,p.2-p.1} : Finset G)).card)^2
      ≤ 10000 * (A.card^2)^2

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 G _ _ _
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1_H2_R1
