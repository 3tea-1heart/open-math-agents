import OMAReductions.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1

namespace OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1_H2_R1

open AlgebraicGeometry CategoryTheory Order
open OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3

/-- Five-dimensional termination of terminal flips (`d = 5`): no infinite sequence of flips exists
for terminal `5`-folds over an algebraically closed field of characteristic zero. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    ∀ X : ℕ → TerminalVariety K 5,
      (∀ i : ℕ, IsFlip (X i) (X (i + 1))) →
      (∀ i : ℕ, 0 < @CartierData.size (X i).V.X (X i).V.integral (X i).canonical) →
      (∀ (i : ℕ) (W : ProjectiveVariety K) (f : (X i).V.X ⟶ W.X)
        (C : Scheme) (c : C ⟶ FieldSpec K) (g : C ⟶ (X i).V.X),
        IsSmallBirational f → IsContractedCurve (X i).V W f c g →
          ¬ IsIso f ∧ ∀ z : C, coheight (g z) ≠ 1 ∧ coheight (f (g z)) ≠ 1) →
      False

/-- Higher-dimensional termination of terminal flips (`d ≥ 6`): no infinite sequence of flips exists
for terminal varieties of dimension at least `6`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ), 6 ≤ d →
    ∀ X : ℕ → TerminalVariety K d,
      (∀ i : ℕ, IsFlip (X i) (X (i + 1))) →
      (∀ i : ℕ, 0 < @CartierData.size (X i).V.X (X i).V.integral (X i).canonical) →
      (∀ (i : ℕ) (W : ProjectiveVariety K) (f : (X i).V.X ⟶ W.X)
        (C : Scheme) (c : C ⟶ FieldSpec K) (g : C ⟶ (X i).V.X),
        IsSmallBirational f → IsContractedCurve (X i).V W f c g →
          ¬ IsIso f ∧ ∀ z : C, coheight (g z) ≠ 1 ∧ coheight (f (g z)) ≠ 1) →
      False

theorem main : H1 → H2 →
    OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1.H2 := by
  intro h5 h6 K _ _ _ d hd5 X hflip hsize hcodim
  by_cases hd : d = 5
  · subst hd
    exact h5 K X hflip hsize hcodim
  · exact h6 K d (by omega) X hflip hsize hcodim

end OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1_H2_R1
