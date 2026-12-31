import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1

/-!
Split H2 by Finite R vs ¬ Finite R.
-/

namespace OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R], Finite R → IsField R → ringKrullDim R = 0 →
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P]
      [Module.Finite (MvPolynomial (Fin n) R) P]
      [Module.Projective (MvPolynomial (Fin n) R) P],
      2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin n) R)), inferInstance⟩ →
      Module.Free (MvPolynomial (Fin n) R) P

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R], ¬ Finite R → IsField R → ringKrullDim R = 0 →
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P]
      [Module.Finite (MvPolynomial (Fin n) R) P]
      [Module.Projective (MvPolynomial (Fin n) R) P],
      2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin n) R)), inferInstance⟩ →
      Module.Free (MvPolynomial (Fin n) R) P

theorem main : H1 → H2 → OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 R _ _ _
  by_cases h : Finite R
  · exact h1 R h
  · exact h2 R (h)

end OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1_H2_R1
