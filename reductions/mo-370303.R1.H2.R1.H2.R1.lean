import OMAReductions.R_mo_370303_R1_H2_R1

/-!
Split H2 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_mo_370303_R1_H2_R1_H2_R1

open OMA.S_mo_370303 MvPolynomial

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)), Finite K → 3 ≤ d → SmoothProjective I d → NegativeKodaira I d →
    ¬ (4 ≤ n ∧ ∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}) →
    ContainsProjectiveLine I

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)), ¬ Finite K → 3 ≤ d → SmoothProjective I d → NegativeKodaira I d →
    ¬ (4 ≤ n ∧ ∃ q : Forms K n, q.IsHomogeneous 2 ∧ I = Ideal.span {q}) →
    ContainsProjectiveLine I

theorem main : H1 → H2 → OMA.R_mo_370303_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ n d I
  by_cases h : Finite K
  · exact h1 K n d I h
  · exact h2 K n d I (h)

end OMA.R_mo_370303_R1_H2_R1_H2_R1
