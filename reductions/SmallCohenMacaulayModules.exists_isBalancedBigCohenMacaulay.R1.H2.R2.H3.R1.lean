import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2

/-!
Split H3 by Finite R vs ¬ Finite R.
-/

namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2_H3_R1

open IsLocalRing Module
open scoped Pointwise

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R], Finite R → (2 : WithBot ℕ∞) ≤ ringKrullDim R → ringChar R ≠ ringChar (ResidueField R) →
    ∀ F : Finset {rs : List R // IsSystemOfParameters R rs}, ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (t : ℕ → B),
      t 0 ∉ maximalIdeal R • (⊤ : Submodule R B) ∧
      (∀ n, t (n+1)^2 ∣ t n) ∧
      ∀ s ∈ F, ∀ (i : Fin s.val.length) (b : B) (n : ℕ),
        s.val[i] • b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B) →
        t (n+1) * b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B)

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R], ¬ Finite R → (2 : WithBot ℕ∞) ≤ ringKrullDim R → ringChar R ≠ ringChar (ResidueField R) →
    ∀ F : Finset {rs : List R // IsSystemOfParameters R rs}, ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (t : ℕ → B),
      t 0 ∉ maximalIdeal R • (⊤ : Submodule R B) ∧
      (∀ n, t (n+1)^2 ∣ t n) ∧
      ∀ s ∈ F, ∀ (i : Fin s.val.length) (b : B) (n : ℕ),
        s.val[i] • b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B) →
        t (n+1) * b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B)

theorem main : H1 → H2 → OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2.H3 := by
  intro h1 h2 R _ _ _ _
  by_cases h : Finite R
  · exact h1 R h
  · exact h2 R (h)

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2_H3_R1
