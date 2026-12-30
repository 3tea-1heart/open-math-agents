import OMAReductions.R_arxiv_2605_18116_R1_H2_R1

/-!
Split H3 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_arxiv_2605_18116_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L], Finite K → ¬ LieAlgebra.IsSolvable L →
    LieAlgebra.center K L = ⊥ →
    (∀ (I J : LieIdeal K L), I ≠ ⊥ → J ≠ ⊥ → ⁅I, J⁆ ≠ ⊥) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → ¬ LieAlgebra.IsSolvable I) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    (∃ (M : LieIdeal K L), M ≠ ⊥ ∧
      (∀ (I : LieIdeal K L), I ≠ ⊥ → M ≤ I) ∧
      ⁅M, M⁆ = M ∧
      (∀ x : L, (∀ m ∈ M, ⁅x, m⁆ = 0) → x = 0) ∧
      Module.Finite K (L ⧸ M)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

def H2 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L], ¬ Finite K → ¬ LieAlgebra.IsSolvable L →
    LieAlgebra.center K L = ⊥ →
    (∀ (I J : LieIdeal K L), I ≠ ⊥ → J ≠ ⊥ → ⁅I, J⁆ ≠ ⊥) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → ¬ LieAlgebra.IsSolvable I) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    (∃ (M : LieIdeal K L), M ≠ ⊥ ∧
      (∀ (I : LieIdeal K L), I ≠ ⊥ → M ≤ I) ∧
      ⁅M, M⁆ = M ∧
      (∀ x : L, (∀ m ∈ M, ⁅x, m⁆ = 0) → x = 0) ∧
      Module.Finite K (L ⧸ M)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

theorem main : H1 → H2 → OMA.R_arxiv_2605_18116_R1_H2_R1.H3 := by
  intro h1 h2 K L _ _ _ _
  by_cases h : Finite K
  · exact h1 K L h
  · exact h2 K L (h)

end OMA.R_arxiv_2605_18116_R1_H2_R1_H3_R1
