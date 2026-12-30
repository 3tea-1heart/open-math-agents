import OMAReductions.R_mo_243113_R1

/-!
# Surjectivity of All Stage Projections `projLimRing R φ →+* R i` in mo-243113.R1.H2

In any projective system `(R_i, φ_i)` of commutative rings with surjective transition maps
`φ_i : R_{i+1} ↠ R_i`, every evaluation homomorphism `π_i : projLimRing R φ →+* R i` is
surjective.
-/

namespace OMA.R_mo_243113_R1_H2_R1

open OMA.S_mo_243113 (projLimRing)

/-- Every stage projection `π_i : projLimRing R φ →+* R i` of a surjective tower is surjective. -/
def H1 : Prop :=
  ∀ (R : ℕ → Type) [∀ i, CommRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i),
    (∀ i, Function.Surjective (φ i)) →
    ∀ i : ℕ, ∃ π : projLimRing R φ →+* R i,
      Function.Surjective π ∧ ∀ x : projLimRing R φ, π x = x.1 i

/-- Regularity of finite-height localizations equipped with surjective stage projections. -/
def H2 : Prop :=
  ∀ (R : ℕ → Type) [∀ i, CommRing (R i)] [∀ i, IsRegularLocalRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i),
    (∀ i, ringKrullDim (R i) < ⊤) →
    (∀ i, Function.Surjective (φ i)) →
    (∀ i : ℕ, ∃ π : projLimRing R φ →+* R i,
      Function.Surjective π ∧ ∀ x : projLimRing R φ, π x = x.1 i) →
    (∃ i, ¬ (IsDomain (R i) ∧ IsPrincipalIdealRing (R i))) →
    ∀ (Q : Ideal (projLimRing R φ)) [Q.IsPrime],
      Q.height < ⊤ → IsRegularLocalRing (Localization.AtPrime Q)

theorem main : H1 → H2 → OMA.R_mo_243113_R1.H2 := by
  intro h1 h2 R _ _ φ hdim hsurj hnonpid Q _ hQ
  exact h2 R φ hdim hsurj (h1 R φ hsurj) hnonpid Q hQ

end OMA.R_mo_243113_R1_H2_R1
