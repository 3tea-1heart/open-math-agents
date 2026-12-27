import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1

/-!
Split H1 by Finite S vs ¬ Finite S.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1_H1_R1

open IsLocalRing Module Ideal TensorProduct Function RingTheory.Sequence
open CategoryTheory MonoidalCategory

def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], Finite S → P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal →
    ∃ m : ℕ, (maximalIdeal S).spanFinrank = m + 4 ∧
    ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module S X) (_ : Module.Finite S X)
      (_ : AddCommGroup Y) (_ : Module S Y) (_ : Module.Finite S Y)
      (f : (S ⧸ P) →ₗ[S] X) (g : (S ⧸ Q) →ₗ[S] Y),
      Injective f ∧ Injective g ∧
      IsFiniteLength S (X ⧸ LinearMap.range f) ∧ IsFiniteLength S (Y ⧸ LinearMap.range g) ∧
      (∃ xs : List S, xs.length = 2 ∧ (∀ x ∈ xs, x ∈ maximalIdeal S) ∧ IsWeaklyRegular X xs) ∧
      (∃ ys : List S, ys.length = 2 ∧ (∀ y ∈ ys, y ∈ maximalIdeal S) ∧ IsWeaklyRegular Y ys) ∧
      IsFiniteLength S (X ⊗[S] Y) ∧
      (∀ i, IsFiniteLength S (((Tor (ModuleCat.{0} S) i).obj (ModuleCat.of S X)).obj
        (ModuleCat.of S Y))) ∧
      (∀ i : ℕ, m < i → Subsingleton (((Tor (ModuleCat.{0} S) i).obj
        (ModuleCat.of S X)).obj (ModuleCat.of S Y))) ∧
      intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = intersectionMultiplicity S X Y

def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], ¬ Finite S → P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal →
    ∃ m : ℕ, (maximalIdeal S).spanFinrank = m + 4 ∧
    ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module S X) (_ : Module.Finite S X)
      (_ : AddCommGroup Y) (_ : Module S Y) (_ : Module.Finite S Y)
      (f : (S ⧸ P) →ₗ[S] X) (g : (S ⧸ Q) →ₗ[S] Y),
      Injective f ∧ Injective g ∧
      IsFiniteLength S (X ⧸ LinearMap.range f) ∧ IsFiniteLength S (Y ⧸ LinearMap.range g) ∧
      (∃ xs : List S, xs.length = 2 ∧ (∀ x ∈ xs, x ∈ maximalIdeal S) ∧ IsWeaklyRegular X xs) ∧
      (∃ ys : List S, ys.length = 2 ∧ (∀ y ∈ ys, y ∈ maximalIdeal S) ∧ IsWeaklyRegular Y ys) ∧
      IsFiniteLength S (X ⊗[S] Y) ∧
      (∀ i, IsFiniteLength S (((Tor (ModuleCat.{0} S) i).obj (ModuleCat.of S X)).obj
        (ModuleCat.of S Y))) ∧
      (∀ i : ℕ, m < i → Subsingleton (((Tor (ModuleCat.{0} S) i).obj
        (ModuleCat.of S X)).obj (ModuleCat.of S Y))) ∧
      intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = intersectionMultiplicity S X Y

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1.H1 := by
  intro h1 h2 S _ _ _ P Q _ _
  by_cases h : Finite S
  · exact h1 S P Q h
  · exact h2 S P Q (h)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1_H1_R1
