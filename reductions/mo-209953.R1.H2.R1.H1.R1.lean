import OMAReductions.R_mo_209953_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_209953_R1_H2_R1_H1_R1

open OMA.S_mo_209953
open Subgroup
open scoped commutatorElement
open scoped IsMulCommutative in

def H1 : Prop :=
  ∀ n p q : ℕ, n ≤ 150 → 8 ≤ n → p.Prime → q.Prime → p ≠ q →
    n < 2 * p → p < n → n < 2 * q → q < n →
    ∀ (G : Type) [Group G] [Finite G],
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ (a b : G) (K : Subgroup G) [K.Normal], K = zpowers ⁅a, b⁆ → K ≤ center G →
      (Nat.card K).Prime → Nat.card K ≠ p → Nat.card K ≠ q →
      Nat.card K ≤ n → (∀ T : Sylow (Nat.card K) G, ¬ IsMulCommutative T) →
      (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard →
      (∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
        classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))) →
      (∀ (H : Subgroup G), H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S]
        (f : H →* S), Function.Surjective f → commutator S = ⊤ →
        p ∣ Nat.card S → q ∣ Nat.card S → ∃ s : S, orderOf s = p * q) →
      ∀ x : G, orderOf x = p → q ∣ (conjugatesOf x).ncard

def H2 : Prop :=
  ∀ n p q : ℕ, 150 < n → n ≤ 300 → 8 ≤ n → p.Prime → q.Prime → p ≠ q →
    n < 2 * p → p < n → n < 2 * q → q < n →
    ∀ (G : Type) [Group G] [Finite G],
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ (a b : G) (K : Subgroup G) [K.Normal], K = zpowers ⁅a, b⁆ → K ≤ center G →
      (Nat.card K).Prime → Nat.card K ≠ p → Nat.card K ≠ q →
      Nat.card K ≤ n → (∀ T : Sylow (Nat.card K) G, ¬ IsMulCommutative T) →
      (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard →
      (∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
        classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))) →
      (∀ (H : Subgroup G), H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S]
        (f : H →* S), Function.Surjective f → commutator S = ⊤ →
        p ∣ Nat.card S → q ∣ Nat.card S → ∃ s : S, orderOf s = p * q) →
      ∀ x : G, orderOf x = p → q ∣ (conjugatesOf x).ncard

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H2_R1.H1 := by
  intro h1 h2 n p q hhi
  by_cases h : n ≤ 150
  · exact h1 n p q h
  · exact h2 n p q (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_209953_R1_H2_R1_H1_R1
