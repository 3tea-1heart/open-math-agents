import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3_H2_R1

open scoped Pointwise
open Subgroup
open MulAction
open MulAction
open Subgroup
open MulAction Subgroup
open Subgroup
open Subgroup
open scoped Classical
open Subgroup
open Subgroup FrobeniusSquare
open scoped Classical
open Subgroup FrobeniusSquare
open scoped Classical
open Subgroup
open scoped Classical
open FrobeniusSquare
open Subgroup Finset
open scoped Classical
open Subgroup Finset
open scoped Classical
open Subgroup Finset
open scoped Classical

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Fintype.card G ≤ 10 → 1 < n → ¬ Squarefree n →
    ¬ IsPrimePow n → n ∣ Nat.card G →
    ¬(Nat.card G/n).Prime →
    ((Nat.card G).minFac ∣ Nat.card G/n → (Nat.card G).minFac^2 ∣ Nat.card G/n) →
    (∀ p q : ℕ, p.Prime → q.Prime → Nat.card G≠p*q*n) →
    (¬∃(S:Finset ℕ) (e w:ℕ→ℕ) (r:ℕ), (∀p∈S,p.Prime) ∧ (∀p∈S,0<e p) ∧
      (∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P) ∧ 0<r ∧ (∑p∈S,w p)≤r ∧
      (∀p∈S,∀q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w p*q) ∧ Nat.card G=(∏p∈S,p^e p)*n) →
    (∀ (p k : ℕ), p.Prime → Nat.card G=p^k*n → ∀ P : Sylow p G, ¬IsMulCommutative P) →
    (∀ (p k : ℕ), p.Prime → 0<k → Nat.card G=p^k*n →
      (∀ x y : G,orderOf x=p → orderOf y=p → ∃ u : G,u*x*u⁻¹∈Subgroup.zpowers y) →
      ∀ y : G,orderOf y=p → Subgroup.normalizer (Subgroup.zpowers y:Set G)≤Subgroup.centralizer (Subgroup.zpowers y:Set G)) →
    (∀ M : Subgroup G, n ∣ Nat.card M → M=⊤) →
    (∀ L : Subgroup G, n ∣ Nat.card L → ¬Group.IsSolvable L) →
    (∀ K : Subgroup G, K.Normal → K≠⊥ →
      ¬Group.IsSolvable K ∧ ¬(Nat.card K).Coprime n ∧ ∃ x : K,x^n≠1) →
    (∀ (X : Type) [Fintype X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X],
      (∀ g : G, g^n≠1 → ∃ x : X,g • x=x) →
      Nat.card X∣n ∧ (Nat.card X).Coprime (Nat.card G/n) ∧
      (∀ x : X,{g : MulAction.stabilizer G x | g^n=1}.ncard=n/Nat.card X) ∧
      ∀ g : G, g^n≠1 → ∃! x : X,g • x=x) →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

set_option maxHeartbeats 800000 in

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 10 < Fintype.card G → 1 < n → ¬ Squarefree n →
    ¬ IsPrimePow n → n ∣ Nat.card G →
    ¬(Nat.card G/n).Prime →
    ((Nat.card G).minFac ∣ Nat.card G/n → (Nat.card G).minFac^2 ∣ Nat.card G/n) →
    (∀ p q : ℕ, p.Prime → q.Prime → Nat.card G≠p*q*n) →
    (¬∃(S:Finset ℕ) (e w:ℕ→ℕ) (r:ℕ), (∀p∈S,p.Prime) ∧ (∀p∈S,0<e p) ∧
      (∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P) ∧ 0<r ∧ (∑p∈S,w p)≤r ∧
      (∀p∈S,∀q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w p*q) ∧ Nat.card G=(∏p∈S,p^e p)*n) →
    (∀ (p k : ℕ), p.Prime → Nat.card G=p^k*n → ∀ P : Sylow p G, ¬IsMulCommutative P) →
    (∀ (p k : ℕ), p.Prime → 0<k → Nat.card G=p^k*n →
      (∀ x y : G,orderOf x=p → orderOf y=p → ∃ u : G,u*x*u⁻¹∈Subgroup.zpowers y) →
      ∀ y : G,orderOf y=p → Subgroup.normalizer (Subgroup.zpowers y:Set G)≤Subgroup.centralizer (Subgroup.zpowers y:Set G)) →
    (∀ M : Subgroup G, n ∣ Nat.card M → M=⊤) →
    (∀ L : Subgroup G, n ∣ Nat.card L → ¬Group.IsSolvable L) →
    (∀ K : Subgroup G, K.Normal → K≠⊥ →
      ¬Group.IsSolvable K ∧ ¬(Nat.card K).Coprime n ∧ ∃ x : K,x^n≠1) →
    (∀ (X : Type) [Fintype X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X],
      (∀ g : G, g^n≠1 → ∃ x : X,g • x=x) →
      Nat.card X∣n ∧ (Nat.card X).Coprime (Nat.card G/n) ∧
      (∀ x : X,{g : MulAction.stabilizer G x | g^n=1}.ncard=n/Nat.card X) ∧
      ∀ g : G, g^n≠1 → ∃! x : X,g • x=x) →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

set_option maxHeartbeats 800000 in

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3.H2 := by
  intro h1 h2 G _ _ n
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G n h
  · exact h2 G n (Nat.lt_of_not_ge h)

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3_H2_R1
