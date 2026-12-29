import OMAStatements.S_ban_linial_internal_partitions_eight_regular

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1
open Finset OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    16 ≤ Nat.card V ∧ Nat.card V ≤ 18 →
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    ∃ part : V → Bool, IsInternal G part

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    86 ≤ Nat.card V →
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    ∃ part : V → Bool, IsInternal G part

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let d := fun (S : Finset V) x => ∑ y ∈ S, if G.Adj x y then 1 else 0
    let e := fun S => ∑ x ∈ S, d S x
    let c := fun (S : Finset V) => ∑ x ∈ S, d Sᶜ x
    let r := fun (S : Finset V) => ∃ T⊆S, T.Nonempty ∧ ∀ x∈T, 4≤d T x
    let p := fun (S : Finset V) x => x∈S ∧ r S ∧ r (S.erase x)ᶜ
    let h := fun S x => p S x ∧ ∀ T y, p T y → c S≤c T
    let level := fun (A : Finset V) =>
      let a := A.card
      a=(Fintype.card V+1)/2 ∧
      (∀ k≤3, ∀ S : Finset V, S.card=a+k → e S≤e A+10*k) ∧
      (e A+12=6*a ∨ (Fintype.card V+1=2*a ∧ e A+10=6*a)) ∧
      (∃ X x, (h X x ∧ ∀ T y, h T y → X.card≤T.card) ∧ X.card=a ∧ c X=c A) ∧
      a+3≤45
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    19 ≤ Fintype.card V ∧ Fintype.card V ≤ 85 →
    ((¬ ∃ c, IsInternal G c) → ∃ A, level A)

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let d := fun (S : Finset V) x => ∑ y ∈ S, if G.Adj x y then 1 else 0
    let e := fun S => ∑ x ∈ S, d S x
    let c := fun (S : Finset V) => ∑ x ∈ S, d Sᶜ x
    let r := fun (S : Finset V) => ∃ T⊆S, T.Nonempty ∧ ∀ x∈T, 4≤d T x
    let p := fun (S : Finset V) x => x∈S ∧ r S ∧ r (S.erase x)ᶜ
    let h := fun S x => p S x ∧ ∀ T y, p T y → c S≤c T
    let level := fun (A : Finset V) =>
      let a := A.card
      a=(Fintype.card V+1)/2 ∧
      (∀ k≤3, ∀ S : Finset V, S.card=a+k → e S≤e A+10*k) ∧
      (e A+12=6*a ∨ (Fintype.card V+1=2*a ∧ e A+10=6*a)) ∧
      (∃ X x, (h X x ∧ ∀ T y, h T y → X.card≤T.card) ∧ X.card=a ∧ c X=c A) ∧
      a+3≤45
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    19 ≤ Fintype.card V ∧ Fintype.card V ≤ 85 →
    ∀ A, level A → ∃ c, IsInternal G c

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_ban_linial_internal_partitions_eight_regular.main := by
  intro small large structure_bound structured V _ G n h
  by_cases lo : Nat.card V ≤ 18
  · exact small V G ⟨n,lo⟩ h
  by_cases hi : 86 ≤ Nat.card V
  · exact large V G hi h
  let _ := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  by_contra hn
  have m : 19 ≤ Fintype.card V ∧ Fintype.card V ≤ 85 := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨A,a⟩ := structure_bound V G h m hn
  exact hn (structured V G h m A a)
end OMA.R_ban_linial_internal_partitions_eight_regular_R1
