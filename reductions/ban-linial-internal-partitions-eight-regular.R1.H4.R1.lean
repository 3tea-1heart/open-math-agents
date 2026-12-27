import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1
open Finset OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical

def H1 : Prop :=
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
    19 ≤ Fintype.card V ∧ Fintype.card V ≤ 20 →
    ∀ A, level A → ∃ c, IsInternal G c

def H2 : Prop :=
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
    22 ≤ Fintype.card V ∧ Fintype.card V ≤ 85 ∧ Fintype.card V % 2 = 0 →
    ∀ A, level A → ∃ c, IsInternal G c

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
    59 ≤ Fintype.card V ∧ Fintype.card V ≤ 85 ∧ Fintype.card V % 2 = 1 →
    ∀ A, level A → ∃ c, IsInternal G c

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
    21 ≤ Fintype.card V ∧ Fintype.card V ≤ 57 ∧ Fintype.card V % 2 = 1 →
    ∀ A, level A → ∃ c, IsInternal G c

theorem main : H1 → H2 → H3 → H4 → OMA.R_ban_linial_internal_partitions_eight_regular_R1.H4 := by
  intro sm ev lg odd V _ _ G _
  dsimp only
  intro h r A z
  by_cases l : Fintype.card V ≤ 20
  · exact sm V G h (by omega) A z
  by_cases p : Fintype.card V % 2 = 0
  · exact ev V G h (by omega) A z
  by_cases k : Fintype.card V ≤ 57
  · exact odd V G h (by omega) A z
  exact lg V G h (by omega) A z
end OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1
