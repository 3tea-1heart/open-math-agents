import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1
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
    let pair := fun (S : Finset V) x y => x∉S ∧ y∉S ∧ x≠y ∧ d S x=5 ∧ d S y=5
    let useU := fun (A U : Finset V) =>
      U.card=A.card+1 ∧ e U=e A+10 ∧
      ((∀ S : Finset V, S.card=A.card+1 ∧ e S=e A+10 → ∀ x y, ¬pair S x y) ∨
       ∃ x y, pair U x y)
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    Fintype.card V = 19 →
    ∀ A, level A → (∃ c, IsInternal G c) ∨ (e A=50 ∧ ∃ U, useU A U)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let d := fun (S : Finset V) x => ∑ y ∈ S, if G.Adj x y then 1 else 0
    let e := fun S => ∑ x ∈ S, d S x
    let pair := fun (S : Finset V) x y => x∉S ∧ y∉S ∧ x≠y ∧ d S x=5 ∧ d S y=5
    let useU := fun (A U : Finset V) =>
      U.card=A.card+1 ∧ e U=e A+10 ∧
      ((∀ S : Finset V, S.card=A.card+1 ∧ e S=e A+10 → ∀ x y, ¬pair S x y) ∨
       ∃ x y, pair U x y)
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) → Fintype.card V = 19 →
    ∀ A U : Finset V, A.card=(Fintype.card V+1)/2 →
    (∀ k≤3, ∀ S : Finset V, S.card=A.card+k → e S≤e A+10*k) →
    e A=50 → useU A U →
    let L := U.filter (fun x => d U x=5)
    let key := L.card*100000000 + ∑ x ∈ L, 16^(d L x)
    0 ≤ key → key < 700009472 → ∃ c, IsInternal G c

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let d := fun (S : Finset V) x => ∑ y ∈ S, if G.Adj x y then 1 else 0
    let e := fun S => ∑ x ∈ S, d S x
    let pair := fun (S : Finset V) x y => x∉S ∧ y∉S ∧ x≠y ∧ d S x=5 ∧ d S y=5
    let useU := fun (A U : Finset V) =>
      U.card=A.card+1 ∧ e U=e A+10 ∧
      ((∀ S : Finset V, S.card=A.card+1 ∧ e S=e A+10 → ∀ x y, ¬pair S x y) ∨
       ∃ x y, pair U x y)
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) → Fintype.card V = 19 →
    ∀ A U : Finset V, A.card=(Fintype.card V+1)/2 →
    (∀ k≤3, ∀ S : Finset V, S.card=A.card+k → e S≤e A+10*k) →
    e A=50 → useU A U →
    let L := U.filter (fun x => d U x=5)
    let key := L.card*100000000 + ∑ x ∈ L, 16^(d L x)
    700009472 ≤ key → ∃ c, IsInternal G c

theorem main : H1 → H2 → H3 → OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1.H1 := by
  intro start p1 p2 V _ _ G _
  dsimp only
  intro h n A l
  rcases start V G h n A l with done|⟨ea,U,u⟩
  · exact done
  have r := l.1
  have t := l.2.1
  have y1 := p1 V G h n A U r t ea u
  have y2 := p2 V G h n A U r t ea u
  dsimp only at y1 y2
  by_contra bad
  have v2 := Nat.lt_of_not_ge (fun ll => bad (y2 ll))
  have v1 := Nat.lt_of_not_ge (fun ll => bad (y1 ll v2))
  omega
end OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1
