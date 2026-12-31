import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1_H2_R1
open Finset OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical

def H1 : Prop :=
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
    0 ≤ key → key < 600065541 → ∃ c, IsInternal G c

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
    600065541 ≤ key → key < 600074496 → ∃ c, IsInternal G c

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
    600074496 ≤ key → key < 600197376 → ∃ c, IsInternal G c

def H4 : Prop :=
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
    600197376 ≤ key → key < 700009472 → ∃ c, IsInternal G c

theorem main : H1 → H2 → H3 → H4 → OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro p1 p2 p3 p4 V _ _ G _
  dsimp only
  intro h n A U r t ea u lo hi
  have y1 := p1 V G h n A U r t ea u
  have y2 := p2 V G h n A U r t ea u
  have y3 := p3 V G h n A U r t ea u
  have y4 := p4 V G h n A U r t ea u
  dsimp only at y1 y2 y3 y4
  by_contra bad
  have v4 := Nat.lt_of_not_ge (fun ll => bad (y4 ll hi))
  have v3 := Nat.lt_of_not_ge (fun ll => bad (y3 ll v4))
  have v2 := Nat.lt_of_not_ge (fun ll => bad (y2 ll v3))
  have v1 := Nat.lt_of_not_ge (fun ll => bad (y1 ll v2))
  omega
end OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1_H2_R1
