import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
open Finset
/- The first 16 points are marked cells in row order. The last three
   are the column, square-zero and row directions. R records which of
   43 labelled lines pass through them. On line 15 we distinguish three
   placements of the remaining eight intersections, with shared pairs
   (4,24), (5,41), (1,35) and shared triples (9,19,34), (22,36,42).
   Each placement can be excluded using orthogonality alone. -/

-- B1 plan 193
def H1 : Prop :=
  let X:=Fin 10
  let C:=X × X
  let D:=Option (Option (Fin 9))
  let P:=Sum C D
  let L:=Option (D × X)
  ∀ F:Fin 9 → C → X, ((∀ i,Function.Injective fun x => (x.1,F i x)) ∧
  (∀ i,Function.Injective fun x => (x.2,F i x)) ∧
  (∀ i j,i≠j → Function.Injective fun x => (F i x,F j x))) →
  let c:D → C → X:=fun d x => d.elim x.1 fun i => i.elim x.2 fun j => F j x
  let E:L → P → Prop:=fun l p => l.elim (p.isRight=true) fun t => p.elim (fun x => c t.1 x=t.2) (·=t.1)
  let S:List P:=([(0,0),(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(2,4),(3,0),(3,1),(3,4),(3,5)]:List C).map Sum.inl ++ [.inr (some none),.inr (some (some 0)),.inr none]
  let R:List (List ℕ):=[[0,4,11,19,20,21,22],[0,5,12,23,24,25,26],[0,7,15,27,28,29,30,31],[0,10,16,32,33,34,35,36],[1,4,13,23,27,32,37],[1,5,14,19,28,33,38],[1,7,16,20,24,39,40,41],[1,8,18,21,25,29,34,42],[2,4,12,29,35,38,39],[2,5,11,30,32,40,42],[2,8,17,19,24,31,36,37],[2,9,18,22,26,27,33,41],[3,4,14,25,30,36,41],[3,5,13,22,31,34,39],[3,9,17,20,23,28,35,42],[3,10,15,21,26,37,38,40],[4,5,6,7,8,9,10],[6,11,12,13,14,15,16,17,18],[0,1,2,3,6]]
  ∀ m:Fin 43 ↪ L, (∀ d:Fin 19,∀ k:Fin 43,k.val∈R.get d → E (m k) (S[d.val]!)) →
  ∀ y:Fin 8 ↪ P, (∀ z,E (m 15) (y z) ∧ ∀ k:Fin 43,k.val∈([[4,24],[5,41],[1,35],[2,20],[8,23,33],[9,19,34],[22,36,42],[25,32,39]]:List (List ℕ))[z.val]! → E (m k) (y z)) → False

-- B1 plan 230
def H2 : Prop :=
  let X:=Fin 10
  let C:=X × X
  let D:=Option (Option (Fin 9))
  let P:=Sum C D
  let L:=Option (D × X)
  ∀ F:Fin 9 → C → X, ((∀ i,Function.Injective fun x => (x.1,F i x)) ∧
  (∀ i,Function.Injective fun x => (x.2,F i x)) ∧
  (∀ i j,i≠j → Function.Injective fun x => (F i x,F j x))) →
  let c:D → C → X:=fun d x => d.elim x.1 fun i => i.elim x.2 fun j => F j x
  let E:L → P → Prop:=fun l p => l.elim (p.isRight=true) fun t => p.elim (fun x => c t.1 x=t.2) (·=t.1)
  let S:List P:=([(0,0),(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(2,4),(3,0),(3,1),(3,4),(3,5)]:List C).map Sum.inl ++ [.inr (some none),.inr (some (some 0)),.inr none]
  let R:List (List ℕ):=[[0,4,11,19,20,21,22],[0,5,12,23,24,25,26],[0,7,15,27,28,29,30,31],[0,10,16,32,33,34,35,36],[1,4,13,23,27,32,37],[1,5,14,19,28,33,38],[1,7,16,20,24,39,40,41],[1,8,18,21,25,29,34,42],[2,4,12,29,35,38,39],[2,5,11,30,32,40,42],[2,8,17,19,24,31,36,37],[2,9,18,22,26,27,33,41],[3,4,14,25,30,36,41],[3,5,13,22,31,34,39],[3,9,17,20,23,28,35,42],[3,10,15,21,26,37,38,40],[4,5,6,7,8,9,10],[6,11,12,13,14,15,16,17,18],[0,1,2,3,6]]
  ∀ m:Fin 43 ↪ L, (∀ d:Fin 19,∀ k:Fin 43,k.val∈R.get d → E (m k) (S[d.val]!)) →
  ∀ y:Fin 8 ↪ P, (∀ z,E (m 15) (y z) ∧ ∀ k:Fin 43,k.val∈([[4,24],[5,41],[1,35],[2,23],[8,20,32],[9,19,34],[22,36,42],[25,33,39]]:List (List ℕ))[z.val]! → E (m k) (y z)) → False

-- B1 plan 232
def H3 : Prop :=
  let X:=Fin 10
  let C:=X × X
  let D:=Option (Option (Fin 9))
  let P:=Sum C D
  let L:=Option (D × X)
  ∀ F:Fin 9 → C → X, ((∀ i,Function.Injective fun x => (x.1,F i x)) ∧
  (∀ i,Function.Injective fun x => (x.2,F i x)) ∧
  (∀ i j,i≠j → Function.Injective fun x => (F i x,F j x))) →
  let c:D → C → X:=fun d x => d.elim x.1 fun i => i.elim x.2 fun j => F j x
  let E:L → P → Prop:=fun l p => l.elim (p.isRight=true) fun t => p.elim (fun x => c t.1 x=t.2) (·=t.1)
  let S:List P:=([(0,0),(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(2,4),(3,0),(3,1),(3,4),(3,5)]:List C).map Sum.inl ++ [.inr (some none),.inr (some (some 0)),.inr none]
  let R:List (List ℕ):=[[0,4,11,19,20,21,22],[0,5,12,23,24,25,26],[0,7,15,27,28,29,30,31],[0,10,16,32,33,34,35,36],[1,4,13,23,27,32,37],[1,5,14,19,28,33,38],[1,7,16,20,24,39,40,41],[1,8,18,21,25,29,34,42],[2,4,12,29,35,38,39],[2,5,11,30,32,40,42],[2,8,17,19,24,31,36,37],[2,9,18,22,26,27,33,41],[3,4,14,25,30,36,41],[3,5,13,22,31,34,39],[3,9,17,20,23,28,35,42],[3,10,15,21,26,37,38,40],[4,5,6,7,8,9,10],[6,11,12,13,14,15,16,17,18],[0,1,2,3,6]]
  ∀ m:Fin 43 ↪ L, (∀ d:Fin 19,∀ k:Fin 43,k.val∈R.get d → E (m k) (S[d.val]!)) →
  ∀ y:Fin 8 ↪ P, (∀ z,E (m 15) (y z) ∧ ∀ k:Fin 43,k.val∈([[4,24],[5,41],[1,35],[2,23],[8,20,33],[9,19,34],[22,36,42],[25,32,39]]:List (List ℕ))[z.val]! → E (m k) (y z)) → False

-- The remaining matching-B grids avoiding all three placements.
def H4 : Prop :=
  let X:=Fin 10
  let C:=X × X
  let D:=Option (Option (Fin 9))
  let P:=Sum C D
  let L:=Option (D × X)
  ∀ F:Fin 9 → C → X, let M:Finset C:={(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(0,2),(0,5),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5)}
  ((∀ i,Function.Injective fun x => (x.1,F i x)) ∧
  (∀ i,Function.Injective fun x => (x.2,F i x)) ∧
  (∀ i j,i≠j → Function.Injective fun x => (F i x,F j x)) ∧
  (∀ i c,let k:=(M.filter fun x => F i x=c).card
         if i.val=0 then k=0 ∨ k=2 else k=1 ∨ k=3)) →
  (∀ t∈({((0,0),(2,1)),((0,1),(2,0)),((1,0),(3,1)),((1,1),(3,0)),((0,2),(3,5)),((0,5),(1,2)),((2,3),(3,4)),((2,4),(1,3))}:Finset (C × C)), F 0 t.1=F 0 t.2) →
  (let c:D → C → X:=fun d x => d.elim x.1 fun i => i.elim x.2 fun j => F j x
  let E:L → P → Prop:=fun l p => l.elim (p.isRight=true) fun t => p.elim (fun x => c t.1 x=t.2) (·=t.1)
  let S:List P:=([(0,0),(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(2,4),(3,0),(3,1),(3,4),(3,5)]:List C).map Sum.inl ++ [.inr (some none),.inr (some (some 0)),.inr none]
  let R:List (List ℕ):=[[0,4,11,19,20,21,22],[0,5,12,23,24,25,26],[0,7,15,27,28,29,30,31],[0,10,16,32,33,34,35,36],[1,4,13,23,27,32,37],[1,5,14,19,28,33,38],[1,7,16,20,24,39,40,41],[1,8,18,21,25,29,34,42],[2,4,12,29,35,38,39],[2,5,11,30,32,40,42],[2,8,17,19,24,31,36,37],[2,9,18,22,26,27,33,41],[3,4,14,25,30,36,41],[3,5,13,22,31,34,39],[3,9,17,20,23,28,35,42],[3,10,15,21,26,37,38,40],[4,5,6,7,8,9,10],[6,11,12,13,14,15,16,17,18],[0,1,2,3,6]]
  ∀ m:Fin 43 ↪ L, (∀ d:Fin 19,∀ k:Fin 43,k.val∈R.get d → E (m k) (S[d.val]!)) →
  ∀ b∈([[[4,24],[5,41],[1,35],[2,20],[8,23,33],[9,19,34],[22,36,42],[25,32,39]],[[4,24],[5,41],[1,35],[2,23],[8,20,32],[9,19,34],[22,36,42],[25,33,39]],[[4,24],[5,41],[1,35],[2,23],[8,20,33],[9,19,34],[22,36,42],[25,32,39]]]:List (List (List ℕ))), ∀ y:Fin 8 ↪ P, (∀ z,E (m 15) (y z) ∧ ∀ k:Fin 43,k.val∈(b:List (List ℕ))[z.val]! → E (m k) (y z)) → False) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro c1 c2 c3 rest
  rintro ⟨F,v,m⟩
  apply rest F v
  · intro t ht
    apply m t
    change t ∈ (({((0,0),(2,1)),((0,1),(2,0)),((1,0),(3,1)),((1,1),(3,0))} : Finset ((Fin 10 × Fin 10) × (Fin 10 × Fin 10))) ∪
      {((0,2),(3,5)),((0,5),(1,2)),((2,3),(3,4)),((2,4),(1,3))})
    simp only [mem_union,mem_insert,mem_singleton] at ht ⊢
    tauto
  · dsimp only
    intro l hl b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact c1 F ⟨v.1,v.2.1,v.2.2.1⟩ l hl
    · exact c2 F ⟨v.1,v.2.1,v.2.2.1⟩ l hl
    · exact c3 F ⟨v.1,v.2.1,v.2.2.1⟩ l hl
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
