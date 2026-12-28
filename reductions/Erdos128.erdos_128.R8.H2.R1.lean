import OMAReductions.R_Erdos128_erdos_128_R8

/-! # Spectral matching surplus and three fixed hosts

A triangle-free graph with a q-edge induced matching and at most q negative
adjacency eigenvalues has exact signed matching contacts. Its matching Schur
complement is positive semidefinite with zero diagonal and therefore vanishes.
The 2q matching neighbourhoods are distinct. Opposite shores of any matching
coordinate induce a complete bipartite graph on the other neighbourhood types,
so one can fold a tag onto an opposite representative, or use one independent-set
star if only one shore is occupied.

The finite H1 asks for a common-neighbour extension of an arbitrary six marked
vertices to one of three concrete palettes: the 16-site Clebsch graph, the
11-site Andrásfai A4 or the 13-site H9 host (the latter two padded by isolates).
Thus the all-orders part through **six** extra neighbourhoods only needs sparse
halves in those three templates. H2 is their weighted/preimage sparse-half
problem; H3 is the strict surplus-seven-and-above part of the parent. This is
not an unrestricted solution. The Clebsch sparse-half theorem is due to
Ivan Reznikov; the Andrásfai case was formalized in OMA by @iskamag.
The remaining H9 template is also a member of the four-negative certificate.
The signed-matrix comparison is isolated in H4. H1 and H4 have independent complete Lean proofs; no claim is made here that H2 or H3 has been closed. -/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R8_H2_R1
open Matrix SimpleGraph Finset
/-- A common-neighbour palette for arbitrary six marked sites in a triangle-free graph. -/
def H1 : Prop := ∀ (V X:Type)[Fintype V][DecidableEq V][Fintype X](G:SimpleGraph V)[DecidableRel G.Adj],
 G.CliqueFree 3 → Nat.card X≤6 → ∀r:X→V,
 let A:Array (Array ℕ):=#[#[33046,16937,9289,6278,6241,9362,17044,33128,5761,10562,18724,34328,24856,37412,37954,26753],#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0],#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63,0,0,0]]
 let edge (t:Fin 3)(i j:Fin 16):Prop:=((A[t.val]?.getD #[])[i.val]?.getD 0).testBit j.val=true
 ∃t:Fin 3,∃f:X→Fin 16,(∀x y,G.Adj (r x) (r y) → edge t (f x) (f y)) ∧
 (∀v:V,∃a:Fin 16,∀x,G.Adj v (r x) → edge t a (f x))

/-- The weighted (arbitrary finite preimage) sparse-half assertions of three fixed graphs. -/
def H2 : Prop := ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
 (let A:Array (Array ℕ):=#[#[33046,16937,9289,6278,6241,9362,17044,33128,5761,10562,18724,34328,24856,37412,37954,26753],#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0],#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63,0,0,0]]
  ∃t:Fin 3,∃f:V→Fin 16,∀u v,G.Adj u v →
   ((A[t.val]?.getD #[])[(f u).val]?.getD 0).testBit (f v).val=true) →
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- Only graphs with seven or more additional neighbourhoods remain outside the palettes. -/
def H3 : Prop := ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],G.CliqueFree 3 →
 Even (Fintype.card V) → (∃q:ℕ,(q=0 ∨ 2^q≤Fintype.card V) ∧
 {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=q ∧ (Set.range G.neighborSet).ncard≤3*q ∧
 2*q+7≤(Set.range G.neighborSet).ncard ∧
 ∃e:(Fin q ⊕ Fin q)↪V,∀i j,G.Adj (e i) (e j) ↔ i=Sum.elim Sum.inr Sum.inl j) →
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- The signed contact characterization for a saturating induced matching. -/
def H4 : Prop := ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
 G.CliqueFree 3 → ∀(q:ℕ)(e:(Fin q⊕Fin q)→V),
 (∀i j,G.Adj (e i) (e j) ↔ i=Sum.elim Sum.inr Sum.inl j) →
 {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q →∀u v,
 G.Adj u v ↔ ∃i:Fin q⊕Fin q,G.Adj u (e (Sum.elim Sum.inr Sum.inl i)) ∧ G.Adj v (e i)

section
namespace ErdosMatchStar28
open SimpleGraph Finset
variable {V X T:Type} {k:ℕ} (G:SimpleGraph V) (H:SimpleGraph T) (r:X→V) (e:(Fin k⊕Fin k)→V)
theorem fold_to (edge:∃a b:T,H.Adj a b)
 (base:∀i j,G.Adj (e i) (e j) ↔ i=(Sum.elim Sum.inr Sum.inl) j)
 (covered:∀v:V,∃s:X⊕(Fin k⊕Fin k),G.neighborSet v=G.neighborSet (Sum.elim r e s))
 (opposed:∀(i:(Fin k⊕Fin k)) (x y:X),G.Adj (e i) (r x)→G.Adj (e ((Sum.elim Sum.inr Sum.inl) i)) (r y)→G.Adj (r x) (r y))
 (f:X→T) (hom:∀x y,G.Adj (r x) (r y)→H.Adj (f x) (f y))
 (star:∀i:(Fin k⊕Fin k),∃t:T,∀x,G.Adj (e i) (r x)→H.Adj t (f x)):
 ∃F:V→T,∀u v,G.Adj u v → H.Adj (F u) (F v):=by
 let sw:Fin k⊕Fin k→Fin k⊕Fin k:=Sum.elim Sum.inr Sum.inl
 have ss (i:Fin k⊕Fin k):sw (sw i)=i:=by cases i<;>rfl

 classical
 obtain ⟨a,b,ab⟩:=edge
 let S (i:(Fin k⊕Fin k)):Prop:=∃x,G.Adj (e i) (r x)
 let side:(Fin k⊕Fin k)→T:=Sum.elim (fun _=>a) (fun _=>b)
 let clr (i:(Fin k⊕Fin k)):T:=if h:S (sw i) then f h.choose else if S i then (star i).choose else side i
 have inc (i:(Fin k⊕Fin k)) (x:X) (h:G.Adj (e i) (r x)):H.Adj (clr i) (f x):=by
  by_cases op:S (sw i)
  · rw[show clr i=f op.choose by simp[clr,op]]
    exact hom _ _ (opposed i _ _ h op.choose_spec).symm
  · have ac:S i:=⟨x,h⟩
    rw[show clr i=(star i).choose by simp[clr,op,ac]];exact (star i).choose_spec x h
 have opposite (i:(Fin k⊕Fin k)):H.Adj (clr i) (clr (sw i)):=by
  by_cases h:S i
  · rw[show clr (sw i)=f h.choose by simp[ss,clr,h]];exact inc i _ h.choose_spec
  · by_cases j:S (sw i)
    · rw[show clr i=f j.choose by simp[clr,j]];exact (inc (sw i) _ j.choose_spec).symm
    · have off:clr i=side i:=by simp[clr,h,j]
      have off':clr (sw i)=side (sw i):=by simp[ss,clr,h,j]
      rw[off,off'];cases i
      · exact ab
      · exact ab.symm
 let tag (v:V):X⊕(Fin k⊕Fin k):=(covered v).choose
 let real:X⊕(Fin k⊕Fin k)→V:=Sum.elim r e
 let col:X⊕(Fin k⊕Fin k)→T:=Sum.elim f clr
 have rr (v:V):G.neighborSet v=G.neighborSet (real (tag v)):=(covered v).choose_spec
 have sur (u v:V) (ed:G.Adj u v):G.Adj (real (tag u)) (real (tag v)):=by
  have one: v∈G.neighborSet (real (tag u)):=by rw[←rr];exact ed
  have two: real (tag u)∈G.neighborSet (real (tag v)):=by rw[←rr];exact one.symm
  exact two.symm
 have lift : ∀u v:X⊕(Fin k⊕Fin k),G.Adj (real u) (real v)→H.Adj (col u) (col v):=by
  rintro (x|i) (y|j) h
  · exact hom _ _ h
  · exact (inc j x h.symm).symm
  · exact inc i y h
  · change G.Adj (e i) (e j) at h
    obtain eq: i=sw j:=(base i j).mp h
    subst i;exact (opposite j).symm
 exact ⟨fun v=>col (tag v),fun u v h=>lift _ _ (sur u v h)⟩
theorem representatives [Fintype V] (base:∀i j,G.Adj (e i) (e j) ↔ i=(Sum.elim Sum.inr Sum.inl) j):
 ∃(X:Type) (_ :Fintype X) (r:X→V),Nat.card X + 2*k = (Set.range G.neighborSet).ncard ∧
 (∀v:V,∃s:X⊕(Fin k⊕Fin k),G.neighborSet v=G.neighborSet (Sum.elim r e s)):=by
 let sw:Fin k⊕Fin k→Fin k⊕Fin k:=Sum.elim Sum.inr Sum.inl
 have ss (i:Fin k⊕Fin k):sw (sw i)=i:=by cases i<;>rfl

 classical
 let U:Set (Set V):=Set.range G.neighborSet
 let F:Set (Set V):=Set.range (fun i=>G.neighborSet (e i))
 let B:=U\F
 have sub:F⊆U:=by rintro _ ⟨i,rfl⟩;exact ⟨e i,rfl⟩
 have inject:Function.Injective (fun i=>G.neighborSet (e i)):=by
  intro i j h
  change G.neighborSet (e i)=G.neighborSet (e j) at h
  have ed:G.Adj (e i) (e (sw i)):=(base _ _).mpr (ss i).symm
  have ed':e (sw i) ∈ G.neighborSet (e j):=by rw[←h];exact ed
  simpa only[show (Sum.elim Sum.inr Sum.inl (sw i):Fin k⊕Fin k)=i from ss i] using ((base j (sw i)).mp ed').symm
 have cf:F.ncard=2*k:=by
  change (Set.range _).ncard=_;rw[Set.ncard_range_of_injective inject,Nat.card_eq_fintype_card]
  simp;omega
 have card:Nat.card B+2*k=U.ncard:=by
  rw[Nat.card_coe_set_eq,←cf];exact Set.ncard_sdiff_add_ncard_of_subset sub
 let r:B→V:=fun x=>x.property.1.choose
 have key (x:B):G.neighborSet (r x)=x.val:=x.property.1.choose_spec
 refine ⟨B,inferInstance,r,card,?_⟩
 intro v;by_cases hf:G.neighborSet v∈F
 · rcases hf with ⟨i,hi⟩;exact ⟨.inr i,hi.symm⟩
 · let s:B:=⟨G.neighborSet v,⟨⟨v,rfl⟩,hf⟩⟩
   exact ⟨.inl s,(key s).symm⟩
end ErdosMatchStar28

end
/-- Given signed matching contacts, fold all orders through the six-site palettes. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R8.H2 :=by
 intro palette known rest contact V _ _ G _ tri even hyp
 obtain ⟨q,many,cap,profiles,e,matching⟩:=hyp
 by_cases few:(Set.range G.neighborSet).ncard≤2*q+6
 · classical
   obtain ⟨X,xfin,r,num,cover⟩:=ErdosMatchStar28.representatives G e matching
   let _ :Fintype X:=xfin
   have small:Nat.card X≤6:=by omega
   let A:Array (Array ℕ):=#[#[33046,16937,9289,6278,6241,9362,17044,33128,5761,10562,18724,34328,24856,37412,37954,26753],#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0],#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63,0,0,0]]
   let edge (t:Fin 3)(i j:Fin 16):Prop:=((A[t.val]?.getD #[])[i.val]?.getD 0).testBit j.val=true
   have cert:∀t:Fin 3,(∀i j:Fin 16,edge t i j → edge t j i) ∧ (∀i:Fin 16,¬edge t i i) ∧
       ∃a b:Fin 16,edge t a b:=by decide +kernel
   obtain ⟨t,c,old,stars⟩:=palette V X G tri small r
   let J:SimpleGraph (Fin 16):={Adj:=edge t,symm:=⟨(cert t).1⟩,loopless:=⟨(cert t).2.1⟩}
   have opp:∀(i:Fin q⊕Fin q)(x y:X),G.Adj (e i) (r x) →
       G.Adj (e (Sum.elim Sum.inr Sum.inl i)) (r y) → G.Adj (r x) (r y):=by
    intro i x y v w
    exact ((contact V G tri q e matching cap.le (r y) (r x)).mpr
      ⟨i,w.symm,v.symm⟩).symm
   obtain ⟨f,hm⟩:=ErdosMatchStar28.fold_to G J r e (cert t).2.2 matching cover opp c old (fun i=>stars (e i))
   exact known V G ⟨t,f,hm⟩
 · exact rest V G tri even ⟨q,many,cap,profiles,by omega,e,matching⟩

end OMA.R_Erdos128_erdos_128_R8_H2_R1
