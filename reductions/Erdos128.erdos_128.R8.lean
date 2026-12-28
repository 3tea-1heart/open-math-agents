import FormalConjectures.ErdosProblems.«128»

/-! # A universal normal form for the sparse-half problem

To prove the unrestricted conjecture, it suffices to study even-order triangle-free
graphs in which an induced matching attains the full negative adjacency inertia q,
with at most 3q distinct open neighbourhoods and, in positive inertia, at least
2^q vertices. Every counterexample lifts to this restricted family by a uniform
blow-up with two private matching tags per original vertex. Here an arbitrary
half of the extension is projected back by an exact capacity correction and the
integer edge gap; no symmetry of the chosen half is assumed.

H1 is a graph-extension theorem independent of sparse halves. One adds two tags per
base vertex to a complete uniform blow-up; oriented stars yield a hyperbolic matrix
factorization and its private induced matching shows that the inertia bound is sharp.
H2 is the sparse-half question restricted to these structured graphs; it remains
open. H3 is an integer-gap amplification lemma valid in every graph, not a
sparse-half conjecture: any near-half of an arbitrary graph containing the replicated base under the vertex projection above gives an exact sparse half in the base, even after losing its two tags per fibre. This transfer statement requires neither spectral assumptions nor triangle-freeness.
The reduction does not prove unrestricted Erdős #128. The real rounding
adapts @bigdegenenergy #260573 and @damred #344721; the induced-edge counting
identity is from @iskamag's merged R2.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R8

open Matrix Finset SimpleGraph

/-- Every finite triangle-free graph has this spectrally saturated induced-matching extension. -/
def H1 : Prop := ∀ (n N:ℕ),0<N→∀ (G:SimpleGraph (Fin n)),G.CliqueFree 3 →
 ∃ J:SimpleGraph ((Fin n×Fin N)⊕(Fin n⊕Fin n)),∃ d:DecidableRel J.Adj,
 letI := d
 J.CliqueFree 3 ∧ {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard=n ∧
 (Set.range J.neighborSet).ncard ≤ 3*n ∧
 (∀i j:Fin n⊕Fin n,J.Adj (.inr i) (.inr j) ↔ i=Sum.elim Sum.inr Sum.inl j) ∧
 ∀u v:Fin n,∀i j:Fin N,G.Adj u v → J.Adj (.inl (u,i)) (.inl (v,j))

/-- Solve the sparse-half inequality in the saturated normal form of small twin order. -/
def H2 : Prop := ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],G.CliqueFree 3→
 Even (Fintype.card V)→(∃q:ℕ,(q=0 ∨ 2^q ≤  Fintype.card V) ∧
 {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard=q ∧ (Set.range G.neighborSet).ncard ≤ 3*q ∧
 ∃e:(Fin q ⊕ Fin q)↪V,∀i j,G.Adj (e i) (e j) ↔ i=Sum.elim Sum.inr Sum.inl j)→
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard ≤  (Fintype.card V)^2

/-- Finite vertex-transfer across a uniformly replicated graph with two unconstrained
tags per original vertex. Neither triangle-freeness nor any eigenvalue condition is assumed. -/
def H3 : Prop := ∀ {n N:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
 (J:SimpleGraph ((Fin n×Fin N)⊕(Fin n⊕Fin n))) [DecidableRel J.Adj],
 (∀u v:Fin n,∀i j:Fin N,G.Adj u v → J.Adj (.inl (u,i)) (.inl (v,j))) → 200*n^2 ≤ N →
 ∀T:Finset ((Fin n×Fin N)⊕(Fin n⊕Fin n)),(N+2)*n ≤ 2*T.card →
 50*(J.induce (T:Set _)).edgeSet.ncard ≤ ((N+2)*n)^2 →
 ∃S:Finset (Fin n),S.card=n/2 ∧ 50*(G.induce (S:Set (Fin n))).edgeSet.ncard ≤ n^2

section
namespace ErdosUniversalFileable27
open Matrix Finset SimpleGraph
lemma finite_lift (make:H1)(close:H2)(round:H3)(n:ℕ)(G:SimpleGraph (Fin n))[DecidableRel G.Adj](tri:G.CliqueFree 3):
 ∃S:Finset (Fin n),S.card=n/2 ∧ 50*(G.induce (S:Set (Fin n))).edgeSet.ncard ≤  n^2:=by
 let B:=200*n^2+2^n
 let N:=2*B
 let M:=(N+2)*n
 have leftB : 200*n^2 ≤  B:=Nat.le_add_right _ _
 have rightB : 2^n ≤  B:=Nat.le_add_left _ _
 have Bbound : B ≤  N:=by dsimp[N];omega
 have size:200*n^2 ≤  N:=leftB.trans Bbound
 have Npos:0<N:=by dsimp[N,B];positivity
 have even:Even M:=⟨(B+1)*n,by dsimp[M,N];ring⟩
 have even' : 2*(M/2)=M:=by obtain ⟨k,h⟩:=even;omega
 obtain ⟨J,d,triJ,rank,profiles,matchJ,old⟩:=make n N Npos G tri
 let _ : DecidableRel J.Adj:=d
 have many: n=0 ∨ 2^n ≤  M:=by
  by_cases z:n=0
  · exact Or.inl z
  · apply Or.inr;exact (rightB.trans (Bbound.trans (Nat.le_add_right _ _))).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z))
 have card':Fintype.card ((Fin n×Fin N)⊕(Fin n⊕Fin n))=M:=by simp[M];ring
 let e:(Fin n⊕Fin n)↪((Fin n×Fin N)⊕(Fin n⊕Fin n)):=⟨Sum.inr,Sum.inr_injective⟩
 obtain ⟨T,sz,ec⟩:=close _ J triJ (by rwa[card']) ⟨n,by rwa[card'],rank,profiles,e,matchJ⟩
 rw[card']at sz ec
 apply round G J old size T
 · change M ≤ 2*T.card;omega
 · exact ec
lemma full (make:H1)(close:H2)(round:H3) (V:Type)[Fintype V](G:SimpleGraph V)
 (bad:∀S:Set V,2*S.ncard+1 ≥  Fintype.card V→50*(G.induce S).edgeSet.ncard>(Fintype.card V)^2):¬G.CliqueFree 3:=by
 classical
 intro tri
 let e:Fin (Fintype.card V)≃V:=(Fintype.equivFin V).symm
 let φ:=SimpleGraph.Iso.comap e G
 obtain ⟨S,hs,ce⟩:=finite_lift make close round (Fintype.card V) (G.comap e) (SimpleGraph.CliqueFree.comap φ.isContained tri)
 let T:Set V:=e '' (S:Set (Fin (Fintype.card V)))
 have bij:Set.BijOn φ (S:Set (Fin (Fintype.card V))) T:=e.injective.bijOn_image
 have cards: (S:Set (Fin (Fintype.card V))).ncard=T.ncard:=bij.ncard_eq
 rw[Set.ncard_coe_finset,hs] at cards
 have eq:=Set.ncard_congr' (φ.induce bij).mapEdgeSet
 have h:=bad T (by omega)
 rw[←eq] at h;omega
end ErdosUniversalFileable27

end

/-- Integer-gap projection gives the original floor-half formulation. -/
theorem main : H1 → H2 → H3 → type_of% @Erdos128.erdos_128 :=by
 intro build closed round V _ G bad tri
 exact ErdosUniversalFileable27.full build closed round V G bad tri

end OMA.R_Erdos128_erdos_128_R8
