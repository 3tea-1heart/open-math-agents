import OMAStatements.S_ramsey_number_even_linked_double_stars
/- 全参数证明改编自 AFTD 的 even_linked_double_star_ramsey_conjecture 及其依赖
https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_ramsey_conjecture/
合并共用引理，展开偶圈证明中的算术步骤，最后将对称边关系转为上游图。 -/
namespace LinkedStars
open SimpleGraph Classical
open scoped BigOperators

-- Ramsey 性质与下界
def forces {α β:Type*} (F:SimpleGraph α) (H:SimpleGraph β) (N:ℕ):Prop:=
 ∀ G:SimpleGraph (Fin N),F.IsContained G∨H.IsContained Gᶜ
noncomputable def rnum {α β:Type*} (F:SimpleGraph α) (H:SimpleGraph β):ℕ:=
 sInf {N:ℕ | 0 < N∧forces F H N}
theorem forces_mono {α β:Type*} (F:SimpleGraph α) (H:SimpleGraph β)
  {N M:ℕ} (hle:N≤ M) (h:forces F H N):
  forces F H M:=by
 intro G
 let emb:Fin N ↪ Fin M:=Fin.castLEEmb hle
 let G':SimpleGraph (Fin N):=G.comap emb
 rcases h G' with hc | hc
 ·left
  obtain ⟨c⟩:=hc
  refine ⟨⟨⟨fun x=>emb (c.toHom x),?_⟩,?_⟩⟩
  ·intro x y hxy
   have h1:=c.toHom.map_adj hxy
   rwa [SimpleGraph.comap_adj] at h1
  ·exact emb.injective.comp c.injective'
 ·right
  obtain ⟨c⟩:=hc
  refine ⟨⟨⟨fun x=>emb (c.toHom x),?_⟩,?_⟩⟩
  ·intro x y hxy
   have h1:=c.toHom.map_adj hxy
   rw [SimpleGraph.compl_adj] at h1 ⊢
   refine ⟨?_,?_⟩
   ·intro heq
    exact h1.1 (emb.injective heq)
   ·intro h2
    exact h1.2 ((SimpleGraph.comap_adj).mpr h2)
  ·exact emb.injective.comp c.injective'
def Link (p n m:ℕ):SimpleGraph (Fin (2 * p) ⊕ Fin n ⊕ Fin m):=
 SimpleGraph.fromRel fun u v=>
  (∃ (i j:Fin (2 * p)),u=Sum.inl i∧v=Sum.inl j∧(i.val+1=j.val∨j.val+1=i.val))∨
  (∃ (i:Fin (2 * p)) (l:Fin n),i.val=0∧
   ((u=Sum.inl i∧v=Sum.inr (Sum.inl l))∨(u=Sum.inr (Sum.inl l)∧v=Sum.inl i)))∨
  (∃ (i:Fin (2 * p)) (r:Fin m),i.val+1=2 * p∧
   ((u=Sum.inl i∧v=Sum.inr (Sum.inr r))∨(u=Sum.inr (Sum.inr r)∧v=Sum.inl i)))
lemma clique_copy {V U:Type*} [Fintype U] (F:SimpleGraph U)
  (G:SimpleGraph V) (K:Finset V) (size:Fintype.card U≤ K.card) (cl:G.IsClique (K:Set V)):
  F.IsContained G:=by
 classical
 obtain ⟨f⟩:Nonempty (U ↪ ↥K):=Function.Embedding.nonempty_of_card_le (by simpa using size)
 let e:=f.trans (Function.Embedding.subtype _)
 refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
 intro i j h; exact cl (f i).property (f j).property (fun he=>h.ne (e.injective he))
def Z5 {V:Type*} (G:SimpleGraph V) (a:ℕ) (S:Finset V):Prop:=
 ∃ K⊆S,a≤ K.card∧G.IsClique (K:Set V)
lemma Z6 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (a:ℕ)
  {R S:Finset V} (x:V) (xs:x∈S) (sub:R⊆S.erase x) (ed:∀ v∈R,G.Adj x v):
  Z5 G a R→ Z5 G (a+1) S:=by
 rintro ⟨K,hK,hc,cl⟩
 have xK:x∉K:=fun h=>(Finset.mem_erase.mp (sub (hK h))).1 rfl
 refine ⟨insert x K,Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))),?_,?_⟩
 ·rw [Finset.card_insert_of_notMem xK]; omega
 ·rw [Finset.coe_insert]; exact cl.insert fun v hv _=>ed v (hK hv)
set_option maxHeartbeats 1600000 in
lemma finiteRamsey {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (a b:ℕ):∀ S:Finset V,2^(a+b)≤ S.card→
  Z5 G a S∨Z5 Gᶜ b S:=by
 classical
 have mono (K:SimpleGraph V) (j:ℕ) {R S:Finset V} (sub:R⊆S):
   Z5 K j R→ Z5 K j S:=fun ⟨X,hX,sz,cl⟩=>⟨X,hX.trans sub,sz,cl⟩
 induction a generalizing b with
 | zero=>exact fun S _=>Or.inl ⟨∅,Finset.empty_subset _,by simp,by simp⟩
 | succ a ia=>
  induction b with
  | zero=>exact fun S _=>Or.inr ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ b ib=>
   intro S hS
   let c:=2^(a+b+1)
   have size:2*c≤ S.card:=by
    dsimp [c]; have eq:a+1+(b+1)=(a+b+1)+1:=by omega
    rw [eq,pow_succ,Nat.mul_comm] at hS; exact hS
   have pos:0 < c:=by dsimp [c]; positivity
   obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0 < S.card by omega)
   let D:=S.erase x
   let R:=D.filter (G.Adj x)
   let B:=D.filter (fun v=>¬G.Adj x v)
   have parts:R.card+B.card=S.card-1:=by
    rw [show R.card+B.card=D.card from Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x),Finset.card_erase_of_mem hx]
   by_cases red:c≤ R.card
   ·rcases ia (b+1) R (by simpa [c,Nat.add_assoc] using red) with h|h
    ·exact Or.inl (Z6 G a x hx (Finset.filter_subset ..)
      (fun _ hv=>(Finset.mem_filter.mp hv).2) h)
    ·exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
   ·have blue:2^(a+1+b)≤ B.card:=by
     rw [show a+1+b=a+b+1 by omega]; change c≤ B.card; omega
    rcases ib B blue with h|h
    ·exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
    ·exact Or.inr (Z6 Gᶜ b x hx (Finset.filter_subset ..) (by
      intro v hv; obtain ⟨vd,neg⟩:=Finset.mem_filter.mp hv
      exact ⟨(Finset.mem_erase.mp vd).1.symm,neg⟩) h)
lemma forces_at_rnum {U:Type*} [Fintype U] (F:SimpleGraph U):
  forces F F (rnum F F):=by
 let a:=Fintype.card U
 let N:=2^(a+a)
 have existsN:{N:ℕ | 0 < N∧forces F F N}.Nonempty:=by
  refine ⟨N,by dsimp [N]; positivity,?_⟩
  intro G
  rcases finiteRamsey G a a Finset.univ (by simp [N]) with ⟨K,_,sz,cl⟩|⟨K,_,sz,cl⟩
  ·exact Or.inl (clique_copy F G K sz cl)
  ·exact Or.inr (clique_copy F Gᶜ K sz cl)
 exact (Nat.sInf_mem existsN).2
lemma Z9 {V:Type*} {G:SimpleGraph V} (f:V→ Prop)
  (edges:∀ x y,G.Adj x y→(f x↔ f y)) (conn:G.Connected) (v w:V):f v↔ f w:=by
 obtain ⟨P⟩:=conn.preconnected v w
 induction P with
 | nil=>rfl
 | cons e P ih=>exact (edges _ _ e).trans ih
set_option maxHeartbeats 1600000 in
lemma Z10 {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) (X Y:Finset V) (conn:G.Connected)
  (part:∀ v,v∈Y↔ v∉X)
  (bip:∀ ⦃u v:V⦄,G.Adj u v→(u∈X∧v∈Y)∨(u∈Y∧v∈X))
  (i j:ℕ) (hi:i < Fintype.card V) (hj:j < Fintype.card V)
  (block:¬ ((X.card≤ i∧Y.card≤ j)∨(X.card≤ j∧Y.card≤ i))):
  i+j+1≤ rnum G G:=by
 classical
 let N:=i+j
 obtain ⟨A,_,ac⟩:=Finset.exists_subset_card_eq (s:=(Finset.univ:Finset (Fin N))) (n:=i)
  (by simp [N])
 let B:=Aᶜ
 have bc:B.card=j:=by have h:=Finset.card_compl_add_card A; simp only [Fintype.card_fin] at h; dsimp [B,N] at *; omega
 let K:SimpleGraph (Fin N):=⟨fun v w=>v≠w∧(v∈A↔ w∈A),
  ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h=>h.1 rfl⟩⟩
 by_contra! small
 have hprop:=forces_mono G G (show rnum G G≤ N by dsimp [N]; omega)
  (forces_at_rnum G) K
 obtain ⟨u⟩:=conn.nonempty
 rcases hprop with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
 ·have same:=Z9 (fun v=>f v∈A) (fun x y e=>(f.toHom.map_rel' e).2) conn
  by_cases h:f u∈A
  ·let g:V ↪ ↥A:=⟨fun v=>⟨f v,(same v u).mpr h⟩,fun v w eq=>f.injective (congrArg Subtype.val eq)⟩
   have c:=Fintype.card_le_of_embedding g
   simp only [Fintype.card_coe,ac] at c; omega
  ·let g:V ↪ ↥B:=⟨fun v=>⟨f v,Finset.mem_compl.mpr (fun hv=>h ((same v u).mp hv))⟩,
     fun v w eq=>f.injective (congrArg Subtype.val eq)⟩
   have c:=Fintype.card_le_of_embedding g
   simp only [Fintype.card_coe,bc] at c; omega
 ·have same:=Z9 (G:=G) (fun v=>v∈X↔ f v∈A) (by
   intro v w edge
   have col:=f.toHom.map_rel' edge
   have diff:¬(f v∈A↔ f w∈A):=fun h=>col.2 ⟨col.ne,h⟩
   have pq:=bip edge
   rw [part v,part w] at pq
   tauto) conn
  have cnt (U:Finset V) (S:Finset (Fin N)) (sub:∀ v∈U,f v∈S):U.card≤ S.card:=by
   let e:↥U ↪ ↥S:=⟨fun v=>⟨f v.val,sub v.val v.property⟩,fun _ _ h=>Subtype.ext (f.injective (congrArg Subtype.val h))⟩
   simpa using Fintype.card_le_of_embedding e
  apply block
  by_cases pos:u∈X↔ f u∈A
  ·have eq (v):=(same v u).mpr pos
   exact Or.inl ⟨ac ▸ cnt X A (fun v h=>(eq v).mp h),
    bc ▸ cnt Y B (fun v h=>Finset.mem_compl.mpr (fun ha=>(part v).mp h ((eq v).mpr ha)))⟩
  ·have neg (v):¬(v∈X↔ f v∈A):=fun hh=>pos ((same v u).mp hh)
   exact Or.inr ⟨bc ▸ cnt X B (fun v h=>Finset.mem_compl.mpr (fun ha=>neg v (iff_of_true h ha))),
    ac ▸ cnt Y A (fun v h=>Classical.byContradiction (fun ha=>neg v (iff_of_false ((part v).mp h) ha)))⟩
theorem bipartite_lower {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) (X Y:Finset V)
  (h_conn:G.Connected)
  (h_disj:Disjoint X Y)
  (h_cov:X∪Y=Finset.univ)
  (h_bip:∀ ⦃u v:V⦄,G.Adj u v→(u∈X∧v∈Y)∨(u∈Y∧v∈X))
  (h_order:Y.card≤ X.card):
  max (2 * X.card - 1) (Fintype.card V+Y.card - 1)≤
   rnum G G:=by
 have hxy:X.card+Y.card=Fintype.card V:=by rw [←Finset.card_union_of_disjoint h_disj,h_cov,Finset.card_univ]
 have part (v):v∈Y↔ v∉X:=by
  have inU:v∈X∪Y:=h_cov ▸ Finset.mem_univ v
  exact ⟨fun vy vx=>Finset.disjoint_left.mp h_disj vx vy,fun vx=>(Finset.mem_union.mp inU).resolve_left vx⟩
 have h1:2*X.card-1≤ rnum G G:=by
  by_cases z:X.card=0
  ·omega
  have h:=Z10 G X Y h_conn part h_bip (X.card-1) (X.card-1) (by omega) (by omega) (by omega)
  omega
 refine max_le h1 ?_
 by_cases z:Y.card=0
 ·omega
 have h:=Z10 G X Y h_conn part h_bip (Fintype.card V-1) (Y.card-1) (by omega) (by omega) (by omega)
 omega
theorem Z12 (p n m:ℕ):
  Fintype.card (Fin (2 * p) ⊕ Fin n ⊕ Fin m)=2 * p+n+m:=by simp <;> omega
set_option maxHeartbeats 1600000 in
theorem link_bipartition (p n m:ℕ) (hp:1≤ p):
  ∃ (X Y:Finset (Fin (2 * p) ⊕ Fin n ⊕ Fin m)),
   (Link p n m).IsBipartiteWith (X:Set (Fin (2 * p) ⊕ Fin n ⊕ Fin m)) (Y:Set (Fin (2 * p) ⊕ Fin n ⊕ Fin m))∧
   X∪Y=Finset.univ∧X.card=n+p∧Y.card=m+p:=by
 classical
 let V:=Fin (2*p) ⊕ Fin n ⊕ Fin m
 let parity (v:V):Bool:=match v with
  | .inl i=>decide (i.val%2=1)
  | .inr (.inl _)=>true
  | .inr (.inr _)=>false
 let X:=Finset.univ.filter fun v=>parity v=true
 let Y:=Xᶜ
 have mx (v:V):v∈X↔ parity v=true:=by simp [X]
 have my (v:V):v∈Y↔ parity v=false:=by simp [Y,mx]
 have count (b:ℕ) (hb:b < 2):(Finset.univ.filter (fun i:Fin (2*p)=>i.val%2=b)).card=p:=by
  let e:Fin p ↪ Fin (2*p):=⟨fun i=>⟨2*i.val+b,by omega⟩,fun i j eq=>by
   have h:=congrArg Fin.val eq; apply Fin.ext; change 2*i.val+b=2*j.val+b at h; omega⟩
  have eq:Finset.univ.filter (fun i:Fin (2*p)=>i.val%2=b)=Finset.univ.map e:=by
   ext i; constructor
   ·intro h; have h':=(Finset.mem_filter.mp h).2
    exact Finset.mem_map.mpr ⟨⟨i.val/2,by omega⟩,Finset.mem_univ _,Fin.ext (by change 2*(i.val/2)+b=i.val; omega)⟩
   ·intro h; obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (2*j.val+b)%2=b; omega⟩
  simp [eq]
 have bip:∀ ⦃v w:V⦄,(Link p n m).Adj v w→ parity v≠parity w:=by
  intro v w edge
  rcases edge.2 with h|h <;>
   rcases h with ⟨i,j,rfl,rfl,edge⟩ | ⟨i,j,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [parity]
  all_goals by_cases odd:i.val%2=1 <;> simp [odd] <;> omega
 have xcard:X.card=n+p:=by
  let o:Fin (2*p) ↪ V:=Function.Embedding.inl
  let l:Fin n ↪ V:=Function.Embedding.inl.trans Function.Embedding.inr
  let O:=(Finset.univ.filter (fun i:Fin (2*p)=>i.val%2=1)).map o
  let L:=Finset.univ.map l
  have oo (i:Fin (2*p)):o i=Sum.inl i:=rfl
  have ll (a:Fin n):l a=Sum.inr (Sum.inl a):=rfl
  have eq:X=O∪L:=by
   ext v; cases v with
   | inl i=>
    simp [X,parity,O,L,oo,ll] <;> exact ⟨fun h=>⟨i,h,rfl⟩,fun ⟨a,h,eq⟩=>Sum.inl.inj eq ▸ h⟩
   | inr v=>cases v <;> simp [X,parity,O,L,oo,ll] <;> (intro x h; cases h)
  have dis:Disjoint O L:=Finset.disjoint_left.mpr (by
   intro v h h'; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; obtain ⟨j,_,eq⟩:=Finset.mem_map.mp h'; cases eq)
  rw [eq,Finset.card_union_of_disjoint dis]
  simp [O,L,count 1 (by omega),Nat.add_comm]
 refine ⟨X,Y,⟨by simpa only [Finset.disjoint_coe] using (disjoint_compl_right:Disjoint X Y),?_⟩,
  by simp [Y],xcard,?_⟩
 ·intro v w e
  change (v∈X∧w∈Y)∨(v∈Y∧w∈X)
  simp only [mx,my]
  have ne:=bip e; cases h₁:parity v <;> cases h₂:parity w <;> simp_all
 ·have total:=Finset.card_compl_add_card X
  change Y.card+X.card=Fintype.card V at total
  simp only [V,Fintype.card_sum,Fintype.card_fin,xcard] at total
  omega
theorem link_connected (p n m:ℕ) (hp:1≤ p):
  (Link p n m).Connected:=by
 let G:=Link p n m
 let u:Fin (2*p):=⟨0,by omega⟩
 let z:Fin (2*p):=⟨2*p-1,by omega⟩
 let f:pathGraph (2*p) →g G:=⟨Sum.inl,fun {i j} h=>⟨fun eq=>h.ne (Sum.inl.inj eq),
  Or.inl (Or.inl ⟨i,j,rfl,rfl,pathGraph_adj.mp h⟩)⟩⟩
 have path (i:Fin (2*p)):G.Reachable (.inl u) (.inl i):=
  ((pathGraph_preconnected (2*p)) u i).map f
 apply (connected_iff_exists_forall_reachable _).mpr
 refine ⟨Sum.inl u,?_⟩
 rintro (i|l|r)
 ·exact path i
 ·exact (show G.Adj (.inl u) (.inr (.inl l)) from
   ⟨by simp,Or.inl (Or.inr (.inl ⟨u,l,rfl,.inl ⟨rfl,rfl⟩⟩))⟩).reachable
 ·exact (path z).trans (show G.Adj (.inl z) (.inr (.inr r)) from
   ⟨by simp,Or.inl (Or.inr (.inr ⟨z,r,by dsimp [z]; omega,.inl ⟨rfl,rfl⟩⟩))⟩).reachable
theorem lowerBound (p n m:ℕ)
  (hnm:m≤ n) (hp:1≤ p):
  max (2 * n+2 * p - 1) (n+2 * m+3 * p - 1)≤
   rnum (Link p n m) (Link p n m):=by
 obtain ⟨X,Y,bip,cov,xc,yc⟩:=link_bipartition p n m hp
 have lb:=bipartite_lower _ X Y (link_connected p n m hp)
  (Finset.disjoint_coe.mp bip.disjoint) cov (fun {_ _} e=>bip.mem_of_adj e) (by omega)
 rw [xc,yc,Z12] at lb
 omega
section
open Fin.NatCast
lemma fromArrays {V:Type*} {G:SimpleGraph V} {p n m:ℕ}
  (path:Fin (2*p)→ V) (left:Fin n→ V) (right:Fin m→ V)
  (hinj:Function.Injective (Sum.elim path (Sum.elim left right)))
  (hp:∀ i j:Fin (2*p),i.val+1=j.val→ G.Adj (path i) (path j))
  (hl:∀ i:Fin (2*p),i.val=0→∀ l,G.Adj (path i) (left l))
  (hr:∀ i:Fin (2*p),i.val+1=2*p→∀ l,G.Adj (path i) (right l)):
  (Link p n m).IsContained G:=by
 let f:=Sum.elim path (Sum.elim left right)
 refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
 intro x y h
 rcases h.2 with h | h <;>
  rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
 all_goals dsimp [f]
 all_goals first
  | exact hp _ _ (by assumption)
  | exact (hp _ _ (by assumption)).symm
  | exact hl _ (by assumption) _
  | exact (hl _ (by assumption) _).symm
  | exact hr _ (by assumption) _
  | exact (hr _ (by assumption) _).symm
lemma Z17 {α β γ:Type*} {f:α→γ} {g:β→γ}
  (hf:Function.Injective f) (hg:Function.Injective g) (h:∀ i j,f i≠g j):
  Function.Injective (Sum.elim f g):=by
 rintro (x|x) (y|y) he
 ·exact congrArg Sum.inl (hf he)
 ·exact (h x y he).elim
 ·exact (h y x he.symm).elim
 ·exact congrArg Sum.inr (hg he)
lemma Z18 {V:Type*} [DecidableEq V] (L R:Finset V) (n m:ℕ)
  (hl:n≤ L.card) (hr:m≤ R.card) (hu:n+m≤(L∪R).card):
  ∃ B⊆R,B.card=m∧n≤(L \ B).card:=by
 by_cases h:m≤(R \ L).card
 ·obtain ⟨B,hB,hc⟩:=Finset.exists_subset_card_eq h
  refine ⟨B,hB.trans Finset.sdiff_subset,hc,?_⟩
  have he:L \ B=L:=by
   ext v; simp only [Finset.mem_sdiff]
   exact ⟨And.left,fun hv=>⟨hv,fun hb=>(Finset.mem_sdiff.mp (hB hb)).2 hv⟩⟩
  rwa [he]
 ·obtain ⟨B,hinc,hB,hc⟩:=Finset.exists_subsuperset_card_eq Finset.sdiff_subset (by omega:(R \ L).card≤ m) hr
  refine ⟨B,hB,hc,?_⟩
  have he:L \ B=(L∪R) \ B:=by
   ext v; simp only [Finset.mem_sdiff,Finset.mem_union]
   exact ⟨fun h=>⟨Or.inl h.1,h.2⟩,fun h=>⟨h.1.elim id
    (fun hr=>by_contra fun hl=>h.2 (hinc (Finset.mem_sdiff.mpr ⟨hr,hl⟩))),h.2⟩⟩
  rw [he,Finset.card_sdiff_of_subset (hB.trans Finset.subset_union_right),hc]
  omega
lemma Z19 {V:Type*} (S:Finset V) (k:ℕ) (h:k≤ S.card):
  ∃ f:Fin k ↪ V,∀ i,f i∈S:=by
 classical
 have he:Nonempty (Fin k ↪ ↥S):=Function.Embedding.nonempty_of_card_le (by simpa using h)
 obtain ⟨e⟩:=he
 exact ⟨e.trans (Function.Embedding.subtype _),fun i=>(e i).property⟩

-- 路径端点的叶子分配
theorem attachLeaves {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (p n m:ℕ) (hp:0 < p) (P:Fin (2*p) ↪ V)
  (hpath:∀ i j,i.val+1=j.val→ G.Adj (P i) (P j))
  (L R:Finset V) (hl:n≤ L.card) (hr:m≤ R.card) (hu:n+m≤(L∪R).card)
  (hle:∀ v∈L,v∉Set.range P∧G.Adj (P ⟨0,by omega⟩) v)
  (hre:∀ v∈R,v∉Set.range P∧G.Adj (P ⟨2*p-1,by omega⟩) v):
  (Link p n m).IsContained G:=by
 obtain ⟨B,hB,hc,hrem⟩:=Z18 L R n m hl hr hu
 obtain ⟨g,hg⟩:=Z19 (L \ B) n hrem
 obtain ⟨f,hf⟩:=Z19 B m hc.ge
 apply fromArrays P g f
 ·apply Z17 P.injective (Z17 g.injective f.injective ?_)
  ·rintro i (j|j) h
   ·exact (hle _ (Finset.mem_sdiff.mp (hg j)).1).1 ⟨i,h⟩
   ·exact (hre _ (hB (hf j))).1 ⟨i,h⟩
  ·intro i j he; exact (Finset.mem_sdiff.mp (hg i)).2 (he ▸ hf j)
 ·exact hpath
 ·intro i hi j
  have he:i=⟨0,by omega⟩:=Fin.ext hi
  rw [he]; exact (hle _ (Finset.mem_sdiff.mp (hg j)).1).2
 ·intro i hi j
  have he:i=⟨2*p-1,by omega⟩:=Fin.ext (by dsimp; omega)
  rw [he]; exact (hre _ (hB (hf j))).2
theorem reduceArm (p n m M:ℕ) (hm:m≤ M):
  (Link p n m).IsContained (Link p n M):=by
 let path (i:Fin (2*p)):Fin (2*p) ⊕ Fin n ⊕ Fin M:=.inl i
 let left (i:Fin n):Fin (2*p) ⊕ Fin n ⊕ Fin M:=.inr (.inl i)
 let right (i:Fin m):Fin (2*p) ⊕ Fin n ⊕ Fin M:=.inr (.inr (i.castLE hm))
 apply fromArrays path left right
 ·apply Z17 Sum.inl_injective
  ·apply Z17 (f:=left) (g:=right)
   ·intro i j h; exact Sum.inl.inj (Sum.inr.inj h)
   ·intro i j h
    have hh:i.castLE hm=j.castLE hm:=Sum.inr.inj (Sum.inr.inj h)
    exact Fin.ext (congrArg (fun a:Fin M=>a.val) hh)
   ·intro i j h; cases h
  ·rintro i (j|j) h <;> cases h
 ·intro i j h
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl h⟩)⟩
  intro he; have:=congrArg Fin.val (Sum.inl.inj he); omega
 ·intro i hi l
  exact ⟨by simp [path,left],Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩
 ·intro i hi l
  exact ⟨by simp [path,right],Or.inl (Or.inr (.inr ⟨i,l.castLE hm,hi,.inl ⟨rfl,rfl⟩⟩))⟩
lemma Z22 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (p n m:ℕ)
  (hk:0 < p) (P:List V) (plen:P.length=2*p) (pn:P.Nodup) (path:P.IsChain G.Adj)
  (u z:V) (first:P.head?=some u) (last:P.getLast?=some z)
  (L R:Finset V) (ln:n≤ L.card) (rm:m≤ R.card) (lr:Disjoint L R)
  (leaves:∀ x∈L,x∉P∧G.Adj u x) (ends:∀ x∈R,x∉P∧G.Adj z x):
  (Link p n m).IsContained G:=by
 let e:Fin (2*p) ↪ V:=⟨fun i=>P.get ⟨i.val,by omega⟩,fun i j h=>
  Fin.ext (congrArg (fun z:Fin P.length=>z.val) (pn.injective_get h))⟩
 have ed i j (hij:i.val+1=j.val):G.Adj (e i) (e j):=by
  have he:=List.isChain_iff_getElem.mp path i.val (by omega)
  change G.Adj P[i.val] P[j.val]; simpa only [hij] using he
 have h0:e ⟨0,by omega⟩=u:=by
  cases P with
  | nil=>simp at first
  | cons v l=>exact Option.some.inj first
 have pne:P≠[]:=by rintro rfl; simp at first
 have h1:e ⟨2*p-1,by omega⟩=z:=by
  rw [List.getLast?_eq_getLast_of_ne_nil pne] at last
  have he:(⟨2*p-1,by omega⟩:Fin P.length)=⟨P.length-1,by omega⟩:=Fin.ext (by dsimp; omega)
  change P.get _=z; rw [he]; simpa only [List.getLast_eq_getElem,List.get_eq_getElem] using Option.some.inj last
 apply attachLeaves G p n m hk e ed L R ln rm
  (by rw [Finset.card_union_of_disjoint lr]; omega)
 ·intro x hx
  refine ⟨?_,h0 ▸ (leaves _ hx).2⟩; rintro ⟨i,rfl⟩; exact (leaves _ hx).1 (List.get_mem ..)
 ·intro x hx
  refine ⟨?_,h1 ▸ (ends _ hx).2⟩; rintro ⟨i,rfl⟩; exact (ends _ hx).1 (List.get_mem ..)
set_option maxHeartbeats 1600000 in
theorem anchors {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (p n m:ℕ) (hp:2≤ p) (u v z:V) (T:List V) (X Y:Finset V)
  (hlen:(u::v::T).length=2*(p-1)) (hn:(u::v::T).Nodup) (hpath:(u::v::T).IsChain G.Adj)
  (hend:(v::T).getLast?=some z) (hX:X.card=n+2) (hY:Y.card=m) (hXY:Disjoint X Y)
  (hx:∀ x∈X,x∉u::v::T∧G.Adj u x) (hy:∀ y∈Y,y∉u::v::T∧G.Adj z y)
  (noTree:¬ (Link p n m).IsContained G):
  ∃ A⊆X,A.card=n+1∧∃ b,b∉A∧b≠u∧(b=v∨b∈X)∧
   (∀ a∈A,Gᶜ.Adj b a)∧
   ∀ w,w∉u::v::T→ w∉X→ w∉Y→∃ a∈A,Gᶜ.Adj w a:=by
 classical
 have vu:v≠u:=fun he=>(List.nodup_cons.mp hn).1 (by rw [←he]; simp)
 have notmem (w) (hw:w∈X):w≠u∧w≠v∧w∉T:=by simpa using (hx _ hw).1
 have ext (A:Finset V) (sub:A⊆X) (size:A.card=n+1) (w:V)
   (wp:w∉u::v::T) (wx:w∉X) (wy:w∉Y):∃ a∈A,Gᶜ.Adj w a:=by
  by_contra! ha
  have wa a (ha':a∈A):G.Adj w a:=by
   by_contra hh
   exact ha a ha' ⟨fun he=>wx (he ▸ sub ha'),hh⟩
  obtain ⟨a,am⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
  have ax:=sub am
  apply noTree
  apply Z22 G p n m (by omega) (w::a::u::v::T) (by simp at hlen ⊢; omega)
   (by simp only [List.nodup_cons,List.mem_cons,not_or] at *; grind)
   (by apply List.IsChain.cons_cons (wa a am); exact List.IsChain.cons_cons (hx a ax).2.symm hpath)
   w z rfl (by simpa only [List.getLast?_cons_cons] using hend)
   (A.erase a) Y (by rw [Finset.card_erase_of_mem am]; omega) hY.ge
   (Finset.disjoint_left.mpr fun x h y=>Finset.disjoint_left.mp hXY (sub (Finset.mem_erase.mp h).2) y)
  ·intro x h; obtain ⟨ne,mA⟩:=Finset.mem_erase.mp h
   exact ⟨by simp [ne,(hx x (sub mA)).1,show x≠w by rintro rfl; exact wx (sub mA)],wa x mA⟩
  ·intro y h
   have ya:y≠a:=fun he=>Finset.disjoint_left.mp hXY ax (he ▸ h)
   have yw:y≠w:=by rintro rfl; exact wy h
   exact ⟨by simp [yw,ya,(hy y h).1],(hy y h).2⟩
 by_cases vhit:∃ x∈X,G.Adj v x
 ·obtain ⟨x,xm,vx⟩:=vhit
  let A:=X.erase x
  have sub:A⊆X:=Finset.erase_subset .. 
  have size:A.card=n+1:=by simp [A,Finset.card_erase_of_mem xm,hX]
  refine ⟨A,sub,size,x,by simp [A],(notmem x xm).1,Or.inr xm,?_,ext A sub size⟩
  intro a am
  obtain ⟨ax,ahX⟩:=Finset.mem_erase.mp am
  refine ⟨ax.symm,?_⟩
  intro red
  apply noTree
  let L:=A.erase a
  have hls:L⊆X:=(Finset.erase_subset ..).trans sub
  have hT:=List.nodup_cons.mp hn
  have hnew:(u::a::x::v::T).Nodup:=by
   have xa:=notmem x xm; have aa:=notmem a ahX
   simp only [List.nodup_cons,List.mem_cons,not_or] at hn ⊢; grind
  apply Z22 G p n m (by omega) (u::a::x::v::T) (by simp at hlen ⊢; omega) hnew
   (List.IsChain.cons_cons (hx a ahX).2 (List.IsChain.cons_cons red.symm (List.IsChain.cons_cons vx.symm hpath.tail)))
   u z rfl (by simpa only [List.getLast?_cons_cons] using hend) L Y
   (by dsimp [L]; rw [Finset.card_erase_of_mem am,size]; omega) hY.ge
   (Finset.disjoint_left.mpr fun y h y'=>Finset.disjoint_left.mp hXY (hls h) y')
  ·intro w hw
   have ha':=(Finset.mem_erase.mp hw).1
   have hx':=(Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
   have old:=(hx w (hls hw)).1
   simp only [List.mem_cons,not_or] at old
   exact ⟨by simp [old,ha',hx'],(hx w (hls hw)).2⟩
  ·intro w hw
   have off (a) (ha:a∈X):w≠a:=by rintro rfl; exact Finset.disjoint_left.mp hXY ha hw
   have old:=(hy w hw).1; simp only [List.mem_cons,not_or] at old
   exact ⟨by simp [old,off _ ahX,off _ xm],(hy w hw).2⟩
 ·obtain ⟨A,sub,size⟩:=Finset.exists_subset_card_eq (show n+1≤ X.card by omega)
  refine ⟨A,sub,size,v,fun h=>(notmem v (sub h)).2.1 rfl,vu,Or.inl rfl,?_,ext A sub size⟩
  intro a h; exact ⟨(notmem a (sub h)).2.1.symm,fun e=>vhit ⟨a,sub h,e⟩⟩
lemma greedy {V:Type*} [DecidableEq V] {k:ℕ}
  (pool:Fin k→ Finset V) (h:∀ i,i.val < (pool i).card):
  ∃ f:Fin k ↪ V,∀ i,f i∈pool i:=by
 induction k with
 | zero=>exact ⟨Function.Embedding.ofIsEmpty,fun i=>i.elim0⟩
 | succ k ih=>
  obtain ⟨f,hf⟩:=ih (fun i=>pool i.castSucc) (fun i=>h i.castSucc)
  have hcard:(Finset.univ.map f).card < (pool (Fin.last k)).card:=by
   simpa using h (Fin.last k)
  obtain ⟨z,hz,hnew⟩:=Finset.exists_mem_notMem_of_card_lt_card hcard
  have hnot:z∉Set.range f:=by
   rintro ⟨i,rfl⟩; exact hnew (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨⟨Fin.snoc f z,Fin.snoc_injective_of_injective f.injective hnot⟩,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  ·simpa using hz
  ·simpa using hf j
lemma Z25 {V:Type*} (S B:Finset V) (k:ℕ) (hS:S.card=k)
  (hB:B⊆S) (hsmall:2*B.card≤ k):
  ∃ X:Fin k ↪ V,Finset.univ.map X=S∧∀ i,X i∉B∨X (finRotate k i)∉B:=by
 classical
 let e:=(Finset.equivFinOfCardEq hS).symm
 let idx (b:↥B):=e.symm ⟨b.val,hB b.property⟩
 let pos (b:↥B):Fin k:=⟨2*(B.equivFin b).val,by have:=(B.equivFin b).isLt; omega⟩
 have hinj:Function.Injective idx:=by
  intro a b h
  have he:=e.symm.injective h
  exact Subtype.ext (congrArg (fun z:↥S=>z.val) he)
 have hpos:Function.Injective pos:=by
  intro a b h
  have hh:=congrArg Fin.val h
  apply B.equivFin.injective; apply Fin.ext
  dsimp [pos] at hh; omega
 obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair pos idx hpos hinj
 let X:Fin k ↪ V:=(σ.trans e).toEmbedding.trans (Function.Embedding.subtype _)
 have hx (i):X i∈S:=(e (σ i)).property
 have xpos (i) (hi:X i∈B):i=pos ⟨X i,hi⟩:=by
  apply σ.injective
  rw [hσ]
  apply e.injective
  exact Subtype.ext (by simp [X,idx])
 refine ⟨X,?_,?_⟩
 ·apply Finset.eq_of_subset_of_card_le
  ·intro v hv; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hv; exact hx i
  ·simp [hS]
 ·intro i
  by_contra! hh
  have h1:=congrArg Fin.val (xpos i hh.1)
  have h2:=congrArg Fin.val (xpos (finRotate k i) hh.2)
  dsimp only [pos] at h1 h2
  have h3:=(B.equivFin ⟨X i,hh.1⟩).isLt
  have hir:(finRotate k i).val=i.val+1:=by
   cases k with
   | zero=>exact i.elim0
   | succ k=>
    obtain ⟨a,ha⟩:=i
    exact congrArg Fin.val (finRotate_of_lt (by dsimp at *; omega:a < k))
  omega
set_option maxHeartbeats 1600000 in
theorem alternatingCycle {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (S B D:Finset V) (k m:ℕ) (hk:2≤ k) (hm:1≤ m)
  (hS:S.card=k) (hdis:Disjoint S D) (hB:B⊆S) (hbad:2*B.card≤ k)
  (hD:k+2*m-1≤ D.card)
  (hmissing:∀ x∈S,(D.filter (fun v=>¬G.Adj x v)).card≤ m-1):
  ∃ X Y:Fin k ↪ V,Finset.univ.map X=S∧Finset.univ.map Y⊆D∧
   (∀ i,G.Adj (X i) (Y i)∧G.Adj (X (finRotate k i)) (Y i))∧
   (∀ i,X i∉B∨X (finRotate k i)∉B)∧
   ∀ i,m≤((D \ Finset.univ.map Y).filter (G.Adj (X i))).card:=by
 classical
 obtain ⟨X,hX,hgood⟩:=Z25 S B k hS hB hbad
 have hx (i):X i∈S:=hX ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 let A (i):=D.filter (G.Adj (X i))
 have hdeg (i):D.card≤(A i).card+(m-1):=by
  have h:=Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj (X i))
  have hh:=hmissing _ (hx i); dsimp [A]; omega
 let Q (i):=A i∩A (finRotate k i)
 have hQ (i:Fin k):k≤(Q i).card:=by
  have hU:(A i∪A (finRotate k i)).card≤ D.card:=Finset.card_le_card
   (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have he:=Finset.card_inter_add_card_union (A i) (A (finRotate k i))
  have h1:=hdeg i; have h2:=hdeg (finRotate k i); dsimp [Q]; omega
 obtain ⟨Y,hY⟩:=greedy Q (fun i=>lt_of_lt_of_le i.isLt (hQ i))
 refine ⟨X,Y,hX,?_,?_,hgood,?_⟩
 ·intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hv
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY i)).1).1
 ·intro i
  obtain ⟨ha,hb⟩:=Finset.mem_inter.mp (hY i)
  exact ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩
 ·intro i
  have he:(D \ Finset.univ.map Y).filter (G.Adj (X i))=A i \ Finset.univ.map Y:=by
   ext v; simp only [A,Finset.mem_filter,Finset.mem_sdiff]; tauto
  rw [he]
  have h1:=Finset.le_card_sdiff (Finset.univ.map Y) (A i)
  have h2:=hdeg i
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h1; omega
set_option maxHeartbeats 1600000 in
lemma Z27 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:2≤ k)
  (A W:Finset V) (r a:V) (hrA:r∉A) (hrW:r∉W) (ha:a∈A) (hAW:Disjoint A W)
  (hcard:n+1≤ A.card) (hr:∀ z∈A,G.Adj r z)
  (P:Fin (2*k) ↪ V) (hP:∀ i,P i∈W)
  (hpath:∀ i j:Fin (2*k),i.val+1=j.val→ G.Adj (P i) (P j))
  (haP:G.Adj a (P ⟨0,by omega⟩)) (D:Finset V) (hDW:D⊆W)
  (hD:∀ i,P i∉D) (hd:m≤(D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card):
  (Link (k+1) n m).IsContained G:=by
 classical
 obtain ⟨L,hL⟩:=Z19 (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
 obtain ⟨R,hR⟩:=Z19 (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
 let F (i:Fin (2*(k+1))):=if h:i.val < 2 then (if i.val=0 then r else a) else P ⟨i.val-2,by omega⟩
 have hAW' (x y) (hx:x∈A) (hy:y∈W):x≠y:=fun he=>Finset.disjoint_left.mp hAW hx (he ▸ hy)
 have hR' (i):R i∈D:=(Finset.mem_filter.mp (hR i)).1
 have hL' (i):L i∈A:=(Finset.mem_erase.mp (hL i)).2
 have hrn (v) (h:v∈W):r≠v:=fun he=>hrW (he ▸ h)
 have hra:r≠a:=fun he=>hrA (he ▸ ha)
 have hDis (i j):P i≠R j:=fun he=>hD i (he ▸ hR' j)
 have hF0 (i:Fin (2*(k+1))) (h:i.val=0):F i=r:=by simp only [F,dif_pos (show i.val < 2 by omega),if_pos h]
 have hF1 (i:Fin (2*(k+1))) (h:i.val=1):F i=a:=by simp only [F,dif_pos (show i.val < 2 by omega),if_neg (show i.val≠0 by omega)]
 have hF2 (i:Fin (2*(k+1))) (h:2≤ i.val):F i=P ⟨i.val-2,by omega⟩:=by
  simp only [F,dif_neg (show ¬i.val < 2 by omega)]
 apply fromArrays F L R
 ·apply Z17
  ·intro i j he
   rcases (show i.val=0∨i.val=1∨2≤ i.val by omega) with h|h|h <;>
    rcases (show j.val=0∨j.val=1∨2≤ j.val by omega) with h'|h'|h'
   all_goals first | rw [hF0 i h] at he | rw [hF1 i h] at he | rw [hF2 i h] at he
   all_goals first | rw [hF0 j h'] at he | rw [hF1 j h'] at he | rw [hF2 j h'] at he
   all_goals first
    | exact (hra he).elim | exact (hra he.symm).elim
    | exact (hrn _ (hP _) he).elim | exact (hrn _ (hP _) he.symm).elim
    | exact (hAW' _ _ ha (hP _) he).elim | exact (hAW' _ _ ha (hP _) he.symm).elim
    | have hh:=congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at hh; omega
    | apply Fin.ext; omega
  ·exact Z17 L.injective R.injective (fun i j=>hAW' _ _ (hL' i) (hDW (hR' j)))
  ·rintro i (j|j) he
   ·change F i=L j at he
    dsimp [F] at he; split at he
    ·split at he
     ·exact hrA (he ▸ hL' j)
     ·exact (Finset.mem_erase.mp (hL j)).1 he.symm
    ·exact hAW' _ _ (hL' j) (hP _) he.symm
   ·change F i=R j at he
    dsimp [F] at he; split at he
    ·split at he
     ·exact hrn _ (hDW (hR' j)) he
     ·exact hAW' _ _ ha (hDW (hR' j)) he
    ·exact hDis _ _ he
 ·intro i j hij
  rcases (show i.val=0∨i.val=1∨2≤ i.val by omega) with h|h|h
  ·rw [hF0 i h,hF1 j (by omega)]; exact hr _ ha
  ·rw [hF1 i h,hF2 j (by omega)]
   have hj:j.val-2=0:=by omega
   simpa only [hj] using haP
  ·rw [hF2 i h,hF2 j (by omega)]
   apply hpath; dsimp; omega
 ·intro i hi j; rw [hF0 i hi]; exact hr _ (hL' j)
 ·intro i hi j
  have hidx:i.val-2=2*k-1:=by omega
  rw [hF2 i (by omega)]; simpa only [hidx] using (Finset.mem_filter.mp (hR j)).2
lemma Z28 {N:ℕ} (hN:1 < N) (i:Fin N):
  (finRotate N i).val=if i.val+1 < N then i.val+1 else 0:=by
 cases N with
 | zero=>exact i.elim0
 | succ q=>
  rw [coe_finRotate]; split <;> rename_i h
  ·subst i; simp
  ·have hi:=Fin.val_lt_last h
   rw [if_pos (by omega)]
def Z29 {V:Type*} {k:ℕ} (X Y:Fin k ↪ V) (i:Fin (2*k)):V:=
 if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩
lemma Z30 {V:Type*} (G:SimpleGraph V) (k:ℕ) (hk:2≤ k)
  (X Y:Fin k ↪ V) (hdis:∀ i j,X i≠Y j)
  (hadj:∀ i,G.Adj (X i) (Y i)∧G.Adj (X (finRotate k i)) (Y i)):
  ∃ Z:Fin (2*k) ↪ V,(∀ i,G.Adj (Z i) (Z (finRotate (2*k) i)))∧
   (∀ i:Fin k,Z ⟨2*i.val,by omega⟩=X i∧Z ⟨2*i.val+1,by omega⟩=Y i)∧
   ∀ i,(∃ j,Z i=X j)∨∃ j,Z i=Y j:=by
 let Z:Fin (2*k) ↪ V:=⟨Z29 X Y,by
  intro i j h; dsimp [Z29] at h; split at h <;> split at h
  ·have hh:=congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega
  ·exact (hdis _ _ h).elim
  ·exact (hdis _ _ h.symm).elim
  ·have hh:=congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega⟩
 refine ⟨Z,?_,?_,?_⟩
 ·intro i
  let j:Fin k:=⟨i.val/2,by omega⟩
  have hi:=Z28 (by omega:1 < 2*k) i
  have hj:=Z28 (by omega:1 < k) j
  change (finRotate k j).val=if i.val/2+1 < k then i.val/2+1 else 0 at hj
  change G.Adj (Z29 X Y i) (Z29 X Y (finRotate (2*k) i))
  unfold Z29; split <;> split
  ·split at hi <;> omega
  ·have he:⟨(finRotate (2*k) i).val / 2,by omega⟩=j:=Fin.ext (by dsimp [j]; split at hi <;> omega)
   rw [he]; exact (hadj j).1
  ·have he:⟨(finRotate (2*k) i).val / 2,by omega⟩=finRotate k j:=Fin.ext (by dsimp; split at hi <;> split at hj <;> omega)
   rw [he]; exact (hadj j).2.symm
  ·split at hi <;> omega
 ·intro i; change Z29 X Y _=X i∧Z29 X Y _=Y i; simp [Z29,Nat.mul_comm]; apply Fin.ext; dsimp; omega
 ·intro i; change (∃ j,Z29 X Y i=X j)∨∃ j,Z29 X Y i=Y j; unfold Z29; split
  ·exact Or.inl ⟨_,rfl⟩
  ·exact Or.inr ⟨_,rfl⟩
lemma Z31 {V:Type*} (G:SimpleGraph V) (N:ℕ) (hN:1 < N)
  (Z:Fin N ↪ V) (hZ:∀ i,G.Adj (Z i) (Z (finRotate N i))) (q:Fin N):
  ∃ P:Fin N ↪ V,(∀ i,∃ j,P i=Z j)∧(∀ i j,i.val+1=j.val→ G.Adj (P i) (P j))∧
   P ⟨0,by omega⟩=Z (finRotate N q)∧P ⟨N-1,by omega⟩=Z q:=by
 letI:NeZero N:=⟨by omega⟩
 let u:=finRotate N q
 let f:Fin N ↪ V:=⟨fun i=>Z (u+i),fun _ _ he=>add_left_cancel (Z.injective he)⟩
 have hv (i j:Fin N) (hij:i.val+1=j.val):finRotate N (u+i)=u+j:=by
  have he:i+1=j:=Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
  rw [finRotate_apply,←he,add_assoc]
 refine ⟨f,fun i=>⟨_,rfl⟩,fun i j hij=>?_,?_,?_⟩
 ·change G.Adj (Z (u+i)) (Z (u+j)); rw [←hv i j hij]; exact hZ _
 ·change Z (u+0)=_; simp [u]
 ·let l:Fin N:=⟨N-1,by omega⟩
  have hl:l+1=0:=by
   apply Fin.ext; rw [←finRotate_apply,Z28 hN]; dsimp [l]; split <;> omega
  change Z (u+l)=Z q
  congr 1
  calc
   u+l=q+(l+1):=by dsimp [u]; rw [finRotate_apply]; abel
   _=q:=by rw [hl,add_zero]
lemma Z32 {V:Type*} (G:SimpleGraph V) (k:ℕ) (hk:2≤ k)
  (X Y:Fin k ↪ V) (hdis:∀ i j,X i≠Y j)
  (hadj:∀ i,G.Adj (X i) (Y i)∧G.Adj (X (finRotate k i)) (Y i))
  (i j:Fin k) (he:j=i∨j=finRotate k i):
  ∃ P:Fin (2*k) ↪ V,(∀ z,(∃ a,P z=X a)∨∃ a,P z=Y a)∧
   (∀ a b,a.val+1=b.val→ G.Adj (P a) (P b))∧
   P ⟨0,by omega⟩=Y i∧P ⟨2*k-1,by omega⟩=X j:=by
 obtain ⟨Z,hZ,hXY,hrange⟩:=Z30 G k hk X Y hdis hadj
 let u:Fin (2*k):=⟨2*i.val,by omega⟩
 let v:Fin (2*k):=⟨2*i.val+1,by omega⟩
 have hv:finRotate (2*k) u=v:=Fin.ext (by rw [Z28 (by omega)]; dsimp [u,v]; split <;> omega)
 rcases he with he|he <;> subst j
 ·obtain ⟨P,hP,hpath,h1,h2⟩:=Z31 G (2*k) (by omega) Z hZ u
  refine ⟨P,fun z=>?_,hpath,?_,h2.trans (hXY i).1⟩
  ·obtain ⟨a,ha⟩:=hP z; exact ha ▸ hrange a
  ·rw [h1,hv]; exact (hXY i).2
 ·have hn:finRotate (2*k) v=⟨2*(finRotate k i).val,by omega⟩:=by
   apply Fin.ext; rw [Z28 (by omega:1 < 2*k)]; dsimp [v]
   rw [Z28 (by omega:1 < k)]; split <;> split <;> omega
  obtain ⟨P,hP,hpath,h1,h2⟩:=Z31 G (2*k) (by omega) Z hZ v
  let Q:Fin (2*k) ↪ V:=⟨fun z=>P z.rev,fun _ _ h=>Fin.rev_injective (P.injective h)⟩
  refine ⟨Q,fun z=>?_,?_,?_,?_⟩
  ·obtain ⟨a,ha⟩:=hP z.rev; exact ha ▸ hrange a
  ·intro a b hab; exact (hpath b.rev a.rev (by simp only [Fin.val_rev]; omega)).symm
  ·have hrev:(⟨0,by omega⟩:Fin (2*k)).rev=⟨2*k-1,by omega⟩:=Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
   change P _=_; rw [hrev,h2]; exact (hXY i).2
  ·have hrev:(⟨2*k-1,by omega⟩:Fin (2*k)).rev=⟨0,by omega⟩:=Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
   change P _=_; rw [hrev,h1,hn]; exact (hXY _).1
set_option maxHeartbeats 1600000 in
lemma Z33 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:2≤ k)
  (r:V) (A W:Finset V) (hrA:r∉A) (hrW:r∉W) (hAW:Disjoint A W)
  (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a)
  (Z:Fin (2*k) ↪ V) (hZ:Finset.univ.map Z⊆W)
  (hcycle:∀ i,G.Adj (Z i) (Z (finRotate _ i)))
  (t:Fin (2*k)) (w:V) (hw:w∈W) (hwZ:w∉Finset.univ.map Z)
  (ha:∃ a∈A,G.Adj w a) (hwt:G.Adj w (Z t))
  (havoid:¬(Link (k+1) n m).IsContained G):
  ((W \ Finset.univ.map Z).filter (G.Adj (Z (finRotate _ (finRotate _ t))))).card < m:=by
 classical
 letI:NeZero (2*k):=⟨by omega⟩
 let o:=finRotate (2*k) t
 let s:=finRotate (2*k) o
 have hZm (i):Z i∈Finset.univ.map Z:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hZn (i):Z i≠w:=fun he=>hwZ (he ▸ hZm i)
 let F (i:Fin (2*k)):=if i=0 then w else Z (o-i)
 let P:Fin (2*k) ↪ V:=⟨F,by
  intro i j he
  by_cases hi:i=0 <;> by_cases hj:j=0
  ·exact hi.trans hj.symm
  ·exact (hZn _ (by simpa [F,hi,hj] using he.symm)).elim
  ·exact (hZn _ (by simpa [F,hi,hj] using he)).elim
  ·apply sub_right_inj.mp
   exact Z.injective (by simpa only [F,if_neg hi,if_neg hj] using he)⟩
 have hP (i):P i∈W:=by
  change F i∈W
  by_cases hi:i=0
  ·simpa only [F,if_pos hi] using hw
  ·simp only [F,if_neg hi]; exact hZ (hZm _)
 have hpath (i j:Fin (2*k)) (hij:i.val+1=j.val):G.Adj (P i) (P j):=by
  have hj:j≠0:=by intro h; subst j; simp at hij
  have he:i+1=j:=Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
  change G.Adj (F i) (F j)
  by_cases hi:i=0
  ·have hj1:j=1:=by rw [←he,hi,zero_add]
   have ht:o-j=t:=by rw [hj1]; dsimp [o]; rw [finRotate_apply,add_sub_cancel_right]
   simpa only [F,if_pos hi,if_neg hj,ht] using hwt
  ·have ht:finRotate (2*k) (o-j)=o-i:=by rw [finRotate_apply,←he]; abel
   simp only [F,if_neg hi,if_neg hj]; exact (ht ▸ hcycle (o-j)).symm
 let l:Fin (2*k):=⟨2*k-1,by omega⟩
 have hl:l≠0:=by intro he; have hh:=congrArg Fin.val he; dsimp [l] at hh; omega
 have hl1:l+1=0:=by
  apply Fin.ext; rw [←finRotate_apply,Z28 (by omega:1 < 2*k)]; dsimp [l]; split <;> omega
 have hlast:P l=Z s:=by
  change F l=Z s
  rw [show F l=Z (o-l) by simp only [F,if_neg hl]]
  congr 1; dsimp [s]; rw [finRotate_apply,sub_eq_iff_eq_add]
  calc
   o=o+(l+1):=by rw [hl1,add_zero]
   _=o+1+l:=by abel
 by_contra! hd
 obtain ⟨a,ha,hwa⟩:=ha
 let D:=(W \ Finset.univ.map Z).filter (G.Adj (Z s))
 let E:=D.erase w
 have hED:E⊆D:=Finset.erase_subset _ _
 have hEC:∀ v∈E,v∉Finset.univ.map Z:=fun _ hv=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).2
 have ho:Z o∉E:=fun h=>hEC _ h (hZm _)
 have hleaf (v) (hv:v∈insert (Z o) E):G.Adj (Z s) v:=by
  rcases Finset.mem_insert.mp hv with rfl|hv
  ·exact (hcycle o).symm
  ·exact (Finset.mem_filter.mp (hED hv)).2
 apply havoid
 apply Z27 G k n m hk A W r a hrA hrW ha hAW hA hr P hP hpath
  (by change G.Adj a (F 0); simpa [F] using hwa.symm) (insert (Z o) E)
 ·intro v hv; rcases Finset.mem_insert.mp hv with rfl|hv
  ·exact hZ (hZm _)
  ·exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).1
 ·intro i hi
  by_cases h:i=0
  ·have hh:P i=w:=by change F i=w; simp [F,h]
   rw [hh] at hi
   rcases Finset.mem_insert.mp hi with hh|hh
   ·exact hZn _ hh.symm
   ·exact (Finset.mem_erase.mp hh).1 rfl
  ·have hh:P i=Z (o-i):=by change F i=_; simp [F,h]
   rw [hh] at hi
   rcases Finset.mem_insert.mp hi with hh|hh
   ·have he:=Z.injective hh
    have hi':o-i=o-0:=by simpa using he
    exact h (sub_right_inj.mp hi')
   ·exact hEC _ hh (hZm _)
 ·change m≤((insert (Z o) E).filter (G.Adj (P l))).card
  rw [hlast,Finset.filter_true_of_mem hleaf,Finset.card_insert_of_notMem ho]
  have hD:m≤ D.card:=hd
  by_cases hw':w∈D
  ·dsimp [E]; rw [Finset.card_erase_of_mem hw']; omega
  ·simpa [E,Finset.erase_eq_of_notMem hw'] using (by omega:m≤ D.card+1)
lemma Z34 (k:ℕ) (hk:2≤ k) (i:Fin k):
  finRotate (2*k) (finRotate _ ⟨2*i.val,by omega⟩)=⟨2*(finRotate k i).val,by omega⟩:=by
 have h:finRotate (2*k) ⟨2*i.val,by omega⟩=⟨2*i.val+1,by omega⟩:=by
  apply Fin.ext; rw [Z28 (by omega)]; dsimp; split <;> omega
 rw [h]; apply Fin.ext; rw [Z28 (by omega)]; dsimp
 rw [Z28 (by omega:1 < k)]; split <;> split <;> omega
set_option maxHeartbeats 1600000 in
theorem pureSide {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:2≤ k) (hm:1≤ m) (r:V) (A W S D:Finset V)
  (hrA:r∉A) (hrW:r∉W) (hAW:Disjoint A W) (hA:n+1≤ A.card)
  (hr:∀ a∈A,G.Adj r a) (hS:S⊆W) (hD:D⊆W)
  (hdis:Disjoint S D) (hSc:S.card=k) (hDc:k+2*m-1≤ D.card)
  (hMiss:∀ x∈S,(D.filter (fun v=>¬G.Adj x v)).card≤ m-1)
  (havo:¬(Link (k+1) n m).IsContained G):
  ∀ x∈S,∀ w∈D,G.Adj x w→∀ a∈A,¬G.Adj w a:=by
 classical
 obtain ⟨X,Y,hX,hY,hedge,_,hspare⟩:=alternatingCycle
  G S ∅ D k m hk hm hSc hdis (Finset.empty_subset _) (by simp) hDc hMiss
 let T:=Finset.univ.map Y
 have hx (i):X i∈S:=hX ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hy (i):Y i∈T:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hST:Disjoint S T:=hdis.mono_right hY
 have hXY (i j):X i≠Y j:=fun h=>Finset.disjoint_left.mp hST (hx i) (h ▸ hy j)
 have hTw:T⊆W:=hY.trans hD
 intro x hxs w hwd hxa a ha hwa
 rw [←hX] at hxs
 obtain ⟨q,_,rfl⟩:=Finset.mem_map.mp hxs
 by_cases hwt:w∈T
 ·obtain ⟨t,_,rfl⟩:=Finset.mem_map.mp hwt
  obtain ⟨P,hP,hpath,hfirst,hlast⟩:=Z32 G k hk X Y hXY hedge t t (Or.inl rfl)
  have hPS (z):P z∈S∨P z∈T:=by
   rcases hP z with ⟨v,hv⟩|⟨v,hv⟩
   ·exact Or.inl (hv ▸ hx v)
   ·exact Or.inr (hv ▸ hy v)
  apply havo
  apply Z27 G k n m hk A W r a hrA hrW ha hAW hA hr P
   (fun z=>(hPS z).elim (fun h=>hS h) (fun h=>hTw h)) hpath
   (by rw [hfirst]; exact hwa.symm) (D \ T) (Finset.sdiff_subset.trans hD)
  ·exact fun z hz=>(hPS z).elim (fun h=>Finset.disjoint_left.mp hdis h (Finset.mem_sdiff.mp hz).1) (Finset.mem_sdiff.mp hz).2
  ·rw [hlast]; exact hspare t
 ·obtain ⟨Z,hcyc,hXY',hZ⟩:=Z30 G k hk X Y hXY hedge
  have hZS:Finset.univ.map Z⊆S∪T:=by
   intro v hv; obtain ⟨t,_,rfl⟩:=Finset.mem_map.mp hv
   rcases hZ t with ⟨g,he⟩|⟨g,he⟩
   ·exact Finset.mem_union_left _ (he ▸ hx g)
   ·exact Finset.mem_union_right _ (he ▸ hy g)
  have hwS:w∉S:=fun h=>Finset.disjoint_left.mp hdis h hwd
  have hwZ:w∉Finset.univ.map Z:=fun h=>(Finset.mem_union.mp (hZS h)).elim hwS hwt
  have hh:=Z33 G k n m hk r A W hrA hrW hAW hA hr Z (hZS.trans (Finset.union_subset hS hTw))
   hcyc ⟨2*q.val,by omega⟩ w (hD hwd) hwZ ⟨a,ha,hwa⟩ (by rw [(hXY' q).1]; exact hxa.symm) havo
  rw [Z34 k hk q,(hXY' _).1] at hh
  have hdsub:D \ T⊆W \ Finset.univ.map Z:=by
   intro v hv; obtain ⟨hd,ht⟩:=Finset.mem_sdiff.mp hv
   exact Finset.mem_sdiff.mpr ⟨hD hd,fun hz=>(Finset.mem_union.mp (hZS hz)).elim
    (fun hs=>Finset.disjoint_left.mp hdis hs hd) ht⟩
  have hh':=Finset.card_le_card (Finset.filter_subset_filter (G.Adj (X (finRotate _ q))) hdsub)
  have hh'':m≤((D \ T).filter (G.Adj (X (finRotate _ q)))).card:=hspare _
  omega
def Z36 {N:ℕ} (l r:ℕ) (hr:r < N) (i:Fin N):Fin N:=
 if h:l < i.val∧i.val≤ r then ⟨l+r+1-i.val,by omega⟩ else i
lemma Z37 {N l r:ℕ} (hr:r < N) (i:Fin N):
  (Z36 l r hr i).val=if l < i.val∧i.val≤ r then l+r+1-i.val else i.val:=by
 dsimp [Z36]; split <;> rfl
def Z38 {N:ℕ} (l r:ℕ) (hr:r < N):Fin N ≃ Fin N where
 toFun:=Z36 l r hr
 invFun:=Z36 l r hr
 left_inv i:=by apply Fin.ext; simp only [Z37]; split_ifs <;> omega
 right_inv i:=by apply Fin.ext; simp only [Z37]; split_ifs <;> omega
lemma Z39 {V:Type*} {N:ℕ} (P:Fin N ≃ V) (R:V→ V→ Prop)
  (hs:Symmetric R) (l r:ℕ) (hl:l < r) (hr:r+1 < N)
  (hold:∀ i j:Fin N,i.val+1=j.val→ i.val≠l→ i.val≠r→ R (P i) (P j))
  (h1:R (P ⟨l,by omega⟩) (P ⟨r,by omega⟩))
  (h2:R (P ⟨l+1,by omega⟩) (P ⟨r+1,by omega⟩)):
  ∃ Q:Fin N ≃ V,(∀ i:Fin N,i.val=0∨i.val+1=N→ Q i=P i)∧
   ∀ i j:Fin N,i.val+1=j.val→ R (Q i) (Q j):=by
 let f:=Z38 l r (by omega:r < N)
 have hval (i:Fin N):(f i).val=if l < i.val∧i.val≤ r then l+r+1-i.val else i.val:=
  Z37 (by omega) i
 refine ⟨f.trans P,?_,?_⟩
 ·intro i hi
  change P (f i)=P i
  congr 1; apply Fin.ext; rw [hval]; split <;> omega
 ·intro i j hij
  change R (P (f i)) (P (f j))
  by_cases he:i.val=l
  ·have hi:f i=⟨l,by omega⟩:=Fin.ext (by rw [hval]; dsimp; split <;> omega)
   have hj:f j=⟨r,by omega⟩:=Fin.ext (by rw [hval]; dsimp; split <;> omega)
   rw [hi,hj]; exact h1
  by_cases hf:i.val=r
  ·have hi:f i=⟨l+1,by omega⟩:=Fin.ext (by rw [hval]; dsimp; split <;> omega)
   have hj:f j=⟨r+1,by omega⟩:=Fin.ext (by rw [hval]; dsimp; split <;> omega)
   rw [hi,hj]; exact h2
  by_cases hin:l < i.val∧i.val < r
  ·apply hs; apply hold
   all_goals simp only [hval]; split_ifs <;> omega
  ·apply hold
   all_goals simp only [hval]; split_ifs <;> omega
lemma Z40 {V:Type*} [Fintype V] {N:ℕ} (hN:Fintype.card V=N)
  (a b:Fin N) (hab:a≠b) (x y:V) (hxy:x≠y):
  ∃ P:Fin N ≃ V,P a=x∧P b=y:=by
 classical
 let e:=(Fintype.equivFinOfCardEq hN).symm
 let Q:=e.trans (Equiv.swap (e a) x)
 have ha:Q a=x:=by simp [Q]
 have hne:x≠Q b:=fun h=>hab (Q.injective (ha.trans h))
 refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
 simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy
set_option maxHeartbeats 1600000 in
lemma Z41 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  (p:ℕ) (hp:2≤ p) (hMiss:∀ v,(Finset.univ.filter (Gᶜ.Adj v)).card≤ p-2)
  (P:Fin (2*p) ≃ V) (i:Fin (2*p-1)):
  ∃ j:Fin (2*p-1),G.Adj (P ⟨i.val,by omega⟩) (P ⟨j.val,by omega⟩)∧
   G.Adj (P ⟨i.val+1,by omega⟩) (P ⟨j.val+1,by omega⟩):=by
 classical
 let e (δ:ℕ) (hδ:δ≤1):Fin (2*p-1) ↪ V:=
  ⟨fun j=>P ⟨j.val+δ,by omega⟩,fun _ _ h=>Fin.ext (by have hh:=congrArg Fin.val (P.injective h); dsimp at hh; omega)⟩
 let bad (δ) (hδ:δ≤1):=Finset.univ.filter (fun j=>¬G.Adj (e δ hδ i) (e δ hδ j))
 have bound (δ) (hδ:δ≤1):(bad δ hδ).card≤ p-1:=by
  let x:=e δ hδ i
  let S:=Finset.univ.filter (Gᶜ.Adj x)
  have hsub:(bad δ hδ).map (e δ hδ)⊆insert x S:=by
   intro v hv; obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hv
   by_cases h:e δ hδ j=x
   ·exact Finset.mem_insert.mpr (Or.inl h)
   ·exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm h,(Finset.mem_filter.mp hj).2⟩))
  have h1:=Finset.card_le_card hsub
  rw [Finset.card_map] at h1
  have h2:=Finset.card_insert_le x S
  have h3:S.card≤ p-2:=hMiss x
  omega
 let B:=bad 0 (by decide)∪bad 1 (by decide)
 have hB:B.card < (Finset.univ:Finset (Fin (2*p-1))).card:=by
  have h:=Finset.card_union_le (bad 0 (by decide)) (bad 1 (by decide))
  have h0:=bound 0 (by decide); have h1:=bound 1 (by decide)
  simp only [Finset.card_univ,Fintype.card_fin]; dsimp only [B]; omega
 obtain ⟨j,_,hj⟩:=Finset.exists_mem_notMem_of_card_lt_card hB
 have h0:j∉bad 0 (by decide):=fun h=>hj (Finset.mem_union_left _ h)
 have h1:j∉bad 1 (by decide):=fun h=>hj (Finset.mem_union_right _ h)
 simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at h0 h1
 exact ⟨j,by simpa [e] using h0,h1⟩
set_option maxHeartbeats 1600000 in
lemma Z42 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  (p:ℕ) (hp:2≤ p) (hN:Fintype.card V=2*p)
  (hMiss:∀ v,(Finset.univ.filter (Gᶜ.Adj v)).card≤ p-2)
  (x y:V) (hxy:x≠y):
  ∃ P:Fin (2*p) ≃ V,P ⟨0,by omega⟩=x∧P ⟨2*p-1,by omega⟩=y∧
   ∀ i j:Fin (2*p),i.val+1=j.val→ G.Adj (P i) (P j):=by
 classical
 let a:Fin (2*p):=⟨0,by omega⟩
 let b:Fin (2*p):=⟨2*p-1,by omega⟩
 let ok (F:Finset (V×V)) (u v:V):=G.Adj u v∨((u,v)∉F∧(v,u)∉F)
 have build (F:Finset (V×V)):∃ P:Fin (2*p) ≃ V,P a=x∧P b=y∧
   ∀ i j:Fin (2*p),i.val+1=j.val→ ok F (P i) (P j):=by
  induction F using Finset.induction_on with
  | empty=>
   obtain ⟨P,hP,hQ⟩:=Z40 hN a b (by intro he; have:=congrArg Fin.val he; dsimp [a,b] at this; omega) x y hxy
   exact ⟨P,hP,hQ,by simp [ok]⟩
  | @insert z F hz ih=>
   obtain ⟨P,hPa,hPb,hpath⟩:=ih
   let R:=ok (insert z F)
   have rs:Symmetric R:=by
    intro u v h
    exact h.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
   by_cases allok:∀ i j:Fin (2*p),i.val+1=j.val→ R (P i) (P j)
   ·exact ⟨P,hPa,hPb,allok⟩
   push Not at allok
   obtain ⟨u,v,huv,hu⟩:=allok
   have noedge:¬G.Adj (P u) (P v):=fun h=>hu (Or.inl h)
   have zid:z=(P u,P v)∨z=(P v,P u):=by
    by_contra! h
    obtain h'|h':=hpath u v huv
    ·exact noedge h'
    ·apply hu; right; simp only [Finset.mem_insert,not_or]
     exact ⟨⟨Ne.symm h.1,h'.1⟩,⟨Ne.symm h.2,h'.2⟩⟩
   have old (i j:Fin (2*p)) (hij:i.val+1=j.val) (hi:i.val≠u.val):R (P i) (P j):=by
    obtain hg|hf:=hpath i j hij
    ·exact Or.inl hg
    right; simp only [Finset.mem_insert,not_or]
    have hne1:(P i,P j)≠z:=by
     rcases zid with h|h <;> rw [h] <;> intro he
     all_goals have h1:=congrArg Fin.val (P.injective (Prod.mk.inj he).1)
     all_goals have h2:=congrArg Fin.val (P.injective (Prod.mk.inj he).2)
     all_goals omega
    have hne2:(P j,P i)≠z:=by
     rcases zid with h|h <;> rw [h] <;> intro he
     all_goals have h1:=congrArg Fin.val (P.injective (Prod.mk.inj he).1)
     all_goals have h2:=congrArg Fin.val (P.injective (Prod.mk.inj he).2)
     all_goals omega
    exact ⟨⟨hne1,hf.1⟩,⟨hne2,hf.2⟩⟩
   obtain ⟨j,ha,hb⟩:=Z41 G p hp hMiss P ⟨u.val,by omega⟩
   have hj:j.val≠u.val:=by
    intro h
    have he:(⟨j.val,by omega⟩:Fin (2*p))=u:=Fin.ext h
    rw [he] at ha; exact ha.ne rfl
   have get:∃ Q:Fin (2*p) ≃ V,(∀ i:Fin (2*p),i.val=0∨i.val+1=2*p→ Q i=P i)∧
     ∀ i j:Fin (2*p),i.val+1=j.val→ R (Q i) (Q j):=by
    by_cases h:u.val < j.val
    ·exact Z39 P R rs u.val j.val h (by omega) (fun i j he hi _=>old i j he hi) (Or.inl ha) (Or.inl hb)
    ·exact Z39 P R rs j.val u.val (by omega) (by omega) (fun i j he _ hi=>old i j he hi) (Or.inl ha.symm) (Or.inl hb.symm)
   obtain ⟨Q,hQ,hq⟩:=get
   exact ⟨Q,(hQ a (Or.inl rfl)).trans hPa,(hQ b (Or.inr (by dsimp [b]; omega))).trans hPb,hq⟩
 obtain ⟨P,hx,hy,hp'⟩:=build Finset.univ
 exact ⟨P,hx,hy,fun i j h=>by simpa [ok] using hp' i j h⟩
set_option maxHeartbeats 1600000 in
lemma Z43 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (p n m:ℕ) (hp:2≤ p) (C:Finset V) (hC:C.card=2*p+n+m)
  (hMiss:∀ v∈C,(C.filter (Gᶜ.Adj v)).card≤ p-2)
  (x y:V) (hx:x∈C) (hy:y∈C) (hxy:x≠y):
  ∃ L R:Finset V,L⊆C∧R⊆C∧Disjoint L R∧L.card=n∧R.card=m∧
   x∉L∧x∉R∧y∉L∧y∉R∧(∀ l∈L,G.Adj x l)∧(∀ r∈R,G.Adj y r):=by
 classical
 let S:=(C.erase x).erase y
 have hy':y∈C.erase x:=Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
 have hc:S.card+2=C.card:=by
  have h1:=Finset.card_erase_add_one hx
  have h2:=Finset.card_erase_add_one hy'
  dsimp [S]; omega
 have hSC:S⊆C:=Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
 have hnS (v) (hv:v∈S):v≠x∧v≠y:=
  ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,(Finset.mem_erase.mp hv).1⟩
 have pool (z:V) (hz:z=x∨z=y):n+m≤(S.filter (G.Adj z)).card:=by
  have hzC:z∈C:=hz.elim (fun h=>h ▸ hx) (fun h=>h ▸ hy)
  have sub:S \ (C.filter (Gᶜ.Adj z))⊆S.filter (G.Adj z):=by
   intro v hv
   obtain ⟨hs,hn⟩:=Finset.mem_sdiff.mp hv
   refine Finset.mem_filter.mpr ⟨hs,?_⟩
   by_contra h
   have hne:z≠v:=hz.elim (fun he=>he ▸ (hnS v hs).1.symm) (fun he=>he ▸ (hnS v hs).2.symm)
   exact hn (Finset.mem_filter.mpr ⟨hSC hs,hne,h⟩)
  have hh:=Finset.card_le_card sub
  have hb:=Finset.le_card_sdiff (C.filter (Gᶜ.Adj z)) S
  have hm:=hMiss z hzC; omega
 obtain ⟨L,hL,hl⟩:=Finset.exists_subset_card_eq (le_trans (by omega:n≤ n+m) (pool x (Or.inl rfl)))
 have hr:m≤((S.filter (G.Adj y)) \ L).card:=by
  have h:=Finset.le_card_sdiff L (S.filter (G.Adj y))
  have h':=pool y (Or.inr rfl); omega
 obtain ⟨R,hR,hr'⟩:=Finset.exists_subset_card_eq hr
 have hLS:L⊆S:=hL.trans (Finset.filter_subset _ _)
 have hRS:R⊆S:=hR.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
 exact ⟨L,R,hLS.trans hSC,hRS.trans hSC,Finset.disjoint_left.mpr (fun _ hl hr=>(Finset.mem_sdiff.mp (hR hr)).2 hl),
  hl,hr',fun h=>(hnS _ (hLS h)).1 rfl,fun h=>(hnS _ (hRS h)).1 rfl,
  fun h=>(hnS _ (hLS h)).2 rfl,fun h=>(hnS _ (hRS h)).2 rfl,
  fun _ h=>(Finset.mem_filter.mp (hL h)).2,fun _ h=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hR h)).1).2⟩
def Z44 {V:Type*} {G:SimpleGraph V} {p n m:ℕ}
  (path:Fin (2*p)→ V) (left:Fin n→ V) (right:Fin m→ V)
  (hinj:Function.Injective (Sum.elim path (Sum.elim left right)))
  (hp:∀ i j:Fin (2*p),i.val+1=j.val→ G.Adj (path i) (path j))
  (hl:∀ i:Fin (2*p),i.val=0→∀ l,G.Adj (path i) (left l))
  (hr:∀ i:Fin (2*p),i.val+1=2*p→∀ l,G.Adj (path i) (right l)):
  (Link p n m).Copy G:=by
 let f:=Sum.elim path (Sum.elim left right)
 refine ⟨⟨f,?_⟩,hinj⟩
 intro x y h
 rcases h.2 with h | h <;>
  rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
 all_goals dsimp [f]
 all_goals first
  | exact hp _ _ (by assumption)
  | exact (hp _ _ (by assumption)).symm
  | exact hl _ (by assumption) _
  | exact (hl _ (by assumption) _).symm
  | exact hr _ (by assumption) _
  | exact (hr _ (by assumption) _).symm
set_option maxHeartbeats 1600000 in
theorem denseSpanning {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) (p n m:ℕ) (hp:2≤ p) (C:Finset V) (hc:C.card=2*p+n+m)
  (hMiss:∀ v∈C,(C.filter (Gᶜ.Adj v)).card≤ p-2)
  (x y:V) (hx:x∈C) (hy:y∈C) (hxy:x≠y):
  ∃ f:(Link p n m).Copy G,(∀ v,f v∈C)∧
   f (.inl ⟨0,by omega⟩)=x∧f (.inl ⟨2*p-1,by omega⟩)=y:=by
 classical
 obtain ⟨L,R,hLC,hRC,hdis,hl,hr,hxl,hxr,hyl,hyr,hL,hR⟩:=Z43 G p n m hp C hc hMiss x y hx hy hxy
 let S:=C \ (L∪R)
 have hSC:S⊆C:=Finset.sdiff_subset
 have hN:Fintype.card ↥S=2*p:=by
  have hu:=Finset.union_subset hLC hRC
  simp only [Fintype.card_coe]
  change (C \ (L∪R)).card=_
  rw [Finset.card_sdiff_of_subset hu,Finset.card_union_of_disjoint hdis,hl,hr,hc]; omega
 let X:↥S:=⟨x,Finset.mem_sdiff.mpr ⟨hx,fun h=>(Finset.mem_union.mp h).elim hxl hxr⟩⟩
 let Y:↥S:=⟨y,Finset.mem_sdiff.mpr ⟨hy,fun h=>(Finset.mem_union.mp h).elim hyl hyr⟩⟩
 let H:=G.induce (S:Set V)
 have miss (v:↥S):(Finset.univ.filter (Hᶜ.Adj v)).card≤ p-2:=by
  let e:=Function.Embedding.subtype (fun z:V=>z∈S)
  have sub:(Finset.univ.filter (Hᶜ.Adj v)).map e⊆C.filter (Gᶜ.Adj v.val):=by
   intro z hz; obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hz
   obtain ⟨hne,hna⟩:=(H.compl_adj _ _).mp (Finset.mem_filter.mp hj).2
   exact Finset.mem_filter.mpr ⟨hSC j.property,fun h=>hne (Subtype.ext h),hna⟩
  simpa using (Finset.card_le_card sub).trans (hMiss _ (hSC v.property))
 obtain ⟨P,ha,hb,hpath⟩:=Z42 H p hp hN miss X Y (fun h=>hxy (congrArg Subtype.val h))
 let A:=(Finset.equivFinOfCardEq hl).symm
 let B:=(Finset.equivFinOfCardEq hr).symm
 let path (i):V:=(P i).val
 let left (i):V:=(A i).val
 let right (i):V:=(B i).val
 have hi:Function.Injective (Sum.elim path (Sum.elim left right)):=by
  apply Z17 (Subtype.val_injective.comp P.injective)
  ·apply Z17 (Subtype.val_injective.comp A.injective) (Subtype.val_injective.comp B.injective)
   intro i j he
   change (A i).val=(B j).val at he
   exact Finset.disjoint_left.mp hdis (A i).property (he ▸ (B j).property)
  ·rintro i (j|j) he
   ·change (P i).val=(A j).val at he
    exact (Finset.mem_sdiff.mp (P i).property).2 (Finset.mem_union_left _ (he ▸ (A j).property))
   ·change (P i).val=(B j).val at he
    exact (Finset.mem_sdiff.mp (P i).property).2 (Finset.mem_union_right _ (he ▸ (B j).property))
 have hfirst (i:Fin (2*p)) (h:i.val=0):path i=x:=by
  have he:i=⟨0,by omega⟩:=Fin.ext h
  rw [he]; exact congrArg Subtype.val ha
 have hlast (i:Fin (2*p)) (h:i.val+1=2*p):path i=y:=by
  have he:i=⟨2*p-1,by omega⟩:=Fin.ext (by dsimp; omega)
  rw [he]; exact congrArg Subtype.val hb
 let f:=Z44 path left right hi hpath (fun i h j=>(hfirst i h) ▸ hL _ (A j).property)
  (fun i h j=>(hlast i h) ▸ hR _ (B j).property)
 refine ⟨f,?_,hfirst _ rfl,hlast _ (by dsimp; omega)⟩
 rintro (i|j|j)
 ·exact hSC (P i).property
 ·exact hLC (A j).property
 ·exact hRC (B j).property
def Z46 {V:Type*} (G:SimpleGraph V) (R:Set V) (P:List V):Prop:=
 P.IsChain G.Adj∧∃ u∈R,∃ v∈R,P.head?=some u∧P.getLast?=some v
lemma Z47 {V:Type*} {G:SimpleGraph V} {R:Set V} {v:V} (h:v∈R):
  Z46 G R [v]:=⟨by simp,v,h,v,h,rfl,rfl⟩
lemma Z48 {V:Type*} (G:SimpleGraph V) (A H:Set V)
  (join:∀ a∈A,∀ h∈H,G.Adj a h) (F:List (List V)) (S:List V)
  (length:S.length=F.length+1) (hs:∀ s∈S,s∈A) (hf:∀ P∈F,Z46 G H P):
  ∃ P:List V,P.Perm (S++F.flatten)∧Z46 G A P:=by
 induction F generalizing S with
 | nil=>
  obtain ⟨s,rfl⟩:=List.length_eq_one_iff.mp (by simpa using length)
  exact ⟨[s],by simp,Z47 (hs _ (by simp))⟩
 | cons T F ih=>
  cases S with
  | nil=>simp at length
  | cons a S=>
   have ha:=hs a (by simp)
   obtain ⟨P,perm,pc,s,hsa,z,hza,hp0,hp1⟩:=ih S (by simpa using length) (fun w hw=>hs _ (by simp [hw]))
    (fun w hw=>hf _ (by simp [hw]))
   obtain ⟨tc,x,hx,y,hy,ht0,ht1⟩:=hf T (by simp)
   have tn:T≠[]:=by rintro rfl; simp at ht0
   have pn:P≠[]:=by rintro rfl; simp at hp0
   have chain:(T++P).IsChain G.Adj:=tc.append pc (by simpa [ht1,hp0] using (join _ hsa _ hy).symm)
   have first:(T++P).head?=some x:=(List.head?_append_of_ne_nil _ tn).trans ht0
   refine ⟨a::(T++P),?_,chain.cons (by simpa [first] using join a ha x hx),a,ha,z,hza,rfl,?_⟩
   ·change (a::(T++P)).Perm (a::(S++(T++F.flatten)))
    apply List.Perm.cons
    exact (perm.append_left T).trans (by simpa [List.append_assoc] using (List.perm_append_comm (l₁:=T) (l₂:=S)).append_right F.flatten)
   ·change ((a::T)++P).getLast?=some z
    rw [List.getLast?_append_of_ne_nil _ pn,hp1]
set_option maxHeartbeats 1600000 in
theorem separateLeaves {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (p n m q:ℕ) (hn:q < p) (A W H:Finset V) (ha:q+1≤ A.card) (hH:H⊆W) (hdis:Disjoint A W)
  (hc:2*p+n+m≤ H.card+q+1) (join:∀ a∈A,∀ v∈H,G.Adj a v)
  (F:List (List V)) (hf:F.length≤ q) (hno:F.flatten.Nodup)
  (hl:F.flatten.length=2*(p-q)-1+F.length) (hw:∀ x∈F.flatten,x∈W)
  (hend:∀ P∈F,P.IsChain G.Adj∧∃ u∈H,∃ v∈H,P.head?=some u∧P.getLast?=some v):
  (Link p n m).IsContained G:=by
 classical
 let I:=F.flatten.toFinset
 have hi:I.card=F.flatten.length:=List.toFinset_card_of_nodup hno
 obtain ⟨U,hU,hUc⟩:=Finset.exists_subset_card_eq (s:=H \ I) (n:=q-F.length) (by have h:=Finset.le_card_sdiff I H; omega)
 let extra:=U.toList.map (fun u=>[u])
 let K:=F++extra
 have flatten_extra:extra.flatten=U.toList:=by
  dsimp [extra]; induction U.toList with
  | nil=>rfl
  | cons u l ih=>simpa using congrArg (List.cons u) ih
 have flat:K.flatten=F.flatten++U.toList:=by simp [K,flatten_extra]
 have kc:K.length=q:=by simp [K,extra,hUc]; omega
 have hKU:K.flatten.Nodup:=by
  rw [flat]; apply hno.append U.nodup_toList
  exact List.disjoint_left.mpr (fun x hx hu=>(Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hu))).2 (List.mem_toFinset.mpr hx))
 have hkW (x) (hx:x∈K.flatten):x∈W:=by
  rw [flat] at hx
  exact (List.mem_append.mp hx).elim (hw x) (fun h=>hH (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp h))).1)
 have hkE (P) (hp:P∈K):Z46 G (H:Set V) P:=by
  rcases List.mem_append.mp hp with h|h
  ·exact hend P h
  ·obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
   exact Z47 (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hu))).1
 obtain ⟨B,hBA,hBc⟩:=Finset.exists_subset_card_eq ha
 obtain ⟨L,hL,eL,s,hs,z,hz,h0,h1⟩:=Z48 G (A:Set V) (H:Set V) join K B.toList (by simp [hBc,kc])
  (fun s h=>hBA (Finset.mem_toList.mp h)) hkE
 have hnodup:L.Nodup:=hL.nodup_iff.mpr (B.nodup_toList.append hKU
  (List.disjoint_left.mpr fun x hx hw=>Finset.disjoint_left.mp hdis (hBA (Finset.mem_toList.mp hx)) (hkW _ hw)))
 have len:L.length=2*p:=by have h:=hL.length_eq; simp only [List.length_append,Finset.length_toList,flat,hBc,hUc] at h; omega
 let P:Fin (2*p) ↪ V:=⟨fun i=>L.get ⟨i.val,by omega⟩,fun i j he=>Fin.ext (congrArg (fun z:Fin L.length=>z.val) (hnodup.injective_get he))⟩
 have hpath (i j:Fin (2*p)) (hij:i.val+1=j.val):G.Adj (P i) (P j):=by
  have e:=List.isChain_iff_getElem.mp eL i.val (by omega)
  change G.Adj L[i.val] L[j.val]; simpa only [hij] using e
 let leaves:=H \ K.flatten.toFinset
 have lsize:n+m≤ leaves.card:=by
  have h:=Finset.le_card_sdiff K.flatten.toFinset H
  have h':=List.toFinset_card_of_nodup hKU
  have lenK:K.flatten.length=F.flatten.length+U.card:=by rw [flat,List.length_append,Finset.length_toList]
  dsimp only [leaves]; omega
 have hLne:L≠[]:=by rintro rfl; simp at h0
 have head:P ⟨0,by omega⟩=s:=by
  cases L with
  | nil=>contradiction
  | cons u l=>exact Option.some.inj h0
 have last:P ⟨2*p-1,by omega⟩=z:=by
  have h:=List.getLast?_eq_getLast_of_ne_nil hLne
  rw [h] at h1
  have he:(⟨2*p-1,by omega⟩:Fin L.length)=⟨L.length-1,by omega⟩:=Fin.ext (by dsimp; omega)
  change L.get _=z; rw [he]; simpa only [List.getLast_eq_getElem,List.get_eq_getElem] using Option.some.inj h1
 have outside w (hw:w∈leaves):w∉Set.range P:=by
  rintro ⟨i,rfl⟩
  have h:=hL.mem_iff.mp (show P i∈L from List.get_mem ..)
  rcases List.mem_append.mp h with h|h
  ·exact Finset.disjoint_left.mp hdis (hBA (Finset.mem_toList.mp h)) (hH (Finset.mem_sdiff.mp hw).1)
  ·exact (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
 exact attachLeaves G p n m (by omega) P hpath leaves leaves
  (by omega) (by omega) (by simpa using lsize)
  (fun w hw=>⟨outside w hw,head ▸ join s hs w (Finset.mem_sdiff.mp hw).1⟩)
  (fun w hw=>⟨outside w hw,last ▸ join z hz w (Finset.mem_sdiff.mp hw).1⟩)
def Z50 {V:Type*} {p n m:ℕ} (X:Fin (n+p)→ V) (Y:Fin (p+m)→ V)
  (i:Fin (2*p)):V:=
 if i.val % 2=0 then Y ⟨i.val/2,by omega⟩ else X ⟨n+i.val/2,by omega⟩
set_option maxHeartbeats 1600000 in
lemma Z51 {V:Type*} {G:SimpleGraph V} {p n m:ℕ} (hp:0 < p)
  (X:Fin (n+p) ↪ V) (Y:Fin (p+m) ↪ V) (hdis:∀ i j,X i≠Y j)
  (hfirst:∀ i:Fin (n+p),i.val≤ n→ G.Adj (Y ⟨0,by omega⟩) (X i))
  (hbridge:∀ (j:Fin (p+m)) (i:Fin (n+p)),
   0 < j.val→ j.val < p→(i.val=n+j.val-1∨i.val=n+j.val)→ G.Adj (Y j) (X i))
  (hlast:∀ j:Fin (p+m),p≤ j.val→ G.Adj (X ⟨n+p-1,by omega⟩) (Y j)):
  (Link p n m).IsContained G:=by
 let L (i:Fin n):=X ⟨i.val,by omega⟩
 let R (j:Fin m):=Y ⟨p+j.val,by omega⟩
 apply fromArrays (Z50 X Y) L R
 ·apply Z17
  ·intro i j he
   unfold Z50 at he
   split at he <;> split at he
   ·have hh:=congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at hh; omega
   ·exact (hdis _ _ he.symm).elim
   ·exact (hdis _ _ he).elim
   ·have hh:=congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at hh; omega
  ·apply Z17 (f:=L) (g:=R)
   ·intro i j he; exact Fin.ext (congrArg (fun a:Fin (n+p)=>a.val) (X.injective he))
   ·intro i j he
    have hh:=congrArg Fin.val (Y.injective he)
    apply Fin.ext; dsimp [R] at hh; omega
   ·exact fun i j=>hdis _ _
  ·rintro i (j|j) he
   ·change Z50 X Y i=X _ at he
    unfold Z50 at he
    split at he
    ·exact hdis _ _ he.symm
    ·have hh:=congrArg Fin.val (X.injective he); dsimp [L] at hh; omega
   ·change Z50 X Y i=Y _ at he
    unfold Z50 at he
    split at he
    ·have hh:=congrArg Fin.val (Y.injective he); dsimp [R] at hh; omega
    ·exact hdis _ _ he
 ·intro i j hij
  unfold Z50
  split <;> split
  ·omega
  ·by_cases hzero:i.val/2=0
   ·have hj:j.val/2=0:=by omega
    simpa [hzero,hj] using hfirst ⟨n,by omega⟩ (by simp)
   ·apply hbridge <;> dsimp <;> omega
  ·apply SimpleGraph.Adj.symm
   apply hbridge <;> dsimp <;> omega
  ·omega
 ·intro i hi l
  simpa [Z50,hi,L] using hfirst ⟨l.val,by omega⟩ (by dsimp; omega)
 ·intro i hi l
  have ho:i.val % 2≠0:=by omega
  have hj:n+i.val/2=n+p-1:=by omega
  simpa [Z50,ho,hj,R] using hlast ⟨p+l.val,by omega⟩ (by dsimp; omega)
set_option maxHeartbeats 1600000 in
lemma Z52 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (k n m:ℕ) (hk:2≤ k)
  (A W U:Finset V) (hAW:Disjoint A W) (hA:n+1≤ A.card) (hU:U⊆W)
  (hUA:∀ u∈U,∀ a∈A,G.Adj u a)
  (J:Fin k ↪ V) (K:Fin (k-1) ↪ V) (u v:V) (hu:u∈U) (hv:v∈U) (huv:u≠v)
  (hJ:∀ i,J i∈W) (hK:∀ i,K i∈W) (hJK:∀ i j,J i≠K j)
  (hJu:∀ i,J i≠u∧J i≠v) (hKu:∀ i,K i≠u∧K i≠v)
  (hmid:∀ i j,G.Adj (J i) (K j))
  (hfirst:G.Adj u (J ⟨0,by omega⟩)) (hlast:G.Adj (J ⟨k-1,by omega⟩) v)
  (F:Finset V) (hF:F⊆U) (hc:m≤ F.card) (huF:u∉F) (hvF:v∉F)
  (hjF:∀ i,J i∉F) (hkF:∀ i,K i∉F):
  (Link (k+1) n m).IsContained G:=by
 classical
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
 obtain ⟨L,hL⟩:=Z19 (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
 obtain ⟨R,hR⟩:=Z19 F m hc
 let Xf (i:Fin (n+(k+1))):=if h:i.val < n then L ⟨i.val,h⟩ else if h:i.val < n+k then J ⟨i.val-n,by omega⟩ else a
 let Yf (i:Fin (k+1+m)):=if h0:i.val=0 then u else if h:i.val < k then K ⟨i.val-1,by omega⟩ else if he:i.val=k then v else R ⟨i.val-(k+1),by omega⟩
 have hne {x y} (hx:x∈A) (hy:y∈W):x≠y:=fun he=>Finset.disjoint_left.mp hAW hx (he ▸ hy)
 have hLA (i):L i∈A:=(Finset.mem_erase.mp (hL i)).2
 have hX0 (i:Fin (n+(k+1))) (hi:i.val < n):Xf i=L ⟨i.val,hi⟩:=by simp [Xf,hi]
 have hX1 (i:Fin (n+(k+1))) (hi:n≤ i.val) (hj:i.val < n+k):Xf i=J ⟨i.val-n,by omega⟩:=by simp [Xf,show ¬i.val < n by omega,hj]
 have hX2 (i:Fin (n+(k+1))) (hi:n+k≤ i.val):Xf i=a:=by simp [Xf,show ¬i.val < n by omega,show ¬i.val < n+k by omega]
 have hY0 (i:Fin (k+1+m)) (hi:i.val=0):Yf i=u:=by simp only [Yf,dif_pos hi]
 have hY1 (i:Fin (k+1+m)) (hi:0 < i.val) (hj:i.val < k):Yf i=K ⟨i.val-1,by omega⟩:=by simp only [Yf,dif_neg (show i.val≠0 by omega),dif_pos hj]
 have hY2 (i:Fin (k+1+m)) (hi:i.val=k):Yf i=v:=by simp only [Yf,dif_neg (show i.val≠0 by omega),dif_neg (show ¬i.val < k by omega),dif_pos hi]
 have hY3 (i:Fin (k+1+m)) (hi:k < i.val):Yf i=R ⟨i.val-(k+1),by omega⟩:=by simp only [Yf,dif_neg (show i.val≠0 by omega),dif_neg (show ¬i.val < k by omega),dif_neg (show i.val≠k by omega)]
 let X:Fin (n+(k+1)) ↪ V:=⟨Xf,by
  intro i j he
  rcases (show i.val < n∨(n≤ i.val∧i.val < n+k)∨n+k≤ i.val by omega) with h|⟨h,g⟩|h <;>
   rcases (show j.val < n∨(n≤ j.val∧j.val < n+k)∨n+k≤ j.val by omega) with h'|⟨h',g'⟩|h'
  all_goals first | rw [hX0 i h] at he | rw [hX1 i h g] at he | rw [hX2 i h] at he
  all_goals first | rw [hX0 j h'] at he | rw [hX1 j h' g'] at he | rw [hX2 j h'] at he
  all_goals first
   | have hh:=congrArg Fin.val (L.injective he); exact Fin.ext hh
   | have hh:=congrArg Fin.val (J.injective he); apply Fin.ext; dsimp at hh; omega
   | exact (hne (hLA _) (hJ _) he).elim
   | exact (hne (hLA _) (hJ _) he.symm).elim
   | exact ((Finset.mem_erase.mp (hL _)).1 he).elim
   | exact ((Finset.mem_erase.mp (hL _)).1 he.symm).elim
   | exact (hne ha (hJ _) he).elim
   | exact (hne ha (hJ _) he.symm).elim
   | apply Fin.ext; omega⟩
 let Y:Fin (k+1+m) ↪ V:=⟨Yf,by
  intro i j he
  rcases (show i.val=0∨(0 < i.val∧i.val < k)∨i.val=k∨k < i.val by omega) with h|⟨h,g⟩|h|h <;>
   rcases (show j.val=0∨(0 < j.val∧j.val < k)∨j.val=k∨k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
  all_goals first | rw [hY0 i h] at he | rw [hY1 i h g] at he | rw [hY2 i h] at he | rw [hY3 i h] at he
  all_goals first | rw [hY0 j h'] at he | rw [hY1 j h' g'] at he | rw [hY2 j h'] at he | rw [hY3 j h'] at he
  all_goals first
   | have hh:=congrArg Fin.val (K.injective he); apply Fin.ext; dsimp at hh; omega
   | have hh:=congrArg Fin.val (R.injective he); apply Fin.ext; dsimp at hh; omega
   | exact (huv he).elim | exact (huv he.symm).elim
   | exact ((hKu _).1 he).elim | exact ((hKu _).1 he.symm).elim
   | exact ((hKu _).2 he).elim | exact ((hKu _).2 he.symm).elim
   | exact (huF (he ▸ hR _)).elim | exact (huF (he.symm ▸ hR _)).elim
   | exact (hvF (he ▸ hR _)).elim | exact (hvF (he.symm ▸ hR _)).elim
   | exact (hkF _ (he ▸ hR _)).elim | exact (hkF _ (he.symm ▸ hR _)).elim
   | apply Fin.ext; omega⟩
 have hYW (i):Y i∈W:=by
  change Yf i∈W
  rcases (show i.val=0∨(0 < i.val∧i.val < k)∨i.val=k∨k < i.val by omega) with h|⟨h,g⟩|h|h
  ·rw [hY0 i h]; exact hU hu
  ·rw [hY1 i h g]; exact hK _
  ·rw [hY2 i h]; exact hU hv
  ·rw [hY3 i h]; exact hU (hF (hR _))
 apply Z51 (by omega:0 < k+1) X Y
 ·intro i j he; change Xf i=Yf j at he
  rcases (show i.val < n∨(n≤ i.val∧i.val < n+k)∨n+k≤ i.val by omega) with h|⟨h,g⟩|h
  ·rw [hX0 i h] at he; exact hne (hLA _) (hYW j) he
  ·rw [hX1 i h g] at he
   rcases (show j.val=0∨(0 < j.val∧j.val < k)∨j.val=k∨k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
   ·rw [hY0 j h'] at he; exact (hJu _).1 he
   ·rw [hY1 j h' g'] at he; exact hJK _ _ he
   ·rw [hY2 j h'] at he; exact (hJu _).2 he
   ·rw [hY3 j h'] at he; exact hjF _ (he ▸ hR _)
  ·rw [hX2 i h] at he; exact hne ha (hYW j) he
 ·intro i hi; change G.Adj (Yf ⟨0,by omega⟩) (Xf i)
  rw [hY0 _ rfl]
  by_cases h:i.val < n
  ·rw [hX0 i h]; exact hUA _ hu _ (hLA _)
  ·rw [hX1 i (by omega) (by omega)]
   have he:i.val-n=0:=by omega
   simpa only [he] using hfirst
 ·intro j i hj hj' he
  change G.Adj (Yf j) (Xf i)
  by_cases h:j.val < k
  ·rw [hY1 j hj h,hX1 i (by omega) (by omega)]; exact (hmid _ _).symm
  ·have hjk:j.val=k:=by omega
   rw [hY2 j hjk]; rcases he with hi|hi
   ·rw [hX1 i (by omega) (by omega)]
    have id:i.val-n=k-1:=by omega
    simpa only [id] using hlast.symm
   ·rw [hX2 i (by omega)]; exact hUA _ hv _ ha
 ·intro j hj; change G.Adj (Xf ⟨n+(k+1)-1,by omega⟩) (Yf j)
  rw [hX2 _ (by dsimp; omega),hY3 j (by omega)]
  exact (hUA _ (hF (hR _)) _ ha).symm
lemma Z53 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:2≤ k) (hm:1≤ m) (r:V) (A W E D F:Finset V)
  (hrA:r∉A) (hrW:r∉W) (hAW:Disjoint A W) (hA:n+1≤ A.card)
  (hr:∀ a∈A,G.Adj r a) (hE:E⊆W) (hD:D⊆W) (hd:k+2*m-1≤ D.card)
  (hdis:Disjoint E D) (hF:F⊆D) (hFc:m≤ F.card)
  (hFa:∀ w∈F,∃ a∈A,G.Adj w a)
  (hc:∀ x∈E,(D.filter (fun v=>¬G.Adj x v)).card≤ m-1)
  (hav:¬(Link (k+1) n m).IsContained G):E.card < k:=by
 classical
 by_contra! hh
 obtain ⟨S,hSE,hSc⟩:=Finset.exists_subset_card_eq hh
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0 < S.card by omega)
 have hv:=pureSide G k n m hk hm r A W S D hrA hrW hAW hA hr
  (hSE.trans hE) hD (hdis.mono_left hSE) hSc hd (fun y hy=>hc y (hSE hy)) hav x hx
 have hsub:F⊆D.filter (fun v=>¬G.Adj x v):=by
  intro w hw
  obtain ⟨a,ha,hwa⟩:=hFa w hw
  exact Finset.mem_filter.mpr ⟨hF hw,fun h=>hv w (hF hw) h a ha hwa⟩
 have h1:=Finset.card_le_card hsub
 have h2:=hc x (hSE hx)
 omega
lemma Z54 {V:Type*} [DecidableEq V] (H J:SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj] (x:V)
  (D:Finset V) (hx:x∉D) (flip:∀ z,x≠z→(¬J.Adj x z↔ H.Adj x z)) (m:ℕ)
  (h:(D.filter (H.Adj x)).card < m):(D.filter (fun v=>¬J.Adj x v)).card≤ m-1:=by
 classical
 have he:D.filter (fun v=>¬J.Adj x v)=D.filter (H.Adj x):=by
  ext z
  by_cases hz:z∈D
  ·have hn:x≠z:=fun he=>hx (he ▸ hz)
   simp [hz,flip z hn]
  ·simp [hz]
 rw [he]; omega
set_option maxHeartbeats 1600000 in
theorem reservedCycle {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:2≤ k) (hm:1≤ m) (r b:V) (A W U B F:Finset V)
  (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W) (hAW:Disjoint A W)
  (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (hW:3*k+2*m-1≤ W.card) (hU:U⊆W) (hB:B=W \ U)
  (hUa:∀ u∈U,∀ a∈A,G.Adj u a) (hBa:∀ v∈B,∃ a∈A,Gᶜ.Adj v a)
  (hFW:F⊆W) (hFc:m≤ F.card) (hFa:∀ v∈F,∃ a∈A,G.Adj v a)
  (hpriority:U⊆F∨F⊆U)
  (Z:Fin (2*k) ↪ V) (hZ:Finset.univ.map Z⊆W) (hzF:Disjoint (Finset.univ.map Z) F)
  (hsupply:2*k-1≤ B.card∨k≤(B \ Finset.univ.map Z).card)
  (hcyc:∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 by_contra hab
 have hav:=not_or.mp hab
 let C:=Finset.univ.map Z
 let D:=W \ C
 have hzm (i):Z i∈C:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hCc:C.card=2*k:=by simp [C]
 have hDc:k+2*m-1≤ D.card:=by
  have he:=Finset.le_card_sdiff C W
  dsimp only [D]; omega
 have hFD:F⊆D:=fun _ h=>Finset.mem_sdiff.mpr ⟨hFW h,fun hh=>Finset.disjoint_left.mp hzF hh h⟩
 have hBd:B⊆W:=hB ▸ Finset.sdiff_subset
 have hBU:Disjoint B U:=by rw [hB]; exact Finset.disjoint_left.mpr fun _ h=>(Finset.mem_sdiff.mp h).2
 let T:=Finset.univ.filter (fun i:Fin (2*k)=>(D.filter (Gᶜ.Adj (Z i))).card < m)
 have hTc:T.card < k:=by
  have hE:T.map Z⊆C:=Finset.map_subset_map.mpr (Finset.subset_univ _)
  have he:=Z53 G k n m hk hm r A W (T.map Z) D F hrA hrW hAW hA hr
   (hE.trans hZ) Finset.sdiff_subset hDc (Finset.disjoint_sdiff.mono_left hE) hFD hFc hFa (by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
    exact Z54 Gᶜ G (Z i) D (fun h=>(Finset.mem_sdiff.mp h).2 (hzm i))
     (fun z h=>by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2) hav.1
  simpa using he
 let R:=finRotate (2*k)
 have hBCc:(B∩C).card < k:=by
  have sub:B∩C⊆T.map (R.toEmbedding.trans Z):=by
   intro w hw
   obtain ⟨hwB,hwC⟩:=Finset.mem_inter.mp hw
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hwC
   let j:=R.symm i
   have hj:R j=i:=R.apply_symm_apply i
   refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,show Z (R j)=Z i from congrArg Z hj⟩
   by_contra! hdeg
   obtain ⟨a,ha,hxa⟩:=hBa _ hwB
   obtain ⟨P,hP,hpath,hfirst,hlast⟩:=Z31 Gᶜ (2*k) (by omega) Z hcyc j
   have hPC (z):P z∈C:=by obtain ⟨i,hi⟩:=hP z; exact hi ▸ hzm i
   apply hav.2
   apply Z27 Gᶜ k n m hk A W b a hbA hbW ha hAW hA hb P (fun z=>hZ (hPC z)) hpath
    (by rw [hfirst,show finRotate (2*k) j=i from hj]; exact hxa.symm) D Finset.sdiff_subset
    (fun z h=>(Finset.mem_sdiff.mp h).2 (hPC z))
   rw [hlast]; exact hdeg
  have he:=Finset.card_le_card sub
  simp only [Finset.card_map] at he
  omega
 let M:=Finset.univ.filter (fun i:Fin (2*k)=>∃ w∈B \ C,Gᶜ.Adj w (Z i))
 have hMc:M.card < k:=by
  have sub:M.map (R.trans R).toEmbedding⊆T:=by
   intro q hq
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hq
   obtain ⟨w,hw,he⟩:=(Finset.mem_filter.mp hi).2
   obtain ⟨hwB,hwC⟩:=Finset.mem_sdiff.mp hw
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Z33 Gᶜ k n m hk b A W hbA hbW hAW hA hb
    Z hZ hcyc i w (hBd hwB) hwC (hBa w hwB) he hav.2⟩
  have he:=Finset.card_le_card sub
  simp only [Finset.card_map] at he
  omega
 let L:=C \ M.map Z
 have hL:k+1≤ L.card:=by
  have h:=Finset.le_card_sdiff (M.map Z) C
  simp only [Finset.card_map] at h; dsimp only [L]; omega
 have hLC:L⊆C:=Finset.sdiff_subset
 have hcut (x) (hx:x∈L) (w) (hw:w∈B \ C):G.Adj w x:=by
  obtain ⟨hxc,hxm⟩:=Finset.mem_sdiff.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hxc
  by_contra h
  exact hxm (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
   fun he=>(Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),h⟩,rfl⟩)
 have hdiff:L \ U⊆B∩C:=fun x hx=>by
  obtain ⟨hxl,hxu⟩:=Finset.mem_sdiff.mp hx
  exact Finset.mem_inter.mpr ⟨hB ▸ Finset.mem_sdiff.mpr ⟨hZ (hLC hxl),hxu⟩,hLC hxl⟩
 have htwo:1 < (L∩U).card:=by
  have h1:=Finset.card_le_card hdiff; have h2:=Finset.card_sdiff_add_card_inter L U
  omega
 obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp htwo
 obtain ⟨huL,huU⟩:=Finset.mem_inter.mp hu
 obtain ⟨hvL,hvU⟩:=Finset.mem_inter.mp hv
 have hUF:F⊆U:=hpriority.elim (fun hh=>False.elim (Finset.disjoint_left.mp hzF (hLC huL) (hh huU))) id
 have hBdc:k≤(B \ C).card:=by
  rcases hsupply with h|h
  ·have he:=Finset.card_sdiff_add_card_inter B C; omega
  ·exact h
 obtain ⟨J,hJ⟩:=Z19 (B \ C) k hBdc
 obtain ⟨K,hK⟩:=Z19 (L \ {u,v}) (k-1) (by
  have h:=Finset.le_card_sdiff ({u,v}:Finset V) L
  have h':({u,v}:Finset V).card≤2:=Finset.card_le_two; omega)
 have hjc (i):=(Finset.mem_sdiff.mp (hJ i)).2
 have hkl (i):=(Finset.mem_sdiff.mp (hK i)).1
 apply hav.1
 exact Z52 G k n m hk A W U hAW hA hU hUa J K u v huU hvU huv
  (fun i=>hBd (Finset.mem_sdiff.mp (hJ i)).1) (fun i=>hZ (hLC (hkl i)))
  (fun i j h=>hjc i (h ▸ hLC (hkl j)))
  (fun i=>⟨fun h=>hjc i (h ▸ hLC huL),fun h=>hjc i (h ▸ hLC hvL)⟩)
  (fun i=>⟨fun h=>(Finset.mem_sdiff.mp (hK i)).2 (Finset.mem_insert.mpr (Or.inl h)),
   fun h=>(Finset.mem_sdiff.mp (hK i)).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩)
  (fun i j=>hcut _ (hkl j) _ (hJ i)) (hcut _ huL _ (hJ _)).symm (hcut _ hvL _ (hJ _))
  F hUF hFc (Finset.disjoint_left.mp hzF (hLC huL)) (Finset.disjoint_left.mp hzF (hLC hvL))
  (fun i h=>Finset.disjoint_left.mp hBU (Finset.mem_sdiff.mp (hJ i)).1 (hUF h))
  (fun i=>Finset.disjoint_left.mp hzF (hLC (hkl i)))
set_option maxHeartbeats 1600000 in
lemma Z56 {α β:Type*} [DecidableEq α] [DecidableEq β]
  (E:α→β→ Prop) [DecidableRel E] (k:ℕ) (R:Finset α) (C:Finset β)
  (u:α) (hu:u∈R) (g:↥C ↪ α)
  (good:∀ c:↥C,g c∈R∧g c≠u∧E (g c) c)
  (deg:∀ x∈R,k≤(C.filter (E x)).card):
  ∃ X:Fin (k+1) ↪ α,∃ Y:Fin k ↪ β,X 0=u∧
   (∀ i,X i∈R)∧(∀ i,Y i∈C)∧
   ∀ i,E (X i.castSucc) (Y i)∧E (X i.succ) (Y i):=by
 classical
 induction k generalizing R C u with
 | zero=>
  exact ⟨⟨fun _=>u,fun i j _=>Fin.ext (by omega)⟩,Function.Embedding.ofIsEmpty,
   rfl,fun _=>hu,fun i=>i.elim0,fun i=>i.elim0⟩
 | succ k ih=>
  obtain ⟨c,hc⟩:=Finset.card_pos.mp (Nat.zero_lt_of_lt (deg u hu))
  obtain ⟨hc,edge⟩:=Finset.mem_filter.mp hc
  let v:=g ⟨c,hc⟩
  let C':=C.erase c
  let R':=R.erase u
  let embed:↥C' ↪ ↥C:=⟨fun b=>⟨b.val,(Finset.mem_erase.mp b.property).2⟩,
   fun _ _ h=>Subtype.ext (congrArg (fun z:↥C=>z.val) h)⟩
  have gv (b:↥C'):g (embed b)≠v:=by
   intro h
   exact (Finset.mem_erase.mp b.property).1 (congrArg Subtype.val (g.injective h))
  have gd (x) (hx:x∈R'):k≤(C'.filter (E x)).card:=by
   have he:C'.filter (E x)=(C.filter (E x)).erase c:=by ext y; simp [C',and_assoc]
   rw [he]
   have h:=deg x (Finset.mem_erase.mp hx).2
   have h':=Finset.pred_card_le_card_erase (a:=c) (s:=C.filter (E x)); omega
  obtain ⟨X,Y,hX0,hX,hY,he⟩:=ih R' C' v
   (Finset.mem_erase.mpr ⟨(good _).2.1,(good _).1⟩) (embed.trans g)
   (fun b=>⟨Finset.mem_erase.mpr ⟨(good _).2.1,(good _).1⟩,gv b,(good _).2.2⟩) gd
  have freshX:u∉Set.range X:=by rintro ⟨i,rfl⟩; exact (Finset.mem_erase.mp (hX i)).1 rfl
  have freshY:c∉Set.range Y:=by rintro ⟨i,rfl⟩; exact (Finset.mem_erase.mp (hY i)).1 rfl
  refine ⟨Fin.Embedding.cons X freshX,Fin.Embedding.cons Y freshY,rfl,?_,?_,?_⟩
  ·exact Fin.cases hu (fun i=>(Finset.mem_erase.mp (hX i)).2)
  ·exact Fin.cases hc (fun i=>(Finset.mem_erase.mp (hY i)).2)
  ·intro i
   refine Fin.cases ?_ (fun j=>?_) i
   ·exact ⟨edge,show E (X 0) c by rw [hX0]; exact (good _).2.2⟩
   ·exact he j
set_option maxHeartbeats 1600000 in
theorem rowPath {α β:Type*} [DecidableEq α] [DecidableEq β]
  (E:α→β→ Prop) [DecidableRel E] (k:ℕ) (R:Finset α) (C:Finset β)
  (hs:C.card < R.card) (deg:∀ x∈R,k≤(C.filter (E x)).card):
  ∃ X:Fin (k+1) ↪ α,∃ Y:Fin k ↪ β,(∀ i,X i∈R)∧(∀ i,Y i∈C)∧
   ∀ i,E (X i.castSucc) (Y i)∧E (X i.succ) (Y i):=by
 classical
 let N (x:α):=C.filter (E x)
 let small:=R.powerset.filter (fun S=>(S.biUnion N).card < S.card)
 have subC (S:Finset α):S.biUnion N⊆C:=by
  intro y hy; obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp hx).1
 have hr:R∈small:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
  lt_of_le_of_lt (Finset.card_le_card (subC R)) hs⟩
 obtain ⟨S,hS,minS⟩:=Finset.exists_min_image small Finset.card ⟨R,hr⟩
 obtain ⟨hSr,deficient⟩:=Finset.mem_filter.mp hS
 have hSR:=Finset.mem_powerset.mp hSr
 obtain ⟨u,hu⟩:=Finset.card_pos.mp (Nat.zero_lt_of_lt deficient)
 let R':=S.erase u
 let C':=S.biUnion N
 have hsub:R'⊆S:=Finset.erase_subset ..
 have hcard:R'.card=S.card-1:=Finset.card_erase_of_mem hu
 have hall (T:Finset ↥R'):T.card≤(T.biUnion (fun x=>N x.val)).card:=by
  let T':=T.map (Function.Embedding.subtype _)
  have hT:T'⊆R':=by intro x h; obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp h; exact a.property
  have he:T'.biUnion N=T.biUnion (fun x=>N x.val):=by ext x; simp [T']
  have sz:T'.card=T.card:=Finset.card_map ..
  by_contra! h
  have member:T'∈small:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((hT.trans hsub).trans hSR),by rw [he,sz]; exact h⟩
  have hmin:=minS T' member
  have hj:=Finset.card_le_card hT; omega
 obtain ⟨f,hfi,hf⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x:↥R'=>N x.val)).mp hall
 let toCol:↥R' ↪ ↥C':=⟨fun x=>⟨f x,Finset.mem_biUnion.mpr ⟨x.val,hsub x.property,hf x⟩⟩,
  fun _ _ h=>hfi (congrArg Subtype.val h)⟩
 have eqc:Fintype.card ↥R'=Fintype.card ↥C':=by
  have hle:=Fintype.card_le_of_embedding toCol
  simp only [Fintype.card_coe] at hle ⊢; dsimp [C'] at *; omega
 let equiv:=Equiv.ofBijective toCol ((Fintype.bijective_iff_injective_and_card toCol).mpr ⟨toCol.injective,eqc⟩)
 let g:=equiv.symm.toEmbedding.trans (Function.Embedding.subtype _)
 have good (y:↥C'):g y∈S∧g y≠u∧E (g y) y:=by
  let x:=equiv.symm y
  have z:=Finset.mem_erase.mp x.property
  have he:f x=y.val:=congrArg Subtype.val (equiv.apply_symm_apply y)
  exact ⟨z.2,z.1,he ▸ (Finset.mem_filter.mp (hf x)).2⟩
 have de (x) (hx:x∈S):k≤(C'.filter (E x)).card:=by
  apply (deg x (hSR hx)).trans (Finset.card_le_card _)
  intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,hy⟩,(Finset.mem_filter.mp hy).2⟩
 obtain ⟨X,Y,_,hX,hY,hE⟩:=Z56 E k S C' u hu g good de
 exact ⟨X,Y,fun i=>hSR (hX i),fun i=>subC S (hY i),hE⟩
lemma Z58 {V:Type*} (G:SimpleGraph V) (k:ℕ) (hk:2≤ k)
  (X Y:Fin k ↪ V) (hxy:∀ i j,Y i≠X j)
  (hsame:∀ i,G.Adj (Y i) (X i))
  (hnext:∀ i j:Fin k,i.val+1=j.val→ G.Adj (X i) (Y j)):
  ∃ P:Fin (2*k) ↪ V,(∀ i,(∃ j,P i=Y j)∨∃ j,P i=X j)∧
   (∀ i j:Fin (2*k),i.val+1=j.val→ G.Adj (P i) (P j))∧
   P ⟨0,by omega⟩=Y ⟨0,by omega⟩∧P ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩:=by
 let P:Fin (2*k) ↪ V:=⟨Z29 Y X,by
  intro i j h; dsimp [Z29] at h; split at h <;> split at h
  ·have hh:=congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega
  ·exact (hxy _ _ h).elim
  ·exact (hxy _ _ h.symm).elim
  ·have hh:=congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega⟩
 refine ⟨P,?_,?_,?_,?_⟩
 ·intro i; change (∃ j,Z29 Y X i=Y j)∨∃ j,Z29 Y X i=X j
  unfold Z29; split
  ·exact Or.inl ⟨_,rfl⟩
  ·exact Or.inr ⟨_,rfl⟩
 ·intro a b h
  change G.Adj (Z29 Y X a) (Z29 Y X b)
  unfold Z29; split <;> split
  ·omega
  ·have he:(⟨b.val/2,by omega⟩:Fin k)=⟨a.val/2,by omega⟩:=Fin.ext (by dsimp; omega)
   rw [he]; exact hsame _
  ·apply hnext; dsimp; omega
  ·omega
 ·change Z29 Y X ⟨0,by omega⟩=Y ⟨0,by omega⟩; simp [Z29]
 ·change Z29 Y X ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩
  unfold Z29
  rw [if_neg (by dsimp; omega)]
  apply congrArg X; apply Fin.ext; dsimp; omega
set_option maxHeartbeats 1600000 in
theorem surplusCut {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hp:2≤ p) (C D:Finset V)
  (hdis:Disjoint C D) (hCard:n+p≤ C.card) (y:V) (hy:y∈D)
  (hsur:(D.erase y).card < C.card) (hjoin:∀ c∈C,G.Adj y c)
  (hdeg:∀ c∈C,p+m≤(D.filter (G.Adj c)).card):
  (Link p n m).IsContained G:=by
 classical
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
 obtain ⟨X,Y,hX,hY,hXY⟩:=rowPath G.Adj k C (D.erase y) hsur (by
  intro x hx
  have he:(D.erase y).filter (G.Adj x)=(D.filter (G.Adj x)).erase y:=by
   ext z; simp [and_assoc]
  have h:=Finset.pred_card_le_card_erase (a:=y) (s:=D.filter (G.Adj x))
  have h':=hdeg x hx
  rw [he]; omega)
 have fresh:y∉Set.range Y:=by rintro ⟨i,rfl⟩; exact (Finset.mem_erase.mp (hY i)).1 rfl
 let Z:=Fin.Embedding.cons Y fresh
 have hZ (i):Z i∈D:=Fin.cases hy (fun j=>(Finset.mem_erase.mp (hY j)).2) i
 obtain ⟨P,hP,hed,h0,h1⟩:=Z58 G (k+1) hp X Z
  (fun i j he=>Finset.disjoint_left.mp hdis (hX j) (he ▸ hZ i))
  (fun i=>Fin.cases (hjoin _ (hX 0)) (fun j=>(hXY j).2.symm) i) (by
   intro i j
   refine Fin.cases ?_ (fun b eq=>?_) j
   ·intro eq; change i.val+1=0 at eq; omega
   ·have e:i=b.castSucc:=Fin.ext (by change i.val+1=b.val+1 at eq; simpa using eq)
    exact e ▸ (hXY b).1)
 let x:=X ⟨k+1-1,by omega⟩
 let L:=C \ Finset.univ.map X
 let R:=(D.filter (G.Adj x)) \ Finset.univ.map Z
 have hl:n≤ L.card:=by
  have h:=Finset.le_card_sdiff (Finset.univ.map X) C
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
  dsimp only [L]; omega
 have hr:m≤ R.card:=by
  have h:=Finset.le_card_sdiff (Finset.univ.map Z) (D.filter (G.Adj x))
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
  have h':=hdeg x (hX _)
  dsimp only [R]; omega
 have hLC:L⊆C:=Finset.sdiff_subset
 have hRD:R⊆D:=Finset.sdiff_subset.trans (Finset.filter_subset _ _)
 have hLR:=hdis.mono hLC hRD
 apply attachLeaves G (k+1) n m (by omega) P hed L R hl hr
   (by rw [Finset.card_union_of_disjoint hLR]; omega)
 ·intro w hw
  refine ⟨?_,?_⟩
  ·rintro ⟨i,rfl⟩
   rcases hP i with ⟨j,hj⟩|⟨j,hj⟩
   ·exact Finset.disjoint_left.mp hdis (hLC hw) (hj ▸ hZ j)
   ·exact (Finset.mem_sdiff.mp hw).2 (hj ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  ·rw [h0]; exact hjoin w (hLC hw)
 ·intro w hw
  refine ⟨?_,?_⟩
  ·rintro ⟨i,rfl⟩
   rcases hP i with ⟨j,hj⟩|⟨j,hj⟩
   ·exact (Finset.mem_sdiff.mp hw).2 (hj ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
   ·exact Finset.disjoint_left.mp hdis (hj ▸ hX j) (hRD hw)
  ·rw [h1]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
lemma Z60 {V:Type*} {G:SimpleGraph V} {v:V} (c:G.Walk v v)
  (hc:c.IsCycle) (x:V) (hx:x∈c.support):
  ∃ y,∃ P:G.Walk x y,P.IsPath∧P.length+1=c.length∧∀ z,z∈P.support↔ z∈c.support:=by
 classical
 let Q:=c.rotate x hx
 have hq:Q.IsCycle:=hc.rotate hx
 refine ⟨_,Q.dropLast,hq.isPath_dropLast,?_,fun z=>?_⟩
 ·simpa [Q] using Walk.length_dropLast_add_one hq.not_nil
 ·have he:=Q.support_dropLast_concat hq.not_nil
  have hxQ:x∈Q.dropLast.support:=Q.dropLast.start_mem_support
  have hh:z∈Q.support↔ z∈Q.dropLast.support:=by
   rw [←he]; simp only [List.mem_append,List.mem_singleton]
   exact ⟨fun h=>h.elim id (fun h=>h ▸ hxQ),Or.inl⟩
  exact hh.symm.trans (c.mem_support_rotate_iff x hx)
lemma Z61 {V:Type*} {G:SimpleGraph V} {v:V} (c:G.Walk v v)
  (hc:c.IsCycle) {s z:V} (P:G.Walk s z) (hp:P.IsPath) (hz:z∈c.support):
  ∃ y,∃ Q:G.Walk s y,Q.IsPath∧c.support⊆Q.support∧
   ∀ w∈Q.support,w∈P.support∨w∈c.support:=by
 induction P with
 | nil=>
  obtain ⟨y,Q,hQ,_,hh⟩:=Z60 c hc _ hz
  exact ⟨y,Q,hQ,fun _ h=>(hh _).2 h,fun _ h=>Or.inr ((hh _).1 h)⟩
 | @cons u z w h P ih=>
  by_cases hu:u∈c.support
  ·obtain ⟨y,Q,hQ,_,hh⟩:=Z60 c hc _ hu
   exact ⟨y,Q,hQ,fun _ h=>(hh _).2 h,fun _ h=>Or.inr ((hh _).1 h)⟩
  ·obtain ⟨ht,hn⟩:=(Walk.cons_isPath_iff _ _).mp hp
   obtain ⟨y,Q,hQ,hsub,hall⟩:=ih ht hz
   have hnot:u∉Q.support:=fun h=>(hall u h).elim hn hu
   refine ⟨y,Q.cons h,hQ.cons hnot,fun x hx=>List.mem_cons_of_mem _ (hsub hx),?_⟩
   intro b hb
   rcases List.mem_cons.mp hb with rfl|hb
   ·exact Or.inl (List.mem_cons_self ..)
   ·exact (hall b hb).imp (List.mem_cons_of_mem _) id
theorem rootedCycle {V:Type*} {G:SimpleGraph V}
  {s v:V} (h:G.Reachable s v) (c:G.Walk v v) (hc:c.IsCycle):
  ∃ y,∃ P:G.Walk s y,P.IsPath∧c.support⊆P.support:=by
 obtain ⟨P,hP⟩:=h.exists_isPath
 obtain ⟨y,Q,hq,hh,_⟩:=Z61 c hc P hP c.start_mem_support
 exact ⟨y,Q,hq,hh⟩
set_option maxHeartbeats 1600000 in
lemma Z63 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B S D:Finset V)
  (t:ℕ) (ht:2≤ t) (X:Fin t ↪ V) (hX:∀ i,X i∈S) (hSB:S⊆B)
  (hdis:∀ i,X i∉D)
  (hpair:∀ i j,t-1≤((D.filter (G.Adj (X i)))∩(D.filter (G.Adj (X j)))).card):
  ∃ s∈S,∃ z,∃ P:G.Walk s z,P.IsPath∧t≤(P.support.toFinset∩B).card:=by
 classical
 let E (i:Fin (t-1)):=(D.filter (G.Adj (X ⟨i.val,by omega⟩)))∩
  (D.filter (G.Adj (X ⟨i.val+1,by omega⟩)))
 obtain ⟨Y,hY⟩:=greedy E (fun i=>lt_of_lt_of_le i.isLt (hpair _ _))
 have hn (i j):X i≠Y j:=fun he=>hdis i (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp (hY j)).1).1)
 let F (i:Fin (2*t-1)):=if h:i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩
 have hf:Function.Injective F:=by
  intro i j he; unfold F at he; split at he <;> split at he
  ·have h:=congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at h; omega
  ·exact (hn _ _ he).elim
  ·exact (hn _ _ he.symm).elim
  ·have h:=congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at h; omega
 let L:=List.ofFn F
 have hl:L≠[]:=by intro h; have hh:=congrArg List.length h; simp [L] at hh; omega
 have had:L.IsChain G.Adj:=by
  apply List.isChain_ofFn.mpr
  intro i hi
  dsimp [F]
  split <;> split
  ·omega
  ·have hei:(i+1)/2=i/2:=by omega
   rw [show (⟨(i+1)/2,by omega⟩:Fin (t-1))=⟨i/2,by omega⟩ from Fin.ext hei]
   exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY ⟨i/2,by omega⟩)).1).2
  ·have hei:(i+1)/2=i/2+1:=by omega
   rw [show (⟨(i+1)/2,by omega⟩:Fin t)=⟨i/2+1,by omega⟩ from Fin.ext hei]
   exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY ⟨i/2,by omega⟩)).2).2.symm
  ·omega
 let P:=Walk.ofSupport L hl had
 have hsup:P.support=L:=Walk.support_ofSupport hl had
 have hf0:L.head hl=X ⟨0,by omega⟩:=by
  rw [List.head_eq_getElem]; simp [L,F]
 have hsub:Finset.univ.map X⊆P.support.toFinset∩B:=by
  intro v hv; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hv
  refine Finset.mem_inter.mpr ⟨?_,hSB (hX i)⟩
  rw [hsup,List.mem_toFinset]
  apply List.mem_ofFn.mpr
  exact ⟨⟨2*i.val,by omega⟩,by simp [F,Nat.mul_comm]⟩
 refine ⟨_,hf0 ▸ hX _,_,P,Walk.IsPath.mk' (by rw [hsup]; exact List.nodup_ofFn_ofInjective hf),?_⟩
 simpa using Finset.card_le_card hsub
set_option maxHeartbeats 1600000 in
theorem rootPath {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (B S:Finset V) (p n t:ℕ)
  (hn:p+3≤ n) (ht:3≤ t) (htp:t < p) (hSB:S⊆B) (hSc:t≤ S.card)
  (hBsize:n+t-1≤ B.card) (hAsize:Bᶜ.card+t+2≤ n+2*p)
  (hdeg:∀ b∈B,B.card-1≤ G.degree b)
  (hcross:∀ b∈B,2*p-t-2≤(Bᶜ.filter (G.Adj b)).card)
  (hweight:(∀ v,∀ c:G.Walk v v,c.IsCycle→(c.support.toFinset∩B).card < t)→
   (∑ b∈B,G.degree b)≤(t-1)*Fintype.card V):
  ∃ s∈S,∃ z,∃ P:G.Walk s z,P.IsPath∧t≤(P.support.toFinset∩B).card:=by
 classical
 by_contra! hav
 let C:=Finset.univ.filter (fun v=>∃ s∈S,G.Reachable s v)
 have hSC:S⊆C:=fun s hs=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,Reachable.refl _⟩
 have hclosed (v w:V) (hv:v∈C) (h:G.Adj v w):w∈C:=by
  obtain ⟨s,hs,hsv⟩:=(Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,hsv.trans h.reachable⟩
 obtain ⟨X,hX⟩:=Z19 S t hSc
 let T:=Finset.univ.map X
 have hT (i):X i∈T:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hTc:T.card=t:=by simp [T]
 have hTC:T⊆C:=by intro v hv; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hv; exact hSC (hX i)
 have hBC:B⊆C:=by
  intro w hwb
  by_contra hwc
  have hOut:G.neighborFinset w⊆Cᶜ.erase w:=by
   intro v hv
   have ha:=(G.mem_neighborFinset w v).mp hv
   exact Finset.mem_erase.mpr ⟨ha.ne.symm,Finset.mem_compl.mpr (fun h=>hwc (hclosed _ _ h ha.symm))⟩
  have hcc:=Finset.card_le_card hOut
  rw [G.card_neighborFinset_eq_degree,Finset.card_erase_of_mem (Finset.mem_compl.mpr hwc)] at hcc
  have hd:=hdeg w hwb
  have hcW:=Finset.card_compl_add_card C
  have hbW:=Finset.card_compl_add_card B
  have hcw:C.card+t+2≤ n+2*p:=by omega
  by_cases hsmall:C.card+3≤2*n
  ·obtain ⟨s,hs,z,P,hP,hcnt⟩:=Z63 G B S (C \ T) t (by omega) X hX hSB
    (fun i h=>(Finset.mem_sdiff.mp h).2 (hT i)) (by
     intro i j
     have hbd (q):B.card-1≤((C \ T).filter (G.Adj (X q))).card+t:=by
      have hs':G.neighborFinset (X q)⊆(C \ T).filter (G.Adj (X q))∪T:=by
       intro v hv; have ha:=(G.mem_neighborFinset _ _).mp hv
       by_cases hvt:v∈T
       ·exact Finset.mem_union_right _ hvt
       ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hclosed _ _ (hSC (hX q)) ha,hvt⟩,ha⟩)
      have h1:=Finset.card_le_card hs'
      rw [G.card_neighborFinset_eq_degree] at h1
      have h2:=Finset.card_union_le ((C \ T).filter (G.Adj (X q))) T
      have h3:=hdeg _ (hSB (hX q)); omega
     have h1:=hbd i; have h2:=hbd j
     have h3:=Finset.card_sdiff_of_subset hTC
     have hh:=Finset.card_inter_add_card_union ((C \ T).filter (G.Adj (X i))) ((C \ T).filter (G.Adj (X j)))
     have hsub:=Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (X i)) (C \ T)) (Finset.filter_subset (G.Adj (X j)) (C \ T)))
     omega)
   exact (not_lt_of_ge hcnt) (hav s hs z P hP)
  ·let A:=C∩Bᶜ
   have hAw:Bᶜ.filter (G.Adj w)⊆Bᶜ \ A:=by
    intro v hv; obtain ⟨hb,ha⟩:=Finset.mem_filter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hb,fun h=>hwc (hclosed _ _ (Finset.mem_inter.mp h).1 ha.symm)⟩
   have haC:A.card≤ n:=by
    have h1:=Finset.card_le_card hAw
    have h2:=Finset.card_sdiff_of_subset (show A⊆Bᶜ from Finset.inter_subset_right)
    have h3:=hcross w hwb
    omega
   have hrow (i):2*p-t-2≤(A.filter (G.Adj (X i))).card:=by
    have he:A.filter (G.Adj (X i))=Bᶜ.filter (G.Adj (X i)):=by
     ext v; simp only [A,Finset.mem_filter,Finset.mem_inter]
     exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨hclosed _ _ (hSC (hX i)) h.2,h.1⟩,h.2⟩⟩
    rw [he]; exact hcross _ (hSB (hX i))
   obtain ⟨s,hs,z,P,hP,hcnt⟩:=Z63 G B S A t (by omega) X hX hSB
    (fun i h=>Finset.mem_compl.mp (Finset.mem_inter.mp h).2 (hSB (hX i))) (by
     intro i j
     have h1:=hrow i; have h2:=hrow j
     have hh:=Finset.card_inter_add_card_union (A.filter (G.Adj (X i))) (A.filter (G.Adj (X j)))
     have hsub:=Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (X i)) A) (Finset.filter_subset (G.Adj (X j)) A))
     omega)
   exact (not_lt_of_ge hcnt) (hav s hs z P hP)
 have hcirc:∀ v,∀ c:G.Walk v v,c.IsCycle→(c.support.toFinset∩B).card < t:=by
  intro v c hc
  by_cases hz:(c.support.toFinset∩B).Nonempty
  ·obtain ⟨y,hy⟩:=hz
   obtain ⟨hyc,hyB⟩:=Finset.mem_inter.mp hy
   have hy':=List.mem_toFinset.mp hyc
   obtain ⟨s,hs,hsy⟩:=(Finset.mem_filter.mp (hBC hyB)).2
   obtain ⟨z,P,hP,hsup⟩:=rootedCycle hsy (c.rotate y hy') (hc.rotate hy')
   have hsub:c.support.toFinset∩B⊆P.support.toFinset∩B:=by
    intro w hw; obtain ⟨hsw,hwB⟩:=Finset.mem_inter.mp hw
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hsup ((c.mem_support_rotate_iff _ _).mpr (List.mem_toFinset.mp hsw))),hwB⟩
   exact lt_of_le_of_lt (Finset.card_le_card hsub) (hav s hs z P hP)
  ·have he:=Finset.not_nonempty_iff_eq_empty.mp hz
   rw [he,Finset.card_empty]; omega
 have hbound:=hweight hcirc
 have hlow:B.card*(B.card-1)≤∑ b∈B,G.degree b:=by
  simpa using Finset.sum_le_sum (s:=B) (f:=fun _=>B.card-1) hdeg
 have hW:=Finset.card_compl_add_card B
 have hp':1≤ B.card:=by omega
 have ht':1≤ t:=by omega
 have hnt':1≤ n+t:=by omega
 zify [hp',ht',hnt'] at hbound hlow hW hn ht htp hBsize hAsize
 let b:ℤ:=B.card
 let a:ℤ:=Bᶜ.card
 have hb:(n:ℤ)+t-1≤ b:=hBsize
 have ha:a+t+2≤ n+2*(p:ℤ):=hAsize
 have mul1:=mul_nonneg (show 0≤ b-((n:ℤ)+t-1) by omega) (show 0≤ b+n-1 by omega)
 have mul2:=mul_nonneg (show 0≤(t:ℤ)-1 by omega) (show 0≤(n:ℤ)+2*p-t-2-a by omega)
 have mul3:=mul_nonneg (show 0≤(n:ℤ)-p by omega) (show 0≤(n:ℤ)+p-1 by omega)
 have sq:=sq_nonneg ((p:ℤ)-t)
 dsimp [b,a] at *
 nlinarith only [hbound,hlow,hW,mul1,mul2,mul3,sq,hn,ht,htp,
  congrArg (fun v:ℤ=>((t:ℤ)-1)*v) hW]
lemma Z65 {V:Type*} [DecidableEq V] {k:ℕ} (Y:Fin k × Bool ↪ V)
  (S:Finset V):∃ J:Finset (Fin k),k≤ J.card+S.card∧∀ i∈J,∀ b,Y (i,b)∉S:=by
 classical
 let J:=Finset.univ.filter (fun i=>∀ b,Y (i,b)∉S)
 have bad (i:↥(Jᶜ)):∃ b,Y (i.val,b)∈S:=by
  by_contra! hh
  exact (Finset.mem_compl.mp i.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
 choose b hb using bad
 let f:↥(Jᶜ) ↪ ↥S:=⟨fun i=>⟨_,hb i⟩,by
  intro i j he; exact Subtype.ext (congrArg Prod.fst (Y.injective (congrArg Subtype.val he)))⟩
 have h:=Fintype.card_le_of_embedding f
 simp only [Fintype.card_coe] at h
 have hu:=Finset.card_compl_add_card J
 simp only [Fintype.card_fin] at hu
 exact ⟨J,by omega,fun i hi=>(Finset.mem_filter.mp hi).2⟩
lemma Z66 {V:Type*} {G:SimpleGraph V} (S H:Set V)
  (P:List V) (hp:Z46 G S P) (u v a b:V)
  (hu:P.head?=some u) (hv:P.getLast?=some v) (ha:a∈H) (hb:b∈H)
  (hau:G.Adj a u) (hvb:G.Adj v b):Z46 G H (a::(P++[b])):=by
 have hne:P≠[]:=by rintro rfl; simp at hu
 have hPB:(P++[b]).IsChain G.Adj:=hp.1.append (by simp) (by simpa [hv] using hvb)
 refine ⟨hPB.cons (by simpa [List.head?_append_of_ne_nil _ hne,hu] using hau),a,ha,b,hb,rfl,?_⟩
 change ((a::P)++[b]).getLast?=some b
 rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
lemma Z67 {V:Type*} {G:SimpleGraph V} (H:Set V) (P:List V)
  (hp:Z46 G H P) (a u:V) (hu:P.head?=some u) (ha:a∈H) (hau:G.Adj a u):
  Z46 G H (a::P):=by
 obtain ⟨hc,x,hx,y,hy,h0,h1⟩:=hp
 have hne:P≠[]:=by rintro rfl; simp at hu
 refine ⟨hc.cons (by simpa [hu] using hau),a,ha,y,hy,rfl,?_⟩
 change ([a]++P).getLast?=some y
 rw [List.getLast?_append_of_ne_nil _ hne,h1]
lemma Z68 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (H W:Finset V)
  (e:ℕ) (F:List (List V)) (hs:F.length≤3) (hn:F.flatten.Nodup)
  (hl:F.flatten.length=e+F.length) (hp:∀ P∈F,Z46 G (H:Set V) P)
  (hw:∀ v∈F.flatten,v∈W):
  ∃ F:List (List V),F.length≤3∧F.flatten.Nodup∧F.flatten.length=e+F.length∧
   (∀ P∈F,P.IsChain G.Adj∧∃ x∈H,∃ y∈H,P.head?=some x∧P.getLast?=some y)∧
   ∀ v∈F.flatten,v∈W:=⟨F,hs,hn,hl,hp,hw⟩
lemma Z69 {V:Type*} [DecidableEq V] (P Q:List V) (S:Finset V)
  (hpq:(P++Q).Nodup) (out:∀ v∈P++Q,v∉S) (a b c d e f:V)
  (hab:[a,b,c,d,e,f].Nodup) (hs:∀ v∈[a,b,c,d,e,f],v∈S):
  ((a::(P++[b]))++(c::(Q++[d]))++[e,f]).Nodup:=by
 have h:=List.nodup_append'.mp hpq
 have hn (v) (hv:v∈[a,b,c,d,e,f]):v∉P∧v∉Q:=
  ⟨fun hh=>out v (List.mem_append_left _ hh) (hs _ hv),fun hh=>out v (List.mem_append_right _ hh) (hs _ hv)⟩
 have na:=hn a (by simp); have nb:=hn b (by simp); have nc:=hn c (by simp)
 have nd:=hn d (by simp); have ne:=hn e (by simp); have nf:=hn f (by simp)
 simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hab
 simp only [List.cons_append,List.nodup_cons,List.nodup_append',List.disjoint_left,List.mem_cons,
  List.not_mem_nil,List.mem_append,List.nodup_nil,List.nil_append,List.singleton_append] at *
 grind [List.disjoint_left]
lemma Z70 {V:Type*} {G:SimpleGraph V} {R:Set V} (P Q:List V)
  (hp:Z46 G R P) (hq:Z46 G R Q) (x y z:V)
  (hx:P.head?=some x) (hy:Q.head?=some y) (hxz:G.Adj x z) (hyz:G.Adj y z):
  Z46 G R (P.reverse++z::Q):=by
 obtain ⟨hP,u,hu,v,hv,h0,h1⟩:=hp
 obtain ⟨hQ,w,hw,a,ha,h2,h3⟩:=hq
 have hpne:P≠[]:=by intro he; simp [he] at hx
 have hqne:Q≠[]:=by intro he; simp [he] at hy
 have rev:P.reverse.IsChain G.Adj:=List.isChain_reverse.mpr (hP.imp (fun _ _ h=>h.symm))
 have hzQ:(z::Q).IsChain G.Adj:=List.isChain_cons.mpr ⟨by simpa [hy] using hyz.symm,hQ⟩
 refine ⟨rev.append hzQ (by simpa [List.getLast?_reverse,hx] using hxz),v,hv,a,ha,?_,?_⟩
 ·rw [List.head?_append_of_ne_nil _ (by simpa using hpne),List.head?_reverse,h1]
 ·rw [List.getLast?_append_cons]
  have he:z::Q=[z]++Q:=rfl
  rw [he,List.getLast?_append_of_ne_nil _ hqne,h3]
lemma Z71 {V:Type*} {G:SimpleGraph V} (a b c:V) (f:Bool→ V)
  (ha:∃ i,G.Adj a (f i)) (hb:∃ i,G.Adj b (f i)) (hc:∃ i,G.Adj c (f i)):
  (∃ i,G.Adj a (f i)∧G.Adj b (f i))∨
  (∃ i,G.Adj a (f i)∧G.Adj c (f i))∨∃ i,G.Adj b (f i)∧G.Adj c (f i):=by
 obtain ⟨i,hi⟩:=ha; obtain ⟨j,hj⟩:=hb; obtain ⟨k,hk⟩:=hc
 by_cases h:i=j
 ·subst j; exact Or.inl ⟨i,hi,hj⟩
 by_cases h':i=k
 ·subst k; exact Or.inr (Or.inl ⟨i,hi,hk⟩)
 have he:j=k:=by cases i <;> cases j <;> cases k <;> simp_all
 subst k; exact Or.inr (Or.inr ⟨j,hj,hk⟩)
set_option maxHeartbeats 1600000 in
lemma Z72 {V:Type*} (G:SimpleGraph V) (s:ℕ)
  (X:Fin (s+2) ↪ V) (Y:Fin s × Bool ↪ V) (dis:∀ i j,X i≠Y j)
  (hit:∀ i j,∃ b,G.Adj (X i) (Y (j,b))):
  ∃ P Q:List V,(P++Q).Nodup∧P.length+Q.length=2*s+2∧
   (∀ L∈[P,Q],L.IsChain G.Adj∧∃ i j,L.head?=some (X i)∧L.getLast?=some (X j))∧
   (∀ v∈P++Q,v∈Set.range X∨v∈Set.range Y)∧(∀ i,X i∈P++Q):=by
 classical
 induction s with
 | zero=>
  refine ⟨[X 0],[X 1],?_,rfl,?_,?_,?_⟩
  ·simp [show X 0≠X 1 by intro h; exact (by decide:(0:Fin 2)≠1) (X.injective h)]
  ·intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl
   ·exact ⟨by simp,0,0,rfl,rfl⟩
   ·exact ⟨by simp,1,1,rfl,rfl⟩
  ·intro v hv; simp at hv; rcases hv with rfl|rfl <;> exact Or.inl ⟨_,rfl⟩
  ·intro i; fin_cases i <;> simp
 | succ s ih=>
  let X0:Fin (s+2) ↪ V:=⟨fun i=>X i.castSucc,fun _ _ h=>Fin.castSucc_injective _ (X.injective h)⟩
  let Y0:Fin s × Bool ↪ V:=⟨fun j=>Y (j.1.castSucc,j.2),by
   intro i j h; obtain ⟨h1,h2⟩:=Prod.mk.inj (Y.injective h)
   exact Prod.ext (Fin.castSucc_injective _ h1) h2⟩
  obtain ⟨P,Q,hpq,hlen,hends,hpool,hrows⟩:=ih X0 Y0
   (fun i j=>dis i.castSucc (j.1.castSucc,j.2)) (fun i j=>hit i.castSucc j.castSucc)
  let R:=Set.range X
  let a:=X (Fin.last (s+2))
  let f (b):=Y (Fin.last s,b)
  have ha:a∈R:=⟨_,rfl⟩
  have hP:=hends P (by simp)
  have hQ:=hends Q (by simp)
  obtain ⟨i,j,hi,hj⟩:=hP.2
  obtain ⟨k,l,hk,hl⟩:=hQ.2
  have eP:Z46 G R P:=⟨hP.1,_,⟨i.castSucc,rfl⟩,_,⟨j.castSucc,rfl⟩,hi,hj⟩
  have eQ:Z46 G R Q:=⟨hQ.1,_,⟨k.castSucc,rfl⟩,_,⟨l.castSucc,rfl⟩,hk,hl⟩
  have inOld (v) (hv:v∈P++Q):v∈R∨v∈Set.range Y:=by
   rcases hpool v hv with ⟨i,rfl⟩|⟨b,rfl⟩
   ·exact Or.inl ⟨i.castSucc,rfl⟩
   ·exact Or.inr ⟨(b.1.castSucc,b.2),rfl⟩
  have newa:a∉P++Q:=by
   intro h; rcases hpool a h with ⟨i,he⟩|⟨b,he⟩
   ·exact Fin.castSucc_ne_last i (X.injective he)
   ·exact dis _ _ he.symm
  have newf (b):f b∉P++Q:=by
   intro h; rcases hpool _ h with ⟨i,he⟩|⟨z,he⟩
   ·exact dis _ _ he
   ·exact Fin.castSucc_ne_last z.1 (congrArg Prod.fst (Y.injective he))
  have af (b):a≠f b:=dis _ _
  have place (P' Q':List V) (b:Bool) (hd:(P'++Q').Nodup) (len:P'.length+Q'.length=2*(s+1)+2)
    (e1:Z46 G R P') (e2:Z46 G R Q')
    (mem:∀ v,v∈P'++Q'↔ v=a∨v=f b∨v∈P++Q):
    ∃ P Q:List V,(P++Q).Nodup∧P.length+Q.length=2*(s+1)+2∧
     (∀ L∈[P,Q],L.IsChain G.Adj∧∃ i j,L.head?=some (X i)∧L.getLast?=some (X j))∧
     (∀ v∈P++Q,v∈Set.range X∨v∈Set.range Y)∧(∀ i,X i∈P++Q):=by
   refine ⟨P',Q',hd,len,?_,?_,?_⟩
   ·intro L h
    have e:Z46 G R L:=by
     simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption
    obtain ⟨h,v,⟨i,rfl⟩,w,⟨j,rfl⟩,hx,hy⟩:=e
    exact ⟨h,i,j,hx,hy⟩
   ·intro v hv
    rcases (mem v).mp hv with rfl|rfl|h
    ·exact Or.inl ha
    ·exact Or.inr ⟨_,rfl⟩
    ·exact inOld _ h
   ·intro i
    apply (mem _).mpr
    refine Fin.lastCases ?_ (fun j=>?_) i
    ·exact Or.inl rfl
    ·exact Or.inr (Or.inr (hrows j))
  have trivP:=(List.nodup_append'.mp hpq)
  have trivQ:=(List.nodup_append_comm.mp hpq)
  have prepend (b) (T:List V) (et:Z46 G R T) (x) (hx:T.head?=some x)
    (ea:G.Adj a (f b)) (ex:G.Adj x (f b)):Z46 G R (a::f b::T):=by
   simpa only [List.reverse_singleton,List.singleton_append] using
    Z70 [a] T (Z47 ha) et a x (f b) rfl hx ea ex
  rcases Z71 a (X0 i) (X0 k) f (hit _ _) (hit _ _) (hit _ _) with
   ⟨b,ea,ei⟩|⟨b,ea,ek⟩|⟨b,ei,ek⟩
  ·apply place (a::f b::P) Q b
   ·simpa only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] using
     And.intro (And.intro (af b) newa) (And.intro (newf b) hpq)
   ·simp; omega
   ·exact prepend b P eP _ hi ea ei
   ·exact eQ
   ·intro v; simp
  ·apply place (a::f b::Q) P b
   ·have ha':a∉Q++P:=by simpa only [List.mem_append,or_comm] using newa
    have hf':f b∉Q++P:=by simpa only [List.mem_append,or_comm] using newf b
    simpa only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] using
     And.intro (And.intro (af b) ha') (And.intro hf' trivQ)
   ·simp; omega
   ·exact prepend b Q eQ _ hk ea ek
   ·exact eP
   ·intro v; simp only [List.mem_append,List.mem_cons]; tauto
  ·apply place (P.reverse++f b::Q) [a] b
   ·have hPQ:(P.reverse++Q).Nodup:=by
     rw [List.nodup_append']; refine ⟨by simpa using trivP.1,trivP.2.1,?_⟩
     exact List.disjoint_left.mpr (fun x hx hq=>List.disjoint_left.mp trivP.2.2 (List.mem_reverse.mp hx) hq)
    have hnew:f b∉P.reverse++Q:=by simpa only [List.mem_append,List.mem_reverse] using newf b
    have hjoin:(P.reverse++f b::Q).Nodup:=List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hnew,hPQ⟩)
    rw [List.nodup_append']; refine ⟨hjoin,by simp,List.disjoint_left.mpr ?_⟩
    intro x hx ha'
    simp only [List.mem_singleton] at ha'; subst x
    simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hx
    rcases hx with h|h|h
    ·exact newa (List.mem_append_left _ h)
    ·exact af b h
    ·exact newa (List.mem_append_right _ h)
   ·simp; omega
   ·exact Z70 P Q eP eQ _ _ _ hi hk ei ek
   ·exact Z47 ha
   ·intro v; simp only [List.mem_append,List.mem_reverse,List.mem_singleton,List.mem_cons]; tauto
lemma Z73 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (k s:ℕ)
  (X:Finset V) (J:Finset (Fin k)) (Y:Fin k × Bool ↪ V)
  (hx:s+2≤ X.card) (hj:s≤ J.card) (hdis:∀ i,Y i∉X)
  (hit:∀ x∈X,∀ i,∃ b,G.Adj x (Y (i,b))):
  ∃ P Q:List V,(P++Q).Nodup∧P.length+Q.length=2*s+2∧
   Z46 G (X:Set V) P∧Z46 G (X:Set V) Q∧
   ∀ v∈P++Q,v∈X∨∃ i∈J,∃ b,v=Y (i,b):=by
 classical
 obtain ⟨f,hf⟩:=Z19 X (s+2) hx
 obtain ⟨g,hg⟩:=Z19 J s hj
 let e:Fin s × Bool ↪ V:=⟨fun a=>Y (g a.1,a.2),by
  intro a b h; have he:=Prod.mk.inj (Y.injective h); exact Prod.ext (g.injective he.1) he.2⟩
 obtain ⟨P,Q,hpq,hl,hends,hpool,_⟩:=Z72 G s f e
  (fun i j he=>hdis _ (he ▸ hf i)) (fun i j=>hit _ (hf i) (g j))
 have ends (T) (hT:T∈[P,Q]):Z46 G (X:Set V) T:=by
  obtain ⟨hc,i,j,hi,hj⟩:=hends T hT; exact ⟨hc,_,hf i,_,hf j,hi,hj⟩
 refine ⟨P,Q,hpq,hl,ends P (by simp),ends Q (by simp),?_⟩
 intro v hv; rcases hpool v hv with ⟨i,rfl⟩|⟨a,rfl⟩
 ·exact Or.inl (hf i)
 ·exact Or.inr ⟨_,hg _,_,rfl⟩
lemma Z74 {V:Type*} {G:SimpleGraph V} {R S:Set V} {P:List V}
  (hs:R⊆S) (hp:Z46 G R P):Z46 G S P:=by
 obtain ⟨h,u,hu,v,hv,h1,h2⟩:=hp
 exact ⟨h,u,hs hu,v,hs hv,h1,h2⟩
set_option maxHeartbeats 1600000 in
theorem pairedForest {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) (p n m:ℕ) (hm:3≤ m) (hmn:m≤ n) (hpn:n < p)
  (W H D:Finset V) (hH:H⊆W) (hD:D⊆W) (hbad:(W \ H).card≤ p-1)
  (hd:p+m-1≤ D.card) (Y:Fin (p-1) × Bool ↪ V)
  (hY:∀ i,Y i∈W) (hsep:∀ i,Y i∉D)
  (hit:∀ d∈D,∀ i,∃ b,G.Adj d (Y (i,b)))
  (hedge:∃ x∈H,∃ y∈H,G.Adj x y):
  ∃ F:List (List V),F.length≤3∧F.flatten.Nodup∧
   F.flatten.length=2*(p-n)-1+F.length∧
   (∀ P∈F,P.IsChain G.Adj∧∃ x∈H,∃ y∈H,P.head?=some x∧P.getLast?=some y)∧
   ∀ v∈F.flatten,v∈W:=by
 classical
 let k:=p-1
 let t:=p-n
 by_cases hone:t=1
 ·obtain ⟨a,ha,b,hb,e⟩:=hedge
  apply Z68 G H W _ [[a,b]] (by simp)
  ·simp [e.ne]
  ·change _=2*t-1+_
   simp [hone]
  ·intro P h
   obtain rfl:=List.mem_singleton.mp h
   exact ⟨by simpa using e,a,ha,b,hb,rfl,rfl⟩
  ·intro v hv
   simp at hv
   rcases hv with rfl|rfl <;> exact hH (by assumption)
 have ht:2≤ t:=by dsimp [t] at *; omega
 let Jbad:=(W \ H) \ D
 obtain ⟨I,hIc,hI'⟩:=Z65 Y Jbad
 have hI i (hi:i∈I) b:Y (i,b)∈H:=by
  by_contra hh; exact hI' i hi b (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hY _,hh⟩,hsep _⟩)
 have hb:(D \ H).card≤ I.card:=by
  have sub:D \ H⊆(W \ H)∩D:=fun v hv=>by
   obtain ⟨hd,hh⟩:=Finset.mem_sdiff.mp hv
   exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hD hd,hh⟩,hd⟩
  have h:=Finset.card_le_card sub; have h2:=Finset.card_sdiff_add_card_inter (W \ H) D
  dsimp [Jbad] at hIc; omega
 have dh:=Finset.card_sdiff_add_card_inter D H
 have outD (S:Finset V) (hs:S⊆D) (i):Y i∉S:=fun h=>hsep i (hs h)
 by_cases few:(D \ H).card≤4
 ·by_cases good:I.Nonempty
  ·obtain ⟨i,hi⟩:=good
   let S:=D∩H
   let J:=(Finset.univ:Finset (Fin (p-1))).erase i
   have hJ:J.card=k-1:=by simp [J,k]
   obtain ⟨P,Q,hpq,hlen,hP,hQ,hpool⟩:=Z73 G k (t-1) S J Y
    (by dsimp [S,t]; omega) (by dsimp [k,t] at *; omega) (outD S Finset.inter_subset_left)
    (fun x hx=>hit x (Finset.mem_inter.mp hx).1)
   obtain ⟨x,hx,y,hy,hx0,hyl⟩:=hP.2
   obtain ⟨b,hadj⟩:=hit x (Finset.mem_inter.mp hx).1 i
   let a:=Y (i,b)
   have ha:=hI i hi b
   have hn:a∉P++Q:=by
    intro h; rcases hpool _ h with h|⟨j,hj,c,he⟩
    ·exact hsep _ (Finset.mem_inter.mp h).1
    ·exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst (Y.injective he)).symm
   have hpH:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V))
    (fun _ h=>(Finset.mem_inter.mp h).2) hP
   have hqH:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V))
    (fun _ h=>(Finset.mem_inter.mp h).2) hQ
   apply Z68 G H W _ [a::P,Q] (by simp)
   ·simpa using List.nodup_cons.mpr ⟨hn,hpq⟩
   ·simp; omega
   ·intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    ·exact Z67 _ P hpH a x hx0 ha hadj.symm
    ·exact hqH
   ·intro v hv; simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,List.mem_cons] at hv
    rcases hv with (rfl|h)|h
    ·exact hY _
    all_goals
     have ho:v∈P++Q:=by simp [h]
     rcases hpool _ ho with h|⟨j,hj,b,rfl⟩
     ·exact hD (Finset.mem_inter.mp h).1
     ·exact hY _
  ·have hzero:I.card=0:=by simpa [Finset.not_nonempty_iff_eq_empty.mp good]
   have hsub:D⊆H:=Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
   obtain ⟨a,ha,b,hb',he⟩:=hedge
   let Z:Finset V:={a,b}
   obtain ⟨J,hJ,hj⟩:=Z65 Y Z
   let S:=D \ Z
   have hzc:Z.card≤2:=Finset.card_le_two
   have hsc:=Finset.le_card_sdiff Z D
   obtain ⟨P,Q,hpq,hlen,hP,hQ,hpool⟩:=Z73 G k (t-1) S J Y (by dsimp [S,t]; omega)
    (by dsimp [k,t] at *; omega) (outD S Finset.sdiff_subset) (fun x hx=>hit x (Finset.mem_sdiff.mp hx).1)
   have orig v (hv:v∈P++Q):v∈W∧v∉Z:=by
    rcases hpool _ hv with h|⟨i,hi,b,rfl⟩
    ·exact ⟨hD (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
    ·exact ⟨hY _,hj i hi b⟩
   have hpH:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V))
    (fun _ h=>hsub (Finset.mem_sdiff.mp h).1) hP
   have hqH:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V))
    (fun _ h=>hsub (Finset.mem_sdiff.mp h).1) hQ
   apply Z68 G H W _ [P,Q,[a,b]] (by simp)
   ·simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,←List.append_assoc] using
     hpq.append (show [a,b].Nodup by simp [he.ne]) (List.disjoint_left.mpr (fun x hx h=>(orig _ hx).2 (by simpa [Z] using h)))
   ·simp; omega
   ·intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    ·exact hpH
    ·exact hqH
    ·exact ⟨by simpa using he,a,ha,b,hb',rfl,rfl⟩
   ·intro v hv
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,←List.append_assoc,List.mem_append] at hv
    rcases hv with (h|h)|h
    ·exact (orig _ (List.mem_append_left _ h)).1
    ·exact (orig _ (List.mem_append_right _ h)).1
    ·simp at h; rcases h with rfl|rfl <;> exact hH (by assumption)
 ·obtain ⟨res,hres⟩:=Z19 I 5 (by omega)
  have hpure:3≤(D∩H).card:=by
   have h:=Finset.card_le_card (show D \ H⊆W \ H from fun _ hv=>Finset.mem_sdiff.mpr ⟨hD (Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp hv).2⟩)
   omega
  by_cases htwo:t=2
  ·obtain ⟨X,hX⟩:=Z19 (D∩H) 3 hpure
   let j (i:Fin 3):Fin 5:=i.castLE (by decide)
   choose b hadj using fun i:Fin 3=>hit (X i) (Finset.mem_inter.mp (hX i)).1 (res (j i))
   let B (i:Fin 3):=Y (res (j i),b i)
   have hBi:Function.Injective B:=fun a b he=>Fin.ext
    (congrArg (fun z:Fin 5=>z.val) (res.injective (congrArg Prod.fst (Y.injective he))))
   have hBH i:B i∈H:=hI _ (hres (j i)) _
   have hxH i:X i∈H:=(Finset.mem_inter.mp (hX i)).2
   have cross (i l:Fin 3):X i≠B l:=fun he=>hsep _ (he ▸ (Finset.mem_inter.mp (hX i)).1)
   have cross' (i l:Fin 3):B l≠X i:=(cross i l).symm
   let edge (i:Fin 3):=[X i,B i]
   have ends (i:Fin 3):Z46 G (H:Set V) (edge i):=
    ⟨by simpa [edge,B] using hadj i,X i,hxH i,B i,hBH i,rfl,rfl⟩
   apply Z68 G H W _ [edge 0,edge 1,edge 2] (by simp)
   ·simp [edge,cross,cross',X.injective.eq_iff,hBi.eq_iff]
   ·change _=2*t-1+_
    simp [edge,htwo]
   ·intro P h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact ends _
   ·intro v hv
    simp only [edge,List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> apply hH <;> first | exact hxH _ | exact hBH _
  have ht3:3≤ t:=by omega
  obtain ⟨d,hdH⟩:=Finset.card_pos.mp (show 0 < (D∩H).card by omega)
  obtain ⟨hdD,hdH⟩:=Finset.mem_inter.mp hdH
  let S:=D.erase d
  let I0:=Finset.univ.map res
  let J:=(Finset.univ:Finset (Fin (p-1))) \ I0
  have hI0:I0.card=5:=by simp [I0]
  have hJ:J.card=k-5:=by simp [J,k,hI0,Finset.card_sdiff_of_subset (Finset.subset_univ I0)]
  have hs:S.card=D.card-1:=Finset.card_erase_of_mem hdD
  have hsD:S⊆D:=Finset.erase_subset ..
  obtain ⟨P,Q,hpq,hlen,hP,hQ,hpool⟩:=Z73 G k (t-3) S J Y
   (by dsimp only [t] at *; omega) (by dsimp only [t,k] at *; omega) (outD S hsD)
   (fun x hx=>hit x (hsD hx))
  obtain ⟨x,hx,y,hy,hx0,hyl⟩:=hP.2
  obtain ⟨z,hz,w,hw,hz0,hwl⟩:=hQ.2
  let endp:Fin 5→ V:=![x,y,z,w,d]
  have heD (i):endp i∈D:=by fin_cases i <;> first | exact hsD hx | exact hsD hy | exact hsD hz | exact hsD hw | exact hdD
  choose col hadj using fun i=>hit (endp i) (heD i) (res i)
  let B (i):=Y (res i,col i)
  have eB:Function.Injective B:=fun i j he=>res.injective (congrArg Prod.fst (Y.injective he))
  have hBH (i):B i∈H:=hI _ (hres i) _
  have hBd (i):B i≠d:=fun he=>hsep _ (he ▸ hdD)
  let K:=insert d (Finset.univ.image B)
  have hK:K⊆H:=by
   intro v hv; rcases Finset.mem_insert.mp hv with rfl|h
   ·exact hdH
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact hBH i
  have hout v (hv:v∈P++Q):v∈W∧v∉K:=by
   rcases hpool _ hv with h|⟨i,hi,b,rfl⟩
   ·refine ⟨hD (hsD h),fun hb=>?_⟩
    rcases Finset.mem_insert.mp hb with he|hb
    ·exact (Finset.mem_erase.mp h).1 he
    ·obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb; exact hsep _ (hsD h)
   ·refine ⟨hY _,fun hb=>?_⟩
    rcases Finset.mem_insert.mp hb with he|hb
    ·exact hsep _ (he ▸ hdD)
    ·obtain ⟨j,_,he⟩:=Finset.mem_image.mp hb
     have eq:res j=i:=congrArg Prod.fst (Y.injective he)
     exact (Finset.mem_sdiff.mp hi).2 (eq ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let P':=B 0::(P++[B 1])
  let Q':=B 2::(Q++[B 3])
  let T:=[d,B 4]
  have hp':Z46 G (H:Set V) P':=Z66 _ _ P hP x y (B 0) (B 1) hx0 hyl
   (hBH _) (hBH _) (hadj 0).symm (hadj 1)
  have hq':Z46 G (H:Set V) Q':=Z66 _ _ Q hQ z w (B 2) (B 3) hz0 hwl
   (hBH _) (hBH _) (hadj 2).symm (hadj 3)
  have ht':Z46 G (H:Set V) T:=⟨by have hh:G.Adj d (B 4):=hadj 4; simpa [T] using hh,d,hdH,B 4,hBH _,rfl,rfl⟩
  apply Z68 G H W _ [P',Q',T] (by simp)
  ·simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
   change ((B 0::(P++[B 1]))++((B 2::(Q++[B 3]))++[d,B 4])).Nodup
   rw [←List.append_assoc]
   apply Z69 P Q K hpq (fun v hv=>(hout v hv).2)
   ·simp [eB.eq_iff,hBd,Ne.symm (hBd 4)]
   ·intro v hv; simp [K] at hv ⊢; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
  ·simp [P',Q',T]; omega
  ·intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl <;> assumption
  ·intro v hv
   simp only [List.flatten_cons,List.flatten_nil,List.append_nil,P',Q',T,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
   have hPW (u) (hu:u∈P):=(hout u (List.mem_append_left _ hu)).1
   have hQW (u) (hu:u∈Q):=(hout u (List.mem_append_right _ hu)).1
   grind
set_option maxHeartbeats 1600000 in
theorem pureForest {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (p n m:ℕ) (hn:n < p) (A W H:Finset V) (ha:n+1≤ A.card) (hH:H⊆W) (hdis:Disjoint A W)
  (hc:2*p+m-1≤ H.card) (join:∀ a∈A,∀ v∈H,G.Adj a v)
  (F:List (List V)) (hf:F.length≤ n) (hno:F.flatten.Nodup)
  (hl:F.flatten.length=2*(p-n)-1+F.length) (hw:∀ x∈F.flatten,x∈W)
  (hend:∀ P∈F,P.IsChain G.Adj∧∃ u∈H,∃ v∈H,P.head?=some u∧P.getLast?=some v):
  (Link p n m).IsContained G:=by
 classical
 let I:=F.flatten.toFinset
 have hi:I.card=F.flatten.length:=List.toFinset_card_of_nodup hno
 obtain ⟨U,hU,hUc⟩:=Finset.exists_subset_card_eq (s:=H \ I) (n:=n-F.length) (by have h:=Finset.le_card_sdiff I H; omega)
 let extra:=U.toList.map (fun u=>[u])
 let K:=F++extra
 have flatten_extra:extra.flatten=U.toList:=by
  dsimp [extra]; induction U.toList with
  | nil=>rfl
  | cons u l ih=>simpa using congrArg (List.cons u) ih
 have flat:K.flatten=F.flatten++U.toList:=by simp [K,flatten_extra]
 have kc:K.length=n:=by simp [K,extra,hUc]; omega
 have hKU:K.flatten.Nodup:=by
  rw [flat]; apply hno.append U.nodup_toList
  exact List.disjoint_left.mpr (fun x hx hu=>(Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hu))).2 (List.mem_toFinset.mpr hx))
 have hkW (x) (hx:x∈K.flatten):x∈W:=by
  rw [flat] at hx
  exact (List.mem_append.mp hx).elim (hw x) (fun h=>hH (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp h))).1)
 have hkE (P) (hp:P∈K):Z46 G (H:Set V) P:=by
  rcases List.mem_append.mp hp with h|h
  ·exact hend P h
  ·obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
   exact Z47 (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hu))).1
 obtain ⟨B,hBA,hBc⟩:=Finset.exists_subset_card_eq ha
 obtain ⟨L,hL,eL,s,hs,z,hz,h0,h1⟩:=Z48 G (A:Set V) (H:Set V) join K B.toList (by simp [hBc,kc])
  (fun s h=>hBA (Finset.mem_toList.mp h)) hkE
 have hnodup:L.Nodup:=hL.nodup_iff.mpr (B.nodup_toList.append hKU
  (List.disjoint_left.mpr fun x hx hw=>Finset.disjoint_left.mp hdis (hBA (Finset.mem_toList.mp hx)) (hkW _ hw)))
 have len:L.length=2*p:=by have h:=hL.length_eq; simp only [List.length_append,Finset.length_toList,flat,hBc,hUc] at h; omega
 let P:Fin (2*p) ↪ V:=⟨fun i=>L.get ⟨i.val,by omega⟩,fun i j he=>Fin.ext (congrArg (fun z:Fin L.length=>z.val) (hnodup.injective_get he))⟩
 have hpath (i j:Fin (2*p)) (hij:i.val+1=j.val):G.Adj (P i) (P j):=by
  have e:=List.isChain_iff_getElem.mp eL i.val (by omega)
  change G.Adj L[i.val] L[j.val]; simpa only [hij] using e
 let leaves:=H \ K.flatten.toFinset
 have lsize:n+m≤ leaves.card:=by
  have h:=Finset.le_card_sdiff K.flatten.toFinset H
  have h':=List.toFinset_card_of_nodup hKU
  have lenK:K.flatten.length=F.flatten.length+U.card:=by rw [flat,List.length_append,Finset.length_toList]
  dsimp only [leaves]; omega
 have hLne:L≠[]:=by rintro rfl; simp at h0
 have head:P ⟨0,by omega⟩=s:=by
  cases L with
  | nil=>contradiction
  | cons u l=>exact Option.some.inj h0
 have last:P ⟨2*p-1,by omega⟩=z:=by
  have h:=List.getLast?_eq_getLast_of_ne_nil hLne
  rw [h] at h1
  have he:(⟨2*p-1,by omega⟩:Fin L.length)=⟨L.length-1,by omega⟩:=Fin.ext (by dsimp; omega)
  change L.get _=z; rw [he]; simpa only [List.getLast_eq_getElem,List.get_eq_getElem] using Option.some.inj h1
 have outside w (hw:w∈leaves):w∉Set.range P:=by
  rintro ⟨i,rfl⟩
  have h:=hL.mem_iff.mp (show P i∈L from List.get_mem ..)
  rcases List.mem_append.mp h with h|h
  ·exact Finset.disjoint_left.mp hdis (hBA (Finset.mem_toList.mp h)) (hH (Finset.mem_sdiff.mp hw).1)
  ·exact (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
 exact attachLeaves G p n m (by omega) P hpath leaves leaves
  (by omega) (by omega) (by simpa using lsize)
  (fun w hw=>⟨outside w hw,head ▸ join s hs w (Finset.mem_sdiff.mp hw).1⟩)
  (fun w hw=>⟨outside w hw,last ▸ join z hz w (Finset.mem_sdiff.mp hw).1⟩)
def Z77 {V:Type*} (G:SimpleGraph V) (H W:Finset V) (e:ℕ):Prop:=
 ∃ F:List (List V),F.length≤2∧F.flatten.Nodup∧F.flatten.length=e+F.length∧
  (∀ P∈F,Z46 G (H:Set V) P)∧∀ v∈F.flatten,v∈W
lemma Z78 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {H W:Finset V}
  {e:ℕ} (P Q L:List V) (p:Z46 G (H:Set V) P) (q:Z46 G (H:Set V) Q)
  (perm:(P++Q).Perm L) (nd:L.Nodup) (len:L.length=e+2) (sub:∀ v∈L,v∈W):
  Z77 G H W e:=by
 refine ⟨[P,Q],by simp,?_,?_,?_,?_⟩
 ·simpa using perm.nodup_iff.mpr nd
 ·simpa using perm.length_eq.trans len
 ·intro X hx
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx:X=P∨X=Q) with rfl|rfl <;> assumption
 ·intro v hv; exact sub v (perm.mem_iff.mp (by simpa using hv))
lemma Z79 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {W H:Finset V} {t:ℕ}
  (P Q:List V) (p:Z46 G (H:Set V) P) (q:Z46 G (H:Set V) Q)
  (nd:(P++Q).Nodup) (len:P.length+Q.length+2=2*t)
  (orig:∀ v∈P++Q,v∈W) (x y c a b:V)
  (px:P.head?=some x) (qy:Q.head?=some y) (xc:G.Adj x c) (yc:G.Adj y c)
  (aH:a∈H) (bH:b∈H) (ab:G.Adj a b) (hH:H⊆W) (cw:c∈W)
  (cn:c∉P++Q) (an:a∉P++Q) (bn:b∉P++Q) (ca:c≠a) (cb:c≠b):
  Z77 G H W (2*t-1):=by
 apply Z78 (P.reverse++c::Q) [a,b] (c::a::b::(P++Q))
 ·exact Z70 P Q p q x y c px qy xc yc
 ·exact ⟨by simpa using ab,a,aH,b,bH,rfl,rfl⟩
 ·(apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)
 ·simp [cn,an,bn,ca,cb,ab.ne,nd]
 ·simp; omega
 ·intro v hv; rcases List.mem_cons.mp hv with rfl|hv
  ·exact cw
  rcases List.mem_cons.mp hv with rfl|hv
  ·exact hH aH
  rcases List.mem_cons.mp hv with rfl|hv
  ·exact hH bH
  ·exact orig _ hv
lemma Z80 {V:Type*} {G:SimpleGraph V} {S:Set V}
  (P:List V) (e:Z46 G S P) (r u z:V) (h:P.head?=some u) (hr:r∈S)
  (a:G.Adj r z) (b:G.Adj u z):Z46 G S (r::z::P):=by
 simpa only [List.reverse_singleton,List.singleton_append] using
  Z70 [r] P (Z47 hr) e r u z rfl h a b
lemma Z81 {V:Type*} {G:SimpleGraph V} {H:Set V} (P:List V)
  (ch:P.IsChain G.Adj) (a b z:V) (ha:P.head?=some a) (hb:P.getLast?=some b)
  (aH:a∈H) (zH:z∈H) (edge:G.Adj b z):Z46 G H (P++[z]):=by
 have ne:P≠[]:=by rintro rfl; simp at ha
 refine ⟨ch.append (by simp) (by simpa [hb] using edge),a,aH,z,zH,?_,?_⟩
 ·rw [List.head?_append_of_ne_nil _ ne,ha]
 ·simp
set_option maxHeartbeats 1600000 in
lemma Z82 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {W H:Finset V} {t:ℕ}
  (P Q:List V) (p:Z46 G (H:Set V) P) (q:Z46 G (H:Set V) Q)
  (nd:(P++Q).Nodup) (len:P.length+Q.length+2=2*t) (orig:∀ v∈P++Q,v∈W)
  (x y w z d a b:V) (px:P.head?=some x) (qy:Q.head?=some y) (pw:P.getLast?=some w)
  (wz:G.Adj w z) (zH:z∈H) (dH:d∈H) (aH:a∈H) (bH:b∈H) (ab:G.Adj a b) (hH:H⊆W)
  (zn:z∉P++Q) (dn:d∉P++Q) (dz:d≠z) (an:a∉P++Q) (bn:b∉P++Q)
  (f:Bool→ V) (fx:∃ j,G.Adj x (f j)) (fy:∃ j,G.Adj y (f j)) (fd:∃ j,G.Adj d (f j))
  (fw:∀ j,f j∈W) (fn:∀ j,f j∉P++Q) (ff:∀ j,f j≠a∧f j≠b∧f j≠d∧f j≠z):
  Z77 G H W (2*t-1):=by
 have xH:x∈H:=by obtain ⟨u,hu,_,_,e,_⟩:=p.2; exact (Option.some.inj (e.symm.trans px)) ▸ hu
 have nz:P≠[]:=by rintro rfl; simp at px
 have pz:=Z81 P p.1 x w z px pw xH zH wz
 have ph:(P++[z]).head?=some x:=by rw [List.head?_append_of_ne_nil _ nz,px]
 have fresh (j):(f j::d::z::(P++Q)).Nodup:=by simp [nd,zn,dn,dz,fn,(ff j).2.2]
 have sub (j):∀ v∈f j::d::z::(P++Q),v∈W:=by
  intro v h; simp only [List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  ·exact fw j
  ·exact hH dH
  ·exact hH zH
  ·exact orig _ h
 rcases Z71 x y d f fx fy fd with ⟨j,hx,hy⟩|⟨j,hx,hd⟩|⟨j,hy,hd⟩
 ·exact Z79 P Q p q nd len orig x y _ a b px qy hx hy aH bH ab hH (fw j) (fn j) an bn (ff j).1 (ff j).2.1
 ·exact Z78 (d::f j::(P++[z])) Q (f j::d::z::(P++Q))
   (Z80 _ pz d x _ ph dH hd hx) q (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)) (fresh j) (by simp; omega) (sub j)
 ·exact Z78 (P++[z]) (d::f j::Q) (f j::d::z::(P++Q)) pz
   (Z80 _ q d y _ qy dH hd hy) (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)) (fresh j) (by simp; omega) (sub j)
lemma Z83 {V:Type*} [DecidableEq V] {k:ℕ} (Y:Fin k × Bool ↪ V)
  (S:Finset V):∃ J:Finset (Fin k),k≤ J.card+S.card∧∀ i∈J,∀ b,Y (i,b)∉S:=by
 classical
 let J:=Finset.univ.filter (fun i=>∀ b,Y (i,b)∉S)
 have bad (i:↥(Jᶜ)):∃ b,Y (i.val,b)∈S:=by
  by_contra! hh; exact (Finset.mem_compl.mp i.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
 choose b hb using bad
 let f:↥(Jᶜ) ↪ ↥S:=⟨fun i=>⟨_,hb i⟩,by
  intro i j he; exact Subtype.ext (congrArg Prod.fst (Y.injective (congrArg Subtype.val he)))⟩
 have h:=Fintype.card_le_of_embedding f
 have hu:=Finset.card_compl_add_card J
 simp only [Fintype.card_coe,Fintype.card_fin] at h hu
 exact ⟨J,by omega,fun i hi=>(Finset.mem_filter.mp hi).2⟩
set_option maxHeartbeats 1600000 in
lemma Z84 {V:Type*} [DecidableEq V] {k t:ℕ} (G:SimpleGraph V)
  (W H D:Finset V) (hH:H⊆W) (dH:D⊆H) (hd:k+2≤ D.card) (ht:2≤ t) (hk:t+1≤ k)
  (Y:Fin k × Bool ↪ V) (inW:∀ a,Y a∈W) (sep:∀ a,Y a∉D)
  (hit:∀ x∈D,∀ i,∃ b,G.Adj x (Y (i,b))) (one:∀ i,∃ b,Y (i,b)∈H)
  (a b:V) (aH:a∈H) (bH:b∈H) (ab:G.Adj a b):Z77 G H W (2*t-1):=by
 classical
 let Z:Finset V:={a,b}
 have zc:Z.card≤2:=Finset.card_le_two
 obtain ⟨J,jc,jOut⟩:=Z83 Y Z
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0<J.card by omega)
 have cardI:=Finset.card_erase_of_mem hi
 obtain ⟨K,hK,kc⟩:=Finset.exists_subset_card_eq (s:=J.erase i) (n:=t-2) (by omega)
 have iK:i∉K:=fun h=>(Finset.mem_erase.mp (hK h)).1 rfl
 have jc':=Finset.card_compl_add_card (insert i K)
 simp only [Fintype.card_fin,Finset.card_insert_of_notMem iK,kc] at jc'
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<((insert i K)ᶜ).card by omega)
 have ji:j≠i:=fun h=>(Finset.mem_compl.mp hj) (h ▸ Finset.mem_insert_self i K)
 have jK:j∉K:=fun h=>(Finset.mem_compl.mp hj) (Finset.mem_insert_of_mem h)
 let T:=D \ Z
 have tc:=Finset.le_card_sdiff Z D
 obtain ⟨d,hdT⟩:=Finset.card_pos.mp (show 0<T.card by dsimp [T]; omega)
 have hcD:=Finset.card_erase_of_mem hdT
 let S:=T.erase d
 have subD (v) (h:v∈S):v∈D:=(Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1
 have dD:=(Finset.mem_sdiff.mp hdT).1
 obtain ⟨P,Q,nd,plen,pS,qS,used⟩:=Z73 G k (t-2) S K Y
   (by dsimp only [S,T] at *; omega) (by omega) (fun v h=>sep v (subD _ h)) (fun v h=>hit v (subD _ h))
 have len:P.length+Q.length+2=2*t:=by omega
 obtain ⟨x,hx,u,hu,px,pu⟩:=pS.2
 obtain ⟨y,hy,v,hv,qy,qv⟩:=qS.2
 have p:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun w h=>dH (subD w h)) pS
 have q:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun w h=>dH (subD w h)) qS
 have orig (w) (h:w∈P++Q):w∈W∧w∉Z∧w≠d:=by
  rcases used _ h with h|⟨z,hz,e,rfl⟩
  ·obtain ⟨ne,mem⟩:=Finset.mem_erase.mp h
   exact ⟨hH (dH (Finset.mem_sdiff.mp mem).1),(Finset.mem_sdiff.mp mem).2,ne⟩
  ·exact ⟨inW _,jOut z (Finset.mem_erase.mp (hK hz)).2 _,fun eq=>sep _ (eq ▸ dD)⟩
 have clean (l) (h:l∉K) (c):Y (l,c)∉P++Q:=by
  intro e; rcases used _ e with m|⟨n,hn,b,eq⟩
  ·exact sep _ (subD _ m)
  ·have eq':l=n:=congrArg Prod.fst (Y.injective eq)
   exact h (by simpa only [eq'] using hn)
 have an:a∉P++Q:=fun m=>(orig _ m).2.1 (by simp [Z])
 have bn:b∉P++Q:=fun m=>(orig _ m).2.1 (by simp [Z])
 have dn:d∉P++Q:=fun m=>(orig _ m).2.2 rfl
 have imp (c) (nH:Y (j,c)∉H):Y (j,c)≠a∧Y (j,c)≠b:=
  ⟨fun e=>nH (e ▸ aH),fun e=>nH (e ▸ bH)⟩
 have ff (c e):Y (i,c)≠a∧Y (i,c)≠b∧Y (i,c)≠d∧Y (i,c)≠Y (j,e):=by
  have z:=jOut i hi c
  exact ⟨fun h=>z (h ▸ (by simp [Z])),fun h=>z (h ▸ (by simp [Z])),
   fun h=>sep _ (h ▸ dD),fun h=>ji (congrArg Prod.fst (Y.injective h)).symm⟩
 obtain ⟨c,uc⟩:=hit u (subD u hu) j
 obtain ⟨e,ve⟩:=hit v (subD v hv) j
 by_cases uH:Y (j,c)∈H
 ·exact Z82 P Q p q nd len (fun w h=>(orig w h).1) x y u (Y (j,c)) d a b px qy pu
   uc uH (dH dD) aH bH ab hH (clean j jK _) dn (fun h=>sep _ (h ▸ dD)) an bn (fun b=>Y (i,b))
   (hit x (subD x hx) i) (hit y (subD y hy) i) (hit d dD i) (fun _=>inW _) (clean i iK) (fun b=>ff b c)
 by_cases vH:Y (j,e)∈H
 ·have sw (w):w∈Q++P↔ w∈P++Q:=by simp only [List.mem_append]; tauto
  exact Z82 Q P q p (List.nodup_append_comm.mp nd) (by omega) (fun w h=>(orig w ((sw w).mp h)).1)
   y x v (Y (j,e)) d a b qy px qv ve vH (dH dD) aH bH ab hH (fun h=>clean j jK e ((sw _).mp h))
   (fun h=>dn ((sw _).mp h)) (fun h=>sep _ (h ▸ dD)) (fun h=>an ((sw _).mp h)) (fun h=>bn ((sw _).mp h))
   (fun b=>Y (i,b)) (hit y (subD y hy) i) (hit x (subD x hx) i) (hit d dD i) (fun _=>inW _)
   (fun e h=>clean i iK e ((sw _).mp h)) (fun b=>ff b e)
 obtain ⟨b',pure⟩:=one j
 have eq:c=e:=by cases c <;> cases e <;> cases b' <;> simp_all
 subst e
 have rev (T:List V) (e:Z46 G (H:Set V) T):Z46 G (H:Set V) T.reverse:=by
  obtain ⟨ch,x,hx,y,hy,xx,yy⟩:=e
  exact ⟨List.isChain_reverse.mpr (ch.imp (fun _ _ h=>h.symm)),y,hy,x,hx,
   List.head?_reverse.trans yy,List.getLast?_reverse.trans xx⟩
 have perm:(P.reverse++Q.reverse).Perm (P++Q):=by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)
 exact Z79 P.reverse Q.reverse (rev _ p) (rev _ q) (perm.nodup_iff.mpr nd)
  (by simpa using len) (fun w h=>(orig w (perm.mem_iff.mp h)).1) u v _ a b
  (List.head?_reverse.trans pu) (List.head?_reverse.trans qv) uc ve aH bH ab hH (inW _)
  (fun h=>clean j jK c (perm.mem_iff.mp h)) (fun h=>an (perm.mem_iff.mp h))
  (fun h=>bn (perm.mem_iff.mp h)) (imp c uH).1 (imp c uH).2
set_option maxHeartbeats 1600000 in
lemma Z85 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (k s:ℕ)
  (X:Finset V) (J:Finset (Fin k)) (Y:Fin k × Bool ↪ V) (d:V) (hd:d∈X)
  (hx:s+2≤ X.card) (hj:s≤ J.card) (outside:∀ i,Y i∉X)
  (hit:∀ x∈X,∀ i,∃ b,G.Adj x (Y (i,b))):
  ∃ P Q:List V,(P++Q).Nodup∧P.length+Q.length=2*s+2∧Z46 G (X:Set V) P∧
   Z46 G (X:Set V) Q∧P.head?=some d∧∀ v∈P++Q,v∈X∨∃ i∈J,∃ b,v=Y (i,b):=by
 classical
 have count:=Finset.card_erase_of_mem hd
 cases s with
 | zero=>
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<(X.erase d).card by omega)
  obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hx
  refine ⟨[d],[x],by simp [Ne.symm ne],rfl,Z47 hd,Z47 mem,rfl,?_⟩
  intro v h; simp at h; rcases h with rfl|rfl <;> exact Or.inl (by assumption)
 | succ s=>
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0<J.card by omega)
  have jc:=Finset.card_erase_of_mem hi
  obtain ⟨P,Q,nd,len,ep,eq,used⟩:=Z73 G k s (X.erase d) (J.erase i) Y
   (by omega) (by omega) (fun a h=>outside a (Finset.mem_erase.mp h).2)
   (fun x h=>hit x (Finset.mem_erase.mp h).2)
  have ep':=Z74 (G:=G) (R:=((X.erase d:Finset V):Set V)) (S:=(X:Set V)) (fun _ h=>(Finset.mem_erase.mp h).2) ep
  have eq':=Z74 (G:=G) (R:=((X.erase d:Finset V):Set V)) (S:=(X:Set V)) (fun _ h=>(Finset.mem_erase.mp h).2) eq
  obtain ⟨x,hx,_,_,headP,_⟩:=ep'.2
  obtain ⟨y,hy,_,_,headQ,_⟩:=eq'.2
  let f (b:Bool):=Y (i,b)
  have fresh (b):(d::f b::(P++Q)).Nodup:=by
   have dd:d∉P++Q:=by
    intro h; rcases used _ h with h|⟨j,_,c,h⟩
    ·exact (Finset.mem_erase.mp h).1 rfl
    ·exact outside (j,c) (h ▸ hd)
   have ff:f b∉P++Q:=by
    intro h; rcases used _ h with h|⟨j,hj,c,h⟩
    ·exact outside _ (Finset.mem_erase.mp h).2
    ·exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst (Y.injective h)).symm
   simp [nd,dd,ff,show d≠f b from fun h=>outside _ (h ▸ hd)]
  have finish (b) (A B:List V) (perm:(A++B).Perm (d::f b::(P++Q)))
    (ea:Z46 G (X:Set V) A) (eb:Z46 G (X:Set V) B) (first:A.head?=some d):
    ∃ P Q:List V,(P++Q).Nodup∧P.length+Q.length=2*(s+1)+2∧Z46 G (X:Set V) P∧
     Z46 G (X:Set V) Q∧P.head?=some d∧∀ v∈P++Q,v∈X∨∃ j∈J,∃ c,v=Y (j,c):=by
   have hl:=perm.length_eq
   simp only [List.length_append,List.length_cons] at hl
   refine ⟨A,B,perm.nodup_iff.mpr (fresh b),by omega,ea,eb,first,?_⟩
   intro v h
   rcases List.mem_cons.mp (perm.mem_iff.mp h) with rfl|h
   ·exact Or.inl hd
   rcases List.mem_cons.mp h with rfl|h
   ·exact Or.inr ⟨i,hi,b,rfl⟩
   rcases used _ h with h|⟨j,hj,c,h⟩
   ·exact Or.inl (Finset.mem_erase.mp h).2
   ·exact Or.inr ⟨j,(Finset.mem_erase.mp hj).2,c,h⟩
  rcases Z71 d x y f (hit d hd i) (hit x hx i) (hit y hy i) with ⟨b,db,xb⟩|⟨b,db,yb⟩|⟨b,xb,yb⟩
  ·exact finish b (d::f b::P) Q (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega))
    (Z80 P ep' d x _ headP hd db xb) eq' rfl
  ·exact finish b (d::f b::Q) P (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega))
    (Z80 Q eq' d y _ headQ hd db yb) ep' rfl
  ·exact finish b [d] (P.reverse++f b::Q) (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)) (Z47 hd)
    (Z70 P Q ep' eq' x y _ headP headQ xb yb) rfl
set_option maxHeartbeats 1600000 in
lemma Z86 {V:Type*} [DecidableEq V] {k t:ℕ} (G:SimpleGraph V)
  (W H D:Finset V) (Dsub:D⊆W) (Y:Fin k × Bool ↪ V) (inW:∀ a,Y a∈W) (sep:∀ a,Y a∉D)
  (hit:∀ x∈D,∀ i,∃ b,G.Adj x (Y (i,b))) (rs:Fin 3 ↪ Fin k)
  (pure:∀ i b,Y (rs i,b)∈H) (d:V) (dD:d∈D) (dH:d∈H)
  (ht:2≤ t) (dk:t≤ D.card) (room:t+1≤ k):Z77 G H W (2*t-1):=by
 classical
 let I:=Finset.univ.map rs
 let J:=(Finset.univ:Finset (Fin k)) \ I
 have hj:J.card=k-3:=by simp [J,I,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
 obtain ⟨P,Q,nd,len,p,q,first,used⟩:=Z85 G k (t-2) D J Y d dD (by omega) (by omega) sep hit
 obtain ⟨_,_,x,hx,_,last⟩:=p.2
 obtain ⟨y,hy,z,hz,hy',hz'⟩:=q.2
 let ends:Fin 3→ V:=![x,y,z]
 have dEnds (a):ends a∈D:=by fin_cases a <;> first | exact hx | exact hy | exact hz
 choose b edges using fun a=>hit (ends a) (dEnds a) (rs a)
 let u (a:Fin 3):=Y (rs a,b a)
 have inj:Function.Injective u:=fun a b eq=>rs.injective (congrArg Prod.fst (Y.injective eq))
 have fresh (a):u a∉P++Q:=by
  intro h; rcases used _ h with h|⟨i,hi,c,eq⟩
  ·exact sep _ h
  ·have e:rs a=i:=congrArg Prod.fst (Y.injective eq)
   exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,e⟩)
 let L:=u 0::u 1::u 2::(P++Q)
 apply Z78 (P++[u 0]) (u 1::(Q++[u 2])) L
 ·exact Z81 P p.1 d x _ first last dH (pure 0 _) (edges 0)
 ·exact Z66 _ _ Q q y z _ _ hy' hz' (pure 1 _) (pure 2 _) (edges 1).symm (edges 2)
 ·dsimp only [L]; (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)
 ·simp [L,inj.eq_iff,fresh,nd]
 ·simp [L]; omega
 ·intro v hv; simp only [L,List.mem_cons] at hv
  rcases hv with rfl|rfl|rfl|h
  ·exact inW _
  ·exact inW _
  ·exact inW _
  rcases used _ h with h|⟨i,_,c,rfl⟩
  ·exact Dsub h
  ·exact inW _

-- 路径森林
set_option maxHeartbeats 1600000 in
theorem twoPaths {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) (p n m:ℕ) (hm:2≤ m) (hmn:m≤ n) (hpn:n<p)
  (W H D:Finset V) (hH:H⊆W) (hD:D⊆W) (hbad:(W \ H).card≤ p-1)
  (hd:p+m-1≤ D.card) (Y:Fin (p-1) × Bool ↪ V) (hY:∀ i,Y i∈W) (sep:∀ i,Y i∉D)
  (hit:∀ d∈D,∀ i,∃ b,G.Adj d (Y (i,b))) (hedge:∃ x∈H,∃ y∈H,G.Adj x y):
  ∃ F:List (List V),F.length≤2∧F.flatten.Nodup∧F.flatten.length=2*(p-n)-1+F.length∧
   (∀ P∈F,P.IsChain G.Adj∧∃ x∈H,∃ y∈H,P.head?=some x∧P.getLast?=some y)∧
   ∀ v∈F.flatten,v∈W:=by
 classical
 let k:=p-1
 let t:=p-n
 change Z77 G H W (2*t-1)
 obtain ⟨a,ha,b,hb,ab⟩:=hedge
 by_cases t1:t=1
 ·refine ⟨[[a,b]],by simp,by simp [ab.ne],by simp [t1],?_,?_⟩
  ·intro L h; obtain rfl:=List.mem_singleton.mp h
   exact ⟨by simpa using ab,a,ha,b,hb,rfl,rfl⟩
  ·intro w h; simp at h; rcases h with rfl|rfl <;> exact hH (by assumption)
 have ht:2≤ t:=by dsimp only [t] at *; omega
 have hk:t+1≤ k:=by dsimp [t,k]; omega
 have hd':k+2≤ D.card:=by dsimp [k]; omega
 let I:=(Finset.univ:Finset (Fin k)).filter (fun i=>∀ b,Y (i,b)∈H)
 have pure i (hi:i∈I) b:=(Finset.mem_filter.mp hi).2 b
 have loss:(D \ H).card≤ I.card:=by
  obtain ⟨J,jc,js⟩:=Z83 Y ((W \ H) \ D)
  have ht:=Finset.card_sdiff_add_card_inter (W \ H) D
  have sub:D \ H⊆(W \ H)∩D:=fun v h=>Finset.mem_inter.mpr
   ⟨Finset.mem_sdiff.mpr ⟨hD (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩,(Finset.mem_sdiff.mp h).1⟩
  have jI:J⊆I:=by
   intro i hi
   apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
   intro e; by_contra h
   exact js i hi e (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hY _,h⟩,sep _⟩)
  have h1:=Finset.card_le_card jI
  have h2:=Finset.card_le_card sub
  dsimp only [k] at *; omega
 have dc:=Finset.card_sdiff_add_card_inter D H
 by_cases three:3≤ I.card
 ·obtain ⟨rs,rsI⟩:=Z19 I 3 three
  have c:=Finset.card_le_card (show D \ H⊆W \ H from fun v h=>Finset.mem_sdiff.mpr
   ⟨hD (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)
  obtain ⟨d,h⟩:=Finset.card_pos.mp (show 0<(D∩H).card by dsimp only [k] at *; omega)
  obtain ⟨dD,dH⟩:=Finset.mem_inter.mp h
  exact Z86 G W H D hD Y hY sep hit rs (fun i=>pure _ (rsI i)) d dD dH ht (by omega) hk
 by_cases has:I.Nonempty
 ·obtain ⟨i,hi⟩:=has
  let J:=(Finset.univ:Finset (Fin k)).erase i
  have jc:J.card=k-1:=by simp [J]
  let S:=D∩H
  obtain ⟨P,Q,nd,len,pS,qS,used⟩:=Z73 G k (t-1) S J Y
   (by dsimp only [S];omega) (by omega) (fun a h=>sep a (Finset.mem_inter.mp h).1)
   (fun x h=>hit x (Finset.mem_inter.mp h).1)
  obtain ⟨x,hx,_,_,px,_⟩:=pS.2
  obtain ⟨b',edge⟩:=hit x (Finset.mem_inter.mp hx).1 i
  let z:=Y (i,b')
  have fresh:z∉P++Q:=by
   intro h; rcases used _ h with h|⟨j,hj,c,eq⟩
   ·exact sep _ (Finset.mem_inter.mp h).1
   ·exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst (Y.injective eq)).symm
  have p:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun _ h=>(Finset.mem_inter.mp h).2) pS
  have q:=Z74 (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun _ h=>(Finset.mem_inter.mp h).2) qS
  apply Z78 (z::P) Q (z::(P++Q)) (Z67 _ P p z x px (pure i hi _) edge.symm) q (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega))
   (List.nodup_cons.mpr ⟨fresh,nd⟩) (by simp; omega)
  intro v hv; rcases List.mem_cons.mp hv with rfl|hv
  ·exact hY _
  rcases used _ hv with h|⟨_,_,_,rfl⟩
  ·exact hD (Finset.mem_inter.mp h).1
  ·exact hY _
 have empty:=Finset.not_nonempty_iff_eq_empty.mp has
 have dsub:D⊆H:=Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by simpa [empty] using loss))
 have bad (i:Fin k):∃ b,Y (i,b)∉H:=by
  by_contra! h; exact has ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
 choose c hc using bad
 let e:Fin k ↪ V:=⟨fun i=>Y (i,c i),fun i j h=>congrArg Prod.fst (Y.injective h)⟩
 have sub:Finset.univ.map e⊆W \ H:=by
  intro v h; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
  exact Finset.mem_sdiff.mpr ⟨hY _,hc i⟩
 have cover:Finset.univ.map e=W \ H:=Finset.eq_of_subset_of_card_le sub (by simpa [k] using hbad)
 have good (i):∃ b,Y (i,b)∈H:=by
  refine ⟨!(c i),?_⟩
  by_contra no
  have mem:Y (i,!(c i))∈Finset.univ.map e:=cover ▸ Finset.mem_sdiff.mpr ⟨hY _,no⟩
  obtain ⟨j,_,eq⟩:=Finset.mem_map.mp mem
  obtain ⟨eqJ,eqB⟩:=Prod.mk.inj (Y.injective eq)
  subst j
  cases h:c i <;> simp [h] at eqB
 exact Z84 G W H D hH dsub hd' ht hk Y hY sep hit good a b ha hb ab
set_option maxHeartbeats 1600000 in
lemma Z88 {V:Type*} (u:V) {l j:ℕ} (L:Fin l ↪ V) (E:Fin j ↪ V)
  (hL:∀ i,u≠L i) (hE:∀ i,u≠E i) (hdis:∀ i z,L i≠E z):
  ∃ X:Fin (1+l+j) ↪ V,X ⟨0,by omega⟩=u∧
   (∀ i:Fin l,X ⟨i.val+1,by omega⟩=L i)∧
   ∀ i:Fin j,X ⟨l+1+i.val,by omega⟩=E i:=by
 let f (i:Fin (1+l+j)):=if h:i.val=0 then u else if h:i.val≤ l then L ⟨i.val-1,by omega⟩ else E ⟨i.val-(l+1),by omega⟩
 have f0 (i:Fin (1+l+j)) (h:i.val=0):f i=u:=by simp only [f,dif_pos h]
 have fL (i:Fin (1+l+j)) (h:0 < i.val) (h':i.val≤ l):f i=L ⟨i.val-1,by omega⟩:=by
  simp only [f,dif_neg (show i.val≠0 by omega),dif_pos h']
 have fE (i:Fin (1+l+j)) (h:l < i.val):f i=E ⟨i.val-(l+1),by omega⟩:=by
  simp only [f,dif_neg (show i.val≠0 by omega),dif_neg (show ¬i.val≤ l by omega)]
 let X:Fin (1+l+j) ↪ V:=⟨f,by
  intro a b he
  rcases (show a.val=0∨(0 < a.val∧a.val≤ l)∨l < a.val by omega) with h|⟨h,g⟩|h <;>
   rcases (show b.val=0∨(0 < b.val∧b.val≤ l)∨l < b.val by omega) with h'|⟨h',g'⟩|h'
  all_goals first | rw [f0 a h] at he | rw [fL a h g] at he | rw [fE a h] at he
  all_goals first | rw [f0 b h'] at he | rw [fL b h' g'] at he | rw [fE b h'] at he
  all_goals first
   | have hh:=congrArg Fin.val (L.injective he); apply Fin.ext; dsimp at hh; omega
   | have hh:=congrArg Fin.val (E.injective he); apply Fin.ext; dsimp at hh; omega
   | exact (hL _ he).elim | exact (hL _ he.symm).elim
   | exact (hE _ he).elim | exact (hE _ he.symm).elim
   | exact (hdis _ _ he).elim | exact (hdis _ _ he.symm).elim
   | apply Fin.ext; omega⟩
 refine ⟨X,?_,?_,?_⟩
 ·change f ⟨0,by omega⟩=u; simp only [f,dif_pos rfl]
 ·intro i; change f ⟨i.val+1,by omega⟩=L i
  simp only [f,dif_neg (show ¬i.val+1=0 by omega),dif_pos (show i.val+1≤ l by omega)]
  apply congrArg L; apply Fin.ext <;> dsimp <;> omega
 ·intro i; change f ⟨l+1+i.val,by omega⟩=E i
  simp only [f,dif_neg (show ¬l+1+i.val=0 by omega),dif_neg (show ¬l+1+i.val≤ l by omega)]
  apply congrArg E; apply Fin.ext; dsimp; omega
set_option maxHeartbeats 1600000 in
lemma Z89 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (l j n m:ℕ) (hl:1≤ l) (hj:1≤ j) (hm:1≤ m) (r:V) (A W D B F:Finset V)
  (hrA:r∉A) (hrW:r∉W) (hAW:Disjoint A W) (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a)
  (hDW:D⊆W) (hDc:(1+l+j)+2*m-1≤ D.card) (hBD:B⊆D) (hBc:l+1≤ B.card)
  (hFD:F⊆D) (hFc:m≤ F.card) (hFB:Disjoint F B) (hFa:∀ v∈F,∃ a∈A,G.Adj v a)
  (x:V) (L:Fin l ↪ V) (E:Fin j ↪ V) (hx:x∈W \ D)
  (hL:∀ i,L i∈W \ D) (hE:∀ i,E i∈W \ D)
  (hxL:∀ i,x≠L i) (hxE:∀ i,x≠E i) (hLE:∀ i q,L i≠E q)
  (hLC:∀ i,∀ b∈B,G.Adj (L i) b)
  (hmx:(D.filter (fun v=>¬G.Adj x v)).card≤ m-1)
  (hmE:∀ i,(D.filter (fun v=>¬G.Adj (E i) v)).card≤ m-1)
  (c d:V) (hcb:c∈B) (hdb:d∈B) (hcd:c≠d) (hxc:G.Adj x c) (hyd:G.Adj (E ⟨0,by omega⟩) d):
  (Link ((1+l+j)+1) n m).IsContained G:=by
 classical
 let k:=1+l+j
 obtain ⟨X,hX0,hXL,hXE⟩:=Z88 x L E hxL hxE hLE
 have hXcases (i:Fin k):X i=x∨(∃ a,X i=L a)∨∃ a,X i=E a:=by
  by_cases h:i.val=0
  ·exact Or.inl ((congrArg X (Fin.ext h)).trans hX0)
  by_cases h':i.val≤ l
  ·exact Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩,(congrArg X (Fin.ext (by dsimp; omega))).trans (hXL _)⟩)
  ·exact Or.inr (Or.inr ⟨⟨i.val-(l+1),by dsimp [k] at *; omega⟩,(congrArg X (Fin.ext (by dsimp; omega))).trans (hXE _)⟩)
 have hX (i):X i∈W \ D:=(hXcases i).elim (fun h=>h ▸ hx)
  (fun h=>h.elim (fun ⟨i,h⟩=>h ▸ hL i) (fun ⟨i,h⟩=>h ▸ hE i))
 have hf:∃ f∈F,G.Adj x f:=by
  by_contra! hh
  have h:=Finset.card_le_card (show F⊆D.filter (fun v=>¬G.Adj x v) from
   fun v hv=>Finset.mem_filter.mpr ⟨hFD hv,hh v hv⟩)
  omega
 obtain ⟨f,hf,hxf⟩:=hf
 obtain ⟨a,ha,hfa⟩:=hFa f hf
 have sub:({c,d}:Finset V)⊆B:=by intro v hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
 obtain ⟨Q,hcdQ,hQB,hQc⟩:=Finset.exists_subsuperset_card_eq sub (le_trans Finset.card_le_two (by omega:2≤ l+1)) hBc
 have hQQ:Fintype.card ↥Q=l+1:=by simpa using hQc
 obtain ⟨q,hq0,hql⟩:=Z40 hQQ (⟨0,by omega⟩:Fin (l+1)) ⟨l,by omega⟩
  (fun h=>by have hh:=congrArg Fin.val h; dsimp at hh; omega)
  (⟨c,hcdQ (by simp)⟩:↥Q) ⟨d,hcdQ (by simp)⟩ (fun h=>hcd (congrArg Subtype.val h))
 let T:=q.toEmbedding.trans (Function.Embedding.subtype _)
 have hT (i):T i∈Q:=(q i).property
 have hT0:T ⟨0,by omega⟩=c:=congrArg Subtype.val hq0
 have hTl:T ⟨l,by omega⟩=d:=congrArg Subtype.val hql
 let N (i:Fin j):=D.filter (G.Adj (E i))
 have hN (i):D.card≤(N i).card+(m-1):=by
  have h1:=Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj (E i)); have h2:=hmE i
  dsimp [N]; omega
 let K (i:Fin (j-1)):=(N ⟨i.val,by omega⟩∩N ⟨i.val+1,by omega⟩) \ insert f Q
 obtain ⟨T',hT'⟩:=greedy K (by
  intro i
  let a:Fin j:=⟨i.val,by omega⟩
  let b:Fin j:=⟨i.val+1,by omega⟩
  have h1:=hN a; have h2:=hN b
  have h3:=Finset.card_inter_add_card_union (N a) (N b)
  have h4:=Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (E a)) D) (Finset.filter_subset (G.Adj (E b)) D))
  change (N a∪N b).card≤ D.card at h4
  have h5:=Finset.le_card_sdiff (insert f Q) (N a∩N b)
  have h6:=Finset.card_insert_le f Q
  change i.val < ((N a∩N b) \ insert f Q).card
  omega)
 have htf (i):f≠T i:=fun h=>Finset.disjoint_left.mp hFB hf (h ▸ hQB (hT i))
 have htf' (i):f≠T' i:=fun h=>(Finset.mem_sdiff.mp (hT' i)).2 (Finset.mem_insert.mpr (Or.inl h.symm))
 have htt (i z):T i≠T' z:=fun h=>(Finset.mem_sdiff.mp (hT' z)).2 (Finset.mem_insert_of_mem (h ▸ hT i))
 obtain ⟨Y0,hY00,hY0T,hY0T'⟩:=Z88 f T T' htf htf' htt
 have heql:k=1+(l+1)+(j-1):=by dsimp [k]; omega
 let Y:=(Fin.castOrderIso heql).toEquiv.toEmbedding.trans Y0
 have hYf:Y ⟨0,by dsimp [k]; omega⟩=f:=hY00
 have hYT (i:Fin (l+1)):Y ⟨i.val+1,by dsimp [k]; omega⟩=T i:=hY0T i
 have hYT' (i:Fin (j-1)):Y ⟨(l+1)+1+i.val,by dsimp [k]; omega⟩=T' i:=hY0T' i
 have hYcase (i:Fin k):Y i=f∨(∃ a,Y i=T a)∨∃ a,Y i=T' a:=by
  by_cases h:i.val=0
  ·exact Or.inl ((congrArg Y (Fin.ext h)).trans hYf)
  by_cases h':i.val≤ l+1
  ·exact Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩,(congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT _)⟩)
  ·exact Or.inr (Or.inr ⟨⟨i.val-(l+2),by dsimp [k] at *; omega⟩,(congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT' _)⟩)
 have hY (i):Y i∈D:=(hYcase i).elim (fun h=>h ▸ hFD hf)
  (fun h=>h.elim (fun ⟨i,h⟩=>h ▸ hBD (hQB (hT i)))
   (fun ⟨i,h⟩=>h ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' i)).1).1).1))
 have typesX (i:Fin k) (h:1≤ i.val) (h':i.val≤ l):X i=L ⟨i.val-1,by omega⟩:=
  (congrArg X (Fin.ext (by dsimp; omega))).trans (hXL _)
 have endX (i:Fin k) (h:l < i.val):X i=E ⟨i.val-(l+1),by dsimp [k] at *; omega⟩:=
  (congrArg X (Fin.ext (by dsimp; omega))).trans (hXE _)
 have typesY (i:Fin k) (h:1≤ i.val) (h':i.val≤ l+1):Y i=T ⟨i.val-1,by omega⟩:=
  (congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT _)
 have endY (i:Fin k) (h:l+1 < i.val):Y i=T' ⟨i.val-(l+2),by dsimp [k] at *; omega⟩:=
  (congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT' _)
 have same (i:Fin k):G.Adj (Y i) (X i):=by
  rcases (show i.val=0∨(1≤ i.val∧i.val≤ l)∨i.val=l+1∨l+1 < i.val by omega) with h|⟨h,g⟩|h|h
  ·have eq:i=⟨0,by dsimp [k]; omega⟩:=Fin.ext h
   rw [eq,hX0,hYf]; exact hxf.symm
  ·rw [typesX i h g,typesY i h (by omega)]; exact (hLC _ _ (hQB (hT _))).symm
  ·rw [typesY i (by omega) (by omega),endX i (by omega)]
   have ht:i.val-1=l:=by omega
   have he:i.val-(l+1)=0:=by omega
   simpa only [ht,he,hTl] using hyd.symm
  ·rw [endY i h,endX i (by omega)]
   let q:Fin (j-1):=⟨i.val-(l+2),by dsimp [k] at *; omega⟩
   have hh:=(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' q)).1).2).2
   have eq:(⟨i.val-(l+1),by dsimp [k] at *; omega⟩:Fin j)=⟨q.val+1,by omega⟩:=Fin.ext (by dsimp [q]; omega)
   rw [eq]; exact hh.symm
 have next (i z:Fin k) (hi:i.val+1=z.val):G.Adj (X i) (Y z):=by
  by_cases h:i.val=0
  ·have eq:i=⟨0,by dsimp [k]; omega⟩:=Fin.ext h
   have eq':z=⟨(⟨0,by omega⟩:Fin (l+1)).val+1,by dsimp [k]; omega⟩:=Fin.ext (by dsimp; omega)
   rw [eq,eq',hX0,hYT,hT0]; exact hxc
  by_cases h':i.val≤ l
  ·rw [typesX i (by omega) h',typesY z (by omega) (by omega)]
   exact hLC _ _ (hQB (hT _))
  ·rw [endX i (by omega),endY z (by omega)]
   let q:Fin (j-1):=⟨z.val-(l+2),by dsimp [k] at *; omega⟩
   have hh:=(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' q)).1).1).2
   have eq:(⟨i.val-(l+1),by dsimp [k] at *; omega⟩:Fin j)=⟨q.val,by omega⟩:=Fin.ext (by dsimp [q]; omega)
   rw [eq]; exact hh
 obtain ⟨P,hP,hpath,h1,h2⟩:=Z58 G k (by dsimp [k]; omega) X Y
  (fun i z h=>(Finset.mem_sdiff.mp (hX z)).2 (h ▸ hY i)) same next
 have hPW (i):P i∈W:=(hP i).elim (fun ⟨i,h⟩=>h ▸ hDW (hY i)) (fun ⟨i,h⟩=>h ▸ (Finset.mem_sdiff.mp (hX i)).1)
 apply Z27 G k n m (by dsimp [k]; omega) A W r a hrA hrW ha hAW hA hr P hPW hpath
  (by rw [h1,hYf]; exact hfa.symm) (D \ Finset.univ.map Y) (Finset.sdiff_subset.trans hDW)
 ·intro i hi
  rcases hP i with ⟨q,h⟩|⟨q,h⟩
  ·exact (Finset.mem_sdiff.mp hi).2 (h ▸ Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩)
  ·exact (Finset.mem_sdiff.mp (hX q)).2 (h ▸ (Finset.mem_sdiff.mp hi).1)
 ·rw [h2,endX _ (by dsimp [k]; omega)]
  let z:Fin j:=⟨(k-1)-(l+1),by dsimp [k]; omega⟩
  have eq:(D \ Finset.univ.map Y).filter (G.Adj (E z))=N z \ Finset.univ.map Y:=by
   ext w; simp only [N,Finset.mem_filter,Finset.mem_sdiff]; tauto
  rw [eq]
  have h:=Finset.le_card_sdiff (Finset.univ.map Y) (N z)
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
  have h':=hN z
  dsimp [k] at h; omega
lemma Z90 {k:ℕ} (hk:0 < k) (S:Finset (Fin (2*k)))
  (hS:S.Nonempty) (hrot:∀ i∈S,finRotate _ (finRotate _ i)∈S):k≤ S.card:=by
 classical
 letI:NeZero (2*k):=⟨by omega⟩
 obtain ⟨u,hu⟩:=hS
 have walk (t:ℕ):u+((2*t:ℕ):Fin (2*k))∈S:=by
  induction t with
  | zero=>simpa using hu
  | succ t ih=>
   have hh:=hrot _ ih
   rw [finRotate_apply,finRotate_apply] at hh
   rw [Nat.mul_succ,Nat.cast_add]
   simpa only [Nat.cast_ofNat,add_assoc,one_add_one_eq_two] using hh
 let e:Fin k ↪ Fin (2*k):=⟨fun i=>u+(⟨2*i.val,by omega⟩:Fin (2*k)),by
  intro a b h
  change u+(⟨2*a.val,by omega⟩:Fin (2*k))=u+⟨2*b.val,by omega⟩ at h
  have eq:(⟨2*a.val,by omega⟩:Fin (2*k))=⟨2*b.val,by omega⟩:=add_left_cancel h
  have z:=congrArg Fin.val eq; apply Fin.ext; change 2*a.val=2*b.val at z; omega⟩
 have sub:Finset.univ.map e⊆S:=by
  intro x hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  have he:((2*i.val:ℕ):Fin (2*k))=⟨2*i.val,by omega⟩:=by
   apply Fin.ext; rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  change u+(⟨2*i.val,by omega⟩:Fin (2*k))∈S
  rw [← he]; exact walk i.val
 simpa using Finset.card_le_card sub
lemma Z91 {k:ℕ} (hk:0 < k) (I T:Finset (Fin (2*k))) (hI:I.Nonempty)
  (ht:T.card < k) (hp:∀ i∈I,(finRotate _).symm i∈T) (hs:∀ i∈I,finRotate _ i∈T):
  I.card < T.card:=by
 let R:=finRotate (2*k)
 have h1:I.map R.toEmbedding⊆T:=by
  intro i hi; obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi; exact hs j hj
 have h2:I.map R.symm.toEmbedding⊆T:=by
  intro i hi; obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi; exact hp j hj
 by_contra! hc
 have he:T=I.map R.symm.toEmbedding:=(Finset.eq_of_subset_of_card_le h2 (by simpa using hc)).symm
 have hi:=Z90 hk I hI (by
  intro i hi
  have hm:=hs i hi
  rw [he] at hm
  obtain ⟨a,ha,h⟩:=Finset.mem_map.mp hm
  have heq:a=R (R i):=(R.apply_symm_apply a).symm.trans (congrArg R h)
  exact heq ▸ ha)
 have h:=Finset.card_le_card h1; simp only [Finset.card_map] at h; omega
set_option maxHeartbeats 1600000 in
lemma Z92 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:2≤ k) (b:V) (A W:Finset V)
  (hbA:b∉A) (hbW:b∉W) (hAW:Disjoint A W) (hA:n+1≤ A.card) (hb:∀ a∈A,G.Adj b a)
  (Z:Fin (2*k) ↪ V) (hZ:Finset.univ.map Z⊆W) (hc:∀ i,G.Adj (Z i) (Z (finRotate _ i)))
  (hav:¬(Link (k+1) n m).IsContained G) (i:Fin (2*k)) (hi:∃ a∈A,G.Adj (Z i) a):
  let D:=W \ Finset.univ.map Z
  (D.filter (G.Adj (Z ((finRotate _).symm i)))).card < m∧
   (D.filter (G.Adj (Z (finRotate _ i)))).card < m:=by
 classical
 let C:=Finset.univ.map Z
 let D:=W \ C
 obtain ⟨a,ha,hia⟩:=hi
 have cap (P:Fin (2*k) ↪ V) (hp:∀ z,∃ j,P z=Z j)
   (hed:∀ u v:Fin (2*k),u.val+1=v.val→ G.Adj (P u) (P v)) (h0:P ⟨0,by omega⟩=Z i):
   (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card < m:=by
  have hPC z:P z∈C:=by obtain ⟨j,hj⟩:=hp z; rw [hj]; exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  by_contra! hh
  exact hav (Z27 G k n m hk A W b a hbA hbW ha hAW hA hb P (fun z=>hZ (hPC z)) hed
   (h0 ▸ hia.symm) D Finset.sdiff_subset (fun z h=>(Finset.mem_sdiff.mp h).2 (hPC z)) hh)
 constructor
 ·obtain ⟨P,hp,he,h0,h1⟩:=Z31 G (2*k) (by omega) Z hc ((finRotate _).symm i)
  have h:=cap P hp he (by rw [h0,Equiv.apply_symm_apply])
  rwa [h1] at h
 ·obtain ⟨P,hp,he,h0,h1⟩:=Z31 G (2*k) (by omega) Z hc i
  let Q:Fin (2*k) ↪ V:=⟨fun z=>P z.rev,fun _ _ h=>Fin.rev_injective (P.injective h)⟩
  have eq0:(⟨0,by omega⟩:Fin (2*k)).rev=⟨2*k-1,by omega⟩:=Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
  have eq1:(⟨2*k-1,by omega⟩:Fin (2*k)).rev=⟨0,by omega⟩:=Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
  have h:=cap Q (fun z=>hp z.rev) (fun u v heq=>(he v.rev u.rev (by simp only [Fin.val_rev]; omega)).symm)
   (by change P _=Z i; rw [eq0,h1])
  change (D.filter (G.Adj (P _))).card < m at h
  rwa [eq1,h0] at h
lemma Z93 {I V:Type*} [DecidableEq I] [DecidableEq V]
  (S:Finset I) (B:Finset V) (hS:1 < S.card) (hB:1 < B.card) (red:I→ V→ Prop)
  (each:∀ i∈S,∃ w∈B,red i w) (avoid:¬ ∃ w∈B,∀ i∈S,¬red i w):
  ∃ x∈S,∃ y∈S,x≠y∧∃ c∈B,∃ d∈B,c≠d∧red x c∧red y d:=by
 classical
 by_contra bad
 obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp hS
 obtain ⟨c,hc,huc⟩:=each u hu
 obtain ⟨d,hd,hvd⟩:=each v hv
 have unique (x) (hx:x∈S) (y) (hy:y∈S) (hxy:x≠y) (a) (ha:a∈B) (b) (hb:b∈B)
   (hxa:red x a) (hyb:red y b):a=b:=by
  by_contra hh; exact bad ⟨x,hx,y,hy,hxy,a,ha,b,hb,hh,hxa,hyb⟩
 have hcd:=unique u hu v hv huv c hc d hd huc hvd
 subst d
 obtain ⟨b,hb,hbc⟩:∃ b∈B,b≠c:=by
  obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0 < (B.erase c).card by rw [Finset.card_erase_of_mem hc]; omega)
  exact ⟨b,(Finset.mem_erase.mp hb).2,(Finset.mem_erase.mp hb).1⟩
 apply avoid
 refine ⟨b,hb,?_⟩
 intro x hx hxb
 by_cases he:x=u
 ·subst x; exact hbc (unique u hu v hv huv b hb c hc hxb hvd)
 ·exact hbc (unique x hx u hu he b hb c hc hxb huc)
set_option maxHeartbeats 1600000 in
lemma Z94 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:2≤ k) (hm:2≤ m) (r b:V) (A W U B F:Finset V)
  (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W) (hAW:Disjoint A W)
  (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (hW:3*k+2*m-1≤ W.card) (hU:U⊆W) (hB:B=W \ U)
  (hUa:∀ u∈U,∀ a∈A,G.Adj u a) (hBa:∀ v∈B,∃ a∈A,Gᶜ.Adj v a)
  (hFW:F⊆W) (hFc:m≤ F.card) (hFa:∀ v∈F,∃ a∈A,G.Adj v a)
  (hpriority:U⊆F∨F⊆U)
  (Z:Fin (2*k) ↪ V) (hZ:Finset.univ.map Z⊆W) (hzF:Disjoint (Finset.univ.map Z) F)
  (hsupply:k≤ B.card) (hblueF:m≤(B \ Finset.univ.map Z).card)
  (hcyc:∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 by_contra hab
 have hav:=not_or.mp hab
 let C:=Finset.univ.map Z
 change m≤(B \ C).card at hblueF
 let D:=W \ C
 have hzm (i):Z i∈C:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hCc:C.card=2*k:=by simp [C]
 have hDc:k+2*m-1≤ D.card:=by
  have he:=Finset.le_card_sdiff C W
  dsimp only [D]; omega
 have hFD:F⊆D:=fun _ h=>Finset.mem_sdiff.mpr ⟨hFW h,fun hh=>Finset.disjoint_left.mp hzF hh h⟩
 have hBd:B⊆W:=hB ▸ Finset.sdiff_subset
 have hBU:Disjoint B U:=by rw [hB]; exact Finset.disjoint_left.mpr fun _ h=>(Finset.mem_sdiff.mp h).2
 let T:=Finset.univ.filter (fun i:Fin (2*k)=>(D.filter (Gᶜ.Adj (Z i))).card < m)
 have hTc:T.card < k:=by
  have hE:T.map Z⊆C:=Finset.map_subset_map.mpr (Finset.subset_univ _)
  have he:=Z53 G k n m hk (by omega) r A W (T.map Z) D F hrA hrW hAW hA hr
   (hE.trans hZ) Finset.sdiff_subset hDc (Finset.disjoint_sdiff.mono_left hE) hFD hFc hFa (by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
    exact Z54 Gᶜ G (Z i) D (fun h=>(Finset.mem_sdiff.mp h).2 (hzm i))
     (fun z h=>by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2) hav.1
  simpa using he
 let R:=finRotate (2*k)
 have hBCc:(B∩C).card < k:=by
  have sub:B∩C⊆T.map (R.toEmbedding.trans Z):=by
   intro w hw
   obtain ⟨hwB,hwC⟩:=Finset.mem_inter.mp hw
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hwC
   let j:=R.symm i
   have hj:R j=i:=R.apply_symm_apply i
   refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,show Z (R j)=Z i from congrArg Z hj⟩
   by_contra! hdeg
   obtain ⟨a,ha,hxa⟩:=hBa _ hwB
   obtain ⟨P,hP,hpath,hfirst,hlast⟩:=Z31 Gᶜ (2*k) (by omega) Z hcyc j
   have hPC (z):P z∈C:=by obtain ⟨i,hi⟩:=hP z; exact hi ▸ hzm i
   apply hav.2
   apply Z27 Gᶜ k n m hk A W b a hbA hbW ha hAW hA hb P (fun z=>hZ (hPC z)) hpath
    (by rw [hfirst,show finRotate (2*k) j=i from hj]; exact hxa.symm) D Finset.sdiff_subset
    (fun z h=>(Finset.mem_sdiff.mp h).2 (hPC z))
   rw [hlast]; exact hdeg
  have he:=Finset.card_le_card sub
  simp only [Finset.card_map] at he
  omega
 let M:=Finset.univ.filter (fun i:Fin (2*k)=>∃ w∈B \ C,Gᶜ.Adj w (Z i))
 have hshift:M.map (R.trans R).toEmbedding⊆T:=by
  intro q hq
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hq
  obtain ⟨w,hw,he⟩:=(Finset.mem_filter.mp hi).2
  obtain ⟨hwB,hwC⟩:=Finset.mem_sdiff.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Z33 Gᶜ k n m hk b A W hbA hbW hAW hA hb
   Z hZ hcyc i w (hBd hwB) hwC (hBa w hwB) he hav.2⟩
 have hMc:M.card < k:=by
  have he:=Finset.card_le_card hshift
  simp only [Finset.card_map] at he
  omega
 let L:=C \ M.map Z
 have hL:k+1≤ L.card:=by
  have h:=Finset.le_card_sdiff (M.map Z) C
  simp only [Finset.card_map] at h; dsimp only [L]; omega
 have hLC:L⊆C:=Finset.sdiff_subset
 have hcut (x) (hx:x∈L) (w) (hw:w∈B \ C):G.Adj w x:=by
  obtain ⟨hxc,hxm⟩:=Finset.mem_sdiff.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hxc
  by_contra h
  exact hxm (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
   fun he=>(Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),h⟩,rfl⟩)
 have hdiff:L \ U⊆B∩C:=fun x hx=>by
  obtain ⟨hxl,hxu⟩:=Finset.mem_sdiff.mp hx
  exact Finset.mem_inter.mpr ⟨hB ▸ Finset.mem_sdiff.mpr ⟨hZ (hLC hxl),hxu⟩,hLC hxl⟩
 have htwo:1 < (L∩U).card:=by
  have h1:=Finset.card_le_card hdiff; have h2:=Finset.card_sdiff_add_card_inter L U
  omega
 obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp htwo
 obtain ⟨huL,huU⟩:=Finset.mem_inter.mp hu
 obtain ⟨hvL,hvU⟩:=Finset.mem_inter.mp hv
 have hUF:F⊆U:=hpriority.elim (fun hh=>False.elim (Finset.disjoint_left.mp hzF (hLC huL) (hh huU))) id
 by_cases hmany:k≤(B \ C).card
 ·exact hab (reservedCycle G k n m hk (by omega) r b A W U B F
   hrA hrW hbA hbW hAW hA hr hb hW hU hB hUa hBa hFW hFc hFa hpriority Z hZ hzF (Or.inr hmany) hcyc)
 let I:=Finset.univ.filter (fun i=>Z i∈B)
 have hiC:I.map Z=B∩C:=by
  ext v; constructor
  ·intro h; obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
   exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,hzm i⟩
  ·intro h; obtain ⟨hb,hc⟩:=Finset.mem_inter.mp h
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hc
   exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
 have hic:I.card=(B∩C).card:=by rw [←hiC,Finset.card_map]
 have hsplus:=Finset.card_sdiff_add_card_inter B C
 have hI:I.Nonempty:=Finset.card_pos.mp (by omega)
 have hcaps (i) (hi:i∈I):=Z92 Gᶜ k n m hk b A W hbA hbW hAW hA hb
  Z hZ hcyc hav.2 i (hBa _ (Finset.mem_filter.mp hi).2)
 have gain:=Z91 (by omega:0 < k) I T hI hTc
  (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).1⟩)
  (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).2⟩)
 have ht2:1 < T.card:=by have hz:=Finset.card_pos.mpr hI; omega
 have hBT:k+1≤(B \ C).card+T.card:=by omega
 have bad (i) (hi:i∈T):(D.filter (fun v=>¬G.Adj (Z i) v)).card≤ m-1:=
  Z54 Gᶜ G (Z i) D (fun h=>(Finset.mem_sdiff.mp h).2 (hzm i))
   (fun z h=>by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2
 have hBD:B \ C⊆D:=fun _ h=>Finset.mem_sdiff.mpr ⟨hBd (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
 have each (i) (hi:i∈T):∃ w∈B \ C,G.Adj (Z i) w:=by
  by_contra! no
  have hh:=Finset.card_le_card (show B \ C⊆D.filter (fun v=>¬G.Adj (Z i) v) from
   fun w hw=>Finset.mem_filter.mpr ⟨hBD hw,no w hw⟩)
  have h':=bad i hi; omega
 have avoid:¬ ∃ w∈B \ C,∀ i∈T,¬G.Adj (Z i) w:=by
  rintro ⟨w,hw,hp⟩
  have hTM:T⊆M:=by
   intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
    fun he=>(Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),fun he=>hp i hi he.symm⟩
  have hit:=Z90 (by omega:0 < k) T (Finset.card_pos.mp (by omega)) (by
   intro i hi
   exact hshift (Finset.mem_map.mpr ⟨i,hTM hi,rfl⟩))
  omega
 obtain ⟨x,hx,y,hy,hxy,c,hc,d,hd,hcd,hxc,hyd⟩:=Z93 T (B \ C) ht2 (by omega)
  (fun i w=>G.Adj (Z i) w) each avoid
 let l:=k-T.card
 let j:=T.card-1
 have hl:1≤ l:=by dsimp [l]; omega
 have hj:1≤ j:=by dsimp [j]; omega
 have hsum:1+l+j=k:=by dsimp [l,j]; omega
 have hs:l+1≤(B \ C).card:=by dsimp [l]; omega
 have hLo:l≤(L \ T.map Z).card:=by
  have h:=Finset.le_card_sdiff (T.map Z) L; simp only [Finset.card_map] at h; dsimp [l]; omega
 obtain ⟨IL,hIL⟩:=Z19 (L \ T.map Z) l hLo
 have hcard:Fintype.card ↥T=T.card:=Fintype.card_coe _
 obtain ⟨o,ho0,ho1⟩:=Z40 hcard (⟨0,by omega⟩:Fin T.card) ⟨1,by omega⟩
  (by intro he; have h:=congrArg Fin.val he; simp at h) (⟨x,hx⟩:↥T) ⟨y,hy⟩
  (fun h=>hxy (congrArg Subtype.val h))
 let o':Fin j ↪ Fin T.card:=⟨fun i=>⟨i.val+1,by dsimp [j] at *; omega⟩,by
  intro i j he; have h:=congrArg Fin.val he; apply Fin.ext; dsimp at h; omega⟩
 let eo:Fin j ↪ Fin (2*k):=o'.trans (o.toEmbedding.trans (Function.Embedding.subtype _))
 let IE:=eo.trans Z
 have heo (i):eo i∈T:=(o (o' i)).property
 have he0:eo ⟨0,by omega⟩=y:=congrArg Subtype.val ho1
 have hTL i (hi:i∈T):Z i∈T.map Z:=Finset.mem_map.mpr ⟨i,hi,rfl⟩
 have hCW:C⊆W \ D:=fun v hv=>Finset.mem_sdiff.mpr ⟨hZ hv,fun h=>(Finset.mem_sdiff.mp h).2 hv⟩
 have hlL i:=(Finset.mem_sdiff.mp (hIL i)).1
 have hlT i:=(Finset.mem_sdiff.mp (hIL i)).2
 have hxe (i):Z x≠IE i:=by
  intro he
  have hval:=Z.injective he
  have heq:o ⟨0,by omega⟩=o (o' i):=Subtype.ext ((congrArg Subtype.val ho0).trans hval)
  have h:=congrArg Fin.val (o.injective heq)
  change 0=i.val+1 at h; omega
 apply hav.1
 change (Link (k+1) n m).IsContained G
 rw [←hsum]
 exact Z89 G l j n m hl hj (by omega) r A W D (B \ C) F
  hrA hrW hAW hA hr Finset.sdiff_subset (by simpa only [hsum] using hDc) hBD hs hFD hFc
  (Finset.disjoint_left.mpr fun w hf h=>Finset.disjoint_left.mp hBU (Finset.mem_sdiff.mp h).1 (hUF hf))
  hFa (Z x) IL IE (hCW (hzm _)) (fun i=>hCW (hLC (hlL i))) (fun i=>hCW (hzm (eo i)))
  (fun i h=>hlT i (h ▸ hTL x hx)) hxe (fun i z h=>hlT i (h ▸ hTL _ (heo z)))
  (fun i w hw=>(hcut _ (hlL i) w hw).symm) (bad x hx) (fun i=>bad _ (heo i))
  c d hc hd hcd hxc (by change G.Adj (Z (eo _)) d; rw [he0]; exact hyd)
lemma Z95 {V:Type*} [DecidableEq V] (S U:Finset V) (m:ℕ)
  (hU:U⊆S) (hm:m≤ S.card):
  ∃ F:Finset V,F⊆S∧F.card=m∧(U⊆F∨F⊆U):=by
 by_cases h:m≤ U.card
 ·obtain ⟨F,hF,hc⟩:=Finset.exists_subset_card_eq h
  exact ⟨F,hF.trans hU,hc,Or.inr hF⟩
 ·obtain ⟨F,hF,hFS,hc⟩:=Finset.exists_subsuperset_card_eq hU (by omega:U.card≤ m) hm
  exact ⟨F,hFS,hc,Or.inl hF⟩

-- 混合情形
set_option maxHeartbeats 1600000 in
theorem mixedSupport {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:3≤ k) (hm:2≤ m) (hmk:m≤ k)
  (r b:V) (A W R B:Finset V) (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W)
  (hAW:Disjoint A W) (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (hW:3*k+2*m-1≤ W.card) (hR:R⊆W) (hB:B⊆W)
  (hrc:k≤ R.card) (hbc:k≤ B.card)
  (hRdef:∀ w∈W,w∈R↔∃ a∈A,G.Adj w a)
  (hBdef:∀ w∈W,w∈B↔∃ a∈A,Gᶜ.Adj w a)
  (hcycle:∀ X:Finset V,X⊆W→ W.card≤ X.card+2*m→∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆X∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 let Ur:=W \ B
 let Ub:=W \ R
 have dis (w) (hw:w∈W) (a) (ha:a∈A):w≠a:=fun h=>Finset.disjoint_left.mp hAW ha (h ▸ hw)
 have red (w) (hw:w∈Ur) (a) (ha:a∈A):G.Adj w a:=by
  obtain ⟨hwW,hwB⟩:=Finset.mem_sdiff.mp hw
  by_contra he
  exact hwB ((hBdef w hwW).mpr ⟨a,ha,dis w hwW a ha,he⟩)
 have blue (w) (hw:w∈Ub) (a) (ha:a∈A):Gᶜ.Adj w a:=by
  obtain ⟨hwW,hwR⟩:=Finset.mem_sdiff.mp hw
  exact ⟨dis w hwW a ha,fun h=>hwR ((hRdef w hwW).mpr ⟨a,ha,h⟩)⟩
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
 have hur:Ur⊆R:=fun w hw=>(hRdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,red w hw a ha⟩
 have hub:Ub⊆B:=fun w hw=>(hBdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,blue w hw a ha⟩
 obtain ⟨F,hFR,hFc,hFp⟩:=Z95 R Ur m hur (by omega)
 obtain ⟨H,hHB,hHc,hHp⟩:=Z95 B Ub m hub (by omega)
 let X:=W \ (F∪H)
 have hX:W.card≤ X.card+2*m:=by
  have h1:=Finset.le_card_sdiff (F∪H) W
  have h2:=Finset.card_union_le F H; dsimp only [X]; omega
 obtain ⟨Z,hZ,hc⟩:=hcycle X Finset.sdiff_subset hX
 have hzr:Disjoint (Finset.univ.map Z) F:=Finset.disjoint_left.mpr fun _ h f=>(Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_left _ f)
 have hzb:Disjoint (Finset.univ.map Z) H:=Finset.disjoint_left.mpr fun _ h f=>(Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_right _ f)
 have br:B=W \ Ur:=by ext w; simp only [Ur,Finset.mem_sdiff]; exact ⟨fun h=>⟨hB h,fun z=>z.2 h⟩,fun h=>Classical.byContradiction fun z=>h.2 ⟨h.1,z⟩⟩
 have rb:R=W \ Ub:=by ext w; simp only [Ub,Finset.mem_sdiff]; exact ⟨fun h=>⟨hR h,fun z=>z.2 h⟩,fun h=>Classical.byContradiction fun z=>h.2 ⟨h.1,z⟩⟩
 have redrest:m≤(R \ Finset.univ.map Z).card:=calc
  m=F.card:=hFc.symm
  _≤_:=Finset.card_le_card (fun w hw=>Finset.mem_sdiff.mpr ⟨hFR hw,fun h=>Finset.disjoint_left.mp hzr h hw⟩)
 have bluerest:m≤(B \ Finset.univ.map Z).card:=calc
  m=H.card:=hHc.symm
  _≤_:=Finset.card_le_card (fun w hw=>Finset.mem_sdiff.mpr ⟨hHB hw,fun h=>Finset.disjoint_left.mp hzb h hw⟩)
 rcases hc with hc|hc
 ·have rev:=Z94 Gᶜ k n m (by omega) hm b r A W Ub R H
   hbA hbW hrA hrW hAW hA hb (by simpa using hr) hW Finset.sdiff_subset rb blue
   (fun v hv=>by simpa using (hRdef v (hR hv)).mp hv) (hHB.trans hB) hHc.ge
   (fun v hv=>(hBdef v (hB (hHB hv))).mp (hHB hv)) hHp Z (hZ.trans Finset.sdiff_subset) hzb hrc redrest (by simpa using hc)
  simpa only [compl_compl] using rev.symm
 ·exact Z94 G k n m (by omega) hm r b A W Ur B F
   hrA hrW hbA hbW hAW hA hr hb hW Finset.sdiff_subset br red
   (fun v hv=>(hBdef v (hB hv)).mp hv) (hFR.trans hR) hFc.ge
   (fun v hv=>(hRdef v (hR (hFR hv))).mp (hFR hv)) hFp Z (hZ.trans Finset.sdiff_subset) hzr hbc bluerest hc
def Z97 {V:Type*} (G:SimpleGraph V) {l:ℕ} (hl:0 < l)
  (P:Fin l ↪ V) (A Y:Finset V) (x z:V):Prop:=
 (∀ i j:Fin l,i.val+1=j.val→ G.Adj (P i) (P j))∧P ⟨0,hl⟩=x∧P ⟨l-1,by omega⟩=z∧∀ i,P i∉A∧P i∉Y
set_option maxHeartbeats 1600000 in
lemma Z98 {V:Type*} (G:SimpleGraph V) (l:ℕ)
  (P:Fin l ↪ V) (path:∀ i j:Fin l,i.val+1=j.val→ G.Adj (P i) (P j))
  (s:ℕ) (hs:s+1 < l) (w:V) (hw:w∉Set.range P)
  (hsw:G.Adj (P ⟨s,by omega⟩) w) (hws:G.Adj w (P ⟨s+1,hs⟩)):
  ∃ Q:Fin (l+1) ↪ V,(∀ i j:Fin (l+1),i.val+1=j.val→ G.Adj (Q i) (Q j))∧
   Q ⟨0,by omega⟩=P ⟨0,by omega⟩∧Q ⟨l,by omega⟩=P ⟨l-1,by omega⟩∧
   ∀ i,Q i∈Set.range P∨Q i=w:=by
 let f (i:Fin (l+1)):=if h:i.val≤ s then P ⟨i.val,by omega⟩ else if i.val=s+1 then w else P ⟨i.val-1,by omega⟩
 have left (i:Fin (l+1)) (h:i.val≤ s):f i=P ⟨i.val,by omega⟩:=by simp [f,h]
 have mid (i:Fin (l+1)) (h:i.val=s+1):f i=w:=by simp [f,show ¬i.val≤ s by omega,h]
 have right (i:Fin (l+1)) (h:s+1 < i.val):f i=P ⟨i.val-1,by omega⟩:=by simp [f,show ¬i.val≤ s by omega,show i.val≠s+1 by omega]
 have off (i):P i≠w:=fun he=>hw ⟨i,he⟩
 let Q:Fin (l+1) ↪ V:=⟨f,by
  intro i j he
  rcases (show i.val≤ s∨i.val=s+1∨s+1 < i.val by omega) with h|h|h <;>
   rcases (show j.val≤ s∨j.val=s+1∨s+1 < j.val by omega) with g|g|g
  all_goals first | rw [left i h] at he | rw [mid i h] at he | rw [right i h] at he
  all_goals first | rw [left j g] at he | rw [mid j g] at he | rw [right j g] at he
  all_goals first
   | have eq:=congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at eq; omega
   | exact (off _ he).elim | exact (off _ he.symm).elim
   | apply Fin.ext; omega⟩
 refine ⟨Q,?_,left ⟨0,by omega⟩ (Nat.zero_le _),right ⟨l,by omega⟩ (by change s+1 < l; omega),?_⟩
 ·intro i j hi
  change G.Adj (f i) (f j)
  rcases (show j.val≤ s∨j.val=s+1∨i.val=s+1∨s+1 < i.val by omega) with h|h|h|h
  ·rw [left i (by omega),left j h]; exact path _ _ hi
  ·rw [left i (by omega),mid j h]
   have eq:i.val=s:=by omega
   simpa only [eq] using hsw
  ·rw [mid i h,right j (by omega)]
   have eq:j.val-1=s+1:=by omega
   simpa only [eq] using hws
  ·rw [right i h,right j (by omega)]; apply path; dsimp; omega
 ·intro i; change f i∈Set.range P∨f i=w
  rcases (show i.val≤ s∨i.val=s+1∨s+1 < i.val by omega) with h|h|h
  ·exact Or.inl ⟨_,(left i h).symm⟩
  ·exact Or.inr (mid i h)
  ·exact Or.inl ⟨_,(right i h).symm⟩
def Z99 {k l:ℕ} (h:2*k≤ l):Fin k × Bool ↪ Fin l where
 toFun a:=⟨2*a.1.val+(if a.2 then 1 else 0),by split <;> omega⟩
 inj':=by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have eq:=congrArg Fin.val he
  change 2*i.val+(if b then 1 else 0)=2*j.val+(if c then 1 else 0) at eq
  cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,Fin.val_mk,Nat.add_zero] at eq
  all_goals first | omega | exact Prod.ext (show i=j from Fin.ext (by change i.val=j.val; omega)) rfl
set_option maxHeartbeats 1600000 in
lemma Z100 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {l k n m:ℕ} (hk:1≤ k) (hl:2*k≤ l) (hl':l≤2*k+1)
  (N:ℕ) (hN:n+2*m+3*(k+1)-1≤ Fintype.card V) (hNl:N=k+m)
  (P:Fin l ↪ V) (A Y:Finset V) (x z:V) (hA:A.card=n+1) (hY:Y.card=m)
  (hp:Z97 G (by omega:0 < l) P A Y x z):
  (∃ D:Finset V,D⊆Aᶜ∧N≤ D.card∧∃ Z:Fin k × Bool ↪ V,
   (∀ i,Z i∉A)∧(∀ i,Z i∉D)∧∀ d∈D,∀ i,∃ b,Gᶜ.Adj d (Z (i,b)))∨
   ∃ Q:Fin (l+1) ↪ V,Z97 G (by omega:0 < l+1) Q A Y x z:=by
 classical
 let Z:=(Z99 hl).trans P
 let C:=Finset.univ.map P
 let D:=(A∪Y∪C)ᶜ
 have pm i:P i∈C:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hd d (hd:d∈D):d∉A∧d∉Y∧d∉C:=by
  have h:=Finset.mem_compl.mp hd
  simp only [Finset.mem_union,not_or] at h; exact ⟨h.1.1,h.1.2,h.2⟩
 have hz i:Z i∉D:=fun h=>(hd _ h).2.2 (pm _)
 by_cases yes:∀ d∈D,∀ i,∃ b,Gᶜ.Adj d (Z (i,b))
 ·refine Or.inl ⟨D,fun d h=>Finset.mem_compl.mpr (hd d h).1,?_,Z,fun i=>(hp.2.2.2 _).1,hz,yes⟩
  have h:=Finset.card_compl_add_card (A∪Y∪C)
  have h1:=Finset.card_union_le A Y; have h2:=Finset.card_union_le (A∪Y) C
  have h3:C.card=l:=by simp [C]
  change N≤(A∪Y∪C)ᶜ.card; omega
 ·push Not at yes
  obtain ⟨d,hd',i,hnot⟩:=yes
  have ed (b):G.Adj d (Z (i,b)):=by
   by_contra hh; exact hnot b ⟨fun e=>hz _ (e ▸ hd'),hh⟩
  have off:d∉Set.range P:=by rintro ⟨j,rfl⟩; exact (hd _ hd').2.2 (pm j)
  have e0:Z (i,false)=P ⟨2*i.val,by omega⟩:=by change P _=P _; congr 1
  have e1:Z (i,true)=P ⟨2*i.val+1,by omega⟩:=by change P _=P _; congr 1
  obtain ⟨Q,hQ,h0,h1,hmem⟩:=Z98 G l P hp.1 (2*i.val) (by omega) d off
   (by rw [←e0]; exact (ed false).symm) (by rw [←e1]; exact ed true)
  refine Or.inr ⟨Q,hQ,h0.trans hp.2.1,?_,?_⟩
  ·simpa using h1.trans hp.2.2.1
  ·intro i; rcases hmem i with ⟨j,he⟩|he
   ·rw [←he]; exact hp.2.2.2 j
   ·rw [he]; exact ⟨(hd _ hd').1,(hd _ hd').2.1⟩
set_option maxHeartbeats 1600000 in
lemma Z101 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) (p n m:ℕ) (hp:2≤ p) (hN:n+2*m+3*p-1≤ Fintype.card V)
  (P:Fin (2*(p-1)) ↪ V) (A Y:Finset V) (x z:V) (ha:A.card=n+1) (hy:Y.card=m)
  (hdis:Disjoint A Y) (hAdj:∀ a∈A,G.Adj x a) (zAdj:∀ y∈Y,G.Adj z y)
  (hed:∀ i j:Fin (2*(p-1)),i.val+1=j.val→ G.Adj (P i) (P j))
  (h0:P ⟨0,by omega⟩=x) (h1:P ⟨2*(p-1)-1,by omega⟩=z) (hsep:∀ i,P i∉A∧P i∉Y)
  (avoid:¬(Link p n m).IsContained G):
  ∃ D:Finset V,D⊆Aᶜ∧p+m-1≤ D.card∧∃ Z:Fin (p-1) × Bool ↪ V,
   (∀ i,Z i∉A)∧(∀ i,Z i∉D)∧∀ d∈D,∀ i,∃ b,Gᶜ.Adj d (Z (i,b)):=by
 classical
 let k:=p-1
 have he:k+1=p:=by dsimp [k]; omega
 have hn':n+2*m+3*(k+1)-1≤ Fintype.card V:=by rw [he]; exact hN
 have init:Z97 G (by dsimp [k]; omega:0 < 2*k) P A Y x z:=⟨hed,h0,h1,hsep⟩
 rcases Z100 G (by dsimp [k]; omega:1≤ k) (le_refl _) (by omega) (p+m-1) hn' (by omega) P A Y x z ha hy init with h|⟨Q,hQ⟩
 ·exact h
 rcases Z100 G (by dsimp [k]; omega:1≤ k) (by omega:2*k≤2*k+1) (le_refl _) (p+m-1) hn' (by omega) Q A Y x z ha hy hQ with h|⟨T,hT⟩
 ·exact h
 exfalso; apply avoid
 have eq:2*p=(2*k+1)+1:=by omega
 let U:=(Fin.castOrderIso eq).toEquiv.toEmbedding.trans T
 have path (i j:Fin (2*p)) (hij:i.val+1=j.val):G.Adj (U i) (U j):=hT.1 _ _ hij
 have uf:U ⟨0,by omega⟩=x:=hT.2.1
 have ul:U ⟨2*p-1,by omega⟩=z:=by
  change T _=z
  have hidx:(Fin.castOrderIso eq ⟨2*p-1,by omega⟩)=(⟨(2*k+1+1)-1,by omega⟩:Fin (2*k+1+1)):=Fin.ext (by change 2*p-1=(2*k+1+1)-1; omega)
  exact (congrArg T hidx).trans hT.2.2.1
 apply attachLeaves G p n m (by omega) U path A Y (by omega) hy.ge
  (by rw [Finset.card_union_of_disjoint hdis]; omega)
 ·intro a h; refine ⟨?_,uf ▸ hAdj a h⟩; rintro ⟨i,rfl⟩; exact (hT.2.2.2 _).1 h
 ·intro y h; refine ⟨?_,ul ▸ zAdj y h⟩; rintro ⟨i,rfl⟩; exact (hT.2.2.2 _).2 h
set_option maxHeartbeats 1600000 in
lemma Z102 {V:Type*} {G:SimpleGraph V} {p n m s:ℕ} (hp:0 < p) (hs:s≤ n)
  (C:Finset V) (f:(Link p (n-s) m).Copy G)
  (hf:∀ v,f v∈C) (g:Fin s ↪ V) (hg:∀ j,g j∉C)
  (hnew:∀ j,G.Adj (f (.inl ⟨0,by omega⟩)) (g j)):
  (Link p n m).IsContained G:=by
 let P (i:Fin (2*p)):=f (.inl i)
 let L (i:Fin n):=if h:i.val < n-s then f (.inr (.inl ⟨i.val,h⟩))
            else g ⟨i.val-(n-s),by omega⟩
 let R (i:Fin m):=f (.inr (.inr i))
 have hfg (v) (j):f v≠g j:=fun he=>hg j (he ▸ hf v)
 apply fromArrays P L R
 ·apply Z17 (f:=P)
  ·intro i j he; exact Sum.inl.inj (f.injective he)
  ·apply Z17 (f:=L) (g:=R)
   ·intro i j he; dsimp [L] at he
    split at he <;> split at he
    ·have hh:=Sum.inl.inj (Sum.inr.inj (f.injective he))
     exact Fin.ext (congrArg (fun a:Fin (n-s)=>a.val) hh)
    ·exact (hfg _ _ he).elim
    ·exact (hfg _ _ he.symm).elim
    ·have hh:=congrArg Fin.val (g.injective he)
     apply Fin.ext; dsimp at hh; omega
   ·intro i j he; exact Sum.inr.inj (Sum.inr.inj (f.injective he))
   ·intro i j he; dsimp [L,R] at he; split at he
    ·cases (Sum.inr.inj (f.injective he))
    ·exact hfg _ _ he.symm
  ·rintro i (j|j) he
   ·change P i=L j at he
    dsimp [L,P] at he; split at he
    ·cases (f.injective he)
    ·exact hfg _ _ he
   ·cases (f.injective he)
 ·intro i j hij
  apply f.toHom.map_rel'
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
  intro he; have hh:=congrArg Fin.val (Sum.inl.inj he); omega
 ·intro i hi l
  dsimp [L,P]; split
  ·apply f.toHom.map_rel'
   exact ⟨by simp,Or.inl (Or.inr (.inl ⟨i,_,hi,.inl ⟨rfl,rfl⟩⟩))⟩
  ·have hzero:i=⟨0,by omega⟩:=Fin.ext hi
   rw [hzero]; exact hnew _
 ·intro i hi l
  apply f.toHom.map_rel'
  exact ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩
lemma Z103 {V U:Type*} [Fintype U] {G:SimpleGraph V}
  (H:SimpleGraph U) (root:U) (C:Finset V) (x:V) (hx:x∈C)
  (hcl:G.IsClique (C:Set V)) (hsize:Fintype.card U≤ C.card):
  ∃ f:H.Copy G,(∀ v,f v∈C)∧f root=x:=by
 classical
 have he:Nonempty (U ↪ ↥C):=Function.Embedding.nonempty_of_card_le (by simpa using hsize)
 obtain ⟨e⟩:=he
 let E:=e.trans (Equiv.swap (e root) ⟨x,hx⟩).toEmbedding
 let f:U ↪ V:=E.trans (Function.Embedding.subtype _)
 have hf (u:U):f u∈C:=(E u).property
 refine ⟨⟨⟨f,?_⟩,f.injective⟩,hf,?_⟩
 ·intro a b hab
  exact hcl (hf a) (hf b) (fun he=>hab.ne (f.injective he))
 ·change ((Equiv.swap (e root) ⟨x,hx⟩) (e root)).val=x
  simp
set_option maxHeartbeats 1600000 in
lemma Z104 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hp:2≤ p)
  (hN:n+2*m+3*p-1≤ Fintype.card V) (C:Finset V)
  (hc:2*p+m≤ C.card) (hbig:n+p≤ C.card) (hhalf:Fintype.card V≤2*C.card)
  (clique:Gᶜ.IsClique (C:Set V)) (y:V) (hy:y∉C) (join:∀ x∈C,G.Adj y x):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 let s:=n+m+2*p-C.card
 let D:=Cᶜ
 have sub:s≤ n:=by dsimp [s]; omega
 have hs:n-s+m+2*p≤ C.card:=by dsimp [s]; omega
 have hD:=Finset.card_compl_add_card C
 have hyD:y∈D:=Finset.mem_compl.mpr hy
 have dis:Disjoint C D:=disjoint_compl_right
 by_cases there:∃ x∈C,s≤(D.filter (Gᶜ.Adj x)).card
 ·right
  obtain ⟨x,hx,d⟩:=there
  obtain ⟨f,hf,h0⟩:=Z103 (G:=Gᶜ) (Link p (n-s) m)
   (Sum.inl ⟨0,by omega⟩) C x hx clique (by simp; omega)
  obtain ⟨g,hg⟩:=Z19 (D.filter (Gᶜ.Adj x)) s d
  apply Z102 (by omega:0 < p) sub C f hf g
  ·intro i; exact Finset.mem_compl.mp (Finset.mem_filter.mp (hg i)).1
  ·intro i; rw [h0]; exact (Finset.mem_filter.mp (hg i)).2
 ·left
  push Not at there
  have Cpos:=Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨w,hw⟩:=Cpos
  have spos:0 < s:=Nat.zero_lt_of_lt (there w hw)
  refine surplusCut G p n m hp C D dis hbig y hyD ?_ join ?_
  ·rw [Finset.card_erase_of_mem hyD]
   change Cᶜ.card - 1 < C.card
   omega
  ·intro x hx
   have eq:D.filter (fun z=>¬G.Adj x z)=D.filter (Gᶜ.Adj x):=by
    ext z; by_cases hz:z∈D
    ·have ne:x≠z:=fun e=>Finset.disjoint_left.mp dis hx (e ▸ hz)
     simp [hz,SimpleGraph.compl_adj,ne]
    ·simp [hz]
   have d:=Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x)
   rw [eq] at d
   have dh:=there x hx
   change D.card+C.card=Fintype.card V at hD
   dsimp only [s] at spos dh
   omega
set_option maxHeartbeats 1600000 in
lemma Z105 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hm:2≤ m) (hmn:m≤ n) (hn:n < p)
  (hN:n+2*m+3*p-1≤ Fintype.card V) (P:Fin (2*(p-1)) ↪ V) (A Y H:Finset V)
  (x z:V) (ha:A.card=n+1) (hy:Y.card=m) (hdis:Disjoint A Y)
  (hAdj:∀ a∈A,G.Adj x a) (zAdj:∀ y∈Y,G.Adj z y)
  (hed:∀ i j:Fin (2*(p-1)),i.val+1=j.val→ G.Adj (P i) (P j))
  (h0:P ⟨0,by omega⟩=x) (h1:P ⟨2*(p-1)-1,by omega⟩=z) (hsep:∀ i,P i∉A∧P i∉Y)
  (hH:H⊆Aᶜ) (hbad:(Aᶜ \ H).card≤ p-1)
  (join:∀ a∈A,∀ v∈H,Gᶜ.Adj a v):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 by_cases red:(Link p n m).IsContained G
 ·exact Or.inl red
 have hW:=Finset.card_compl_add_card A
 have hCard:=Finset.card_sdiff_of_subset hH
 have hsize:2*p+2*m-1≤ H.card:=by omega
 by_cases hasEdge:∃ a∈H,∃ b∈H,Gᶜ.Adj a b
 ·obtain ⟨D,hD,hd,Z,hZ,sep,hit⟩:=Z101 G p n m (by omega) hN
   P A Y x z ha hy hdis hAdj zAdj hed h0 h1 hsep red
  obtain ⟨F,hF,nd,flen,ends,pool⟩:=twoPaths
   Gᶜ p n m hm hmn hn Aᶜ H D hH hD hbad hd Z (fun i=>Finset.mem_compl.mpr (hZ i)) sep hit hasEdge
  exact Or.inr (pureForest Gᶜ p n m hn A Aᶜ H ha.ge hH
   disjoint_compl_right (by omega) join F (by omega) nd flen pool ends)
 ·have clique:G.IsClique (H:Set V):=by
   intro u hu v hv uv
   by_contra e
   exact hasEdge ⟨u,hu,v,hv,uv,e⟩
  obtain ⟨a,ha'⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
  have haH:a∉H:=fun e=>Finset.mem_compl.mp (hH e) ha'
  have hc:Gᶜᶜ.IsClique (H:Set V):=by rw [compl_compl]; exact clique
  have rev:=Z104 Gᶜ p n m (by omega) hN H
   (by omega) (by omega) (by have hle:=Finset.card_le_card hH; omega) hc a haH (join a ha')
  simpa using rev.symm
lemma Z106 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  [DecidableRel G.Adj] (p n m:ℕ) (hp:2≤ p) (hn:p-1≤ n) (hm:2≤ m)
  (hN:n+2*m+3*p-1≤ Fintype.card V) (A H:Finset V) (ha:A.card=n+1)
  (dis:Disjoint A H) (join:∀ a∈A,∀ x∈H,G.Adj a x)
  (hbig:n+p≤ H.card) (hbound:2*m+2*p-1≤ H.card) (hhalf:Fintype.card V≤2*H.card):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 by_cases large:p+m≤ A.card
 ·left
  obtain ⟨X,hX⟩:=Z19 H (n+p) hbig
  obtain ⟨Y,hY⟩:=Z19 A (p+m) large
  apply Z51 (by omega:0 < p) X Y
   (fun i j he=>Finset.disjoint_left.mp dis (hY j) (he ▸ hX i))
  ·intro i _; exact join _ (hY _) _ (hX i)
  ·intro j i _ _ _; exact join _ (hY j) _ (hX i)
  ·intro j _; exact (join _ (hY _) _ (hX _)).symm
 by_cases e:∃ x∈H,∃ y∈H,G.Adj x y
 ·left
  obtain ⟨x,hx,y,hy,xy⟩:=e
  apply separateLeaves G p n m (p-1) (by omega) A H H
   (by omega) (Finset.Subset.refl _) dis (by omega) join [[x,y]] (by simp; omega)
   (by simp [xy.ne]) (by simp; omega)
  ·intro w h; simp at h; rcases h with rfl|rfl <;> assumption
  ·intro P h; obtain rfl:=List.mem_singleton.mp h
   exact ⟨by simpa using xy,x,hx,y,hy,rfl,rfl⟩
 ·have clique:Gᶜ.IsClique (H:Set V):=by
   intro x hx y hy ne; exact ⟨ne,fun r=>e ⟨x,hx,y,hy,r⟩⟩
  obtain ⟨a,mem⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
  exact Z104 G p n m hp hN H (by omega) hbig hhalf clique a
   (Finset.disjoint_left.mp dis mem) (join a mem)
set_option maxHeartbeats 1600000 in
lemma Z107 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  [DecidableRel G.Adj] (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n) (hmp:m < p)
  (room:n < p∨2*n+2*p≤ Fintype.card V)
  (hN:n+2*m+3*p-1≤ Fintype.card V) (P:Fin (2*(p-1)) ↪ V) (A Y:Finset V)
  (u z b:V) (ha:A.card=n+1) (hy:Y.card=m) (hdis:Disjoint A Y)
  (hAdj:∀ a∈A,G.Adj u a) (zAdj:∀ y∈Y,G.Adj z y)
  (hed:∀ i j:Fin (2*(p-1)),i.val+1=j.val→ G.Adj (P i) (P j))
  (h0:P ⟨0,by omega⟩=u) (h1:P ⟨2*(p-1)-1,by omega⟩=z) (hsep:∀ i,P i∉A∧P i∉Y)
  (hba:b∉A) (hbu:b≠u) (hb:∀ a∈A,Gᶜ.Adj b a)
  (D:Finset V) (hd:p-1≤ D.card) (outside:∀ d∈D,d∉A∧d≠u∧d≠b∧∃ a∈A,Gᶜ.Adj d a)
  (cycle:∀ S:Finset V,Fintype.card V≤ S.card+2*m+n+3→∃ Z:Fin (2*(p-1)) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 let W:=(Aᶜ.erase u).erase b
 let R:=W.filter (fun w=>∃ a∈A,G.Adj w a)
 let B:=W.filter (fun w=>∃ a∈A,Gᶜ.Adj w a)
 have hu:u∉A:=h0 ▸ (hsep _).1
 have hw (w):w∈W↔ w≠b∧w≠u∧w∉A:=by simp [W,and_assoc]
 have hwc:W.card+n+3=Fintype.card V:=by
  have c:=Finset.card_compl_add_card A
  dsimp only [W]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbu,Finset.mem_compl.mpr hba⟩),
   Finset.card_erase_of_mem (Finset.mem_compl.mpr hu)]
  omega
 have sb:D⊆B:=by
  intro d h
  obtain ⟨ha,hu,hb,e⟩:=outside d h
  exact Finset.mem_filter.mpr ⟨(hw d).mpr ⟨hb,hu,ha⟩,e⟩
 by_cases hR:p-1≤ R.card
 ·have hup:(p-1)+1=p:=by omega
  have both:=mixedSupport G (p-1) n m (by omega) (by omega) (by omega)
   u b A W R B hu (fun h=>(hw u).mp h |>.2.1 rfl) hba (fun h=>((hw b).mp h).1 rfl)
   (Finset.disjoint_left.mpr fun a h h'=>((hw a).mp h').2.2 h) ha.ge hAdj hb (by omega)
   (Finset.filter_subset ..) (Finset.filter_subset ..) hR (hd.trans (Finset.card_le_card sb))
   (fun w h=>by simp [R,h]) (fun w h=>by simp [B,h]) (fun S _ h=>cycle S (by omega))
  rwa [hup] at both
 ·let H:=Aᶜ \ insert u R
  have bad:Aᶜ \ H⊆insert u R:=by
   intro w h
   obtain ⟨ha,hH⟩:=Finset.mem_sdiff.mp h
   by_contra hn
   exact hH (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
  have bound:=Finset.card_le_card bad
  have plus:=Finset.card_insert_le u R
  have join (a) (ham:a∈A) (v) (hv:v∈H):Gᶜ.Adj a v:=by
   obtain ⟨hvA,notR⟩:=Finset.mem_sdiff.mp hv
   have off:=Finset.mem_compl.mp hvA
   by_cases vb:v=b
   ·subst v; exact (hb a ham).symm
   have vu:v≠u:=fun e=>notR (Finset.mem_insert.mpr (Or.inl e))
   refine ⟨fun e=>off (e ▸ ham),fun e=>?_⟩
   exact notR (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hw v).mpr ⟨vb,vu,off⟩,a,ham,e.symm⟩))
  by_cases small:n < p
  ·exact Z105 G p n m hm hmn small hN P A Y H u z ha hy hdis
    hAdj zAdj hed h0 h1 hsep Finset.sdiff_subset (by omega) join
  ·have card:2*n+2*p≤ Fintype.card V:=by omega
   have sh:H⊆Aᶜ:=Finset.sdiff_subset
   have ch:=Finset.card_compl_add_card A
   have dh:=Finset.card_sdiff_of_subset sh
   have le:=Finset.card_le_card sh
   have rev:=Z106 Gᶜ p n m (by omega) (by omega) (by omega)
    hN A H ha (disjoint_compl_right.mono_right sh) join (by omega) (by omega) (by omega)
   simpa using rev.symm
lemma Z108 {p n m:ℕ} (i:Fin (2*p)) (l:Fin n) (hi:i.val=0):
  (Link p n m).Adj (.inl i) (.inr (.inl l)):=
 ⟨by simp,Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩
lemma Z109 {p n m:ℕ} (i j:Fin (2*p)) (hij:i.val+1=j.val):
  (Link p n m).Adj (.inl i) (.inl j):=by
 refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
 intro h; have:=congrArg Fin.val (Sum.inl.inj h); omega
lemma Z110 {p n m:ℕ} (i:Fin (2*p)) (l:Fin m) (hi:i.val+1=2*p):
  (Link p n m).Adj (.inl i) (.inr (.inr l)):=
 ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩
set_option maxHeartbeats 1600000 in
lemma extendShorter {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n) (hmp:m < p)
  (room:n < p∨2*n+2*p≤ Fintype.card V)
  (hN:n+2*m+3*p-1≤ Fintype.card V)
  (short:(Link (p-1) (n+2) m).IsContained G)
  (cycle:∀ S:Finset V,Fintype.card V≤ S.card+2*m+n+3→∃ Z:Fin (2*(p-1)) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 by_cases red:(Link p n m).IsContained G
 ·exact Or.inl red
 obtain ⟨f⟩:=short
 let P:Fin (2*(p-1)) ↪ V:=⟨fun i=>f (.inl i),fun _ _ e=>Sum.inl.inj (f.injective e)⟩
 let L:Fin (n+2) ↪ V:=⟨fun i=>f (.inr (.inl i)),fun _ _ e=>Sum.inl.inj (Sum.inr.inj (f.injective e))⟩
 let M:Fin m ↪ V:=⟨fun i=>f (.inr (.inr i)),fun _ _ e=>Sum.inr.inj (Sum.inr.inj (f.injective e))⟩
 let X:=Finset.univ.map L
 let Y:=Finset.univ.map M
 have xCard:X.card=n+2:=by simp [X]
 have yCard:Y.card=m:=by simp [Y]
 have hxy:Disjoint X Y:=by
  apply Finset.disjoint_left.mpr
  rintro _ hx hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  obtain ⟨j,_,h⟩:=Finset.mem_map.mp hy
  cases Sum.inr.inj (f.injective h)
 have sep i:P i∉X∧P i∉Y:=by
  constructor <;> intro h <;> obtain ⟨j,_,e⟩:=Finset.mem_map.mp h <;> cases f.injective e
 have path (i j) (e:i.val+1=j.val):G.Adj (P i) (P j):=f.toHom.map_rel' (Z109 i j e)
 let spine:=List.ofFn P
 have len:spine.length=2*(p-1):=List.length_ofFn
 obtain ⟨u,v,T,seq⟩:∃ u v T,spine=u::v::T:=by
  cases eq:spine with
  | nil=>rw [eq] at len; simp at len; omega
  | cons u T=>
   cases T with
   | nil=>rw [eq] at len; simp at len; omega
   | cons v T=>exact ⟨_,_,_,rfl⟩
 have listLen:(u::v::T).length=2*(p-1):=seq ▸ len
 have listNo:(u::v::T).Nodup:=seq ▸ List.nodup_ofFn_ofInjective P.injective
 have listPath:(u::v::T).IsChain G.Adj:=seq ▸ List.isChain_ofFn.mpr (fun i hi=>path _ _ rfl)
 have ne:List.ofFn P≠[]:=by change spine≠[]; rw [seq]; simp
 have h0:P ⟨0,by omega⟩=u:=by
  rw [← List.head_ofFn ne]
  change spine.head _=u; simp [seq]
 let z:=P ⟨2*(p-1)-1,by omega⟩
 have hz:(v::T).getLast?=some z:=by
  have h:(List.ofFn P).getLast?=some z:=by
   rw [List.getLast?_eq_getLast_of_ne_nil ne,List.getLast_ofFn]
  change spine.getLast?=_ at h
  simpa only [seq,List.getLast?_cons_cons] using h
 have mem (w):w∈u::v::T↔∃ i,P i=w:=by rw [←seq]; simp [spine,List.mem_ofFn,Set.mem_range]
 have leaf (x) (hx:x∈X):x∉u::v::T∧G.Adj u x:=by
  constructor
  ·rintro h; obtain ⟨i,rfl⟩:=(mem _).mp h; exact (sep i).1 hx
  ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   rw [←h0]; exact f.toHom.map_rel' (Z108 _ i rfl)
 have tip (y) (hy:y∈Y):y∉u::v::T∧G.Adj z y:=by
  constructor
  ·rintro h; obtain ⟨i,rfl⟩:=(mem _).mp h; exact (sep i).2 hy
  ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hy
   exact f.toHom.map_rel' (Z110 ⟨2*(p-1)-1,by omega⟩ i (by dsimp; omega))
 obtain ⟨A,sub,size,b,hba,hbu,hloc,hb,out⟩:=anchors
  G p n m (by omega) u v z T X Y listLen listNo listPath hz xCard yCard hxy leaf tip red
 let Q:=Finset.univ.map P
 let D:=(Q∪(X∪Y))ᶜ
 have qc:Q.card=2*(p-1):=by simp [Q]
 have dc:p-1≤ D.card:=by
  have h:=Finset.card_compl_add_card (Q∪(X∪Y))
  have h1:=Finset.card_union_le Q (X∪Y)
  have h2:=Finset.card_union_le X Y; dsimp only [D]; omega
 apply Z107 G p n m hp hm hmn hmp room hN P A Y u z b size yCard (hxy.mono_left sub)
  (fun a h=>(leaf a (sub h)).2) (fun y h=>(tip y h).2) path h0 rfl
  (fun i=>⟨fun h=>(sep i).1 (sub h),(sep i).2⟩) hba hbu hb D dc _ cycle
 intro d hd
 have off:=Finset.mem_compl.mp hd
 have dx:d∉X:=fun h=>off (Finset.mem_union_right _ (Finset.mem_union_left _ h))
 have dy:d∉Y:=fun h=>off (Finset.mem_union_right _ (Finset.mem_union_right _ h))
 have dp:d∉u::v::T:=by
  intro h; obtain ⟨i,rfl⟩:=(mem d).mp h
  exact off (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
 refine ⟨fun h=>dx (sub h),fun e=>dp (e ▸ by simp),?_,out d dp dx dy⟩
 rintro rfl
 rcases hloc with rfl|h
 ·exact dp (by simp)
 ·exact dx h
lemma Z112 {U V:Type*} [Fintype U] [DecidableEq V] (F:SimpleGraph U)
  (G:SimpleGraph V) (S:Finset V) (h:rnum F F≤ S.card):
  (∃ f:F.Copy G,∀ u,f u∈S)∨(∃ f:F.Copy Gᶜ,∀ u,f u∈S):=by
 classical
 let e:Fin S.card ↪ V:=S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
 have mem (i):e i∈S:=Subtype.property _
 let H:=G.comap e
 rcases forces_mono F F h (forces_at_rnum F) H with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
 ·let g:H.Copy G:=⟨⟨e,fun h=>h⟩,e.injective⟩
  exact Or.inl ⟨g.comp f,fun _=>mem _⟩
 ·let g:Hᶜ.Copy Gᶜ:=⟨⟨e,fun h=>⟨fun eq=>h.ne (e.injective eq),h.2⟩⟩,e.injective⟩
  exact Or.inr ⟨g.comp f,fun _=>mem _⟩
lemma Z113 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (k:ℕ) (hk:2≤ k)
  (S:Finset V) (hs:rnum (cycleGraph (2*k)) (cycleGraph (2*k))≤ S.card):
  ∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i)))):=by
 have adj {j:ℕ} (hj:2≤ j) (i:Fin j):(cycleGraph j).Adj i (finRotate _ i):=by
  cases j with
  | zero=>omega
  | succ j=>
   cases j with
   | zero=>omega
   | succ n=>
    rw [cycleGraph_adj,finRotate_apply]
    exact Or.inr (by abel)
 have pack (K:SimpleGraph V) (f:(cycleGraph (2*k)).Copy K) (mem:∀ u,f u∈S):
   ∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆S∧∀ i,K.Adj (Z i) (Z (finRotate _ i)):=by
  refine ⟨⟨f,f.injective⟩,?_,fun i=>f.toHom.map_rel' (adj (by omega) i)⟩
  intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx; exact mem i
 rcases Z112 (cycleGraph (2*k)) G S hs with ⟨f,hf⟩|⟨f,hf⟩
 ·obtain ⟨Z,sub,ed⟩:=pack G f hf; exact ⟨Z,sub,Or.inl ed⟩
 ·obtain ⟨Z,sub,ed⟩:=pack Gᶜ f hf; exact ⟨Z,sub,Or.inr ed⟩
set_option maxHeartbeats 1600000 in
lemma cycleLower (k:ℕ) (hk:2≤ k):
  3*k-1≤ rnum (cycleGraph (2*k)) (cycleGraph (2*k)):=by
 classical
 let N:=3*k-2
 obtain ⟨B,_,bc⟩:=Finset.exists_subset_card_eq (s:=(Finset.univ:Finset (Fin N))) (n:=k-1)
  (by simp [N]; omega)
 let G:SimpleGraph (Fin N):=⟨fun i j=>i≠j∧(i∈B↔ j∈B),
  ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h=>h.1 rfl⟩⟩
 let C:=cycleGraph (2*k)
 by_contra! small
 have hm:=forces_mono C C (show rnum C C≤ N by dsimp [N,C]; omega)
  (forces_at_rnum C) G
 rcases hm with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
 ·have same (v w:Fin (2*k)) (P:C.Walk v w):f v∈B↔ f w∈B:=by
   induction P with
   | nil=>rfl
   | cons edge P ih=>exact (f.toHom.map_rel' edge).2.trans ih
  let e:Fin (2*k) ↪ Fin N:=⟨f,f.injective⟩
  let u:Fin (2*k):=⟨0,by omega⟩
  have hh (i:Fin (2*k)):f i∈B↔ f u∈B:=
   (cycleGraph_preconnected i u).elim (same i u)
  have hc:=Finset.card_compl_add_card B
  simp only [Fintype.card_fin] at hc
  by_cases mem:f u∈B
  ·have sub:Finset.univ.map e⊆B:=by
    intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; exact (hh i).mpr mem
   have h:=Finset.card_le_card sub; simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h; omega
  ·have sub:Finset.univ.map e⊆Bᶜ:=by
    intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_compl.mpr (fun h=>mem ((hh i).mp h))
   have h:=Finset.card_le_card sub; simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
   dsimp only [N] at hc; omega
 ·let a (i:Fin k):Fin (2*k):=⟨2*i.val,by omega⟩
  let b (i:Fin k):Fin (2*k):=⟨2*i.val+1,by omega⟩
  have ed (i:Fin k):C.Adj (a i) (b i):=pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
  have hit (i:Fin k):f (a i)∈B∨f (b i)∈B:=by
   by_contra! neither
   have e:=f.toHom.map_rel' (ed i)
   exact e.2 ⟨e.ne,iff_of_false neither.1 neither.2⟩
  let g (i:Fin k):=if f (a i)∈B then a i else b i
  have mem (i):f (g i)∈B:=by
   by_cases h:f (a i)∈B
   ·simpa only [g,if_pos h] using h
   ·simpa only [g,if_neg h] using (hit i).resolve_left h
  let e:Fin k ↪ ↥B:=⟨fun i=>⟨_,mem i⟩,by
   intro i j h; have eq:=congrArg Fin.val (f.injective (congrArg Subtype.val h))
   change (g i).val=(g j).val at eq
   dsimp only [g] at eq; split at eq <;> split at eq <;> apply Fin.ext <;> dsimp [a,b] at eq <;> omega⟩
  have c:=Fintype.card_le_of_embedding e
  simp only [Fintype.card_fin,Fintype.card_coe] at c; omega
lemma armRecurrence (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n) (hmp:m < p):
  let T:=Link p n m
  let U:=Link (p-1) (n+2) m
  let C:=cycleGraph (2*(p-1))
  rnum T T≤
   max (rnum U U) (n+2*m+3+rnum C C):=by
 classical
 let T:=Link p n m
 let U:=Link (p-1) (n+2) m
 let C:=cycleGraph (2*(p-1))
 let b:=rnum C C
 let N:=max (rnum U U) (n+2*m+3+b)
 change rnum T T≤ N
 have low:3*(p-1)-1≤ b:=cycleLower (p-1) (by omega)
 have cn:n+2*m+3+b≤ N:=le_max_right _ _
 have sn:rnum U U≤ N:=le_max_left _ _
 apply Nat.sInf_le
 refine ⟨by omega,?_⟩
 intro G
 have ub:max (2*(n+2)+2*(p-1)-1) (n+2+2*m+3*(p-1)-1)≤ rnum U U:=
  lowerBound (p-1) (n+2) m (by omega) (by omega)
 have step (K:SimpleGraph (Fin N)) (short:U.IsContained K):T.IsContained K∨T.IsContained Kᶜ:=by
  apply extendShorter K p n m hp hm hmn hmp
   (Or.inr (by rw [Fintype.card_fin]; omega))
   (by rw [Fintype.card_fin]; omega) short
  intro S hS
  apply Z113 K (p-1) (by omega) S
  rw [Fintype.card_fin] at hS
  change b≤ S.card; omega
 rcases forces_mono U U sn (forces_at_rnum U) G with h|h
 ·exact step G h
 ·simpa using (step Gᶜ h).symm
set_option maxHeartbeats 1600000 in
lemma Z116 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hm:3≤ m) (hmn:m≤ n) (hn:n < p)
  (hN:n+2*m+3*p-1≤ Fintype.card V) (P:Fin (2*(p-1)) ↪ V) (A Y H:Finset V)
  (x z:V) (ha:A.card=n+1) (hy:Y.card=m) (hdis:Disjoint A Y)
  (hAdj:∀ a∈A,G.Adj x a) (zAdj:∀ y∈Y,G.Adj z y)
  (hed:∀ i j:Fin (2*(p-1)),i.val+1=j.val→ G.Adj (P i) (P j))
  (h0:P ⟨0,by omega⟩=x) (h1:P ⟨2*(p-1)-1,by omega⟩=z) (hsep:∀ i,P i∉A∧P i∉Y)
  (hH:H⊆Aᶜ) (hbad:(Aᶜ \ H).card≤ p-1)
  (join:∀ a∈A,∀ v∈H,Gᶜ.Adj a v):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 by_cases red:(Link p n m).IsContained G
 ·exact Or.inl red
 have hW:=Finset.card_compl_add_card A
 have hCard:=Finset.card_sdiff_of_subset hH
 have hsize:2*p+2*m-1≤ H.card:=by omega
 by_cases hasEdge:∃ a∈H,∃ b∈H,Gᶜ.Adj a b
 ·obtain ⟨D,hD,hd,Z,hZ,sep,hit⟩:=Z101 G p n m (by omega) hN
   P A Y x z ha hy hdis hAdj zAdj hed h0 h1 hsep red
  obtain ⟨F,hF,nd,flen,ends,pool⟩:=pairedForest
   Gᶜ p n m hm hmn hn Aᶜ H D hH hD hbad hd Z (fun i=>Finset.mem_compl.mpr (hZ i)) sep hit hasEdge
  exact Or.inr (pureForest Gᶜ p n m hn A Aᶜ H ha.ge hH
   disjoint_compl_right (by omega) join F (by omega) nd flen pool ends)
 ·have clique:G.IsClique (H:Set V):=by
   intro u hu v hv uv
   by_contra e
   exact hasEdge ⟨u,hu,v,hv,uv,e⟩
  obtain ⟨a,ha'⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
  have haH:a∉H:=fun e=>Finset.mem_compl.mp (hH e) ha'
  have hc:Gᶜᶜ.IsClique (H:Set V):=by rw [compl_compl]; exact clique
  have rev:=Z104 Gᶜ p n m (by omega) hN H
   (by omega) (by omega) (by have hle:=Finset.card_le_card hH; omega) hc a haH (join a ha')
  simpa using rev.symm
set_option maxHeartbeats 1600000 in
lemma Z117 {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:3≤ k) (hm:2≤ m)
  (r b:V) (A W R B:Finset V) (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W)
  (hAW:Disjoint A W) (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (hW:3*k+2*m-1≤ W.card) (hR:R⊆W) (hB:B⊆W)
  (hrc:k≤ R.card) (hbc:k≤ B.card) (rm:m≤ R.card) (bm:m≤ B.card)
  (hRdef:∀ w∈W,w∈R↔∃ a∈A,G.Adj w a)
  (hBdef:∀ w∈W,w∈B↔∃ a∈A,Gᶜ.Adj w a)
  (hcycle:∀ X:Finset V,X⊆W→ W.card≤ X.card+2*m→∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆X∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 let Ur:=W \ B
 let Ub:=W \ R
 have dis (w) (hw:w∈W) (a) (ha:a∈A):w≠a:=fun h=>Finset.disjoint_left.mp hAW ha (h ▸ hw)
 have red (w) (hw:w∈Ur) (a) (ha:a∈A):G.Adj w a:=by
  obtain ⟨hwW,hwB⟩:=Finset.mem_sdiff.mp hw
  by_contra he
  exact hwB ((hBdef w hwW).mpr ⟨a,ha,dis w hwW a ha,he⟩)
 have blue (w) (hw:w∈Ub) (a) (ha:a∈A):Gᶜ.Adj w a:=by
  obtain ⟨hwW,hwR⟩:=Finset.mem_sdiff.mp hw
  exact ⟨dis w hwW a ha,fun h=>hwR ((hRdef w hwW).mpr ⟨a,ha,h⟩)⟩
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
 have hur:Ur⊆R:=fun w hw=>(hRdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,red w hw a ha⟩
 have hub:Ub⊆B:=fun w hw=>(hBdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,blue w hw a ha⟩
 obtain ⟨F,hFR,hFc,hFp⟩:=Z95 R Ur m hur (by omega)
 obtain ⟨H,hHB,hHc,hHp⟩:=Z95 B Ub m hub (by omega)
 let X:=W \ (F∪H)
 have hX:W.card≤ X.card+2*m:=by
  have h1:=Finset.le_card_sdiff (F∪H) W
  have h2:=Finset.card_union_le F H; dsimp only [X]; omega
 obtain ⟨Z,hZ,hc⟩:=hcycle X Finset.sdiff_subset hX
 have hzr:Disjoint (Finset.univ.map Z) F:=Finset.disjoint_left.mpr fun _ h f=>(Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_left _ f)
 have hzb:Disjoint (Finset.univ.map Z) H:=Finset.disjoint_left.mpr fun _ h f=>(Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_right _ f)
 have br:B=W \ Ur:=by ext w; simp only [Ur,Finset.mem_sdiff]; exact ⟨fun h=>⟨hB h,fun z=>z.2 h⟩,fun h=>Classical.byContradiction fun z=>h.2 ⟨h.1,z⟩⟩
 have rb:R=W \ Ub:=by ext w; simp only [Ub,Finset.mem_sdiff]; exact ⟨fun h=>⟨hR h,fun z=>z.2 h⟩,fun h=>Classical.byContradiction fun z=>h.2 ⟨h.1,z⟩⟩
 have redrest:m≤(R \ Finset.univ.map Z).card:=calc
  m=F.card:=hFc.symm
  _≤_:=Finset.card_le_card (fun w hw=>Finset.mem_sdiff.mpr ⟨hFR hw,fun h=>Finset.disjoint_left.mp hzr h hw⟩)
 have bluerest:m≤(B \ Finset.univ.map Z).card:=calc
  m=H.card:=hHc.symm
  _≤_:=Finset.card_le_card (fun w hw=>Finset.mem_sdiff.mpr ⟨hHB hw,fun h=>Finset.disjoint_left.mp hzb h hw⟩)
 rcases hc with hc|hc
 ·have rev:=Z94 Gᶜ k n m (by omega) hm b r A W Ub R H
   hbA hbW hrA hrW hAW hA hb (by simpa using hr) hW Finset.sdiff_subset rb blue
   (fun v hv=>by simpa using (hRdef v (hR hv)).mp hv) (hHB.trans hB) hHc.ge
   (fun v hv=>(hBdef v (hB (hHB hv))).mp (hHB hv)) hHp Z (hZ.trans Finset.sdiff_subset) hzb hrc redrest (by simpa using hc)
  simpa only [compl_compl] using rev.symm
 ·exact Z94 G k n m (by omega) hm r b A W Ur B F
   hrA hrW hbA hbW hAW hA hr hb hW Finset.sdiff_subset br red
   (fun v hv=>(hBdef v (hB hv)).mp hv) (hFR.trans hR) hFc.ge
   (fun v hv=>(hRdef v (hR (hFR hv))).mp (hFR hv)) hFp Z (hZ.trans Finset.sdiff_subset) hzr hbc bluerest hc
set_option maxHeartbeats 1600000 in
lemma Z118 {V:Type*} [DecidableEq V] (k:ℕ) (hk:3≤ k) (U:Finset V)
  (Z:Fin (2*k) ↪ V) (hexc:(Finset.univ.map Z \ U).card≤ k-2):
  ∃ T:Finset (Fin (2*k)),T.card=k∧(∀ i∈T,Z (finRotate _ i)∈U)∧
   ∃ i∈T,∃ j∈T,i≠j∧finRotate _ i∉T∧finRotate _ j∉T:=by
 classical
 let R:=finRotate (2*k)
 let J:=Finset.univ.filter (fun i:Fin (2*k)=>Z (R i)∈U)
 let K:=(Finset.univ:Finset (Fin (2*k))) \ J
 have hc:K.card≤ k-2:=by
  let f:=R.toEmbedding.trans Z
  have hsub:K.map f⊆(Finset.univ.map Z \ U):=by
   intro x hx; obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨R i,Finset.mem_univ _,rfl⟩,?_⟩
   exact fun hh=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hh:=Finset.card_le_card hsub
  simp only [Finset.card_map] at hh; omega
 have hcJ:k+2≤ J.card:=by
  have hh:=Finset.le_card_sdiff J (Finset.univ:Finset (Fin (2*k)))
  simp only [Finset.card_univ,Fintype.card_fin] at hh; dsimp [K] at hc; omega
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0 < J.card by omega)
 let D:=({i,R i,R.symm i}:Finset _)
 have hD:D.card≤3:=by
  have hh:=Finset.card_insert_le i ({R i,R.symm i}:Finset _)
  have hp:({R i,R.symm i}:Finset _).card≤2:=Finset.card_le_two
  dsimp [D]; omega
 obtain ⟨j,hj,hjd⟩:=Finset.exists_mem_notMem_of_card_lt_card (show D.card < J.card by omega)
 have hij:i≠j:=fun he=>hjd (by simp [D,he])
 have hjr:j≠R i:=fun he=>hjd (by simp [D,he])
 have hir:i≠R j:=by
  intro he; apply hjd
  have hh:j=R.symm i:=R.eq_symm_apply.mpr he.symm
  simp [D,hh]
 have hfix (q:Fin (2*k)):q≠R q:=by
  intro he
  have hh:=congrArg Fin.val he
  change q.val=(finRotate _ q).val at hh
  rw [Z28 (by omega)] at hh; split at hh <;> omega
 let L:=J \ {R i,R j}
 have hL:k≤ L.card:=by
  have hh:=Finset.le_card_sdiff ({R i,R j}:Finset _) J
  have hp:({R i,R j}:Finset _).card≤2:=Finset.card_le_two
  dsimp [L]; omega
 have hSL:({i,j}:Finset _)⊆L:=by
  intro q hq; rcases Finset.mem_insert.mp hq with hqi|hq
  ·subst q; exact Finset.mem_sdiff.mpr ⟨hi,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hfix i,hir⟩⟩
  ·have hqj:=Finset.mem_singleton.mp hq; subst q
   exact Finset.mem_sdiff.mpr ⟨hj,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hjr,hfix j⟩⟩
 obtain ⟨T,hST,hTL,hTc⟩:=Finset.exists_subsuperset_card_eq hSL (le_trans Finset.card_le_two (by omega:2≤ k)) hL
 exact ⟨T,hTc,fun q hq=>(Finset.mem_filter.mp (Finset.sdiff_subset (hTL hq))).2,
  i,hST (by simp),j,hST (by simp),hij,fun h=>(Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_self _ _),
  fun h=>(Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
set_option maxHeartbeats 1600000 in
lemma Z119 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (k n m:ℕ) (hk:2≤ k)
  (A W U S D:Finset V) (hAW:Disjoint A W) (hA:n+1≤ A.card) (hU:U⊆W)
  (hUc:m+k+2≤ U.card) (hUA:∀ u∈U,∀ a∈A,G.Adj u a)
  (hS:S⊆W) (hD:D⊆W) (hSc:S.card=k) (hDc:k-1≤ D.card)
  (hdis:Disjoint S D) (hpure:Disjoint S U∨Disjoint D U)
  (u v x y:V) (hu:u∈U) (hv:v∈U) (huv:u≠v)
  (hus:u∉S) (hvs:v∉S) (hud:u∉D) (hvd:v∉D)
  (hx:x∈S) (hy:y∈S) (hxy:x≠y) (hux:G.Adj u x) (hyv:G.Adj y v)
  (hcut:∀ s∈S,∀ z∈D,G.Adj s z):
  (Link (k+1) n m).IsContained G:=by
 classical
 have hty:Fintype.card ↥S=k:=by simpa using hSc
 obtain ⟨e,he0,he1⟩:=Z40 hty (⟨0,by omega⟩:Fin k) ⟨k-1,by omega⟩
  (fun h=>by have hh:=congrArg Fin.val h; dsimp at hh; omega)
  (⟨x,hx⟩:↥S) ⟨y,hy⟩ (fun h=>hxy (congrArg Subtype.val h))
 let J:=e.toEmbedding.trans (Function.Embedding.subtype _)
 have hJ (i):J i∈S:=(e i).property
 obtain ⟨K,hK⟩:=Z19 D (k-1) hDc
 let T:=Finset.univ.map K
 have hT (i):K i∈T:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 have hTD:T⊆D:=by intro z hz; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hz; exact hK i
 let F:=((U \ S) \ T) \ {u,v}
 have hF:F⊆U:=Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
 have hc:m≤ F.card:=by
  have h1:=Finset.le_card_sdiff S U
  have h2:=Finset.le_card_sdiff T (U \ S)
  have h3:=Finset.le_card_sdiff ({u,v}:Finset V) ((U \ S) \ T)
  have hpair:({u,v}:Finset V).card≤2:=Finset.card_le_two
  have hcnt:T.card=k-1:=by simp [T]
  change m≤((((U \ S) \ T) \ {u,v}):Finset V).card
  rcases hpure with hh|hh
  ·have eq1:U \ S=U:=Finset.sdiff_eq_self_of_disjoint hh.symm
   rw [eq1] at h2 h3 ⊢; omega
  ·have dis:Disjoint (U \ S) T:=hh.symm.mono Finset.sdiff_subset hTD
   have eq2:=Finset.sdiff_eq_self_of_disjoint dis
   rw [eq2] at h3 ⊢; omega
 apply Z52 G k n m hk A W U hAW hA hU hUA J K u v hu hv huv
  (fun i=>hS (hJ i)) (fun i=>hD (hK i))
  (fun i j h=>Finset.disjoint_left.mp hdis (hJ i) (h ▸ hK j))
  (fun i=>⟨fun he=>hus (he ▸ hJ i),fun he=>hvs (he ▸ hJ i)⟩)
  (fun i=>⟨fun he=>hud (he ▸ hK i),fun he=>hvd (he ▸ hK i)⟩)
  (fun i j=>hcut _ (hJ i) _ (hK j))
  (by change G.Adj u (e _).val; rw [he0]; exact hux)
  (by change G.Adj (e _).val v; rw [he1]; exact hyv) F hF hc
 ·exact fun h=>(Finset.mem_sdiff.mp h).2 (by simp)
 ·exact fun h=>(Finset.mem_sdiff.mp h).2 (by simp)
 ·exact fun i h=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 (hJ i)
 ·exact fun i h=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (hT i)
set_option maxHeartbeats 1600000 in
lemma Z120 {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:3≤ k) (hm:1≤ m)
  (r b:V) (A W U:Finset V) (hAW:Disjoint A W)
  (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W)
  (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (hW:3*k+2*m-1≤ W.card) (hU:U⊆W) (hUc:m+k+2≤ U.card)
  (hUr:∀ u∈U,∀ a∈A,G.Adj u a)
  (hUb:∀ z∈W,z∉U→∃ a∈A,Gᶜ.Adj z a)
  (Z:Fin (2*k) ↪ V) (hZ:Finset.univ.map Z⊆W)
  (hcyc:∀ i,G.Adj (Z i) (Z (finRotate _ i)))
  (hexc:(Finset.univ.map Z \ U).card≤ k-2)
  (hrest:k≤((W \ U) \ Finset.univ.map Z).card):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 by_contra hneg
 have hav:=not_or.mp hneg
 let C:=Finset.univ.map Z
 let B:=(W \ U) \ C
 let D:=W \ C
 have hC:C.card=2*k:=by simp [C]
 have hBW:B⊆W:=Finset.sdiff_subset.trans Finset.sdiff_subset
 have hBU:Disjoint B U:=Finset.disjoint_left.mpr fun _ h h'=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h'
 have hZm (i):Z i∈C:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
 obtain ⟨I,hIc,hpure,i,hi,j,hj,hij,hi',hj'⟩:=Z118 k hk U Z hexc
 let S:=I.map Z
 have hSC:S⊆C:=Finset.map_subset_map.mpr (Finset.subset_univ _)
 have hSc:S.card=k:=by simp [S,hIc]
 have hSD:Disjoint S D:=Finset.disjoint_sdiff.mono_left hSC
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
 have hcap (x) (hx:x∈S):(D.filter (fun v=>¬Gᶜ.Adj x v)).card≤ m-1:=by
  obtain ⟨t,ht,rfl⟩:=Finset.mem_map.mp hx
  apply Z54 G Gᶜ (Z t) D (fun h=>(Finset.mem_sdiff.mp h).2 (hZm t))
   (fun z hn=>by simp [SimpleGraph.compl_adj,hn])
  by_contra! hlarge
  obtain ⟨P,hP,hpath,hfirst,hlast⟩:=Z31 G (2*k) (by omega) Z hcyc t
  have hPC (z):P z∈C:=by obtain ⟨j,hj⟩:=hP z; exact hj ▸ hZm j
  apply hav.1
  apply Z27 G k n m (by omega) A W r a hrA hrW ha hAW hA hr P (fun z=>hZ (hPC z)) hpath
   (by rw [hfirst]; exact (hUr _ (hpure t ht) a ha).symm) D Finset.sdiff_subset
   (fun z h=>(Finset.mem_sdiff.mp h).2 (hPC z))
  rw [hlast]; exact hlarge
 have hDc:k+2*m-1≤ D.card:=by
  have hh:=Finset.le_card_sdiff C W; dsimp [D]; omega
 have hno:=pureSide Gᶜ k n m (by omega) hm b A W S D
  hbA hbW hAW hA hb (hSC.trans hZ) Finset.sdiff_subset hSD hSc hDc hcap hav.2
 have hcut (v) (hv:v∈S) (w) (hw:w∈B):G.Adj v w:=by
  have hwd:w∈D:=Finset.mem_sdiff.mpr ⟨hBW hw,(Finset.mem_sdiff.mp hw).2⟩
  obtain ⟨a,ha,hwa⟩:=hUb w (hBW hw) ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2)
  by_contra hh
  exact hno v hv w hwd ⟨fun he=>Finset.disjoint_left.mp hSD hv (he ▸ hwd),hh⟩ a ha hwa
 let u:=Z (finRotate (2*k) i)
 let v:=Z (finRotate (2*k) j)
 have hu:=hpure i hi
 have hv:=hpure j hj
 have hus:u∉S:=by
  intro h; obtain ⟨q,hq,he⟩:=Finset.mem_map.mp h
  exact hi' (Z.injective he ▸ hq)
 have hvs:v∉S:=by
  intro h; obtain ⟨q,hq,he⟩:=Finset.mem_map.mp h
  exact hj' (Z.injective he ▸ hq)
 apply hav.1
 exact Z119 G k n m (by omega) A W U S B hAW hA hU hUc hUr (hSC.trans hZ) hBW hSc
  (Nat.le_trans (Nat.sub_le k 1) hrest) (Finset.disjoint_sdiff.mono_left hSC) (Or.inr hBU)
  u v (Z i) (Z j) hu hv (fun h=>hij ((finRotate _).injective (Z.injective h)))
  hus hvs (fun h=>Finset.disjoint_left.mp hBU h hu) (fun h=>Finset.disjoint_left.mp hBU h hv)
  (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  (fun h=>hij (Z.injective h)) (hcyc i).symm (hcyc j) hcut
set_option maxHeartbeats 1600000 in
lemma Z121 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:3≤ k) (hm:2≤ m) (r b:V) (A W B:Finset V)
  (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W) (aw:Disjoint A W)
  (ac:n+1≤ A.card) (red:∀ a∈A,G.Adj r a) (blue:∀ a∈A,Gᶜ.Adj b a)
  (wc:3*k+2*m-1≤ W.card) (bw:B⊆W) (kb:k≤ B.card) (bm:B.card < m)
  (support:∀ w∈W,w∈B↔∃ a∈A,Gᶜ.Adj w a)
  (cycle:∀ X:Finset V,X⊆W→ W.card≤ X.card+2*m→∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆X∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 let U:=W \ B
 have uc:U.card=W.card-B.card:=Finset.card_sdiff_of_subset bw
 have bwu:B=W \ U:=by
  ext w
  simp only [U,Finset.mem_sdiff]
  exact ⟨fun h=>⟨bw h,fun c=>c.2 h⟩,fun h=>Classical.byContradiction fun hn=>h.2 ⟨h.1,hn⟩⟩
 have pure (w) (hu:w∈U) (a) (ha:a∈A):G.Adj w a:=by
  have ⟨hw,miss⟩:=Finset.mem_sdiff.mp hu
  by_contra h
  exact miss ((support w hw).mpr ⟨a,ha,fun eq=>Finset.disjoint_left.mp aw ha (eq ▸ hw),h⟩)
 have su (w) (hw:w∈W) (neg:w∉U):=(support w hw).mp (bwu ▸ Finset.mem_sdiff.mpr ⟨hw,neg⟩:w∈B)
 obtain ⟨F,fu,fc⟩:=Finset.exists_subset_card_eq (s:=U) (n:=m) (by omega)
 let X:=U \ F
 have xc:X.card=U.card-m:=by rw [show X=U \ F from rfl,Finset.card_sdiff_of_subset fu,fc]
 obtain ⟨Z,zin,col⟩:=cycle X (Finset.sdiff_subset.trans (show U⊆W from Finset.sdiff_subset)) (by omega)
 let C:=Finset.univ.map Z
 have cz:C⊆U:=zin.trans Finset.sdiff_subset
 have cw:C⊆W:=cz.trans Finset.sdiff_subset
 have rest:k≤(B \ C).card:=by
  have e:B \ C=B:=Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (fun w wb wc'=>
   (Finset.mem_sdiff.mp (cz wc')).2 wb))
  rwa [e]
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<A.card by omega)
 rcases col with c|c
 ·exact Z120 G k n m hk (by omega) r b A W U aw hrA hrW hbA hbW ac red blue wc
   Finset.sdiff_subset (by omega) pure su Z cw c (by rw [Finset.sdiff_eq_empty_iff_subset.mpr cz];simp)
   (by rwa [←bwu])
 ·exact reservedCycle G k n m (by omega) (by omega) r b A W U B F
   hrA hrW hbA hbW aw ac red blue wc Finset.sdiff_subset bwu pure (fun w h=>(support w (bw h)).mp h)
   (fu.trans Finset.sdiff_subset) fc.ge (fun w h=>⟨a,ha,pure w (fu h) a ha⟩) (Or.inr fu) Z cw
   (Finset.disjoint_left.mpr fun w hw wf=>(Finset.mem_sdiff.mp (zin hw)).2 wf) (Or.inr rest) c
lemma Z122 {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:3≤ k) (hm:2≤ m)
  (r b:V) (A W R B:Finset V) (hrA:r∉A) (hrW:r∉W) (hbA:b∉A) (hbW:b∉W)
  (hAW:Disjoint A W) (hA:n+1≤ A.card) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (hW:3*k+2*m-1≤ W.card) (hR:R⊆W) (hB:B⊆W)
  (hrc:k≤ R.card) (hbc:k≤ B.card)
  (hRdef:∀ w∈W,w∈R↔∃ a∈A,G.Adj w a)
  (hBdef:∀ w∈W,w∈B↔∃ a∈A,Gᶜ.Adj w a)
  (hcycle:∀ X:Finset V,X⊆W→ W.card≤ X.card+2*m→∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆X∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 by_cases bm:m≤ B.card
 ·by_cases rm:m≤ R.card
  ·exact Z117 G k n m hk hm r b A W R B hrA hrW hbA hbW hAW hA hr hb hW hR hB hrc hbc rm bm hRdef hBdef hcycle
  ·have h:=Z121 Gᶜ k n m hk hm b r A W R hbA hbW hrA hrW hAW hA hb (by simpa using hr)
    hW hR hrc (by omega) (by simpa only [compl_compl] using hRdef) (by simpa only [compl_compl,or_comm] using hcycle)
   simpa only [compl_compl] using h.symm
 ·exact Z121 G k n m hk hm r b A W B hrA hrW hbA hbW hAW hA hr hb hW hB hbc (by omega) hBdef hcycle
set_option maxHeartbeats 1600000 in
lemma Z123 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  [DecidableRel G.Adj] (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n) (arms:3≤ m∨p-1≤ n)
  (room:n < p∨2*n+2*p≤ Fintype.card V)
  (hN:n+2*m+3*p-1≤ Fintype.card V) (P:Fin (2*(p-1)) ↪ V) (A Y:Finset V)
  (u z b:V) (ha:A.card=n+1) (hy:Y.card=m) (hdis:Disjoint A Y)
  (hAdj:∀ a∈A,G.Adj u a) (zAdj:∀ y∈Y,G.Adj z y)
  (hed:∀ i j:Fin (2*(p-1)),i.val+1=j.val→ G.Adj (P i) (P j))
  (h0:P ⟨0,by omega⟩=u) (h1:P ⟨2*(p-1)-1,by omega⟩=z) (hsep:∀ i,P i∉A∧P i∉Y)
  (hba:b∉A) (hbu:b≠u) (hb:∀ a∈A,Gᶜ.Adj b a)
  (D:Finset V) (hd:p-1≤ D.card) (outside:∀ d∈D,d∉A∧d≠u∧d≠b∧∃ a∈A,Gᶜ.Adj d a)
  (cycle:∀ S:Finset V,Fintype.card V≤ S.card+2*m+n+3→∃ Z:Fin (2*(p-1)) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 let W:=(Aᶜ.erase u).erase b
 let R:=W.filter (fun w=>∃ a∈A,G.Adj w a)
 let B:=W.filter (fun w=>∃ a∈A,Gᶜ.Adj w a)
 have hu:u∉A:=h0 ▸ (hsep _).1
 have hw (w):w∈W↔ w≠b∧w≠u∧w∉A:=by simp [W,and_assoc]
 have hwc:W.card+n+3=Fintype.card V:=by
  have c:=Finset.card_compl_add_card A
  dsimp only [W]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbu,Finset.mem_compl.mpr hba⟩),
   Finset.card_erase_of_mem (Finset.mem_compl.mpr hu)]
  omega
 have sb:D⊆B:=by
  intro d h
  obtain ⟨ha,hu,hb,e⟩:=outside d h
  exact Finset.mem_filter.mpr ⟨(hw d).mpr ⟨hb,hu,ha⟩,e⟩
 by_cases hR:p-1≤ R.card
 ·have hup:(p-1)+1=p:=by omega
  have both:=Z122 G (p-1) n m (by omega) (by omega)
   u b A W R B hu (fun h=>(hw u).mp h |>.2.1 rfl) hba (fun h=>((hw b).mp h).1 rfl)
   (Finset.disjoint_left.mpr fun a h h'=>((hw a).mp h').2.2 h) ha.ge hAdj hb (by omega)
   (Finset.filter_subset ..) (Finset.filter_subset ..) hR (hd.trans (Finset.card_le_card sb))
   (fun w h=>by simp [R,h]) (fun w h=>by simp [B,h]) (fun S _ h=>cycle S (by omega))
  rwa [hup] at both
 ·let H:=Aᶜ \ insert u R
  have bad:Aᶜ \ H⊆insert u R:=by
   intro w h
   obtain ⟨ha,hH⟩:=Finset.mem_sdiff.mp h
   by_contra hn
   exact hH (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
  have bound:=Finset.card_le_card bad
  have plus:=Finset.card_insert_le u R
  have join (a) (ham:a∈A) (v) (hv:v∈H):Gᶜ.Adj a v:=by
   obtain ⟨hvA,notR⟩:=Finset.mem_sdiff.mp hv
   have off:=Finset.mem_compl.mp hvA
   by_cases vb:v=b
   ·subst v; exact (hb a ham).symm
   have vu:v≠u:=fun e=>notR (Finset.mem_insert.mpr (Or.inl e))
   refine ⟨fun e=>off (e ▸ ham),fun e=>?_⟩
   exact notR (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hw v).mpr ⟨vb,vu,off⟩,a,ham,e.symm⟩))
  by_cases small:3≤ m∧n < p
  ·exact Z116 G p n m small.1 hmn small.2 hN P A Y H u z ha hy hdis
    hAdj zAdj hed h0 h1 hsep Finset.sdiff_subset (by omega) join
  ·have card:2*n+2*p≤ Fintype.card V:=by omega
   have sh:H⊆Aᶜ:=Finset.sdiff_subset
   have ch:=Finset.card_compl_add_card A
   have dh:=Finset.card_sdiff_of_subset sh
   have le:=Finset.card_le_card sh
   have rev:=Z106 Gᶜ p n m (by omega) (by omega) (by omega)
    hN A H ha (disjoint_compl_right.mono_right sh) join (by omega) (by omega) (by omega)
   simpa using rev.symm
set_option maxHeartbeats 1600000 in
lemma Z124 {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n) (arms:3≤ m∨p-1≤ n)
  (room:n < p∨2*n+2*p≤ Fintype.card V)
  (hN:n+2*m+3*p-1≤ Fintype.card V)
  (short:(Link (p-1) (n+2) m).IsContained G)
  (cycle:∀ S:Finset V,Fintype.card V≤ S.card+2*m+n+3→∃ Z:Fin (2*(p-1)) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i))))):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 by_cases red:(Link p n m).IsContained G
 ·exact Or.inl red
 obtain ⟨f⟩:=short
 let P:Fin (2*(p-1)) ↪ V:=⟨fun i=>f (.inl i),fun _ _ e=>Sum.inl.inj (f.injective e)⟩
 let L:Fin (n+2) ↪ V:=⟨fun i=>f (.inr (.inl i)),fun _ _ e=>Sum.inl.inj (Sum.inr.inj (f.injective e))⟩
 let M:Fin m ↪ V:=⟨fun i=>f (.inr (.inr i)),fun _ _ e=>Sum.inr.inj (Sum.inr.inj (f.injective e))⟩
 let X:=Finset.univ.map L
 let Y:=Finset.univ.map M
 have xCard:X.card=n+2:=by simp [X]
 have yCard:Y.card=m:=by simp [Y]
 have hxy:Disjoint X Y:=by
  apply Finset.disjoint_left.mpr
  rintro _ hx hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  obtain ⟨j,_,h⟩:=Finset.mem_map.mp hy
  cases Sum.inr.inj (f.injective h)
 have sep i:P i∉X∧P i∉Y:=by
  constructor <;> intro h <;> obtain ⟨j,_,e⟩:=Finset.mem_map.mp h <;> cases f.injective e
 have path (i j) (e:i.val+1=j.val):G.Adj (P i) (P j):=f.toHom.map_rel' (Z109 i j e)
 let spine:=List.ofFn P
 have len:spine.length=2*(p-1):=List.length_ofFn
 obtain ⟨u,v,T,seq⟩:∃ u v T,spine=u::v::T:=by
  cases eq:spine with
  | nil=>rw [eq] at len; simp at len; omega
  | cons u T=>
   cases T with
   | nil=>rw [eq] at len; simp at len; omega
   | cons v T=>exact ⟨_,_,_,rfl⟩
 have listLen:(u::v::T).length=2*(p-1):=seq ▸ len
 have listNo:(u::v::T).Nodup:=seq ▸ List.nodup_ofFn_ofInjective P.injective
 have listPath:(u::v::T).IsChain G.Adj:=seq ▸ List.isChain_ofFn.mpr (fun i hi=>path _ _ rfl)
 have ne:List.ofFn P≠[]:=by change spine≠[]; rw [seq]; simp
 have h0:P ⟨0,by omega⟩=u:=by
  rw [← List.head_ofFn ne]
  change spine.head _=u; simp [seq]
 let z:=P ⟨2*(p-1)-1,by omega⟩
 have hz:(v::T).getLast?=some z:=by
  have h:(List.ofFn P).getLast?=some z:=by
   rw [List.getLast?_eq_getLast_of_ne_nil ne,List.getLast_ofFn]
  change spine.getLast?=_ at h
  simpa only [seq,List.getLast?_cons_cons] using h
 have mem (w):w∈u::v::T↔∃ i,P i=w:=by rw [←seq]; simp [spine,List.mem_ofFn,Set.mem_range]
 have leaf (x) (hx:x∈X):x∉u::v::T∧G.Adj u x:=by
  constructor
  ·rintro h; obtain ⟨i,rfl⟩:=(mem _).mp h; exact (sep i).1 hx
  ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   rw [←h0]; exact f.toHom.map_rel' (Z108 _ i rfl)
 have tip (y) (hy:y∈Y):y∉u::v::T∧G.Adj z y:=by
  constructor
  ·rintro h; obtain ⟨i,rfl⟩:=(mem _).mp h; exact (sep i).2 hy
  ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hy
   exact f.toHom.map_rel' (Z110 ⟨2*(p-1)-1,by omega⟩ i (by dsimp; omega))
 obtain ⟨A,sub,size,b,hba,hbu,hloc,hb,out⟩:=anchors
  G p n m (by omega) u v z T X Y listLen listNo listPath hz xCard yCard hxy leaf tip red
 let Q:=Finset.univ.map P
 let D:=(Q∪(X∪Y))ᶜ
 have qc:Q.card=2*(p-1):=by simp [Q]
 have dc:p-1≤ D.card:=by
  have h:=Finset.card_compl_add_card (Q∪(X∪Y))
  have h1:=Finset.card_union_le Q (X∪Y)
  have h2:=Finset.card_union_le X Y; dsimp only [D]; omega
 apply Z123 G p n m hp hm hmn arms room hN P A Y u z b size yCard (hxy.mono_left sub)
  (fun a h=>(leaf a (sub h)).2) (fun y h=>(tip y h).2) path h0 rfl
  (fun i=>⟨fun h=>(sep i).1 (sub h),(sep i).2⟩) hba hbu hb D dc _ cycle
 intro d hd
 have off:=Finset.mem_compl.mp hd
 have dx:d∉X:=fun h=>off (Finset.mem_union_right _ (Finset.mem_union_left _ h))
 have dy:d∉Y:=fun h=>off (Finset.mem_union_right _ (Finset.mem_union_right _ h))
 have dp:d∉u::v::T:=by
  intro h; obtain ⟨i,rfl⟩:=(mem d).mp h
  exact off (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
 refine ⟨fun h=>dx (sub h),fun e=>dp (e ▸ by simp),?_,out d dp dx dy⟩
 rintro rfl
 rcases hloc with rfl|h
 ·exact dp (by simp)
 ·exact dx h
lemma Z125 (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n) (arms:3≤ m∨p-1≤ n):
  let T:=Link p n m
  let U:=Link (p-1) (n+2) m
  let C:=cycleGraph (2*(p-1))
  rnum T T≤
   max (rnum U U) (n+2*m+3+rnum C C):=by
 classical
 let T:=Link p n m
 let U:=Link (p-1) (n+2) m
 let C:=cycleGraph (2*(p-1))
 let b:=rnum C C
 let N:=max (rnum U U) (n+2*m+3+b)
 change rnum T T≤ N
 have low:3*(p-1)-1≤ b:=cycleLower (p-1) (by omega)
 have cn:n+2*m+3+b≤ N:=le_max_right _ _
 have sn:rnum U U≤ N:=le_max_left _ _
 apply Nat.sInf_le
 refine ⟨by omega,?_⟩
 intro G
 have ub:max (2*(n+2)+2*(p-1)-1) (n+2+2*m+3*(p-1)-1)≤ rnum U U:=
  lowerBound (p-1) (n+2) m (by omega) (by omega)
 have step (K:SimpleGraph (Fin N)) (short:U.IsContained K):T.IsContained K∨T.IsContained Kᶜ:=by
  apply Z124 K p n m hp hm hmn arms
   (Or.inr (by rw [Fintype.card_fin]; omega))
   (by rw [Fintype.card_fin]; omega) short
  intro S hS
  apply Z113 K (p-1) (by omega) S
  rw [Fintype.card_fin] at hS
  change b≤ S.card; omega
 rcases forces_mono U U sn (forces_at_rnum U) G with h|h
 ·exact step G h
 ·simpa using (step Gᶜ h).symm

-- 缩短连接路径
theorem shorten (p n m:ℕ) (hp:4≤ p) (hm:2≤ m) (hmn:m≤ n):
  let T:=Link p n m
  let U:=Link (p-1) (n+2) m
  let C:=cycleGraph (2*(p-1))
  rnum T T≤
   max (rnum U U) (n+2*m+3+rnum C C):=by
 by_cases covered:3≤ m∨p-1≤ n
 ·exact Z125 p n m hp hm hmn covered
 ·exact armRecurrence p n m hp hm hmn (by omega)
def Z127 (N a b:ℕ):ℕ:=
 if a≤ b then b-a else N-a+b
def Z128 {V:Type*} (r:V→ℕ) (N:ℕ) (s:Bool) (u v:V):ℕ:=
 if s then Z127 N (r u) (r v) else Z127 N (r v) (r u)
lemma Z129 {V:Type*} {r:V→ℕ} {B:Finset V} {N:ℕ}
  (bound:∀ x∈B,r x < N) (inj:Set.InjOn r (B:Set V))
  (s:Bool) {u v w:V} (hu:u∈B) (hv:v∈B) (hw:w∈B)
  (e:Z128 r N s u v=Z128 r N s u w):v=w:=by
 apply inj hv hw
 have bu:=bound u hu
 have bv:=bound v hv
 have bw:=bound w hw
 cases s <;> simp only [Z128,Bool.false_eq_true,if_false,if_true,Z127] at e <;>
  split_ifs at e <;> omega
def Z130 {V:Type*} (G:SimpleGraph V) (B:Finset V) (r:V→ℕ)
  (c:ℕ) (s:Bool) (u v:V):Prop:=
 ∃ L:List V,L.length=c∧(u::v::L).Nodup∧(u::v::L).IsChain G.Adj∧
  (∀ w∈u::v::L,w∈B)∧
  ∀ w∈v::L,Z128 r B.card s u v≤ Z128 r B.card s u w
lemma Z131 {V:Type*} {G:SimpleGraph V} {B:Finset V} {r:V→ℕ}
  {c s u v} (h:Z130 G B r c s u v):G.Adj u v:=by
 obtain ⟨L,_,_,ch,_,_⟩:=h
 exact (List.isChain_cons_cons.mp ch).1
lemma Z132 {V:Type*} (B:Finset V) (f:V→ℕ) (j:ℕ)
  (h:B.card*j < ∑ u∈B,f u):∃ u∈B,j < f u:=by
 by_contra! none
 have le:=Finset.sum_le_sum none
 simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at le
 omega
set_option maxHeartbeats 1600000 in
lemma Z133 {V:Type*} {r:V→ℕ} {B:Finset V} {N:ℕ}
  (bound:∀ x∈B,r x < N) (s:Bool) {u x w:V} (hu:u∈B) (hx:x∈B) (hw:w∈B)
  (lt:Z128 r N s u x < Z128 r N s u w):
  Z128 r N (!s) x u≤ Z128 r N (!s) x w:=by
 have bu:=bound u hu
 have bx:=bound x hx
 have bw:=bound w hw
 cases s <;> simp [Z128,Z127] at lt ⊢ <;> split_ifs at * <;> omega
lemma Z134 {V:Type*} {G:SimpleGraph V} {B:Finset V} {r:V→ℕ}
  (bound:∀ w∈B,r w < B.card) {c s u v x}
  (old:Z130 G B r c s u v) (hx:x∈B) (edge:G.Adj u x)
  (lt:Z128 r B.card s u x < Z128 r B.card s u v):
  Z130 G B r (c+1) (!s) x u:=by
 obtain ⟨L,len,nd,ch,inside,gap⟩:=old
 have hu:=inside u (by simp)
 have fresh:x∉u::v::L:=by
  intro h
  rcases List.mem_cons.mp h with e|h
  ·exact edge.ne e.symm
  ·exact (not_lt_of_ge (gap x h)) lt
 refine ⟨v::L,by simp [len],List.nodup_cons.mpr ⟨fresh,nd⟩,
  List.isChain_cons_cons.mpr ⟨edge.symm,ch⟩,?_,?_⟩
 ·intro w h
  rcases List.mem_cons.mp h with rfl|h
  ·exact hx
  ·exact inside _ h
 ·intro w h
  rcases List.mem_cons.mp h with rfl|h
  ·exact le_rfl
  ·exact Z133 bound s hu hx (inside w (List.mem_cons_of_mem _ h)) (lt_of_lt_of_le lt (gap w h))
set_option maxHeartbeats 1600000 in
lemma Z135 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (B:Finset V) (r:V→ℕ) (bound:∀ w∈B,r w < B.card) (inj:Set.InjOn r (B:Set V)) (c:ℕ):
  ∃ s:Bool,(∑ u∈B,(B.filter (G.Adj u)).card)≤
   c * B.card+∑ u∈B,(B.filter (Z130 G B r c s u)).card:=by
 classical
 induction c with
 | zero=>
  refine ⟨true,?_⟩
  simp only [Nat.zero_mul,Nat.zero_add]
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hv,edge⟩:=Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨hv,[],rfl,?_,?_,?_,?_⟩
  ·simpa using edge.ne
  ·simpa using edge
  ·simpa using And.intro hu hv
  ·simp
 | succ c ih=>
  obtain ⟨s,hs⟩:=ih
  let Q:=Z130 G B r c s
  let T:=Z130 G B r (c+1) (!s)
  have row (u:V) (hu:u∈B):
    (B.filter (Q u)).card≤1+(B.filter (fun x=>T x u)).card:=by
   let A:=B.filter (Q u)
   change A.card≤_
   by_cases ne:A.Nonempty
   ·obtain ⟨v,hv,mx⟩:=A.exists_max_image (Z128 r B.card s u) ne
    obtain ⟨hvB,ov⟩:=Finset.mem_filter.mp hv
    have sub:A.erase v⊆B.filter (fun x=>T x u):=by
     intro x hx
     obtain ⟨nx,hx⟩:=Finset.mem_erase.mp hx
     obtain ⟨hxB,ox⟩:=Finset.mem_filter.mp hx
     have lt:=lt_of_le_of_ne (mx x hx) (fun eq=>nx (Z129 bound inj s hu hxB hvB eq))
     exact Finset.mem_filter.mpr ⟨hxB,Z134 bound ov hxB (Z131 ox) lt⟩
    have card:=Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hv] at card
    omega
   ·rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp
  have sum:=Finset.sum_le_sum row
  rw [Finset.sum_add_distrib] at sum
  have swap:(∑ u∈B,(B.filter (fun x=>T x u)).card)=∑ u∈B,(B.filter (T u)).card:=
   (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow T (s:=B) (t:=B)).symm
  rw [swap] at sum
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  refine ⟨!s,?_⟩
  change _≤(c+1)*B.card+∑ u∈B,(B.filter (T u)).card
  change _≤ c*B.card+∑ u∈B,(B.filter (Q u)).card at hs
  rw [Nat.add_mul,one_mul]; omega
set_option maxHeartbeats 1600000 in
lemma broomCopy {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (t m:ℕ) (ht:1≤ t) (hm:2≤ m) (B:Finset V)
  (dense:B.card*(m+t-2) < ∑ b∈B,(B.filter (G.Adj b)).card):
  ∃ z x:V,∃ P:List V,∃ M:Finset V,P.length=t∧P.Nodup∧P.IsChain G.Adj∧
   P.head?=some z∧P.getLast?=some x∧(∀ v∈P,v∈B)∧m≤ M.card∧M⊆B∧
   ∀ v∈M,v∉P∧G.Adj z v:=by
 classical
 cases t with
 | zero=>omega
 | succ t=>
  cases t with
  | zero=>
   obtain ⟨u,hu,degree⟩:=Z132 B _ _ dense
   refine ⟨u,u,[u],B.filter (G.Adj u),rfl,by simp,by simp,rfl,rfl,?_,by omega,
    Finset.filter_subset _ _,?_⟩
   ·simpa using hu
   ·intro v hv
    have edge:=(Finset.mem_filter.mp hv).2
    exact ⟨by simpa using edge.ne.symm,edge⟩
  | succ c=>
   let r (v:V):=if hv:v∈B then ((Fintype.equivFin ↥B) ⟨v,hv⟩).val else 0
   have bound (w:V) (hw:w∈B):r w < B.card:=by
    simpa [r,hw] using ((Fintype.equivFin ↥B) ⟨w,hw⟩).isLt
   have inj:Set.InjOn r (B:Set V):=by
    intro x hx y hy e
    change x∈B at hx
    change y∈B at hy
    have ee:(Fintype.equivFin ↥B) ⟨x,hx⟩=(Fintype.equivFin ↥B) ⟨y,hy⟩:=Fin.ext (by simpa [r,hx,hy] using e)
    exact congrArg Subtype.val ((Fintype.equivFin ↥B).injective ee)
   obtain ⟨s,hs⟩:=Z135 G B r bound inj c
   let Q:=Z130 G B r c s
   have hi:B.card*m < ∑ u∈B,(B.filter (Q u)).card:=by
    change _≤_+∑ u∈B,(B.filter (Q u)).card at hs
    rw [show m+(c+1+1)-2=m+c by omega,Nat.mul_add,Nat.mul_comm B.card c] at dense
    omega
   obtain ⟨u,hu,du⟩:=Z132 B _ _ hi
   let A:=B.filter (Q u)
   change m < A.card at du
   have ne:A.Nonempty:=Finset.card_pos.mp (by omega)
   obtain ⟨v,hv,mx⟩:=A.exists_max_image (Z128 r B.card s u) ne
   obtain ⟨hvB,ov⟩:=Finset.mem_filter.mp hv
   obtain ⟨L,len,nd,ch,inside,gap⟩:=ov
   let P:=u::v::L
   refine ⟨u,P.getLast (by simp [P]),P,A.erase v,by simp [P,len],nd,ch,rfl,
    List.getLast?_eq_getLast_of_ne_nil _,inside,?_,(Finset.erase_subset _ _).trans (Finset.filter_subset _ _),?_⟩
   ·rw [Finset.card_erase_of_mem hv]; omega
   ·intro x hx
    obtain ⟨nx,hx⟩:=Finset.mem_erase.mp hx
    obtain ⟨hxB,ox⟩:=Finset.mem_filter.mp hx
    have lt:=lt_of_le_of_ne (mx x hx) (fun eq=>nx (Z129 bound inj s hu hxB hvB eq))
    have edge:=Z131 ox
    refine ⟨?_,edge⟩
    intro h
    rcases List.mem_cons.mp h with e|h
    ·exact edge.ne e.symm
    ·exact (not_lt_of_ge (gap x h)) lt
def Z137 (p n m:ℕ):ℕ:=max (2*n+2*p-1) (n+2*m+3*p-1)
def Z138 {V:Type*} (G:SimpleGraph V) (n:ℕ):Prop:=
 ∃ r b:V,∃ A:Finset V,A.card=n+1∧(∀ a∈A,G.Adj r a)∧(∀ a∈A,Gᶜ.Adj b a)
def Z139 {V:Type*} (G:SimpleGraph V) (p n m:ℕ):Prop:=
 (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ
noncomputable def Z140 (p n m:ℕ):=rnum
 (Link p n m) (Link p n m)
lemma Z141 (p n m M:ℕ) (hm:m≤ M):Z140 p n m≤ Z140 p n M:=by
 let U:=Link p n M
 let K:=rnum U U
 have pos:0 < K:=by
  let D:={r:ℕ | 0 < r∧forces U U r}
  have nonempty:D.Nonempty:=by
   refine ⟨max 1 K,by omega,?_⟩
   exact forces_mono U U (le_max_right ..) (forces_at_rnum U)
  exact (Nat.sInf_mem nonempty).1
 apply Nat.sInf_le
 refine ⟨pos,?_⟩
 intro G; have sub:=reduceArm p n m M hm
 exact (forces_at_rnum U G).imp sub.trans sub.trans
def Z142 (p n m:ℕ):=max (2*n+2*p-1) (n+2*m+3*p-1)
set_option maxHeartbeats 1600000 in
lemma baseRows
  (cycles:∀ k:ℕ,3≤ k→
   rnum (cycleGraph (2*k)) (cycleGraph (2*k))≤3*k-1)
  (base:∀ p n m:ℕ,2≤ p→2≤ m→ m≤ n→ p≤3→
   rnum (Link p n m) (Link p n m)=Z142 p n m)
  (critical:∀ p n m:ℕ,2≤ m→4≤ p→2*m+p-1≤ n→ n≤2*m+p+1→
   ∀ G:SimpleGraph (Fin (Z142 p n m)),
    (Link (p-1) (n+1) m).IsContained G→
    (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ):
  ∀ p n m:ℕ,2≤ p→2≤ m→ m≤ n→
   rnum (Link p n m) (Link p n m)=Z142 p n m:=by
 classical
 intro p
 induction p using Nat.strong_induction_on with
 | h p ip=>
  have work (q:ℕ):∀ n m,n-m=q→2≤ p→2≤ m→ m≤ n→
    rnum (Link p n m) (Link p n m)=Z142 p n m:=by
   induction q using Nat.strong_induction_on with
   | h q iq=>
    intro n m hq hp hm hmn
    by_cases short:p≤3
    ·exact base p n m hp hm hmn short
    apply le_antisymm _ (lowerBound p n m hmn (by omega))
    by_cases low:n≤2*m+p-2
    ·have boundStep:=shorten p n m (by omega) hm hmn
     have old:=ip (p-1) (by omega) (n+2) m (by omega) hm (by omega)
     have cy:=cycles (p-1) (by omega)
     dsimp only [Z142] at old ⊢
     change rnum (Link p n m) (Link p n m)≤_ at boundStep
     apply boundStep.trans
     rw [old]
     omega
    ·by_cases high:2*m+p+2≤ n
     ·have next:=iq (n-(m+1)) (by omega) n (m+1) rfl hp (by omega) (by omega)
      have order:=Z141 p n m (m+1) (by omega)
      dsimp only [Z140] at order
      apply order.trans; rw [next]; dsimp [Z142]; omega
     ·let N:=Z142 p n m
      let U:=Link (p-1) (n+1) m
      have old:=ip (p-1) (by omega) (n+1) m (by omega) hm (by omega)
      have has:rnum U U≤ N:=by
       change rnum (Link (p-1) (n+1) m) _≤ Z142 p n m
       rw [old]; dsimp [Z142]; omega
      apply Nat.sInf_le
      have pos:0<N:=by dsimp [N,Z142]; omega
      refine ⟨pos,?_⟩
      intro G
      have go:=critical p n m hm (by omega) (by omega) (by omega)
      rcases forces_mono U U has (forces_at_rnum U) G with red|blue
      ·exact go G red
      ·have h:=go Gᶜ blue
       exact h.elim Or.inr (fun h₂=>Or.inl (Eq.mp (congrArg
        (fun K:SimpleGraph (Fin N)=>(Link p n m).IsContained K) (compl_compl G)) h₂))
  exact fun n m hp hm hnm=>work (n-m) n m rfl hp hm hnm
def Z144 (V:Type*) [DecidableEq V] (m:ℕ):Prop:=
 ∀ (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℕ),1≤ t→∀ B:Finset V,
  B.card*(m+t-2) < ∑ b∈B,(B.filter (G.Adj b)).card→
   ∃ z x:V,∃ P:List V,∃ M:Finset V,P.length=t∧P.Nodup∧P.IsChain G.Adj∧
    P.head?=some z∧P.getLast?=some x∧(∀ v∈P,v∈B)∧m≤ M.card∧M⊆B∧∀ v∈M,v∉P∧G.Adj z v
def Z145 (V:Type*) [DecidableEq V]:Prop:=
 ∀ (t:ℕ),3≤ t→∀ (W:Finset V) (K:SimpleGraph ↥W) [DecidableRel K.Adj] (D:Finset ↥W),
  (∀ v,∀ c:K.Walk v v,c.IsCycle→(c.support.toFinset∩D).card < t)→
   (∑ b∈D,K.degree b)≤(t-1)*Fintype.card ↥W
lemma Z146 (n p t:ℕ) (h:t < p):n+(2*p-t-1)=n+2*p-t-1:=by omega
lemma Z147 (p m t n a b:ℕ) (hp:2≤ p) (hm:2≤ m) (ht:1≤ t) (tp:t < p)
  (hn:n≥2*m+p-1) (ha:a=n+2*p-t-1) (hb:max n (2*m+p)+t-1≤ b):
  a*(m+t-1)+b*(m+t-2) < b*b:=by
 let z:=max n (2*m+p)
 have zp:2*m+p≤ z:=le_max_right .. 
 have zn:n≤ z:=le_max_left .. 
 have zt:1≤ z+t:=by omega
 have eb:z+t-1≤ b:=hb
 have la:a≤ z+2*p-t-1:=by omega
 have ld:1≤ z+2*p-t:=by omega
 have coef:z-m+1≤ b-(m+t-2):=by omega
 have mult:=Nat.mul_le_mul eb coef
 have mult':=Nat.mul_le_mul_right (m+t-1) la
 have conflict:(z+2*p-t-1)*(m+t-1) < (z+t-1)*(z-m+1):=by
  zify [show t≤ z+2*p by omega,ld,zt,show 1≤ m+t by omega,show m≤ z by omega] at *
  have hprod:0≤((z:ℤ)-2*m-p)*((z:ℤ)+p+1):=mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg ((p:ℤ)-t)]
 have bd:m+t-2≤ b:=by omega
 have eq:b*(m+t-2)+b*(b-(m+t-2))=b*b:=by rw [←Nat.mul_add]; congr 1; omega
 omega
lemma Z148 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m t:ℕ) (hp:2≤ p) (hm:2≤ m) (ht:1≤ t) (tp:t < p) (hn:n≥2*m+p-1)
  (A B:Finset V) (ha:A.card=n+2*p-t-1) (hb:max n (2*m+p)+t-1≤ B.card) (ab:Disjoint A B)
  (deg:∀ b∈B,B.card≤((A∪B).filter (G.Adj b)).card):
  B.card*(m+t-2) < ∑ b∈B,(B.filter (G.Adj b)).card∨∃ y∈A,m+t≤(B.filter (G.Adj y)).card:=by
 classical
 by_contra! bad
 obtain ⟨inside,no⟩:=bad
 have split (b:V):((A∪B).filter (G.Adj b)).card=(A.filter (G.Adj b)).card+(B.filter (G.Adj b)).card:=by
  rw [Finset.filter_union,Finset.card_union_of_disjoint (ab.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
 have lower:B.card*B.card≤(∑ b∈B,(A.filter (G.Adj b)).card)+(∑ b∈B,(B.filter (G.Adj b)).card):=by
  have h:=Finset.sum_le_sum (s:=B) (f:=fun _=>B.card) deg
  simpa only [split,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using h
 have cross:∑ b∈B,(A.filter (G.Adj b)).card=∑ a∈A,(B.filter (G.Adj a)).card:=by
  calc
   _=∑ a∈A,(B.filter (fun b=>G.Adj b a)).card:=Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=A) G.Adj
   _=_:=Finset.sum_congr rfl (fun a _=>congrArg Finset.card (Finset.filter_congr (fun b _=>G.adj_comm b a)))
 have upper:∑ a∈A,(B.filter (G.Adj a)).card≤ A.card*(m+t-1):=by
  have h:=Finset.sum_le_sum (s:=A) (g:=fun _=>m+t-1) (fun a ha=>show (B.filter (G.Adj a)).card≤ m+t-1 by have:=no a ha; omega)
  simpa using h
 have contra:=Z147 p m t n A.card B.card hp hm ht tp hn ha hb
 omega
lemma Z149 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m:ℕ) (hm:2≤ m) (hp:4≤ p) (hi:n≤2*m+p+1)
  (A S:Finset V) (y:V) (ya:y∈A) (ac:A.card=n+2*p-3) (sc:m+2≤ S.card)
  (bd:∀ s∈S,2*p-3≤(A.filter (G.Adj s)).card):
  ∃ s∈S,∃ b∈S,s≠b∧∃ a∈A.erase y,G.Adj s a∧G.Adj b a:=by
 classical
 by_contra! fail
 let C:=A.erase y
 have cc:C.card=n+2*p-4:=by rw [Finset.card_erase_of_mem ya,ac]; omega
 have low (s) (hs:s∈S):2*p-4≤(C.filter (G.Adj s)).card:=by
  have le:=Finset.pred_card_le_card_erase (s:=A.filter (G.Adj s)) (a:=y)
  dsimp only [C]; rw [Finset.filter_erase]; have h:=bd s hs; omega
 have one (a) (ha:a∈C):(S.filter (fun s=>G.Adj s a)).card≤1:=by
  apply Finset.card_le_one.mpr
  intro s hs b hb
  obtain ⟨sm,se⟩:=Finset.mem_filter.mp hs
  obtain ⟨bm,be⟩:=Finset.mem_filter.mp hb
  by_contra neq
  exact fail s sm b bm neq a ha se be
 have count:∑ s∈S,(C.filter (G.Adj s)).card=∑ a∈C,(S.filter (fun s=>G.Adj s a)).card:=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=C) G.Adj
 have avg:=Finset.sum_le_sum (s:=S) (f:=fun _=>2*p-4) low
 have cap:=Finset.sum_le_sum (s:=C) (g:=fun _=>1) one
 simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at avg cap
 have lh:=Nat.mul_le_mul_right (2*p-4) sc
 have pos:n+2*p-4 < (m+2)*(2*p-4):=by
  zify [show 4≤2*p by omega,show 4≤ n+2*p by omega]
  have prod:0≤((m:ℤ)-2)*(2*p-6):=mul_nonneg (by omega) (by omega)
  nlinarith
 omega
lemma Z150 {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (q:ℕ) (x:V) (C:Finset V)
  (hx:q≤(C.filter (G.Adj x)).card) (hc:∀ v∈C,q≤(C.filter (G.Adj v)).card+1):
  ∃ L:List V,L.length=q∧L.Nodup∧(∀ v∈L,v∈C)∧(x::L).IsChain G.Adj:=by
 classical
 induction q generalizing x C with
 | zero=>exact ⟨[],rfl,by simp,by simp,by simp⟩
 | succ q ih=>
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (show 0 < (C.filter (G.Adj x)).card by omega)
  obtain ⟨vC,xv⟩:=Finset.mem_filter.mp hv
  have root:q≤((C.erase v).filter (G.Adj v)).card:=by
   rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)]
   have h:=hc v vC; omega
  have inner (w) (hw:w∈C.erase v):q≤((C.erase v).filter (G.Adj w)).card+1:=by
   rw [Finset.filter_erase]
   have d:=hc w (Finset.mem_erase.mp hw).2
   have le:=Finset.pred_card_le_card_erase (s:=C.filter (G.Adj w)) (a:=v)
   omega
  obtain ⟨L,len,nd,mem,ed⟩:=ih v (C.erase v) root inner
  refine ⟨v::L,by simp [len],List.nodup_cons.mpr ⟨fun h=>(Finset.mem_erase.mp (mem v h)).1 rfl,nd⟩,?_,
   List.IsChain.cons_cons xv ed⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|h
  ·exact vC
  ·exact (Finset.mem_erase.mp (mem w h)).2
set_option maxHeartbeats 1600000 in
lemma Z151 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m t d:ℕ) (eqn:d+t+1=2*p) (hd:0<d) (u z x:V) (A B M:Finset V) (P:List V)
  (ac:n+d≤ A.card) (ab:Disjoint A B) (ua:u∉A) (ub:u∉B) (univ:∀ a∈A,G.Adj u a)
  (inner:∀ a∈A,d≤(A.filter (G.Adj a)).card+1) (tail:d≤(A.filter (G.Adj x)).card)
  (plen:P.length=t) (pn:P.Nodup) (pc:P.IsChain G.Adj) (first:P.head?=some z) (last:P.getLast?=some x)
  (pm:∀ v∈P,v∈B) (mc:m≤ M.card) (mb:M⊆B) (leaves:∀ v∈M,v∉P∧G.Adj z v):
  (Link p n m).IsContained G:=by
 classical
 obtain ⟨Q,len,qn,qm,qed⟩:=Z150 G d x A tail inner
 have qne:Q≠[]:=by rintro rfl; simp at len; omega
 let U:=P++Q
 let T:=U++[u]
 have pu:u∉P:=fun h=>ub (pm u h)
 have qu:u∉Q:=fun h=>ua (qm u h)
 have pd:P.Disjoint Q:=fun _ h h'=>Finset.disjoint_left.mp ab (qm _ h') (pm _ h)
 have tn:T.Nodup:=List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨pn,qn,pd⟩,by simp,by simp [U,pu,qu]⟩
 have uc:U.IsChain G.Adj:=pc.append qed.tail (by simpa [last] using qed.rel_head?)
 have tc:T.IsChain G.Adj:=uc.append (by simp) (by
  intro w hw v hv
  obtain rfl:=Option.some.inj hv
  rw [List.getLast?_append_of_ne_nil _ qne] at hw
  exact (univ w (qm _ (List.mem_of_mem_getLast? hw))).symm)
 have tl:T.length=2*p:=by simp [T,U,plen,len]; omega
 have Lc:n≤(A \ Q.toFinset).card:=by
  have qc:=List.toFinset_card_of_nodup qn
  have le:=Finset.le_card_sdiff Q.toFinset A; omega
 have firstT:T.head?=some z:=by
  have pne:P≠[]:=by rintro rfl; simp at first
  change ((P++Q)++[u]).head?=some z
  rw [List.append_assoc,List.head?_append_of_ne_nil P pne,first]
 apply Z22 G p n m (by omega) T.reverse (by simpa using tl) (List.nodup_reverse.mpr tn)
  (List.isChain_reverse.mpr (tc.imp (fun x y h=>h.symm))) u z (by simp [T]) (by simpa using firstT)
  (A \ Q.toFinset) M Lc mc (ab.mono Finset.sdiff_subset mb)
 ·intro w hw; obtain ⟨wa,nq⟩:=Finset.mem_sdiff.mp hw
  have wq:w∉Q:=fun h=>nq (List.mem_toFinset.mpr h)
  have wp:w∉P:=fun h=>Finset.disjoint_left.mp ab wa (pm _ h)
  exact ⟨by simp [T,U,wp,wq,show w≠u by rintro rfl; exact ua wa],univ w wa⟩
 ·intro w hw
  have wp:=(leaves w hw).1
  have wq:w∉Q:=fun h=>Finset.disjoint_left.mp ab (qm w h) (mb hw)
  exact ⟨by simp [T,U,wp,wq,show w≠u by rintro rfl; exact ub (mb hw)],(leaves w hw).2⟩
def Z152 {V:Type*} [DecidableEq V] (t:ℕ):Prop:=
 ∀ (W:Finset V) (K:SimpleGraph ↥W) [DecidableRel K.Adj] (D:Finset ↥W),
  (∀ v,∀ c:K.Walk v v,c.IsCycle→(c.support.toFinset∩D).card < t)→
  (∑ b∈D,K.degree b)≤(t-1)*Fintype.card ↥W
lemma Z153 {V:Type*} [DecidableEq V] (L:List V) (B:Finset V) (nd:L.Nodup):
  (L.toFinset∩B).card=(L.filter (fun v=>decide (v∈B))).length:=by
 have eq:L.toFinset∩B=L.toFinset.filter (fun v=>v∈B):=by ext v; simp
 rw [eq,L.filter_toFinset]
 exact List.toFinset_card_of_nodup (nd.filter _)
set_option maxHeartbeats 1600000 in
lemma Z154 {V:Type*} [DecidableEq V] (B:Finset V) (q:ℕ) (s:V) (hs:s∈B)
  (L:List V) (chain:(s::L).IsChain (fun x y=>x∈B∨y∈B))
  (count:q+1≤((s::L).filter (fun v=>decide (v∈B))).length):
  ∃ P:List V,P <+:s::L∧P.head?=some s∧∃ z∈B,P.getLast?=some z∧
   (P.filter (fun v=>decide (v∈B))).length=q+1∧P.length≤2*q+1:=by
 induction q generalizing s L with
 | zero=>
  exact ⟨[s],⟨L,rfl⟩,rfl,s,hs,rfl,by simp [hs],by simp⟩
 | succ q ih=>
  cases L with
  | nil=>simp [hs] at count
  | cons v L=>
   by_cases hv:v∈B
   ·have cnt:q+1≤((v::L).filter (fun w=>decide (w∈B))).length:=by
     have eq:(List.filter (fun w=>decide (w∈B)) (s::v::L)).length=
       (List.filter (fun w=>decide (w∈B)) (v::L)).length+1:=by simp [hs]
     omega
    obtain ⟨P,⟨tail,ht⟩,first,z,hz,last,num,le⟩:=ih v hv L (List.isChain_cons_cons.mp chain).2 cnt
    have ne:P≠[]:=by rintro rfl; simp at first
    refine ⟨s::P,⟨tail,by simpa only [List.cons_append,ht]⟩,rfl,z,hz,?_,?_,?_⟩
    ·exact (List.getLast?_cons_of_ne_nil ne).trans last
    ·simp [hs,num]
    ·simp only [List.length_cons]; omega
   ·cases L with
    | nil=>simp [hs,hv] at count
    | cons w L=>
     have hw:=((List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1).resolve_left hv
     have cnt:q+1≤((w::L).filter (fun u=>decide (u∈B))).length:=by
      have eq:(List.filter (fun w=>decide (w∈B)) (s::v::w::L)).length=
        (List.filter (fun w=>decide (w∈B)) (w::L)).length+1:=by simp [hs,hv]
      omega
     obtain ⟨P,⟨tail,ht⟩,first,z,hz,last,num,le⟩:=ih w hw L
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).2 cnt
     have ne:P≠[]:=by rintro rfl; simp at first
     refine ⟨s::v::P,⟨tail,by simpa only [List.cons_append,ht]⟩,rfl,z,hz,?_,?_,?_⟩
     ·rw [List.getLast?_cons_cons,List.getLast?_cons_of_ne_nil ne,last]
     ·simp [hs,hv,num]
     ·simp only [List.length_cons]; omega
set_option maxHeartbeats 1600000 in
lemma markedPath {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m t d:ℕ) (ht:1≤ t) (hd:t+1≤ d) (hlen:d+t+1=2*p)
  (u y:V) (A B S:Finset V) (ac:A.card=n+d) (dis:Disjoint A B) (ua:u∉A) (ub:u∉B) (ya:y∈A)
  (join:∀ a∈A,G.Adj u a) (ad:∀ a∈A,d≤(A.filter (G.Adj a)).card+1)
  (bd:∀ b∈B,d≤(A.filter (G.Adj b)).card) (sb:S⊆B) (sc:m+t≤ S.card) (ys:∀ s∈S,G.Adj y s)
  (s:V) (hs:s∈S) (L:List V) (nd:(s::L).Nodup) (path:(s::L).IsChain G.Adj)
  (chain:(s::L).IsChain (fun x z=>x∈B∨z∈B)) (parts:∀ v∈s::L,v∈A∨v∈B)
  (avoid:y∉s::L) (count:t≤((s::L).toFinset∩B).card):
  (Link p n m).IsContained G:=by
 classical
 rw [Z153 _ _ nd] at count
 obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
 obtain ⟨P,initialPart,first,z,hz,last,num,pl⟩:=Z154 B q s (sb hs) L chain count
 have Pn:=nd.sublist initialPart.sublist
 have yp:y∉P:=fun h=>avoid (initialPart.subset h)
 have psub (v) (h:v∈P):=parts v (initialPart.subset h)
 have pne:P≠[]:=by rintro rfl; simp at first
 let F:=(y::P).toFinset
 let I:=F∩A
 let C:=A \ F
 have fn:(y::P).Nodup:=List.nodup_cons.mpr ⟨yp,Pn⟩
 have fc:F.card=P.length+1:=List.toFinset_card_of_nodup fn
 have fb:(F∩B).card=q+1:=by
  rw [Z153 _ _ fn]; simpa [Finset.disjoint_left.mp dis ya] using num
 have union:I∪(F∩B)=F:=by
  ext v
  constructor
  ·intro h; exact (Finset.mem_union.mp h).elim (fun h=>(Finset.mem_inter.mp h).1) (fun h=>(Finset.mem_inter.mp h).1)
  ·intro h
   have m':v∈y::P:=List.mem_toFinset.mp h
   have ab:v∈A∨v∈B:=(List.mem_cons.mp m').elim (fun e=>Or.inl (e ▸ ya)) (psub v)
   exact Finset.mem_union.mpr (ab.imp (fun a=>Finset.mem_inter.mpr ⟨h,a⟩) (fun b=>Finset.mem_inter.mpr ⟨h,b⟩))
 have idis:Disjoint I (F∩B):=dis.mono Finset.inter_subset_right Finset.inter_subset_right
 have size:I.card+(q+1)=P.length+1:=by
  rw [←fc,←union,Finset.card_union_of_disjoint idis,fb]
 have cut (v:V):(A.filter (G.Adj v)).card≤(C.filter (G.Adj v)).card+I.card:=by
  have eq:(A.filter (G.Adj v)) \ I=C.filter (G.Adj v):=by ext w; simp [I,C]; tauto
  have h:=Finset.le_card_sdiff I (A.filter (G.Adj v)); rw [eq] at h; omega
 obtain ⟨Q,ql,qn,qm,qed⟩:=Z150 G (d-I.card) z C
  (by have h:=cut z; have h':=bd z hz; omega) (by
   intro w hw; have h:=cut w; have h':=ad w (Finset.mem_sdiff.mp hw).1; omega)
 have qne:Q≠[]:=by rintro rfl; simp only [List.length_nil] at ql; omega
 have lastP:(y::P).getLast?=some z:=(List.getLast?_cons_of_ne_nil pne).trans last
 let U:=(y::P)++Q
 let T:=U++[u]
 have pchain:(y::P).IsChain G.Adj:=(show P.IsChain G.Adj from by obtain ⟨q1,eq1⟩:=initialPart; rw [←eq1] at path; exact path.left_of_append).cons (by simpa [first] using ys s hs)
 have uc:U.IsChain G.Adj:=pchain.append qed.tail (by simpa [lastP] using qed.rel_head?)
 have ulast:U.getLast?=Q.getLast?:=List.getLast?_append_of_ne_nil _ qne
 have tc:T.IsChain G.Adj:=uc.append (by simp) (by
  intro w hw v hv; have eq:u=v:=Option.some.inj hv
  subst v
  rw [ulast] at hw
  have wQ:=List.mem_of_mem_getLast? hw
  exact (join _ (Finset.mem_sdiff.mp (qm w wQ)).1).symm)
 have qu:u∉Q:=fun mem=>ua (Finset.mem_sdiff.mp (qm u mem)).1
 have pu:u∉P:=fun h=>(psub u h).elim ua ub
 have un:U.Nodup:=List.nodup_append'.mpr ⟨fn,qn,by
  intro w h h'; exact (Finset.mem_sdiff.mp (qm w h')).2 (List.mem_toFinset.mpr h)⟩
 have uy:u≠y:=fun he=>ua (he ▸ ya)
 have tn:T.Nodup:=List.nodup_append'.mpr ⟨un,by simp,by
  intro w h h'
  have eq:w=u:=List.mem_singleton.mp h'
  rw [eq] at h
  exact (show u∉U by simp [U,uy,pu,qu]) h⟩
 have tl:T.length=2*p:=by simp only [T,U,List.length_append,List.length_cons,List.length_nil,List.length_singleton]; omega
 have asize:n≤(C \ Q.toFinset).card:=by
  have eq:A \ F=A \ I:=by ext w; simp [I] <;> tauto
  have cc:C.card=A.card-I.card:=by rw [show C=A \ I from eq,Finset.card_sdiff_of_subset Finset.inter_subset_right]
  have qc:=List.toFinset_card_of_nodup qn
  have le:=Finset.le_card_sdiff Q.toFinset C
  have hIA:=Finset.card_le_card (show I⊆A from Finset.inter_subset_right); omega
 have bsize:m≤(S \ F).card:=by
  have eq:S \ (F∩B)=S \ F:=by
   ext w; by_cases h:w∈S <;> simp [h,show w∈S→ w∈B from @sb w]
  have le:=Finset.le_card_sdiff (F∩B) S; rw [eq,fb] at le; omega
 have off (w:V) (wy:w≠y) (wp:w∉P) (wq:w∉Q) (wu:w≠u):w∉T.reverse:=by simp [T,U,wy,wp,wq,wu]
 apply Z22 G p n m (by omega) T.reverse (by simpa using tl) (List.nodup_reverse.mpr tn)
  (List.isChain_reverse.mpr (tc.imp (fun x y h=>h.symm))) u y
  (by rw [List.head?_reverse]; simp [T]) (by rw [List.getLast?_reverse]; simp [T,U]) (C \ Q.toFinset) (S \ F) asize bsize
  (dis.mono (Finset.sdiff_subset.trans Finset.sdiff_subset) (Finset.sdiff_subset.trans sb))
 ·intro w hw
  obtain ⟨wc,nq⟩:=Finset.mem_sdiff.mp hw
  obtain ⟨wa,nf⟩:=Finset.mem_sdiff.mp wc
  exact ⟨off w (fun e=>nf (by simp [F,e])) (fun h=>nf (by simp [F,h]))
   (fun h=>nq (List.mem_toFinset.mpr h)) (fun e=>ua (e ▸ wa)),
   join w wa⟩
 ·intro w hw
  obtain ⟨ws,nf⟩:=Finset.mem_sdiff.mp hw
  have wb:=sb ws
  have nq:w∉Q:=fun h=>Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp (qm w h)).1 wb
  exact ⟨off w (fun e=>nf (by simp [F,e])) (fun h=>nf (by simp [F,h]))
   nq (fun e=>ub (e ▸ wb)),
   ys w ws⟩
set_option maxHeartbeats 1600000 in
lemma Z156 {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m t:ℕ) (hn:p+3≤ n) (ht:3≤ t) (htp:t < p)
  (u y:V) (A B S:Finset V) (ac:A.card=n+2*p-t-1) (bc:n+t-1≤ B.card)
  (ab:Disjoint A B) (ua:u∉A) (ub:u∉B) (ya:y∈A) (sb:S⊆B) (sc:m+t≤ S.card)
  (join:∀ a∈A,G.Adj u a) (ys:∀ s∈S,G.Adj y s)
  (ad:∀ a∈A,2*p-t-1≤(A.filter (G.Adj a)).card+1)
  (cross:∀ b∈B,2*p-t-1≤(A.filter (G.Adj b)).card)
  (deg:∀ b∈B,B.card≤((A∪B).filter (G.Adj b)).card)
  (weight:Z152 (V:=V) t):
  (Link p n m).IsContained G:=by
 classical
 let W:=(A∪B).erase y
 let inc:↥W ↪ V:=Function.Embedding.subtype _
 let D:=B.subtype (·∈W)
 let T:=S.subtype (·∈W)
 let K:SimpleGraph ↥W:=⟨fun v w=>G.Adj v.val w.val∧(v.val∈B∨w.val∈B),
  ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h=>h.1.ne rfl⟩⟩
 have yB:y∉B:=Finset.disjoint_left.mp ab ya
 have bw:B⊆W:=fun v h=>Finset.mem_erase.mpr ⟨fun he=>yB (he ▸ h),Finset.mem_union_right _ h⟩
 have dc:D.card=B.card:=by rw [Finset.card_subtype,Finset.filter_true_of_mem bw]
 have tc:T.card=S.card:=by rw [Finset.card_subtype,Finset.filter_true_of_mem (sb.trans bw)]
 have dmem (b:↥W):b∈D↔ b.val∈B:=Finset.mem_subtype
 have wc:Fintype.card ↥W=A.card+B.card-1:=by
  rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_union_left B ya),Finset.card_union_of_disjoint ab]
 have crossset (b:↥W) (hb:b∈D):
   (Dᶜ.filter (K.Adj b)).map inc=((A.filter (G.Adj b.val)).erase y):=by
  ext v
  constructor
  ·intro h
   obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp h
   obtain ⟨wd,e⟩:=Finset.mem_filter.mp hw
   obtain ⟨wy,wa⟩:=Finset.mem_erase.mp w.property
   exact Finset.mem_erase.mpr ⟨wy,Finset.mem_filter.mpr ⟨(Finset.mem_union.mp wa).resolve_right
    (fun h=>Finset.mem_compl.mp wd ((dmem w).mpr h)),e.1⟩⟩
  ·intro hv; obtain ⟨vy,hv⟩:=Finset.mem_erase.mp hv; obtain ⟨va,e⟩:=Finset.mem_filter.mp hv
   let w:↥W:=⟨v,Finset.mem_erase.mpr ⟨vy,Finset.mem_union_left B va⟩⟩
   exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (fun h=>
     Finset.disjoint_left.mp ab va ((dmem w).mp h)),e,Or.inl ((dmem b).mp hb)⟩,rfl⟩
 have edgeset (b:↥W) (hb:b∈D):(K.neighborFinset b).map inc=
   (((A∪B).filter (G.Adj b.val)).erase y):=by
  ext v
  constructor
  ·intro hv; obtain ⟨w,h,rfl⟩:=Finset.mem_map.mp hv
   obtain ⟨vy,vab⟩:=Finset.mem_erase.mp w.property
   exact Finset.mem_erase.mpr ⟨vy,Finset.mem_filter.mpr ⟨vab,((K.mem_neighborFinset b w).mp h).1⟩⟩
  ·intro hv; obtain ⟨vy,hv⟩:=Finset.mem_erase.mp hv
   obtain ⟨vab,e⟩:=Finset.mem_filter.mp hv
   let w:↥W:=⟨v,Finset.mem_erase.mpr ⟨vy,vab⟩⟩
   exact Finset.mem_map.mpr ⟨w,(K.mem_neighborFinset b w).mpr ⟨e,Or.inl ((dmem b).mp hb)⟩,rfl⟩
 obtain ⟨s,hs,z,P,hP,hcnt⟩:=rootPath K D T p n t hn ht htp
  (fun v h=>(dmem v).mpr (sb (Finset.mem_subtype.mp h))) (by omega) (by omega)
  (by have eq:=Finset.card_compl_add_card D; omega)
  (fun b hb=>by
   have eq:=congrArg Finset.card (edgeset b hb); simp only [Finset.card_map,K.card_neighborFinset_eq_degree] at eq
   have h:=Finset.pred_card_le_card_erase (s:=(A∪B).filter (G.Adj b.val)) (a:=y)
   have d:=deg b.val ((dmem b).mp hb); omega)
  (fun b hb=>by
   have eq:=congrArg Finset.card (crossset b hb); simp only [Finset.card_map] at eq
   have h:=Finset.pred_card_le_card_erase (s:=A.filter (G.Adj b.val)) (a:=y)
   have d:=cross b.val ((dmem b).mp hb); omega)
  (weight W K D)
 let L:=P.support.tail.map inc
 have head:s.val::L=P.support.map inc:=by
  change (s::P.support.tail).map inc=P.support.map inc
  rw [P.cons_tail_support]
 have parts (v:V) (h:v∈s.val::L):v∈W:=by
  rw [head] at h; obtain ⟨w,_,rfl⟩:=List.mem_map.mp h; exact w.property
 have nd:=(P.isPath_def.mp hP).map inc.injective
 have eqcnt:((P.support.toFinset∩D).map inc)=(P.support.map inc).toFinset∩B:=by
  ext v
  constructor
  ·intro h; obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp h
   obtain ⟨inP,inD⟩:=Finset.mem_inter.mp hw
   exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_toFinset.mp inP,rfl⟩),(dmem w).mp inD⟩
  ·intro h; obtain ⟨inP,wb⟩:=Finset.mem_inter.mp h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp inP)
   exact Finset.mem_map.mpr ⟨w,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hw,(dmem w).mpr wb⟩,rfl⟩
 apply markedPath G p n m t (2*p-t-1) (by omega) (by omega) (by omega)
  u y A B S (by omega) ab ua ub ya join ad cross sb sc ys s.val (Finset.mem_subtype.mp hs) L
  (head ▸ nd)
 ·rw [head]; exact (List.isChain_map inc).mpr (P.isChain_adj_support.imp (fun _ _ h=>h.1))
 ·rw [head]; exact (List.isChain_map inc).mpr (P.isChain_adj_support.imp (fun _ _ h=>h.2))
 ·intro v h; exact Finset.mem_union.mp (Finset.mem_erase.mp (parts v h)).2
 ·intro h; exact (Finset.mem_erase.mp (parts y h)).1 rfl
 ·rw [head,←eqcnt,Finset.card_map]; exact hcnt
set_option maxHeartbeats 1600000 in
lemma criticalDegree {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m t:ℕ) (hm:2≤ m) (hp:4≤ p) (lo:2*m+p-1≤ n) (hi:n≤2*m+p+1) (ht:1≤ t) (tp:t < p)
  (u:V) (A B:Finset V) (ac:A.card=n+2*p-t-1) (bc:max n (2*m+p)+t-1≤ B.card)
  (ab:Disjoint A B) (ua:u∉A) (ub:u∉B) (join:∀ a∈A,G.Adj u a)
  (ad:∀ a∈A,2*p-t-1≤(A.filter (G.Adj a)).card+1)
  (bd:∀ b∈B,2*p-t-1≤(A.filter (G.Adj b)).card)
  (deg:∀ b∈B,B.card≤((A∪B).filter (G.Adj b)).card)
  (broom:B.card*(m+t-2) < ∑ b∈B,(B.filter (G.Adj b)).card→
   ∃ z x:V,∃ P:List V,∃ M:Finset V,P.length=t∧P.Nodup∧P.IsChain G.Adj∧
    P.head?=some z∧P.getLast?=some x∧(∀ v∈P,v∈B)∧m≤ M.card∧M⊆B∧∀ v∈M,v∉P∧G.Adj z v)
  (weight:3≤ t→∀ (W:Finset V) (K:SimpleGraph ↥W) [DecidableRel K.Adj] (D:Finset ↥W),
   (∀ v,∀ c:K.Walk v v,c.IsCycle→(c.support.toFinset∩D).card < t)→
   (∑ b∈D,K.degree b)≤(t-1)*Fintype.card ↥W):
  (Link p n m).IsContained G:=by
 classical
 have splitA:A.card=n+(2*p-t-1):=ac.trans (Z146 n p t tp).symm
 rcases Z148 G p n m t (by omega) hm ht tp lo A B ac bc ab deg with dense|⟨y,ya,ys⟩
 ·obtain ⟨z,x,P,M,len,nd,path,first,last,mem,mc,mb,leaves⟩:=broom dense
  exact Z151 G p n m t (2*p-t-1) (by omega) (by omega) u z x A B M P splitA.ge
   ab ua ub join ad (bd x (mem x (List.mem_of_mem_getLast? last))) len nd path first last mem mc mb leaves
 let S:=B.filter (G.Adj y)
 have sb:S⊆B:=Finset.filter_subset .. 
 have ys' (s) (hs:s∈S):=(Finset.mem_filter.mp hs).2
 have sc:m+t≤ S.card:=ys
 by_cases big:3≤ t
 ·exact Z156 G p n m t (by omega) big tp u y A B S ac (by omega)
   ab ua ub ya sb sc join ys' ad bd deg (weight big)
 have mk:=markedPath G p n m t (2*p-t-1) ht (by omega) (by omega) u y
  A B S splitA ab ua ub ya join ad bd sb sc ys'
 have yB:y∉B:=Finset.disjoint_left.mp ab ya
 by_cases one:t=1
 ·subst t
  obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0 < S.card by omega)
  apply mk s hs [] (by simp) (by simp) (by simp) (by simpa using Or.inr (sb hs))
   (by simpa using (show y≠s from fun e=>yB (e ▸ sb hs)))
  simp [sb hs]
 ·have two:t=2:=by omega
  subst t
  obtain ⟨s,hs,b,hb,ne,a,ay,sa,ba⟩:=Z149 G p n m hm hp hi A S y ya (by omega)
   sc (fun w h=>by have d:=bd w (sb h); omega)
  have aA:=(Finset.mem_erase.mp ay).2
  have aB:a∉B:=Finset.disjoint_left.mp ab aA
  have ys:y≠s:=fun e=>yB (e ▸ sb hs)
  have yb:y≠b:=fun e=>yB (e ▸ sb hb)
  apply mk s hs [a,b] (by simp [ne,show s≠a from fun e=>aB (e ▸ sb hs),show a≠b from fun e=>aB (e ▸ sb hb)])
   (by simp [sa,ba.symm]) (by simp [sb hs,sb hb]) (by simp; aesop) (by simp [ys,yb,(Finset.mem_erase.mp ay).1.symm])
  simp [sb hs,sb hb,aB,ne]
set_option maxHeartbeats 1600000 in
lemma Z158 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hm:2≤ m) (hp:4≤ p)
  (lo:2*m+p-1≤ n) (hi:n≤2*m+p+1)
  (hc:Fintype.card V=max (2*n+2*p-1) (n+2*m+3*p-1)) (u:V)
  (low:n+p≤ G.degree u) (high:G.degree u≤ n+2*p-2)
  (maxdeg:∀ v,Gᶜ.degree v≤ G.degree u)
  (nopair:∀ r b:V,∀ I:Finset V,(∀ x∈I,G.Adj r x)→(∀ x∈I,Gᶜ.Adj b x)→ I.card≤ n)
  (broom:Z144 V m) (weight:Z145 V):
  (Link p n m).IsContained G:=by
 classical
 let A:=G.neighborFinset u
 let B:=Aᶜ.erase u
 let t:=n+2*p-1-A.card
 have ac:A.card=G.degree u:=G.card_neighborFinset_eq_degree u
 have ht:1≤ t:=by dsimp only [t]; omega
 have tp:t < p:=by dsimp only [t]; omega
 have asize:A.card=n+2*p-t-1:=by dsimp only [t]; omega
 have ua:u∉A:=by simp [A]
 have ub:u∉B:=Finset.notMem_erase _ _
 have part:B.card+A.card+1=Fintype.card V:=by
  dsimp only [B]
  rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr ua)]
  have h:=Finset.card_compl_add_card A
  have pos:=Finset.card_pos.mpr ⟨u,Finset.mem_compl.mpr ua⟩
  omega
 have ab:Disjoint A B:=disjoint_compl_right.mono_right (Finset.erase_subset ..)
 have join (a) (ha:a∈A):G.Adj u a:=(G.mem_neighborFinset u a).mp ha
 have miss (z:V):((A.erase z).filter (fun a=>¬G.Adj z a)).card≤ n:=by
  apply nopair u z
  ·intro a h; exact join a (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
  ·intro a h; obtain ⟨az,e⟩:=Finset.mem_filter.mp h; exact ⟨(Finset.mem_erase.mp az).1.symm,e⟩
 have sides (z:V):(A.filter (G.Adj z)).card+((A.erase z).filter (fun a=>¬G.Adj z a)).card=(A.erase z).card:=by
  have eq:=Finset.card_filter_add_card_filter_not (s:=A.erase z) (p:=G.Adj z)
  rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)] at eq
  exact eq
 apply criticalDegree G p n m t hm hp lo hi ht tp u A B asize (by omega) ab ua ub join
 ·intro a h; have d:=sides a; rw [Finset.card_erase_of_mem h] at d; have e:=miss a; omega
 ·intro b h; have d:=sides b; have e:=miss b
  rw [Finset.erase_eq_of_notMem (fun x=>Finset.disjoint_left.mp ab x h)] at d e; omega
 ·intro b h
  have bu:=(Finset.mem_erase.mp h).1
  have no:=Finset.mem_compl.mp (Finset.mem_erase.mp h).2
  have eq:(A∪B).filter (G.Adj b)=G.neighborFinset b:=by
   ext x; constructor
   ·intro h; exact (G.mem_neighborFinset b x).mpr (Finset.mem_filter.mp h).2
   ·intro hx
    have ed:=(G.mem_neighborFinset b x).mp hx
    have xu:x≠u:=fun he=>no ((G.mem_neighborFinset u b).mpr (he ▸ ed.symm))
    refine Finset.mem_filter.mpr ⟨?_,ed⟩
    by_cases ax:x∈A
    ·exact Finset.mem_union_left _ ax
    ·exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨xu,Finset.mem_compl.mpr ax⟩)
  rw [eq,G.card_neighborFinset_eq_degree]
  have bound:=maxdeg b
  rw [G.degree_compl] at bound
  omega
 ·exact broom G t ht B
 ·exact weight t
def Z159 (V:Type*) [DecidableEq V] (k:ℕ):Prop:=
 ∀ (K:SimpleGraph V) [DecidableRel K.Adj] (S H:Finset V) (δ:ℕ),
  Disjoint S H→ S.card=k+1→ k+1≤δ→ H.card+1≤2*δ→
  (∀ s∈S,δ≤(H.filter (K.Adj s)).card)→
  ∃ X:Fin (k+1) ↪ V,∃ Y:Fin k ↪ V,(∀ i,X i∈S)∧(∀ i,Y i∈H)∧
   ∀ i,K.Adj (X i.castSucc) (Y i)∧K.Adj (X i.succ) (Y i)
set_option maxHeartbeats 1600000 in
lemma Z160 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (p n m:ℕ) (hp:2≤ p) (hn:p+m≤ n) (A H:Finset V) (ha:A.card=n+1)
  (hh:H.card=n+p-1) (dis:Disjoint A H) (join:∀ a∈A,∀ h∈H,G.Adj a h)
  (a w:V) (aA:a∈A) (off:w∉H) (aw:G.Adj a w):
  (Link p n m).IsContained G:=by
 classical
 let k:=n+p-1
 obtain ⟨X0,hx⟩:=Z19 H k hh.ge
 let X1:=Fin.Embedding.cons X0 (show w∉Set.range X0 by rintro ⟨i,rfl⟩; exact off (hx _))
 have e:n+p=k+1:=by dsimp [k]; omega
 let X:=(Fin.castOrderIso e).toEquiv.toEmbedding.trans X1
 have xm (i:Fin (n+p)) (hi:0 < i.val):X i∈H:=by
  let j:Fin k:=⟨i.val-1,by dsimp [k]; omega⟩
  have he:Fin.cast e i=j.succ:=Fin.ext (by dsimp [j]; omega)
  change X1 (Fin.cast e i)∈H; rw [he]; exact hx j
 have xz (i:Fin (n+p)) (hi:i.val=0):X i=w:=by
  have he:Fin.cast e i=0:=Fin.ext hi
  change X1 (Fin.cast e i)=w; rw [he]; rfl
 let B:=A.erase w
 have ac:a∈B:=Finset.mem_erase.mpr ⟨aw.ne,aA⟩
 have aux:=Finset.pred_card_le_card_erase (a:=w) (s:=A)
 have bc:p+m≤ B.card:=by dsimp [B]; omega
 obtain ⟨S,hSB,hS,hAS⟩:∃ S⊆B,S.card=p+m∧a∈S:=by
  obtain ⟨S,h1,h2,h3⟩:=Finset.exists_subsuperset_card_eq (show {a}⊆B by simpa using ac)
   (show ({a}:Finset V).card≤ p+m by simp; omega) bc
  exact ⟨S,h2,h3,h1 (Finset.mem_singleton_self _)⟩
 let o:=(Finset.equivFinOfCardEq hS).symm
 let f:=o.trans (Equiv.swap (o ⟨0,by omega⟩) ⟨a,hAS⟩)
 let Y:=f.toEmbedding.trans (Function.Embedding.subtype _)
 have ym (i):Y i∈B:=hSB (f i).property
 have y0:Y ⟨0,by omega⟩=a:=by simp [Y,f]
 apply Z51 (by omega:0 < p) X Y
 ·intro i j he; by_cases z:i.val=0
  ·exact (Finset.mem_erase.mp (ym j)).1 (he.symm.trans (xz i z))
  ·exact Finset.disjoint_left.mp dis (Finset.mem_erase.mp (ym j)).2 (he ▸ xm i (by omega))
 ·intro i _
  rw [y0]; by_cases z:i.val=0
  ·rwa [xz i z]
  ·exact join a aA _ (xm i (by omega))
 ·intro j i hj _ ind; exact join _ (Finset.mem_erase.mp (ym j)).2 _ (xm i (by rcases ind with h|h <;> omega))
 ·intro j _; exact (join _ (Finset.mem_erase.mp (ym j)).2 _ (xm _ (by dsimp; omega))).symm
set_option maxHeartbeats 1600000 in
lemma Z161 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (k n m:ℕ) (hk:1≤ k) (A H S:Finset V) (asize:n≤ A.card)
  (asdis:Disjoint A S) (ahdis:Disjoint A H) (shdis:Disjoint S H)
  (join:∀ a∈A,∀ z∈H,G.Adj a z) (deg:∀ s∈S,k+1+m≤(H.filter (G.Adj s)).card)
  (X:Fin (k+1) ↪ V) (Y:Fin k ↪ V) (xm:∀ i,X i∈S) (ym:∀ i,Y i∈H)
  (ed:∀ i,G.Adj (X i.castSucc) (Y i)∧G.Adj (X i.succ) (Y i)):
  (Link (k+1) n m).IsContained G:=by
 classical
 have supply:=Finset.le_card_sdiff (Finset.univ.map Y) (H.filter (G.Adj (X 0)))
 simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at supply
 have rootdeg:=deg (X 0) (xm 0)
 obtain ⟨w,h⟩:=Finset.card_pos.mp (show 0 < ((H.filter (G.Adj (X 0))) \ Finset.univ.map Y).card by omega)
 obtain ⟨wh,off⟩:=Finset.mem_sdiff.mp h
 obtain ⟨wh,ew⟩:=Finset.mem_filter.mp wh
 have wy:w∉Set.range Y:=by rintro ⟨i,rfl⟩; exact off (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
 let Z:=Fin.Embedding.cons Y wy
 have zm (i):Z i∈H:=Fin.cases wh ym i
 obtain ⟨P,vertices,path,first,last⟩:=Z58 G (k+1) (by omega) X Z
  (fun i j e=>Finset.disjoint_left.mp shdis (xm j) (e ▸ zm i))
  (fun i=>Fin.cases ew.symm (fun j=>(ed j).2.symm) i) (by
   intro i j; refine Fin.cases ?_ (fun b eq=>?_) j
   ·intro eq; change i.val+1=0 at eq; omega
   ·have e:i=b.castSucc:=Fin.ext (by change i.val+1=b.val+1 at eq; simpa using eq)
    exact e ▸ (ed b).1)
 let x:=X ⟨k+1-1,by omega⟩
 let B:=H.filter (G.Adj x) \ Finset.univ.map Z
 have bc:m≤ B.card:=by
  have c:=Finset.le_card_sdiff (Finset.univ.map Z) (H.filter (G.Adj x))
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at c
  have d:=deg x (xm _)
  dsimp only [B]; omega
 have bh:B⊆H:=Finset.sdiff_subset.trans (Finset.filter_subset ..)
 apply attachLeaves G (k+1) n m (by omega) P path A B asize bc
  (by rw [Finset.card_union_of_disjoint (ahdis.mono_right bh)]; omega)
 ·intro a ha
  refine ⟨?_,first ▸ (join a ha _ wh).symm⟩
  rintro ⟨i,rfl⟩
  rcases vertices i with ⟨j,h⟩|⟨j,h⟩
  ·exact Finset.disjoint_left.mp ahdis ha (h ▸ zm j)
  ·exact Finset.disjoint_left.mp asdis ha (h ▸ xm j)
 ·intro b hb
  refine ⟨?_,last ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2⟩
  rintro ⟨i,rfl⟩
  rcases vertices i with ⟨j,h⟩|⟨j,h⟩
  ·exact (Finset.mem_sdiff.mp hb).2 (h ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  ·exact Finset.disjoint_left.mp shdis (h ▸ xm j) (bh hb)
set_option maxHeartbeats 1600000 in
lemma Z162 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  [DecidableRel G.Adj] (k n m:ℕ) (hk:1≤ k) (hm:2≤ m) (hn:2*m+(k+1)≤ n)
  (A H J:Finset V) (ac:A.card=n+1) (hc:H.card=n+(k+1)-1) (jc:J.card=k)
  (ah:Disjoint A H) (aj:Disjoint A J) (jh:Disjoint J H)
  (join:∀ a∈A,∀ z∈H,G.Adj a z)
  (cover:∀ S:Finset V,Disjoint S H→ S.card=k+1→
   (∀ s∈S,n-m≤(H.filter (G.Adj s)).card)→
   ∃ X:Fin (k+1) ↪ V,∃ Y:Fin k ↪ V,(∀ i,X i∈S)∧(∀ i,Y i∈H)∧
   ∀ i,G.Adj (X i.castSucc) (Y i)∧G.Adj (X i.succ) (Y i)):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 by_cases extra:∃ a∈A,∃ w∉H,G.Adj a w
 ·obtain ⟨a,ha,w,hw,e⟩:=extra
  exact Or.inl (Z160 G (k+1) n m (by omega) (by omega) A H ac hc ah join a w ha hw e)
 push Not at extra
 let S:=A∪J
 have sc:S.card=n+(k+1):=by rw [Finset.card_union_of_disjoint aj,ac,jc]; omega
 have sh:Disjoint S H:=Finset.disjoint_left.mpr fun v hv hh=>(Finset.mem_union.mp hv).elim
  (fun h=>Finset.disjoint_left.mp ah h hh) (fun h=>Finset.disjoint_left.mp jh h hh)
 have miss (v) (hv:v∈S):(S.filter (Gᶜᶜ.Adj v)).card≤(k+1)-2:=by
  have sub:S.filter (Gᶜᶜ.Adj v)⊆J.erase v:=by
   intro u hu
   obtain ⟨su,e⟩:=Finset.mem_filter.mp hu
   have r:G.Adj v u:=by simpa using e
   have nu:u∉A:=fun h=>extra u h v (Finset.disjoint_left.mp sh hv) r.symm
   exact Finset.mem_erase.mpr ⟨r.ne.symm,(Finset.mem_union.mp su).resolve_left nu⟩
  by_cases vj:v∈J
  ·have h:=Finset.card_le_card sub
   rw [Finset.card_erase_of_mem vj,jc] at h
   omega
  ·have va:=(Finset.mem_union.mp hv).resolve_right vj
   have empty:S.filter (Gᶜᶜ.Adj v)=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
    intro u hu
    obtain ⟨su,e⟩:=Finset.mem_filter.mp hu
    exact extra v va u (Finset.disjoint_left.mp sh su) (by simpa using e))
   rw [empty]; simp
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
 by_cases blue:∃ z∈J,(k+1)+m≤(H.filter (Gᶜ.Adj z)).card
 ·right
  obtain ⟨z,hz,d⟩:=blue
  obtain ⟨f,hf,h0,_⟩:=denseSpanning (V:=V) Gᶜ (k+1) (n-((k+1)+m)) m
   (by omega) S (by omega) (by
    intro v hv
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (miss v hv)
    ext w; simp only [Finset.mem_filter]) z a (Finset.mem_union_right _ hz) (Finset.mem_union_left _ ha)
   (fun e=>Finset.disjoint_left.mp aj (e ▸ ha) hz)
  obtain ⟨L,hL⟩:=Z19 (H.filter (Gᶜ.Adj z)) ((k+1)+m) d
  apply Z102 (by omega:0 < k+1) (by omega:(k+1)+m≤ n) S f hf L
  ·intro i h; exact Finset.disjoint_left.mp sh h (Finset.mem_filter.mp (hL i)).1
  ·intro i; rw [h0]; exact (Finset.mem_filter.mp (hL i)).2
 ·left
  push Not at blue
  let R:=insert a J
  have aJ:a∉J:=Finset.disjoint_left.mp aj ha
  have rc:R.card=k+1:=by simp [R,aJ,jc]
  have rs:R⊆S:=by
   intro z h; rcases Finset.mem_insert.mp h with rfl|j
   ·exact Finset.mem_union_left _ ha
   ·exact Finset.mem_union_right _ j
  have redDeg (z) (hz:z∈R):n-m≤(H.filter (G.Adj z)).card:=by
   rcases Finset.mem_insert.mp hz with eqz|j
   ·subst z
    have eq:H.filter (G.Adj a)=H:=Finset.filter_true_of_mem (join a ha)
    rw [eq]; omega
   ·have e:H.filter (fun h=>¬G.Adj z h)=H.filter (Gᶜ.Adj z):=by
     ext h; by_cases hh:h∈H
     ·have ne:z≠h:=fun e=>Finset.disjoint_left.mp jh j (e ▸ hh)
      simp [hh,SimpleGraph.compl_adj,ne]
     ·simp [hh]
    have c:=Finset.card_filter_add_card_filter_not (s:=H) (p:=G.Adj z)
    rw [e] at c
    have b:=blue z j; omega
  have rh:=sh.mono_left rs
  obtain ⟨X,Y,xm,ym,ed⟩:=cover R rh rc redDeg
  have ar:Disjoint (A.erase a) R:=by
   apply Finset.disjoint_left.mpr
   intro z hz h
   obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hz
   exact (Finset.mem_insert.mp h).elim ne (Finset.disjoint_left.mp aj mem)
  apply Z161 G k n m hk (A.erase a) H R
   (by rw [Finset.card_erase_of_mem ha,ac]; omega) ar (ah.mono_left (Finset.erase_subset ..)) rh
   (fun u h=>join u (Finset.mem_erase.mp h).2) (fun s hs=>(show k+1+m≤ n-m by omega).trans (redDeg s hs))
   X Y xm ym ed
lemma Z163 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:1≤ k) (hm:2≤ m) (hn:k≤ n)
  (hN:Fintype.card V=max (2*n+2*(k+1)-1) (n+2*m+3*(k+1)-1))
  (A H J:Finset V) (ac:A.card=n+1) (jc:J.card≤ k)
  (parts:H.card+A.card+J.card=Fintype.card V)
  (ah:Disjoint A H) (aj:Disjoint A J) (jh:Disjoint J H) (join:∀ a∈A,∀ x∈H,G.Adj a x)
  (cover:∀ (S:Finset V) (δ:ℕ),Disjoint S H→ S.card=k+1→ k+1≤δ→ H.card+1≤2*δ→
   (∀ s∈S,δ≤(H.filter (G.Adj s)).card)→
   ∃ X:Fin (k+1) ↪ V,∃ Y:Fin k ↪ V,(∀ i,X i∈S)∧(∀ i,Y i∈H)∧
   ∀ i,G.Adj (X i.castSucc) (Y i)∧G.Adj (X i.succ) (Y i)):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 by_cases big:n+(k+1)≤ H.card
 ·exact Z106 G (k+1) n m (by omega) (by omega) hm
   (by omega) A H ac ah join big (by omega) (by omega)
 ·apply Z162 G k n m hk hm (by omega) A H J ac
   (by omega) (by omega) ah aj jh join
  intro S dis sz ds
  apply cover S (n-m) dis sz (by omega) (by omega) ds
lemma Z164 {V:Type*} [DecidableEq V] [Fintype V] (K:SimpleGraph V)
  [DecidableRel K.Adj] (k n m:ℕ) (hk:1≤ k) (hm:2≤ m) (hn:k≤ n)
  (hN:Fintype.card V=max (2*n+2*(k+1)-1) (n+2*m+3*(k+1)-1))
  (A W B:Finset V) (r b:V) (hr:r∉A) (hb:b∉A) (hA:A.card=n+1)
  (hW:∀ w,w∈W↔ w∉A∧w≠r∧w≠b) (sub:B⊆W) (small:B.card < k)
  (join:∀ a∈A,K.Adj r a) (pure:∀ w∈W,w∉B→∀ a∈A,K.Adj w a)
  (cover:Z159 V k):
  (Link (k+1) n m).IsContained K∨(Link (k+1) n m).IsContained Kᶜ:=by
 classical
 let J:=insert b B
 let H:=Aᶜ \ J
 have jA:J⊆Aᶜ:=by
  intro j hj
  rcases Finset.mem_insert.mp hj with eq|mem
  ·exact Finset.mem_compl.mpr (eq ▸ hb)
  ·exact Finset.mem_compl.mpr ((hW j).mp (sub mem)).1
 have jc:J.card≤ k:=(Finset.card_insert_le ..).trans (by omega)
 have part:=Finset.card_sdiff_of_subset jA
 have pa:=Finset.card_compl_add_card A
 have le:=Finset.card_le_card jA
 refine Z163 K k n m hk hm hn hN A H J hA jc
  (by dsimp only [H]; omega) (disjoint_compl_right.mono_right Finset.sdiff_subset)
  (disjoint_compl_right.mono_right jA) (Finset.disjoint_left.mpr (fun _ h e=>(Finset.mem_sdiff.mp e).2 h)) ?_ ?_
 ·intro a ha w hw
  obtain ⟨wc,nj⟩:=Finset.mem_sdiff.mp hw
  by_cases eq:w=r
  ·rw [eq]; exact (join a ha).symm
  ·have wp:w∈W:=(hW w).mpr ⟨Finset.mem_compl.mp wc,eq,fun e=>nj (Finset.mem_insert.mpr (Or.inl e))⟩
   exact (pure w wp (fun e=>nj (Finset.mem_insert_of_mem e)) a ha).symm
 ·intro S δ; exact cover K S H δ
set_option maxHeartbeats 1600000 in
lemma Z165 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (k n m:ℕ) (hk:3≤ k) (hn:k≤ n) (hm:2≤ m)
  (hN:Fintype.card V=max (2*n+2*(k+1)-1) (n+2*m+3*(k+1)-1))
  (r b:V) (A:Finset V) (ac:A.card=n+1) (hr:∀ a∈A,G.Adj r a) (hb:∀ a∈A,Gᶜ.Adj b a)
  (cycle:∀ S:Finset V,3*k-1≤ S.card→∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i)))))
  (cover:Z159 V k):
  (Link (k+1) n m).IsContained G∨(Link (k+1) n m).IsContained Gᶜ:=by
 classical
 have rA:r∉A:=fun h=>(hr _ h).ne rfl
 have bA:b∉A:=fun h=>(hb _ h).ne rfl
 obtain ⟨a,ham⟩:=Finset.card_pos.mp (show 0 < A.card by omega)
 have br:b≠r:=fun h=>(hb a ham).2 (h ▸ hr a ham)
 let W:=(Aᶜ.erase r).erase b
 let R:=W.filter (fun w=>∃ a∈A,G.Adj w a)
 let B:=W.filter (fun w=>∃ a∈A,Gᶜ.Adj w a)
 have hW (w):w∈W↔ w∉A∧w≠r∧w≠b:=by simp [W,and_comm,and_left_comm,and_assoc]
 have wc:3*k+2*m-1≤ W.card:=by
  have pc:=Finset.card_compl_add_card A
  dsimp only [W]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨br,Finset.mem_compl.mpr bA⟩),
   Finset.card_erase_of_mem (Finset.mem_compl.mpr rA)]
  omega
 have wb (w) (h:w∈W):w∈B↔∃ a∈A,Gᶜ.Adj w a:=by simp [B,h]
 have wr (w) (h:w∈W):w∈R↔∃ a∈A,G.Adj w a:=by simp [R,h]
 by_cases hR:k≤ R.card
 ·by_cases hB:k≤ B.card
  ·exact Z122 G k n m hk hm r b A W R B rA
    (fun h=>((hW r).mp h).2.1 rfl) bA (fun h=>((hW b).mp h).2.2 rfl)
    (Finset.disjoint_left.mpr fun v h h'=>((hW v).mp h').1 h) ac.ge hr hb wc
    (Finset.filter_subset ..) (Finset.filter_subset ..) hR hB wr wb (fun S _ hs=>cycle S (by omega))
  ·apply Z164 G k n m (by omega) hm hn hN A W B r b rA bA ac hW
    (Finset.filter_subset ..) (by omega) hr _ cover
   intro w hw neg a ha
   by_contra no
   exact neg ((wb _ hw).mpr ⟨a,ha,fun e=>((hW w).mp hw).1 (e ▸ ha),no⟩)
 ·have rev:=Z164 Gᶜ k n m (by omega) hm hn hN A W R b r bA rA ac
   (fun w=>by rw [hW]; tauto) (Finset.filter_subset ..) (by omega) hb (by
    intro w hw neg a ha
    exact ⟨fun e=>((hW w).mp hw).1 (e ▸ ha),fun red=>neg ((wr _ hw).mpr ⟨a,ha,red⟩)⟩) cover
  simpa using rev.symm
lemma Z166 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m:ℕ) (hp:2≤ p) (u:V) (A B:Finset V) (ac:A.card=n+p-1)
  (ab:Disjoint A B) (ua:u∉A) (ub:u∉B) (join:∀ a∈A,G.Adj u a)
  (ad:∀ a∈A,p-1≤(A.filter (G.Adj a)).card+1) (bd:∀ b∈B,p-1≤(A.filter (G.Adj b)).card)
  (deg:∀ b∈B,B.card≤((A∪B).filter (G.Adj b)).card)
  (broom:B.card*(m+p-2) < ∑ b∈B,(B.filter (G.Adj b)).card→
   ∃ z x:V,∃ P:List V,∃ M:Finset V,P.length=p∧P.Nodup∧P.IsChain G.Adj∧
    P.head?=some z∧P.getLast?=some x∧(∀ v∈P,v∈B)∧m≤ M.card∧M⊆B∧∀ v∈M,v∉P∧G.Adj z v)
  (fail:¬(Link p n m).IsContained G):
  B.card*B.card≤(∑ b∈B,(A.filter (G.Adj b)).card)+B.card*(m+p-2):=by
 classical
 have sparse:∑ b∈B,(B.filter (G.Adj b)).card≤ B.card*(m+p-2):=by
  by_contra! dense
  obtain ⟨z,x,P,M,len,nd,path,first,last,mem,mc,mb,leaves⟩:=broom dense
  apply fail
  exact Z151 G p n m p (p-1) (by omega) (by omega) u z x A B M P (by omega)
   ab ua ub join ad (bd x (mem _ (List.mem_of_mem_getLast? last))) len nd path first last mem mc mb leaves
 have split (v:V):((A∪B).filter (G.Adj v)).card=(A.filter (G.Adj v)).card+(B.filter (G.Adj v)).card:=by
  rw [Finset.filter_union,Finset.card_union_of_disjoint (ab.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
 have lower:=Finset.sum_le_sum (s:=B) (f:=fun _=>B.card) deg
 simp only [split,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at lower
 omega
set_option maxHeartbeats 1600000 in
lemma Z167 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m l:ℕ) (hp:2≤ p) (u x:V) (A B:Finset V) (ua:u∉A) (ub:u∉B) (ux:u≠x)
  (ab:Disjoint A B) (join:∀ a∈A,G.Adj u a)
  (space:n+(2*p-2)+l≤(A.erase x).card)
  (dx:2*p-2+l≤((A.erase x).filter (G.Adj x)).card)
  (da:∀ a∈A.erase x,2*p-2+l≤((A.erase x).filter (G.Adj a)).card+1)
  (db:m-l≤(B.filter (G.Adj x)).card):
  (Link p n m).IsContained G:=by
 classical
 obtain ⟨J,sub,jc⟩:=Finset.exists_subset_card_eq (s:=(A.erase x).filter (G.Adj x)) (n:=l) (by omega)
 let D:=B.filter (G.Adj x)
 let M:=J∪D
 let C:=A.erase x \ J
 let E:=insert x M
 have jA:J⊆A.erase x:=sub.trans (Finset.filter_subset ..)
 have cc:n+(2*p-2)≤ C.card:=by rw [show C=A.erase x \ J from rfl,Finset.card_sdiff_of_subset jA,jc]; omega
 have mb (v) (h:v∈M):v≠x∧v≠u∧G.Adj x v:=by
  rcases Finset.mem_union.mp h with j|d
  ·obtain ⟨a,edge⟩:=Finset.mem_filter.mp (sub j)
   exact ⟨edge.ne.symm,fun eq=>ua (eq ▸ (Finset.mem_erase.mp a).2),edge⟩
  ·obtain ⟨b,edge⟩:=Finset.mem_filter.mp d
   exact ⟨edge.ne.symm,fun eq=>ub (eq ▸ b),edge⟩
 have mc:m≤ M.card:=by
  have sep:=ab.mono (jA.trans (Finset.erase_subset ..)) (show D⊆B from Finset.filter_subset ..)
  dsimp only [M]; rw [Finset.card_union_of_disjoint sep,jc]; dsimp only [D]; omega
 have ce:Disjoint C E:=Finset.disjoint_left.mpr (by
  intro a c e
  obtain ⟨ae,nj⟩:=Finset.mem_sdiff.mp c
  rcases Finset.mem_insert.mp e with eq|m
  ·exact (Finset.mem_erase.mp ae).1 eq
  ·exact (Finset.mem_union.mp m).elim nj (fun d=>Finset.disjoint_left.mp ab (Finset.mem_erase.mp ae).2 (Finset.mem_filter.mp d).1))
 have loss (v:V):((A.erase x).filter (G.Adj v)).card≤(C.filter (G.Adj v)).card+l:=by
  have le:=Finset.le_card_sdiff J ((A.erase x).filter (G.Adj v))
  have eq:(A.erase x).filter (G.Adj v) \ J=C.filter (G.Adj v):=by ext a; simp [C,and_comm,and_left_comm,and_assoc]
  rw [eq,jc] at le; omega
 apply Z151 G p n m 1 (2*p-2) (by omega) (by omega) u x x C E M [x] cc ce
  (fun h=>ua (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2)
  (fun h=>(Finset.mem_insert.mp h).elim ux (fun m=>(mb _ m).2.1 rfl))
  (fun a c=>join a (Finset.mem_erase.mp (Finset.mem_sdiff.mp c).1).2)
  (fun a h=>by have h':=da a (Finset.mem_sdiff.mp h).1; have ℓ:=loss a; omega)
  (by have h:=loss x; omega) rfl (by simp) (by simp) rfl rfl (by simp [E])
  mc (Finset.subset_insert ..)
 intro v h; exact ⟨by simpa using (mb v h).1,(mb v h).2.2⟩
set_option maxHeartbeats 1600000 in
lemma Z168 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (p n m r:ℕ) (hp:2≤ p) (hm:2≤ m) (u:V) (A B:Finset V)
  (ac:A.card=n+2*p-1+r) (bc:B.card=max n (2*m+p)-r-1) (ab:Disjoint A B) (ua:u∉A) (ub:u∉B)
  (join:∀ a∈A,G.Adj u a)
  (ad:∀ a∈A,2*p-2+r≤(A.filter (G.Adj a)).card)
  (bd:∀ b∈B,2*p-1+r≤(A.filter (G.Adj b)).card)
  (deg:∀ b∈B,B.card≤((A∪B).filter (G.Adj b)).card):
  (Link p n m).IsContained G:=by
 classical
 have rootA (a) (ha:a∈A) (h:m-r≤(B.filter (G.Adj a)).card):(Link p n m).IsContained G:=by
  apply Z167 G p n m (min r m) hp u a A B ua ub (fun eq=>ua (eq ▸ ha)) ab join
  ·rw [Finset.card_erase_of_mem ha]; omega
  ·rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)]; have e:=ad a ha; omega
  ·intro v hv; rw [Finset.filter_erase]
   have h':=ad v (Finset.mem_erase.mp hv).2
   have dr:=Finset.pred_card_le_card_erase (s:=A.filter (G.Adj v)) (a:=a); omega
  ·omega
 have rootB (b) (hb:b∈B) (h:m-(r+1)≤(B.filter (G.Adj b)).card):(Link p n m).IsContained G:=by
  have nb:b∉A:=fun e=>Finset.disjoint_left.mp ab e hb
  apply Z167 G p n m (min (r+1) m) hp u b A B ua ub (fun eq=>ub (eq ▸ hb)) ab join
  ·rw [Finset.erase_eq_of_notMem nb]; omega
  ·rw [Finset.erase_eq_of_notMem nb]; have e:=bd b hb; omega
  ·rw [Finset.erase_eq_of_notMem nb]; intro a ha; have e:=ad a ha; omega
  ·omega
 by_contra fail
 have da (a) (ha:a∈A):(B.filter (G.Adj a)).card < m-r:=Nat.lt_of_not_ge (fun h=>fail (rootA a ha h))
 have db (b) (hb:b∈B):(B.filter (G.Adj b)).card < m-(r+1):=Nat.lt_of_not_ge (fun h=>fail (rootB b hb h))
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<A.card by omega)
 have rl:r < m:=by have h:=da a ha; omega
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<B.card by omega)
 have rl':r+1 < m:=by have h:=db b hb; omega
 have split (v:V):((A∪B).filter (G.Adj v)).card=(A.filter (G.Adj v)).card+(B.filter (G.Adj v)).card:=by
  rw [Finset.filter_union,Finset.card_union_of_disjoint (ab.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
 have lower:B.card*B.card≤(∑ b∈B,(A.filter (G.Adj b)).card)+(∑ b∈B,(B.filter (G.Adj b)).card):=by
  have s:=Finset.sum_le_sum (s:=B) (f:=fun _=>B.card) deg
  simpa only [split,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using s
 have cross:∑ b∈B,(A.filter (G.Adj b)).card=∑ a∈A,(B.filter (G.Adj a)).card:=by
  calc
   _=∑ a∈A,(B.filter (fun b=>G.Adj b a)).card:=Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=A) G.Adj
   _=_:=Finset.sum_congr rfl (fun a _=>congrArg Finset.card (Finset.filter_congr (fun b _=>G.adj_comm b a)))
 rw [cross] at lower
 have l₁:=Finset.sum_le_sum (s:=A) (g:=fun _=>m-r-1) (fun a ha=>show (B.filter (G.Adj a)).card≤ m-r-1 by have h:=da a ha; omega)
 have l₂:=Finset.sum_le_sum (s:=B) (g:=fun _=>m-r-2) (fun b hb=>show (B.filter (G.Adj b)).card≤ m-r-2 by have h:=db b hb; omega)
 simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at l₁ l₂
 let z:=max n (2*m+p)
 have zl:2*m+p≤ z:=le_max_right .. 
 have zn:n≤ z:=le_max_left .. 
 have ac':A.card≤ z+2*p-1+r:=by omega
 have mult:=Nat.mul_le_mul_right (m-r-1) ac'
 have bc':B.card=z-r-1:=bc
 have upper:(z-r-1)*(z-r-1)≤(z+2*p-1+r)*(m-r-1)+(z-r-1)*(m-r-2):=by rw [←bc']; omega
 zify [show r≤ z by omega,show 1≤ z-r by omega,show 1≤ z+2*p by omega,
  show r≤ m by omega,show 1≤ m-r by omega,show 2≤ m-r by omega] at upper
 have hprod:0≤((z:ℤ)-2*m-p)*((z:ℤ)+p+1):=mul_nonneg (by omega) (by omega)
 nlinarith [sq_nonneg ((p:ℤ)+r)]
set_option maxHeartbeats 1600000 in
lemma Z169 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (n:ℕ) (u:V)
  (maxdeg:∀ v,Gᶜ.degree v≤ G.degree u)
  (nopair:∀ r b:V,∀ I:Finset V,(∀ x∈I,G.Adj r x)→(∀ x∈I,Gᶜ.Adj b x)→ I.card≤ n):
  let A:=G.neighborFinset u
  let B:=Gᶜ.neighborFinset u
  A.card+B.card+1=Fintype.card V∧
   (∀ a∈A,A.card≤(A.filter (G.Adj a)).card+n+1)∧
   (∀ b∈B,A.card≤(A.filter (G.Adj b)).card+n)∧
   ∀ b∈B,B.card≤((A∪B).filter (G.Adj b)).card:=by
 classical
 let A:=G.neighborFinset u
 let B:=Gᶜ.neighborFinset u
 have ac:A.card=G.degree u:=G.card_neighborFinset_eq_degree u
 have bc:B.card=Fintype.card V-1-G.degree u:=by rw [show B=Gᶜ.neighborFinset u from rfl,Gᶜ.card_neighborFinset_eq_degree,G.degree_compl]
 have nonempty:0<Fintype.card V:=Fintype.card_pos_iff.mpr ⟨u⟩
 have ub:G.degree u < Fintype.card V:=G.degree_lt_card_verts u
 have part:A.card+B.card+1=Fintype.card V:=by omega
 have miss (z:V):((A.erase z).filter (fun a=>¬G.Adj z a)).card≤ n:=by
  apply nopair u z
  ·intro a h; exact (G.mem_neighborFinset u a).mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
  ·intro a h; obtain ⟨az,e⟩:=Finset.mem_filter.mp h; exact ⟨(Finset.mem_erase.mp az).1.symm,e⟩
 have sides (z:V):(A.filter (G.Adj z)).card+((A.erase z).filter (fun a=>¬G.Adj z a)).card=(A.erase z).card:=by
  have eq:=Finset.card_filter_add_card_filter_not (s:=A.erase z) (p:=G.Adj z)
  rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)] at eq
  exact eq
 refine ⟨part,?_,?_,?_⟩
 ·intro a h; change A.card≤(A.filter (G.Adj a)).card+n+1; have d:=sides a; have hsize:=Finset.pred_card_le_card_erase (s:=A) (a:=a); have e:=miss a; omega
 ·intro b h; change A.card≤(A.filter (G.Adj b)).card+n; have d:=sides b
  have nA:b∉A:=fun a=>((Gᶜ.mem_neighborFinset u b).mp h).2 ((G.mem_neighborFinset u b).mp a)
  have e:=miss b; rw [Finset.erase_eq_of_notMem nA] at d e; omega
 ·intro b h
  have no:=(Gᶜ.mem_neighborFinset u b).mp h
  have eq:(A∪B).filter (G.Adj b)=G.neighborFinset b:=by
   ext x; constructor
   ·intro hx; exact (G.mem_neighborFinset b x).mpr (Finset.mem_filter.mp hx).2
   ·intro hx
    have ed:=(G.mem_neighborFinset b x).mp hx
    have xu:u≠x:=by rintro rfl; exact no.2 ed.symm
    refine Finset.mem_filter.mpr ⟨?_,ed⟩
    by_cases red:G.Adj u x
    ·exact Finset.mem_union_left _ ((G.mem_neighborFinset u x).mpr red)
    ·exact Finset.mem_union_right _ ((Gᶜ.mem_neighborFinset u x).mpr ⟨xu,red⟩)
  change B.card≤((A∪B).filter (G.Adj b)).card
  rw [eq,G.card_neighborFinset_eq_degree]
  have bound:=maxdeg b; rw [G.degree_compl] at bound; omega
set_option maxHeartbeats 1600000 in
lemma outerDegree {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (p n m:ℕ) (hm:2≤ m) (hp:2≤ p) (lo:2*m+p-1≤ n)
  (hc:Fintype.card V=max (2*n+2*p-1) (n+2*m+3*p-1)) (u:V)
  (mx:∀ v,G.degree v≤ G.degree u∧Gᶜ.degree v≤ G.degree u)
  (out:G.degree u<n+p∨n+2*p-1≤ G.degree u)
  (nopair:∀ r b:V,∀ I:Finset V,(∀ x∈I,G.Adj r x)→(∀ x∈I,Gᶜ.Adj b x)→ I.card≤ n)
  (broom:∀ (K:SimpleGraph V) [DecidableRel K.Adj] (B:Finset V),
   B.card*(m+p-2) < ∑ b∈B,(B.filter (K.Adj b)).card→
    ∃ z x:V,∃ P:List V,∃ M:Finset V,P.length=p∧P.Nodup∧P.IsChain K.Adj∧
     P.head?=some z∧P.getLast?=some x∧(∀ v∈P,v∈B)∧m≤ M.card∧M⊆B∧∀ v∈M,v∉P∧K.Adj z v):
  (Link p n m).IsContained G∨(Link p n m).IsContained Gᶜ:=by
 classical
 let A:=G.neighborFinset u
 let B:=Gᶜ.neighborFinset u
 have ac:A.card=G.degree u:=G.card_neighborFinset_eq_degree u
 have bc:B.card=Gᶜ.degree u:=Gᶜ.card_neighborFinset_eq_degree u
 have ua:u∉A:=by simp [A]
 have ub:u∉B:=by simp [B]
 have join (v) (h:v∈A):=(G.mem_neighborFinset u v).mp h
 have blue (v) (h:v∈B):=(Gᶜ.mem_neighborFinset u v).mp h
 have ab:Disjoint A B:=Finset.disjoint_left.mpr (fun _ a b=>(blue _ b).2 (join _ a))
 obtain ⟨part,ad,bd,deg⟩:=Z169 G n u (fun v=>(mx v).2) nopair
 change A.card+B.card+1=Fintype.card V at part
 change ∀ a∈A,A.card≤(A.filter (G.Adj a)).card+n+1 at ad
 change ∀ b∈B,A.card≤(A.filter (G.Adj b)).card+n at bd
 have dom:=(mx u).2
 rcases out with small|large
 ·have eqA:A.card=n+p-1:=by omega
  have eqB:B.card=n+p-1:=by omega
  have eq:G.degree u=Gᶜ.degree u:=by omega
  have rev (r b:V) (I:Finset V) (h:∀ x∈I,Gᶜ.Adj r x) (k:∀ x∈I,Gᶜᶜ.Adj b x):I.card≤ n:=
   nopair b r I (by simpa using k) h
  have dom' (v:V):Gᶜᶜ.degree v≤ Gᶜ.degree u:=by
   rw [Gᶜ.degree_compl,G.degree_compl,←eq]
   have l:=G.degree_lt_card_verts v
   have h:=(mx v).1; omega
  have back:Gᶜᶜ.neighborFinset u=A:=by
   ext v
   change v∈Gᶜᶜ.neighborFinset u↔ v∈G.neighborFinset u
   simp only [SimpleGraph.mem_neighborFinset]
   exact Iff.of_eq (congrArg (fun K:SimpleGraph V=>K.Adj u v) (compl_compl G))
  obtain ⟨_,ad',bd',deg'⟩:=Z169 Gᶜ n u dom' rev
  rw [back] at bd' deg'
  change ∀ b∈B,B.card≤(B.filter (Gᶜ.Adj b)).card+n+1 at ad'
  change ∀ a∈A,B.card≤(B.filter (Gᶜ.Adj a)).card+n at bd'
  by_contra noTarget
  have neither:=not_or.mp noTarget
  have red:=Z166 G p n m hp u A B eqA ab ua ub join
   (fun a h=>by have d:=ad a h; omega) (fun b h=>by have d:=bd b h; omega) deg (broom G B) neither.1
  have blu:=Z166 Gᶜ p n m hp u B A eqB ab.symm ub ua blue
   (fun b h=>by have d:=ad' b h; change B.card≤_ at d; omega)
   (fun a h=>by have d:=bd' a h; change B.card≤_ at d; omega) deg' (broom Gᶜ A) neither.2
  have rc:∑ b∈B,(A.filter (G.Adj b)).card=∑ a∈A,(B.filter (G.Adj a)).card:=by
   calc
    _=∑ a∈A,(B.filter (fun b=>G.Adj b a)).card:=Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=A) G.Adj
    _=_:=Finset.sum_congr rfl (fun a _=>congrArg Finset.card (Finset.filter_congr (fun b _=>G.adj_comm b a)))
  have total:(∑ a∈A,(B.filter (G.Adj a)).card)+(∑ a∈A,(B.filter (Gᶜ.Adj a)).card)=A.card*B.card:=by
   rw [←Finset.sum_add_distrib]
   have row (a) (ha:a∈A):(B.filter (G.Adj a)).card+(B.filter (Gᶜ.Adj a)).card=B.card:=by
    have eq:B.filter (Gᶜ.Adj a)=B.filter (fun b=>¬G.Adj a b):=Finset.filter_congr (by
     intro b hb; exact ⟨fun e=>e.2,fun e=>⟨fun h=>Finset.disjoint_left.mp ab (h ▸ ha) hb,e⟩⟩)
    rw [eq]; exact Finset.card_filter_add_card_filter_not ..
   simp only [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [rc] at red
  have le:(n+p-1)*(n+p-1)≤(n+p-1)*(2*(m+p-2)):=by
   simp only [eqA,eqB] at total red blu
   rw [show (n+p-1)*(2*(m+p-2))=(n+p-1)*(m+p-2)+(n+p-1)*(m+p-2) by ring]
   omega
  have strict:2*(m+p-2)<n+p-1:=by omega
  exact (Nat.not_lt_of_ge le) (Nat.mul_lt_mul_of_pos_left strict (by omega))
 ·left
  let r:=A.card-(n+2*p-1)
  have av:A.card=n+2*p-1+r:=by dsimp [r]; omega
  exact Z168 G p n m r hp hm u A B av (by omega) ab ua ub join
   (fun a h=>by have d:=ad a h; omega) (fun b h=>by have d:=bd b h; omega) deg
set_option maxHeartbeats 1600000 in
lemma Z171
  (cycle:∀ k:ℕ,3≤ k→
   rnum (cycleGraph (2*k)) (cycleGraph (2*k))≤3*k-1)
  (short:∀ p n m:ℕ,2≤ p→2≤ m→ m≤ n→ p≤3→
   rnum (Link p n m) (Link p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)))
  (cover:∀ (N k:ℕ) (G:SimpleGraph (Fin N)) [DecidableRel G.Adj] (S H:Finset (Fin N)) (δ:ℕ),
   Disjoint S H→ S.card=k+1→ k+1≤δ→ H.card+1≤2*δ→(∀ s∈S,δ≤(H.filter (G.Adj s)).card)→
    ∃ X:Fin (k+1) ↪ Fin N,∃ Y:Fin k ↪ Fin N,(∀ i,X i∈S)∧(∀ i,Y i∈H)∧
     ∀ i,G.Adj (X i.castSucc) (Y i)∧G.Adj (X i.succ) (Y i))
  (broom:∀ (N t m:ℕ),1≤ t→2≤ m→∀ (G:SimpleGraph (Fin N)) [DecidableRel G.Adj] (B:Finset (Fin N)),
   B.card*(m+t-2) < ∑ b∈B,(B.filter (G.Adj b)).card→
    ∃ z x:Fin N,∃ P:List (Fin N),∃ M:Finset (Fin N),P.length=t∧P.Nodup∧P.IsChain G.Adj∧
     P.head?=some z∧P.getLast?=some x∧(∀ v∈P,v∈B)∧m≤ M.card∧M⊆B∧∀ v∈M,v∉P∧G.Adj z v)
  (weight:∀ (N t:ℕ),3≤ t→∀ (W:Finset (Fin N)) (K:SimpleGraph ↥W) [DecidableRel K.Adj] (D:Finset ↥W),
   (∀ v,∀ c:K.Walk v v,c.IsCycle→(c.support.toFinset∩D).card < t)→
    (∑ b∈D,K.degree b)≤(t-1)*Fintype.card ↥W):
  ∀ (p n m:ℕ),2≤ p→2≤ m→ m≤ n→
   rnum (Link p n m) (Link p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)):=by
 classical
 apply baseRows cycle short
 intro p n m hm hp lo hi G _
 let N:=Z137 p n m
 change SimpleGraph (Fin N) at G
 letI:DecidableRel G.Adj:=fun _ _=>Classical.propDecidable _
 have Npos:0 < N:=by dsimp [N,Z137]; omega
 haveI:Nonempty (Fin N):=⟨⟨0,Npos⟩⟩
 have handle (K:SimpleGraph (Fin N)) [DecidableRel K.Adj] (u:Fin N)
   (mx:∀ v,K.degree v≤ K.degree u∧Kᶜ.degree v≤ K.degree u):Z139 K p n m:=by
  have extract (pair:Z138 K n):Z139 K p n m:=by
   obtain ⟨r,b,A,ac,hr,hb⟩:=pair
   have eq:p-1+1=p:=by omega
   have h:=Z165 K (p-1) n m (by omega) (by omega) hm
    (by rw [Fintype.card_fin,eq]; rfl) r b A ac hr hb
    (fun S sz=>Z113 K (p-1) (by omega) S ((cycle (p-1) (by omega)).trans sz)) (cover N (p-1))
   rwa [eq] at h
  by_cases pair:Z138 K n
  ·exact extract pair
  have no (r b:Fin N) (I:Finset (Fin N)) (red:∀ a∈I,K.Adj r a) (blue:∀ a∈I,Kᶜ.Adj b a):I.card≤ n:=by
   by_contra! large
   obtain ⟨A,sub,ac⟩:=Finset.exists_subset_card_eq (s:=I) (n:=n+1) (by omega)
   exact pair ⟨r,b,A,ac,fun a h=>red a (sub h),fun a h=>blue a (sub h)⟩
  by_cases outside:K.degree u < n+p∨n+2*p-1≤ K.degree u
  ·exact outerDegree K p n m hm (by omega) lo (Fintype.card_fin _) u mx outside no (broom N p m (by omega) hm)
  apply Or.inl
  apply Z158 K p n m hm hp lo hi (Fintype.card_fin _) u (by omega) (by omega) (fun v=>(mx v).2) no
  ·intro J _ t ht B; exact broom N t m ht hm J B
  ·exact weight N
 obtain ⟨r,_,mr⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin N)) (fun v:Fin N=>G.degree v) Finset.univ_nonempty
 obtain ⟨b,_,mb⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin N)) (fun v:Fin N=>Gᶜ.degree v) Finset.univ_nonempty
 by_cases red:Gᶜ.degree b≤ G.degree r
 ·exact handle G r (fun v=>⟨mr v (Finset.mem_univ _),(mb v (Finset.mem_univ _)).trans red⟩)
 ·have blue:=handle Gᶜ b (fun v=>⟨mb v (Finset.mem_univ _),by
    rw [Gᶜ.degree_compl,G.degree_compl]
    have d:=G.degree_lt_card_verts v
    have h:G.degree v≤ G.degree r:=mr v (Finset.mem_univ _); omega⟩)
  change (Link p n m).IsContained Gᶜ∨(Link p n m).IsContained Gᶜᶜ at blue
  exact blue.elim Or.inr (fun h₂=>Or.inl (Eq.mp (congrArg
   (fun K:SimpleGraph (Fin N)=>(Link p n m).IsContained K) (compl_compl G)) h₂))

-- 上界归纳
theorem reduction
  (cycle:∀ k:ℕ,3≤ k→
   rnum (cycleGraph (2*k)) (cycleGraph (2*k))≤3*k-1)
  (short:∀ p n m:ℕ,2≤ p→2≤ m→ m≤ n→ p≤3→
   rnum (Link p n m) (Link p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)))
  (cover:∀ (N k:ℕ) (G:SimpleGraph (Fin N)) [DecidableRel G.Adj] (S H:Finset (Fin N)) (δ:ℕ),
   Disjoint S H→ S.card=k+1→ k+1≤δ→ H.card+1≤2*δ→(∀ s∈S,δ≤(H.filter (G.Adj s)).card)→
    ∃ X:Fin (k+1) ↪ Fin N,∃ Y:Fin k ↪ Fin N,(∀ i,X i∈S)∧(∀ i,Y i∈H)∧
     ∀ i,G.Adj (X i.castSucc) (Y i)∧G.Adj (X i.succ) (Y i))
  (weight:∀ (N t:ℕ),3≤ t→∀ (W:Finset (Fin N)) (K:SimpleGraph ↥W) [DecidableRel K.Adj] (D:Finset ↥W),
   (∀ v,∀ c:K.Walk v v,c.IsCycle→(c.support.toFinset∩D).card < t)→
    (∑ b∈D,K.degree b)≤(t-1)*Fintype.card ↥W):
  ∀ (p n m:ℕ),2≤ p→2≤ m→ m≤ n→
   rnum (Link p n m) (Link p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)):=by
 apply Z171 cycle short cover _ weight
 intro N t m ht hm G _ B dense
 exact broomCopy G t m ht hm B dense
end

-- 标记圈的度数和
def Z173 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (r:V) (C:Finset V) (x:V):Prop:=
 ∃ P:List V,P.head?=some r∧P.getLast?=some x∧P.Nodup∧P.IsChain G.Adj∧P.toFinset=C
lemma Z174 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {r x y w:V}
  (A D:List V) (hd:(A++y::w::D).head?=some r) (tl:(A++y::w::D).getLast?=some x)
  (nd:(A++y::w::D).Nodup) (ch:(A++y::w::D).IsChain G.Adj) (edge:G.Adj x y):
  Z173 G r (A++y::w::D).toFinset w:=by
 let Q:=(A++[y])++(w::D).reverse
 have alt:(A++y::w::D)=(A++[y])++(w::D):=by simp
 have last:(w::D).getLast?=some x:=by
  rwa [alt,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w D)] at tl
 have head:(w::D).reverse.head?=some x:=by rw [List.head?_reverse]; exact last
 have perm:Q.Perm (A++y::w::D):=by
  rw [alt]; exact (List.reverse_perm (w::D)).append_left _
 refine ⟨Q,?_,?_,perm.nodup_iff.mpr nd,?_,?_⟩
 ·cases A <;> simpa [Q] using hd
 ·change ((A++[y])++(w::D).reverse).getLast?=some w
  rw [List.getLast?_append_of_ne_nil _ (by simp:(w::D).reverse≠[]),List.getLast?_reverse];rfl
 ·have start:=(List.isChain_append_cons_cons.mp ch).1
  have rest:=(List.isChain_append_cons_cons.mp ch).2.2
  refine start.append (List.isChain_reverse.mpr (rest.imp (fun _ _ h=>h.symm))) ?_
  intro a ha b hb
  have ay:a=y:=Eq.symm (by simpa using ha)
  have bx:b=x:=Eq.symm (by simpa only [head,Option.mem_some_iff] using hb)
  simpa [ay,bx] using edge.symm
 ·ext b; exact List.mem_toFinset.trans ((perm.mem_iff (a:=b)).trans List.mem_toFinset.symm)
set_option maxHeartbeats 1600000 in
lemma Z175 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (W:Finset V) (r:V) (hr:r∈W):
  ∃ C E:Finset V,C⊆W∧E.Nonempty∧E⊆C∧(∀ x,x∈E↔ Z173 G r C x)∧
   (∀ U⊆W,∀ y,Z173 G r U y→ U.card≤ C.card)∧∀ x∈E,W.filter (G.Adj x)⊆C∧(W.filter (G.Adj x)).card≤ E.card:=by
 classical
 let candidates:=W.powerset.filter (fun C=>∃ x,Z173 G r C x)
 have seed:({r}:Finset V)∈candidates:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr),r,[r],rfl,rfl,by simp,by simp,by simp⟩
 obtain ⟨C,ok,maximal⟩:=candidates.exists_max_image Finset.card ⟨_,seed⟩
 obtain ⟨cw,x,ex⟩:=Finset.mem_filter.mp ok
 have subCW:=Finset.mem_powerset.mp cw
 let E:=C.filter (Z173 G r C)
 have members {v:V} (ev:Z173 G r C v):v∈C:=by
  obtain ⟨P,_,hl,_,_,eq⟩:=ev
  rw [←eq]
  exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simpa [hl]))
 have allNeighbors (x:V) (hx:Z173 G r C x):W.filter (G.Adj x)⊆C:=by
  obtain ⟨P,hd,hl,nd,ch,peq⟩:=hx
  intro y hy
  obtain ⟨yw,xy⟩:=Finset.mem_filter.mp hy
  by_contra yout
  have yp:y∉P:=fun h=>yout (peq ▸ List.mem_toFinset.mpr h)
  have ne:P≠[]:=by intro e; simp [e] at hd
  have ext:Z173 G r (insert y C) y:=by
   refine ⟨P++[y],?_,by simp,?_,?_,?_⟩
   ·simpa [List.head?_append_of_ne_nil _ ne] using hd
   ·simp [List.nodup_append,nd,yp,List.disjoint_left]; aesop
   ·refine ch.append (by simp) ?_
    intro v hv w hw
    have vx:v=x:=Eq.symm (by simpa [hl] using hv)
    have wy:w=y:=Eq.symm (by simpa using hw)
    simpa [vx,wy] using xy
   ·ext w; simp [←peq,or_comm]
  have big:=maximal (insert y C) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset yw subCW),y,ext⟩)
  rw [Finset.card_insert_of_notMem yout] at big; omega
 refine ⟨C,E,subCW,⟨x,Finset.mem_filter.mpr ⟨members ex,ex⟩⟩,Finset.filter_subset _ _,
  fun _=>⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨members h,h⟩⟩,
  fun U uw y ey=>maximal U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr uw,y,ey⟩),?_⟩
 intro x hx
 have ex:=(Finset.mem_filter.mp hx).2
 have neighbors:=allNeighbors x ex
 refine ⟨neighbors,?_⟩
 obtain ⟨P,hd,tl,nd,ch,peq⟩:=ex
 have ne:P≠[]:=by intro e; simp [e] at hd
 let f (y:V):=P.nextOr y (P.head ne)
 have memP {y:V} (h:y∈W.filter (G.Adj x)):y∈P:=List.mem_toFinset.mp (peq.symm ▸ neighbors h)
 have drop {y:V} (h:y∈W.filter (G.Adj x)):y∈P.dropLast:=by
  have mem:=memP h
  rw [← List.dropLast_append_getLast ne,List.mem_append,List.mem_singleton] at mem
  rcases mem with hy|eq
  ·exact hy
  ·have e:P.getLast ne=x:=by simpa [List.getLast?_eq_getLast_of_ne_nil ne] using tl
   exact ((Finset.mem_filter.mp h).2.ne (eq.trans e).symm).elim
 apply Finset.card_le_card_of_injOn f
 ·intro y hy
  obtain ⟨A,D,rep⟩:=List.nextOr_infix_of_mem_dropLast (drop hy) (P.head ne)
  have eq:P=A++y::(f y)::D:=by simpa [f,List.append_assoc] using rep.symm
  have rot:=Z174 A D (eq ▸ hd) (eq ▸ tl) (eq ▸ nd) (eq ▸ ch) (Finset.mem_filter.mp hy).2
  rw [←eq,peq] at rot
  exact Finset.mem_filter.mpr ⟨members rot,rot⟩
 ·intro a ha b hb eq
  have same (v:V) (hv:v∈W.filter (G.Adj x)):P.next v (memP hv)=f v:=
   List.nextOr_eq_nextOr_of_mem_dropLast P v _ _ (drop hv)
  have e:P.next a (memP ha)=P.next b (memP hb):=(same a ha).trans (eq.trans (same b hb).symm)
  have l:=P.prev_next nd a (memP ha)
  have h:=P.prev_next nd b (memP hb)
  calc a=P.prev _ (P.next_mem a (memP ha)):=l.symm
     _=P.prev _ (P.next_mem b (memP hb)):=by congr 1
     _=b:=h
def Z176 {V:Type*} (G:SimpleGraph V) [DecidableRel G.Adj] (X Y:Finset V):ℕ:=
 ∑ x∈X,(Y.filter (G.Adj x)).card
lemma Z177 {V:Type*} (G:SimpleGraph V) [DecidableRel G.Adj] (X Y:Finset V):
  Z176 G X Y=Z176 G Y X:=by
 classical
 unfold Z176
 calc
  _=∑ y∈Y,(X.filter (fun x=>G.Adj x y)).card:=
   Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s:=X) (t:=Y)
  _=_:=by
   apply Finset.sum_congr rfl
   intro y _
   congr 1
   ext x; simp [adj_comm]
lemma Z178 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  {X Y:Finset V} (h:Disjoint X Y) (Z:Finset V):
  Z176 G (X∪Y) Z=Z176 G X Z+Z176 G Y Z:=Finset.sum_union h
lemma Z179 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (W B E:Finset V) (sub:E⊆W):
  Z176 G (W∩B) W=Z176 G ((W\E)∩B) (W\E)+
   Z176 G (E∩B) W+Z176 G E ((W\E)∩B):=by
 classical
 let U:=W\E
 have dis:Disjoint U E:=disjoint_sdiff_self_left
 have disB:Disjoint (U∩B) (E∩B):=dis.mono Finset.inter_subset_left Finset.inter_subset_left
 have un:U∪E=W:=Finset.sdiff_union_of_subset sub
 have unB:(U∩B)∪(E∩B)=W∩B:=by rw [←un,Finset.union_inter_distrib_right]
 calc
  Z176 G (W∩B) W=Z176 G (U∩B) W+Z176 G (E∩B) W:=by rw [←Z178 G disB,unB]
  _=(Z176 G U (U∩B)+Z176 G E (U∩B))+Z176 G (E∩B) W:=by
   rw [←Z178 G dis,un,Z177 G W (U∩B)]
  _=_:=by rw [Z177 G U (U∩B)]; dsimp only [U]; omega
set_option maxHeartbeats 1600000 in
lemma Z180 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (B:Finset V) (d:ℕ) (W:Finset V)
  (peel:∀ U⊆W,U.Nonempty→∃ C E:Finset V,C⊆U∧(C∩B).card≤ d∧E.Nonempty∧E⊆C∧
   ∀ x∈E,U.filter (G.Adj x)⊆C∧(U.filter (G.Adj x)).card≤ E.card):
  Z176 G (W∩B) W≤ d*W.card:=by
 classical
 induction W using Finset.strongInductionOn with
 | _ W ih=>
  by_cases nw:W.Nonempty
  ·obtain ⟨C,E,cw,cd,ne,ec,neighbors⟩:=peel W (fun _ h=>h) nw
   obtain ⟨x,hx⟩:=ne
   have remove (D:Finset V) (dn:D.Nonempty) (dw:D⊆W)
     (loss:Z176 G (D∩B) W+Z176 G D ((W\D)∩B)≤ d*D.card):
     Z176 G (W∩B) W≤ d*W.card:=by
    have strict:W\D ⊂ W:=by
     refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
     intro eq
     obtain ⟨v,hv⟩:=dn
     have bad:v∈W\D:=by rw [eq]; exact dw hv
     exact (Finset.mem_sdiff.mp bad).2 hv
    have small:=ih (W\D) strict (fun U u ne=>peel U (u.trans Finset.sdiff_subset) ne)
    have Wsum:(W\D).card+D.card=W.card:=Finset.card_sdiff_add_card_eq_card dw
    rw [Z179 G W B D dw,←Wsum,Nat.mul_add]; omega
   by_cases bad:∃ y∈E,y∉B
   ·obtain ⟨y,hy,yb⟩:=bad
    apply remove {y} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (cw (ec hy)))
    have empty:({y}:Finset V)∩B=∅:=by ext v; simp [yb]
    have subset:(((W\{y})∩B).filter (G.Adj y))⊆C∩B:=by
     intro z hz
     obtain ⟨hzm,hzy⟩:=Finset.mem_filter.mp hz
     obtain ⟨hzW,hzB⟩:=Finset.mem_inter.mp hzm
     exact Finset.mem_inter.mpr ⟨(neighbors y hy).1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hzW).1,hzy⟩),hzB⟩
    simpa [empty,Z176] using (Finset.card_le_card subset).trans cd
   ·push_neg at bad
    have eb:E⊆B:=fun y hy=>bad y hy
    have es:E⊆C∩B:=Finset.subset_inter ec eb
    apply remove E ⟨x,hx⟩ (ec.trans cw)
    rw [Finset.inter_eq_left.mpr eb]
    unfold Z176
    rw [←Finset.sum_add_distrib]
    calc
     _≤∑ _y∈E,d:=by
      apply Finset.sum_le_sum
      intro y hy
      have small:(((W\E)∩B).filter (G.Adj y))⊆(C∩B)\E:=by
       intro z hz
       obtain ⟨hz,hzy⟩:=Finset.mem_filter.mp hz
       obtain ⟨wd,b⟩:=Finset.mem_inter.mp hz
       obtain ⟨w,out⟩:=Finset.mem_sdiff.mp wd
       exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(neighbors y hy).1 (Finset.mem_filter.mpr ⟨w,hzy⟩),b⟩,out⟩
      have h1:=(neighbors y hy).2
      have h2:=Finset.card_le_card small
      have h3:=Finset.card_sdiff_add_card_eq_card es
      omega
     _=_:=by simp [Nat.mul_comm]
  ·rw [Finset.not_nonempty_iff_eq_empty.mp nw]; simp [Z176]
lemma Z181 {V:Type*} [DecidableEq V] (B:Finset V) (d:ℕ)
  (P:List V) (extra:d < (P.toFinset∩B).card):
  ∃ L z Q,P=L++z::Q∧z∈B∧(Q.toFinset∩B).card=d:=by
 induction P with
 | nil=>simp at extra
 | cons a P ih=>
  by_cases rest:d < (P.toFinset∩B).card
  ·obtain ⟨L,z,Q,eq,zb,h⟩:=ih rest
   exact ⟨a::L,z,Q,by simp [eq],zb,h⟩
  ·have ab:a∈B:=by
    by_contra no
    have eq:(a::P).toFinset∩B=P.toFinset∩B:=by ext v; simp; aesop
    rw [eq] at extra; omega
   have eq:(a::P).toFinset∩B=insert a (P.toFinset∩B):=by ext v; simp; aesop
   have le:=Finset.card_insert_le a (P.toFinset∩B)
   rw [eq] at extra
   exact ⟨[],a,P,rfl,ab,by omega⟩
lemma Z182 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (B:Finset V) (d:ℕ) (hd:2≤ d)
  (avoid:∀ v,∀ c:G.Walk v v,c.IsCycle→(c.support.toFinset∩B).card≤ d)
  (y:V) (K:List V) (x:V) (last:(y::K).getLast?=some x)
  (nd:(y::K).Nodup) (ch:(y::K).IsChain G.Adj) (edge:G.Adj x y):
  ((y::K).toFinset∩B).card≤ d:=by
 by_contra! big
 have la:(y::K).getLast (List.cons_ne_nil y K)=x:=by
  simpa [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil y K)] using last
 subst x
 let P:=Walk.ofSupport (y::K) (List.cons_ne_nil y K) ch
 have sp:P.support=y::K:=Walk.support_ofSupport _ _
 have pp:P.IsPath:=Walk.IsPath.mk' (by rw [sp]; exact nd)
 have len:1<P.length:=by
  have bound:=Finset.card_le_card (show (y::K).toFinset∩B⊆(y::K).toFinset from Finset.inter_subset_left)
  have card:(y::K).toFinset.card=(y::K).length:=List.toFinset_card_of_nodup nd
  have plen:=P.length_support
  rw [sp] at plen; omega
 have dis:P.support.tail.Disjoint edge.toWalk.support.tail:=by
  rw [sp]; simpa [List.disjoint_left] using (List.nodup_cons.mp nd).1
 have cyc:=pp.isCycle_append edge.isPath_toWalk dis (Or.inl len)
 have small:=avoid y (P.append edge.toWalk) cyc
 have sub:(y::K).toFinset∩B⊆(P.append edge.toWalk).support.toFinset∩B:=by
  apply Finset.inter_subset_inter_right
  intro v hv
  rw [Walk.support_append,List.mem_toFinset,List.mem_append]
  exact Or.inl (by rw [sp]; exact List.mem_toFinset.mp hv)
 exact (not_lt_of_ge ((Finset.card_le_card sub).trans small)) big
set_option maxHeartbeats 1600000 in
lemma Z183 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (B:Finset V) (d:ℕ) (hd:2≤ d)
  (avoid:∀ v,∀ c:G.Walk v v,c.IsCycle→(c.support.toFinset∩B).card≤ d)
  (W C:Finset V) (r:V) (cw:C⊆W)
  (outer:∀ x,Z173 G r C x→ W.filter (G.Adj x)⊆C)
  (x:V) (ep:Z173 G r C x) (big:d<(C∩B).card):
  ∃ D E:Finset V,D⊆W∧(D∩B).card≤ d∧E.Nonempty∧E⊆D∧
   ∀ x∈E,W.filter (G.Adj x)⊆D∧(W.filter (G.Adj x)).card≤ E.card:=by
 classical
 obtain ⟨P,head,_,nd,ch,peq⟩:=ep
 obtain ⟨L,z,Q,rep,zb,count⟩:=Z181 B d P (by rwa [peq])
 cases Q with
 | nil=>simp at count; omega
 | cons o T=>
  let A:=L++[z]
  let F:=(o::T).toFinset
  have repr:P=A++(o::T):=by simpa [A] using rep
  have part:C=A.toFinset∪F:=by simp [←peq,repr,F]
  have fw:F⊆W:=by
   intro v hv; apply cw; rw [part]; exact Finset.mem_union_right _ hv
  have hnd:(A++(o::T)).Nodup:=repr ▸ nd
  have hch:(A++(o::T)).IsChain G.Adj:=repr ▸ ch
  have on:=(List.nodup_append.mp hnd).2.1
  have oc:=hch.right_of_append
  obtain ⟨D,E,df,en,ed,ends,largest,degs⟩:=Z175 G F o (by simp [F])
  have feasible:Z173 G o F ((o::T).getLast (List.cons_ne_nil o T)):=
   ⟨o::T,rfl,List.getLast?_eq_getLast_of_ne_nil _,on,oc,rfl⟩
  have deq:D=F:=Finset.eq_of_subset_of_card_le df (largest F (fun _ h=>h) _ feasible)
  subst D
  refine ⟨F,E,fw,count.le,en,ed,?_⟩
  intro y hy
  obtain ⟨Q,first,last,qn,qc,qe⟩:=(ends y).mp hy
  have qne:Q≠[]:=by intro e; simp [e] at first
  have perm:Q.Perm (o::T):=(List.perm_ext_iff_of_nodup qn on).mpr (by
   intro v; change v∈Q↔ v∈o::T
   simpa [F] using (Finset.ext_iff.mp qe v))
  have fullnd:=(perm.append_left A).nodup_iff.mpr hnd
  have fullch:(A++Q).IsChain G.Adj:=hch.left_of_append.append qc (by
   intro a ha b hb
   have bo:b=o:=Eq.symm (by simpa [first] using hb)
   exact (List.isChain_append.mp hch).2.2 a ha _ (by simp [bo]))
  have full:Z173 G r C y:=by
   refine ⟨A++Q,?_,?_,fullnd,fullch,?_⟩
   ·have ane:A≠[]:=by simp [A]
    simpa [repr,List.head?_append_of_ne_nil _ ane] using head
   ·rwa [List.getLast?_append_of_ne_nil _ qne]
   ·rw [part,List.toFinset_append,qe]
  have small:W.filter (G.Adj y)⊆F:=by
   intro a ha
   have mem:=outer y full ha
   rw [part,Finset.mem_union] at mem
   rcases mem with pre|q
   ·have ap:a∈A:=List.mem_toFinset.mp pre
    obtain ⟨J,H,pref⟩:=List.mem_iff_append.mp ap
    have zmem:z∈a::H:=by
     have alast:A.getLast?=some z:=by simp [A]
     rw [pref,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a H)] at alast
     exact List.mem_of_mem_getLast? (by simp [alast])
    have decomp:A++Q=J++(a::(H++Q)):=by simp [pref,List.append_assoc]
    have suffixN:(a::(H++Q)).Nodup:=(List.nodup_append.mp (decomp ▸ fullnd)).2.1
    have suffixC:(a::(H++Q)).IsChain G.Adj:=(decomp ▸ fullch).right_of_append
    have suffixL:(a::(H++Q)).getLast?=some y:=by
     change ((a::H)++Q).getLast?=some y; rwa [List.getLast?_append_of_ne_nil _ qne]
    have sz:=Z182 G B d hd avoid a (H++Q) y suffixL suffixN suffixC (Finset.mem_filter.mp ha).2
    have dis:=(List.nodup_append'.mp hnd).2.2
    have zf:z∉F:=fun zm=>List.disjoint_left.mp dis (by simp [A]) (List.mem_toFinset.mp zm)
    have sub:insert z (F∩B)⊆(a::(H++Q)).toFinset∩B:=by
     intro v hv
     rcases Finset.mem_insert.mp hv with rfl|h
     ·exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left Q zmem),zb⟩
     ·obtain ⟨vf,vb⟩:=Finset.mem_inter.mp h
      have vq:=List.mem_toFinset.mp (qe.symm ▸ vf)
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ vq)),vb⟩
    have hbound:=(Finset.card_le_card sub).trans sz
    rw [Finset.card_insert_of_notMem (fun h=>zf (Finset.mem_inter.mp h).1)] at hbound
    change (F∩B).card=d at count
    omega
   ·exact q
  refine ⟨small,le_trans (Finset.card_le_card ?_) (degs y hy).2⟩
  intro a ha; exact Finset.mem_filter.mpr ⟨small ha,(Finset.mem_filter.mp ha).2⟩
theorem markedDegree {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (t:ℕ) (ht:3≤ t)
  (h:∀ v,∀ c:G.Walk v v,c.IsCycle→(c.support.toFinset∩B).card < t):
  (∑ b∈B,G.degree b)≤(t-1)*Fintype.card V:=by
 classical
 have result:=Z180 G B (t-1) Finset.univ (by
  intro W _ ne
  obtain ⟨r,hr⟩:=ne
  obtain ⟨C,E,cw,en,ec,ends,_,degs⟩:=Z175 G W r hr
  by_cases small:(C∩B).card≤ t-1
  ·exact ⟨C,E,cw,small,en,ec,degs⟩
  ·obtain ⟨x,hx⟩:=en
   exact Z183 G B (t-1) (by omega) (fun v c hc=>by have:=h v c hc; omega)
    W C r cw (fun y ey=>(degs y ((ends y).mpr ey)).1) x ((ends x).mp hx) (by omega))
 have eq (b:V):(Finset.univ.filter (G.Adj b)).card=G.degree b:=by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext v; simp
 simpa [Z176,eq] using result

-- 偶圈 Ramsey 上界
def Z185 (n d i j:ℕ):Prop:=i+d=j∨i+d=j+n
def Z186 {V:Type*} {n:ℕ} (K:SimpleGraph V) (Z:Fin n ↪ V) (d:ℕ):Prop:=
 ∀ i j:Fin n,Z185 n d i j→ K.Adj (Z i) (Z j)
def cycleOrder {V:Type*} (G:SimpleGraph V) (S:Set V) (n:ℕ):Prop:=
 ∃ Z:Fin n ↪ V,(∀ i,Z i∈S)∧(Z186 G Z 1∨Z186 Gᶜ Z 1)
lemma Z188 {V:Type*} (G:SimpleGraph V) (S:Set V) (q:ℕ):
  cycleOrder Gᶜ S q↔ cycleOrder G S q:=by
 simp only [cycleOrder,compl_compl,or_comm]
lemma Z189 (n:ℕ) (i:Fin n):Z185 n 1 i (finRotate _ i):=by
 cases n with
 | zero=>exact i.elim0
 | succ n=>
  by_cases e:i=Fin.last n
  ·subst i
   exact Or.inr (by simp [finRotate_last])
  ·exact Or.inl (coe_finRotate_of_ne_last e).symm
def Z190 (n d i j:ℕ):Prop:=Z185 n d i j∨Z185 n d j i
def Z191 (n a i:ℕ):ℕ:=if a+i<n then a+i else a+i-n
lemma Z192 {V:Type*} {n:ℕ} {K:SimpleGraph V} {Z:Fin n ↪ V}
  {d:ℕ} (ch:Z186 K Z d) {i j:Fin n} (h:Z190 n d i j):K.Adj (Z i) (Z j):=
 h.elim (ch i j) (fun hh=>(ch j i hh).symm)
lemma Z193 {V:Type*} {n q:ℕ} {G:SimpleGraph V} {S:Set V}
  (Z:Fin n ↪ V) (inside:∀ i,Z i∈S) (a:Fin n) (f:ℕ→ℕ)
  (bounds:∀ i<q,f i<n) (inject:∀ i<q,∀ j<q,f i=f j→ i=j)
  (edges:∀ i<q,∀ j<q,Z185 q 1 i j→
   ∀ x y:Fin n,x.val=Z191 n a (f i)→ y.val=Z191 n a (f j)→ G.Adj (Z x) (Z y)):
  cycleOrder G S q:=by
 let move (i:Fin q):Fin n:=⟨Z191 n a (f i),by
  have ha:=a.isLt
  have hb:=bounds i i.isLt
  dsimp only [Z191]; split <;> omega⟩
 have unique:Function.Injective move:=by
  intro i j eq
  have e:=congrArg Fin.val eq
  change Z191 n a (f i)=Z191 n a (f j) at e
  have ha:=a.isLt
  have hi:=bounds i i.isLt
  have hj:=bounds j j.isLt
  apply Fin.ext (inject i i.isLt j j.isLt ?_)
  dsimp only [Z191] at e; split_ifs at e <;> omega
 refine ⟨(⟨move,unique⟩:Fin q ↪ Fin n).trans Z,fun i=>inside _,Or.inl ?_⟩
 intro i j h
 exact edges i i.isLt j j.isLt h (move i) (move j) rfl rfl
lemma Z194 {n d a i j:ℕ} (ha:a<n) (hi:i<n) (hj:j<n) (hd:d≤ n)
  (h:Z190 n d i j):
  Z190 n d (Z191 n a i) (Z191 n a j):=by
 dsimp only [Z190,Z185,Z191] at *
 split_ifs <;> omega
def Z195 (d i j:ℕ):Prop:=(i=0∧j=d)∨(j=0∧i=d)
def Z196 (n d e b i j:ℕ):Prop:=
 Z190 n d i j∨Z190 n e i j∨Z195 b i j
lemma Z197 {V:Type*} {n q:ℕ} {G:SimpleGraph V} {S:Set V}
  (Z:Fin n ↪ V) (inside:∀ i,Z i∈S) (none:¬ cycleOrder G S q)
  {d e b:ℕ} (hd:Z186 G Z d) (he:Z186 G Z e) (dn:d≤ n) (en:e≤ n) (bp:0<b) (bn:b<n)
  (f:ℕ→ℕ) (bounds:∀ i<q,f i<n) (inject:∀ i<q,∀ j<q,f i=f j→ i=j)
  (good:∀ i<q,∀ j<q,Z185 q 1 i j→ Z196 n d e b (f i) (f j)):
  Z186 Gᶜ Z b:=by
 intro a v av
 have ha:=a.isLt
 have hv:=v.isLt
 have av':Z191 n a b=v.val:=by
  dsimp only [Z185] at av; dsimp only [Z191]; split <;> omega
 refine ⟨fun h=>?_,fun edge=>none ?_⟩
 ·have h':=congrArg Fin.val (Z.injective h)
  dsimp only [Z185] at av; omega
 apply Z193 Z inside a f bounds inject
 intro i hi j hj ij x y hx hy
 rcases good i hi j hj ij with h|h|⟨h,h'⟩|⟨h,h'⟩
 ·exact Z192 hd (by rw [hx,hy]; exact Z194 ha (bounds i hi) (bounds j hj) dn h)
 ·exact Z192 he (by rw [hx,hy]; exact Z194 ha (bounds i hi) (bounds j hj) en h)
 ·have xx:x=a:=Fin.ext (by rw [hx,h]; simp [Z191,ha])
  have yy:y=v:=Fin.ext (by rw [hy,h',av'])
  simpa only [xx,yy] using edge
 ·have yy:y=a:=Fin.ext (by rw [hy,h]; simp [Z191,ha])
  have xx:x=v:=Fin.ext (by rw [hx,h',av'])
  simpa only [xx,yy] using edge.symm
lemma Z198 {V:Type*} {n q:ℕ} {G:SimpleGraph V} {S:Set V}
  (Z:Fin n ↪ V) (inside:∀ i,Z i∈S) (hn:0<n)
  {d e:ℕ} (hd:Z186 G Z d) (he:Z186 G Z e)
  (f:ℕ→ℕ) (bounds:∀ i<q,f i<n) (inject:∀ i<q,∀ j<q,f i=f j→ i=j)
  (good:∀ i<q,∀ j<q,Z185 q 1 i j→
   Z190 n d (f i) (f j)∨Z190 n e (f i) (f j)):
  cycleOrder G S q:=by
 apply Z193 Z inside ⟨0,hn⟩ f bounds inject
 intro i hi j hj ij x y hx hy
 simp [Z191,bounds i hi,bounds j hj] at hx hy
 rcases good i hi j hj ij with h|h
 ·exact Z192 hd (by rwa [hx,hy])
 ·exact Z192 he (by rwa [hx,hy])
def Z199 (b i:ℕ):=if i=0 then 0 else i+b-1
def Z200 (l i:ℕ):=if i≤ l then 2*i else 2*i-(2*l+1)
def Z201 (l i:ℕ):=Z200 l (Z199 2 i)
def Z202 (i:ℕ):=if i=0 then 0 else if i<4 then 4-i else i+1
def Z203 (l i:ℕ):=
 if i=0 then 0 else if i=1 then 3 else if i<l then 2*i+2
 else if i=l then 1 else if i=2*l-1 then 2 else 4*l+1-2*i
def Z204 (l i:ℕ):=
 if i=0 then 0 else if i<l then 2*l-2*i else 4*l-1-2*i
set_option maxHeartbeats 1600000 in
lemma Z205 (l:ℕ) (hl:3≤ l):
  ∀ i<2*l,Z203 l i<2*l+1:=by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)
set_option maxHeartbeats 1600000 in
lemma Z206 (l:ℕ) (hl:3≤ l):
  ∀ i<2*l,∀ j<2*l,Z203 l i=Z203 l j→ i=j:=by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)
set_option maxHeartbeats 1600000 in
lemma Z207 (l:ℕ) (hl:3≤ l):
  ∀ i<2*l,∀ j<2*l,Z185 (2*l) 1 i j→
   Z190 (2*l+1) 2 (Z203 l i) (Z203 l j)∨
   Z190 (2*l+1) 3 (Z203 l i) (Z203 l j):=by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)
set_option maxHeartbeats 1600000 in
lemma shrinkOdd {V:Type*} {G:SimpleGraph V} {S:Set V} (l:ℕ) (hl:3≤ l)
  (h:cycleOrder G S (2*l+1)):cycleOrder G S (2*l):=by
 have work (K:SimpleGraph V) (Z:Fin (2*l+1) ↪ V) (inside:∀ i,Z i∈S)
   (one:Z186 K Z 1):cycleOrder K S (2*l):=by
  by_contra none
  have two:Z186 Kᶜ Z 2:=Z197 Z inside none one one (by omega) (by omega) (by omega) (by omega)
   (Z199 2) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega))
  have none':¬cycleOrder Kᶜ S (2*l):=fun hh=>none ((Z188 K _ _).mp hh)
  have four:Z186 K Z 4:=by
   simpa only [compl_compl] using Z197 Z inside none' two two (b:=4) (by omega) (by omega) (by omega) (by omega)
    (Z201 l) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega))
  have three:Z186 Kᶜ Z 3:=Z197 Z inside none one four (by omega) (by omega) (by omega) (by omega)
   Z202 (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega))
  exact none' (Z198 Z inside (by omega) two three (Z203 l)
   (Z205 l hl) (Z206 l hl) (Z207 l hl))
 obtain ⟨Z,inS,c|c⟩:=h
 ·exact work G Z inS c
 ·exact (Z188 G _ _).mp (work Gᶜ Z inS c)
set_option maxHeartbeats 1600000 in
lemma shrinkEven {V:Type*} {G:SimpleGraph V} {S:Set V} (l:ℕ) (hl:4≤ l)
  (h:cycleOrder G S (2*l)):cycleOrder G S (2*(l-1)):=by
 by_cases odd:cycleOrder G S (2*(l-1)+1)
 ·exact shrinkOdd (l-1) (by omega) odd
 have work (K:SimpleGraph V) (Z:Fin (2*l) ↪ V) (inside:∀ i,Z i∈S)
   (one:Z186 K Z 1) (odd:¬cycleOrder K S (2*(l-1)+1)):
   cycleOrder K S (2*(l-1)):=by
  by_contra none
  have two:Z186 Kᶜ Z 2:=Z197 Z inside odd one one (by omega) (by omega) (by omega) (by omega)
   (Z199 2) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega))
  have three:Z186 Kᶜ Z 3:=Z197 Z inside none one one (by omega) (by omega) (by omega) (by omega)
   (Z199 3) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega))
  apply odd
  exact (Z188 K _ _).mp (Z198 Z inside (by omega) two three
   (Z204 l) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)) (by (intros; simp only [Z201,Z200,Z199,Z202,Z203,Z204,Z196,Z195,Z190,Z185] at *; (try split_ifs at * <;> try omega) <;> omega)))
 obtain ⟨Z,inS,c|c⟩:=h
 ·exact work G Z inS c odd
 ·exact (Z188 G _ _).mp (work Gᶜ Z inS c (fun hh=>odd ((Z188 G _ _).mp hh)))
lemma shortenCycle {V:Type*} (G:SimpleGraph V) (S:Set V) (k L:ℕ) (hk:3≤ k)
  (long:2*k≤ L) (existsLong:cycleOrder G S L):cycleOrder G S (2*k):=by
 have ev (l:ℕ) (h:k≤ l) (cycle:cycleOrder G S (2*l)):cycleOrder G S (2*k):=by
  induction l,h using Nat.le_induction with
  | base=>exact cycle
  | succ l hl ih=>exact ih (shrinkEven (l+1) (by omega) cycle)
 by_cases even:L%2=0
 ·exact ev (L/2) (by omega) (by rwa [show 2*(L/2)=L by omega])
 ·have h:cycleOrder G S (2*(L/2)+1):=by rwa [show 2*(L/2)+1=L by omega]
  exact ev (L/2) (by omega) (shrinkOdd (L/2) (by omega) h)
inductive DecisionTree where
 | tip (i:ℕ) | br (e:ℕ) (blue red:DecisionTree)
abbrev Z211:=ℕ × Bool
abbrev Z212:=Bool × List ℕ
def Z213 (a b:ℕ):ℕ:=16*(min a b)+max a b
def Z214 {n:ℕ} (i:Fin n):Fin n:=
 ⟨if i.val+1<n then i.val+1 else 0,by have h:=i.isLt; split <;> omega⟩
def Z215 (p:List ℕ):List ℕ:=
 List.ofFn (fun i:Fin (p.length-1)=>
  Z213 (p.get ⟨i.val,by have h:=i.isLt; omega⟩)
   (p.get ⟨i.val+1,by have h:=i.isLt; omega⟩))
def Z216 (cyclic:Bool) (bridge:Option ℕ) (w:Z212):List Z211:=
 let es:=if cyclic then List.ofFn (fun i:Fin w.2.length=>
   Z213 (w.2.get i) (w.2.get (Z214 i)))
  else Z215 w.2
 (es.filter (fun e=>!(w.1 && decide (some e=bridge)))).map (fun e=>(e,w.1))
def valid (accepts:Z212→ Bool) (guards:Z212→ List Z211)
  (W:Array Z212) (A:List Z211):DecisionTree→ Bool
 | .tip i=>match W[i]? with
  | some w=>accepts w && (guards w).all (fun l=>decide (l∈A))
  | none=>false
 | .br e b r=>valid accepts guards W ((e,false)::A) b &&
          valid accepts guards W ((e,true)::A) r
lemma certSound (accepts:Z212→ Bool) (guards:Z212→ List Z211)
  (W:Array Z212) (A:List Z211) (T:DecisionTree)
  (check:valid accepts guards W A T=true) (red:ℕ→ Bool)
  (fixed:∀ l∈A,red l.1=l.2):
  ∃ w:Z212,accepts w=true∧∀ l∈guards w,red l.1=l.2:=by
 induction T generalizing A with
 | tip i=>
  simp only [valid] at check
  split at check
  next w eq=>
   obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
   exact ⟨w,ok,fun l hl=>fixed l (of_decide_eq_true ((List.all_eq_true.mp all) l hl))⟩
  next=>contradiction
 | br e b r ib ir=>
  obtain ⟨cb,cr⟩:=Bool.and_eq_true_iff.mp check
  cases h:red e
  ·apply ib ((e,false)::A) cb
   intro l hl; rcases List.mem_cons.mp hl with rfl|hl
   ·exact h
   ·exact fixed l hl
  ·apply ir ((e,true)::A) cr
   intro l hl; rcases List.mem_cons.mp hl with rfl|hl
   ·exact h
   ·exact fixed l hl
def Z219 (n low:ℕ) (w:Z212):Bool:=
 decide (w.2.Nodup∧low≤ w.2.length) && w.2.all (fun i=>decide (i<n))
def Z220 (g:ℕ) (stretch:Bool) (w:Z212):Bool:=
 let path:=w.2
 decide (path.Nodup∧path.head?=some 0∧path.getLast?=some (g+1)) &&
 path.all (fun i=>decide (i<g+5)) &&
 if w.1 then decide (g+3≤ path.length) && (!stretch || decide (Z213 2 3∈Z215 path))
 else decide (path.length=7∨(g=3∧path.length=6))
def Z221 (h last bound:ℕ) (single:Bool) (w:Z212):Bool:=
 let p:=w.2
 decide p.Nodup && p.all (fun i=>decide (i<last+5)) &&
 if w.1 then
  match p.head?,p.getLast? with
  | some i,some j=>decide (i<j∧j≤ last∧j+2≤ i+p.length) &&
    p.all (fun x=>decide (i≤ x∧x≤ j∨last<x))
  | _,_=>false
 else
  if single then match p with
   | [u,x,v,y,w]=>decide (last<u∧last<v∧last<w∧x<y∧y≤ x+2∧y≤ last)
   | _=>false
  else match p with
   | [s,u,x,v,y,w]=>decide (s=h∧last<u∧last<v∧last<w∧
     h<x∧x≤ h+2∧x<y∧y≤ x+2∧y≤ bound)
   | _=>false
def Z222:Array Z212:=#[
 (true,[0,1,3]),
 (false,[0,1,3]),
 (true,[0,1,4]),
 (false,[0,1,4]),
 (true,[0,1,5]),
 (false,[0,1,5]),
 (true,[0,2,3]),
 (false,[0,2,3]),
 (true,[0,2,4]),
 (false,[0,2,4]),
 (true,[0,2,5]),
 (false,[0,2,5]),
 (true,[0,3,4]),
 (false,[0,3,4]),
 (true,[0,3,5]),
 (false,[0,3,5]),
 (true,[0,4,5]),
 (false,[0,4,5]),
 (true,[1,2,3]),
 (false,[1,2,3]),
 (true,[1,2,4]),
 (false,[1,2,4]),
 (true,[1,2,5]),
 (false,[1,2,5]),
 (true,[1,3,4]),
 (false,[1,3,4]),
 (true,[1,3,5]),
 (false,[1,3,5]),
 (true,[1,4,5]),
 (false,[1,4,5]),
 (true,[2,3,4]),
 (false,[2,3,4]),
 (true,[2,3,5]),
 (false,[2,3,5]),
 (true,[2,4,5]),
 (false,[2,4,5]),
 (true,[3,4,5]),
 (false,[3,4,5])
]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
def Z223:DecisionTree:=(.br 69 (.br 4 (.br 5 (.tip 17) (.br 53 (.br 52 (.tip 37) (.br 35 (.br 37 (.tip 33) (.br 2 (.br 3 (.tip 7) (.br 36 (.tip 9) (.br 20 (.br 1 (.tip 3) (.br 21 (.tip 29) (.tip 4))) (.br 19 (.br 18 (.tip 19) (.tip 20)) (.tip 24))))) (.tip 10))) (.br 36 (.br 2 (.tip 9) (.br 37 (.tip 35) (.tip 10))) (.tip 30)))) (.br 3 (.br 52 (.tip 13) (.br 37 (.br 36 (.tip 35) (.br 35 (.br 2 (.tip 7) (.br 21 (.br 18 (.tip 23) (.br 20 (.tip 29) (.tip 20))) (.br 19 (.br 1 (.tip 1) (.tip 4)) (.tip 26)))) (.tip 30))) (.br 35 (.br 2 (.tip 7) (.tip 10)) (.tip 32)))) (.tip 14)))) (.br 3 (.br 36 (.br 37 (.tip 35) (.br 53 (.br 5 (.tip 15) (.br 2 (.br 35 (.tip 7) (.br 52 (.tip 37) (.br 20 (.br 18 (.tip 21) (.br 21 (.tip 29) (.tip 22))) (.br 19 (.br 1 (.tip 1) (.tip 2)) (.tip 24))))) (.tip 10))) (.br 35 (.br 2 (.tip 7) (.br 5 (.br 52 (.tip 31) (.br 21 (.br 1 (.tip 5) (.br 20 (.tip 29) (.tip 2))) (.br 19 (.br 18 (.tip 19) (.tip 22)) (.tip 26)))) (.tip 10))) (.tip 32)))) (.br 2 (.br 35 (.tip 7) (.br 52 (.br 53 (.tip 37) (.br 37 (.br 5 (.tip 11) (.br 21 (.br 18 (.tip 23) (.br 20 (.tip 29) (.tip 20))) (.br 19 (.br 1 (.tip 1) (.tip 4)) (.tip 26)))) (.tip 32))) (.tip 30))) (.tip 8))) (.br 52 (.br 53 (.tip 37) (.br 5 (.br 37 (.br 2 (.tip 11) (.br 36 (.tip 35) (.tip 8))) (.br 35 (.br 36 (.tip 31) (.br 2 (.br 21 (.br 1 (.tip 5) (.br 20 (.tip 29) (.tip 2))) (.br 19 (.br 18 (.tip 19) (.tip 22)) (.tip 26))) (.tip 8))) (.tip 32))) (.tip 14))) (.tip 12)))) (.br 53 (.br 36 (.br 21 (.br 19 (.tip 27) (.br 4 (.br 2 (.tip 9) (.br 52 (.br 3 (.tip 13) (.br 35 (.tip 31) (.tip 6))) (.br 20 (.br 1 (.tip 3) (.br 3 (.br 5 (.tip 15) (.br 37 (.br 18 (.tip 21) (.br 35 (.tip 33) (.tip 18))) (.tip 10))) (.tip 0))) (.tip 24)))) (.br 5 (.br 1 (.tip 5) (.br 20 (.br 3 (.tip 15) (.tip 0)) (.tip 2))) (.tip 16)))) (.br 20 (.br 18 (.tip 21) (.br 37 (.br 35 (.tip 33) (.br 19 (.br 52 (.tip 25) (.br 5 (.br 2 (.tip 11) (.br 3 (.tip 15) (.tip 6))) (.br 4 (.br 1 (.tip 3) (.tip 4)) (.tip 16)))) (.tip 18))) (.tip 22))) (.tip 28))) (.br 37 (.br 35 (.tip 33) (.br 52 (.br 21 (.br 18 (.tip 23) (.br 20 (.br 19 (.tip 25) (.tip 18)) (.tip 20))) (.br 20 (.br 19 (.tip 25) (.br 18 (.br 5 (.br 2 (.tip 11) (.br 4 (.br 3 (.tip 13) (.tip 6)) (.tip 8))) (.br 4 (.br 1 (.tip 3) (.tip 4)) (.tip 16))) (.tip 18))) (.tip 28))) (.tip 30))) (.tip 34))) (.br 52 (.br 37 (.br 20 (.br 19 (.tip 25) (.br 21 (.br 18 (.tip 23) (.br 35 (.br 36 (.tip 31) (.br 5 (.br 1 (.tip 5) (.br 3 (.br 2 (.tip 7) (.br 4 (.tip 13) (.tip 8))) (.tip 0))) (.br 4 (.br 3 (.tip 13) (.tip 14)) (.tip 16)))) (.tip 18))) (.tip 26))) (.br 21 (.br 18 (.tip 23) (.br 36 (.br 35 (.tip 31) (.br 19 (.br 5 (.br 1 (.tip 5) (.br 4 (.br 2 (.tip 9) (.br 3 (.tip 13) (.tip 6))) (.tip 2))) (.br 4 (.br 3 (.tip 13) (.tip 14)) (.tip 16))) (.tip 18))) (.tip 20))) (.tip 28))) (.br 36 (.br 35 (.tip 31) (.tip 32)) (.tip 34))) (.tip 36))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z224 (red:ℕ→ Bool) (fixed:∀ l∈([]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z219 6 3) w=true∧∀ l∈(Z216 true none) w,red l.1=l.2:=by
 apply certSound (Z219 6 3) (Z216 true none) Z222 [] Z223 _ red fixed
 decide
def Z225:Array Z212:=#[
 (true,[0,1,2,3]),
 (true,[0,1,3,2]),
 (true,[0,2,1,3]),
 (true,[0,1,2,4]),
 (true,[0,1,4,2]),
 (true,[0,2,1,4]),
 (true,[0,1,2,5]),
 (true,[0,1,5,2]),
 (true,[0,2,1,5]),
 (true,[0,1,2,6]),
 (true,[0,1,6,2]),
 (true,[0,1,2,7]),
 (true,[0,1,7,2]),
 (true,[0,2,1,7]),
 (false,[0,3,1,4]),
 (false,[0,3,1,5]),
 (false,[0,4,1,5]),
 (false,[0,5,1,7]),
 (false,[0,6,1,7]),
 (false,[0,3,2,4]),
 (false,[0,3,2,5]),
 (false,[0,3,2,7]),
 (false,[0,4,2,5]),
 (false,[0,4,2,7]),
 (false,[0,5,2,7]),
 (true,[0,2,7,6]),
 (false,[1,3,2,4]),
 (false,[1,3,2,5]),
 (false,[1,3,2,7]),
 (false,[1,4,2,5]),
 (false,[1,4,2,7]),
 (false,[1,5,2,7]),
 (true,[1,2,7,6]),
 (false,[0,5,2,6,7]),
 (false,[1,5,2,6,7])
]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
def Z226:DecisionTree:=(.br 39 (.br 38 (.br 37 (.br 36 (.br 35 (.br 23 (.br 19 (.tip 28) (.br 3 (.br 4 (.tip 19) (.br 20 (.tip 30) (.tip 5))) (.tip 2))) (.br 7 (.br 3 (.tip 21) (.br 19 (.br 4 (.tip 23) (.br 20 (.tip 26) (.tip 5))) (.tip 2))) (.tip 13))) (.br 19 (.br 3 (.br 23 (.br 20 (.tip 30) (.br 4 (.br 5 (.tip 22) (.br 21 (.tip 31) (.tip 8))) (.tip 5))) (.br 7 (.br 4 (.tip 23) (.br 20 (.br 5 (.tip 24) (.br 21 (.tip 29) (.tip 8))) (.tip 5))) (.tip 13))) (.tip 0)) (.tip 1))) (.br 20 (.br 4 (.br 35 (.br 23 (.br 19 (.tip 28) (.br 3 (.br 5 (.tip 20) (.br 21 (.tip 31) (.tip 8))) (.tip 2))) (.br 7 (.br 3 (.tip 21) (.br 19 (.br 5 (.tip 24) (.br 21 (.tip 27) (.tip 8))) (.tip 2))) (.tip 13))) (.br 19 (.br 3 (.tip 14) (.tip 0)) (.tip 1))) (.tip 3)) (.tip 4))) (.br 21 (.br 5 (.br 36 (.br 35 (.br 23 (.br 7 (.tip 17) (.br 19 (.tip 28) (.br 3 (.br 4 (.tip 19) (.br 20 (.tip 30) (.tip 5))) (.tip 2)))) (.br 7 (.br 3 (.tip 21) (.br 19 (.br 4 (.tip 23) (.br 20 (.tip 26) (.tip 5))) (.tip 2))) (.tip 13))) (.br 19 (.br 3 (.tip 15) (.tip 0)) (.tip 1))) (.br 20 (.br 4 (.tip 16) (.tip 3)) (.tip 4))) (.tip 6)) (.tip 7))) (.br 22 (.br 6 (.br 37 (.br 36 (.br 35 (.br 23 (.br 7 (.tip 18) (.br 19 (.tip 28) (.br 3 (.br 4 (.tip 19) (.br 20 (.tip 30) (.tip 5))) (.tip 2)))) (.br 7 (.br 3 (.tip 21) (.br 19 (.br 4 (.tip 23) (.br 20 (.tip 26) (.tip 5))) (.tip 2))) (.tip 13))) (.br 19 (.br 3 (.br 23 (.br 7 (.tip 18) (.br 20 (.tip 30) (.br 4 (.br 5 (.tip 22) (.br 21 (.tip 31) (.tip 8))) (.tip 5)))) (.br 7 (.br 4 (.tip 23) (.br 20 (.br 5 (.tip 24) (.br 21 (.tip 29) (.tip 8))) (.tip 5))) (.tip 13))) (.tip 0)) (.tip 1))) (.br 20 (.br 4 (.br 35 (.br 23 (.br 7 (.tip 18) (.br 19 (.tip 28) (.br 3 (.br 5 (.tip 20) (.br 21 (.tip 31) (.tip 8))) (.tip 2)))) (.br 7 (.br 3 (.tip 21) (.br 19 (.br 5 (.tip 24) (.br 21 (.tip 27) (.tip 8))) (.tip 2))) (.tip 13))) (.br 19 (.br 3 (.tip 14) (.tip 0)) (.tip 1))) (.tip 3)) (.tip 4))) (.br 21 (.br 5 (.br 36 (.br 35 (.br 23 (.br 7 (.tip 17) (.br 19 (.tip 28) (.br 3 (.br 4 (.tip 19) (.br 20 (.tip 30) (.tip 5))) (.tip 2)))) (.br 7 (.br 3 (.tip 21) (.br 19 (.br 4 (.tip 23) (.br 20 (.tip 26) (.tip 5))) (.tip 2))) (.tip 13))) (.br 19 (.br 3 (.tip 15) (.tip 0)) (.tip 1))) (.br 20 (.br 4 (.tip 16) (.tip 3)) (.tip 4))) (.tip 6)) (.tip 7))) (.tip 9)) (.tip 10))) (.br 23 (.br 7 (.br 38 (.br 37 (.br 36 (.br 35 (.br 21 (.br 5 (.tip 17) (.br 19 (.tip 27) (.br 3 (.br 4 (.tip 19) (.br 20 (.tip 29) (.tip 5))) (.tip 2)))) (.br 5 (.br 3 (.tip 20) (.br 19 (.br 4 (.tip 22) (.br 20 (.tip 26) (.tip 5))) (.tip 2))) (.tip 8))) (.br 19 (.br 3 (.br 21 (.br 5 (.tip 15) (.br 20 (.tip 29) (.br 4 (.br 103 (.tip 34) (.br 22 (.br 6 (.tip 18) (.tip 25)) (.tip 32))) (.tip 5)))) (.br 5 (.br 4 (.tip 22) (.br 20 (.br 103 (.tip 33) (.br 22 (.br 6 (.tip 18) (.tip 25)) (.tip 32))) (.tip 5))) (.tip 8))) (.tip 0)) (.tip 1))) (.br 20 (.br 4 (.br 19 (.br 3 (.tip 14) (.br 35 (.br 21 (.tip 27) (.br 5 (.br 103 (.tip 33) (.br 22 (.br 6 (.tip 18) (.tip 25)) (.tip 32))) (.tip 8))) (.tip 0))) (.br 35 (.br 3 (.br 5 (.tip 20) (.br 21 (.br 103 (.tip 34) (.br 22 (.br 6 (.tip 18) (.tip 25)) (.tip 32))) (.tip 8))) (.tip 2)) (.tip 1))) (.tip 3)) (.tip 4))) (.br 21 (.br 5 (.tip 17) (.tip 6)) (.tip 7))) (.br 22 (.br 6 (.tip 18) (.tip 9)) (.tip 10))) (.tip 11)) (.tip 12)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z227 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(2,true)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z219 8 4) w=true∧∀ l∈(Z216 true none) w,red l.1=l.2:=by
 apply certSound (Z219 8 4) (Z216 true none) Z225 [(1,true),(18,true),(2,true)] Z226 _ red fixed
 decide
set_option maxHeartbeats 1600000 in
def Z228:Array Z212:=#[
 (true,[0,1,2,3,4]),
 (true,[0,1,2,4,3]),
 (true,[0,1,4,2,3]),
 (true,[0,3,2,1,4]),
 (true,[0,1,2,3,5]),
 (true,[0,1,2,5,3]),
 (true,[0,1,3,2,5]),
 (true,[0,1,5,2,3]),
 (true,[0,1,5,3,2]),
 (true,[0,3,2,1,5]),
 (true,[0,1,2,3,6]),
 (true,[0,1,2,6,3]),
 (true,[0,1,3,2,6]),
 (true,[0,1,6,2,3]),
 (true,[0,3,2,1,6]),
 (true,[0,1,2,3,7]),
 (true,[0,1,2,7,3]),
 (true,[0,1,7,2,3]),
 (true,[0,1,7,3,2]),
 (true,[0,3,2,1,7]),
 (true,[0,1,2,6,4]),
 (true,[0,1,2,7,4]),
 (true,[0,1,2,6,5]),
 (true,[0,1,2,7,5]),
 (true,[0,1,5,6,3]),
 (true,[0,1,5,7,3]),
 (true,[0,1,7,5,3]),
 (true,[0,1,6,7,3]),
 (false,[0,5,1,7,6]),
 (false,[0,6,5,1,7]),
 (false,[0,5,2,4,6]),
 (false,[0,2,5,7,4]),
 (false,[0,4,7,2,5]),
 (false,[0,2,7,6,5]),
 (false,[0,5,2,6,7]),
 (false,[0,6,2,5,7]),
 (false,[0,4,3,7,5]),
 (false,[0,4,7,3,5]),
 (false,[0,5,3,6,7]),
 (false,[1,4,3,5,6]),
 (false,[1,5,3,4,6]),
 (false,[1,4,3,6,7]),
 (false,[1,4,3,7,6]),
 (false,[1,6,3,4,7]),
 (false,[1,3,6,7,5]),
 (false,[1,3,7,6,5]),
 (false,[1,5,7,3,6]),
 (false,[2,4,5,3,7]),
 (false,[2,5,4,3,7]),
 (false,[2,6,4,3,7]),
 (false,[2,5,3,6,7]),
 (false,[2,5,3,7,6]),
 (false,[2,5,6,3,7]),
 (false,[2,6,3,5,7]),
 (false,[2,6,5,3,7]),
 (true,[0,1,2,3,5,4]),
 (true,[0,1,2,5,4,3]),
 (true,[0,1,2,3,6,4]),
 (true,[0,1,2,4,6,3]),
 (true,[0,1,4,6,2,3]),
 (true,[0,1,6,3,2,4]),
 (true,[0,1,2,7,4,3]),
 (true,[0,1,4,7,2,3]),
 (true,[0,3,2,1,4,7]),
 (true,[0,1,2,5,6,3]),
 (true,[0,1,2,6,5,3]),
 (true,[0,1,5,6,2,3]),
 (true,[0,1,2,3,7,5]),
 (true,[0,1,2,7,5,3]),
 (true,[0,1,7,3,2,5]),
 (true,[0,1,7,5,2,3]),
 (true,[0,3,2,1,5,7]),
 (true,[0,1,2,3,6,7]),
 (true,[0,1,2,3,7,6]),
 (true,[0,1,2,6,7,3]),
 (true,[0,1,6,7,2,3]),
 (false,[0,4,1,7,2,5]),
 (false,[0,5,1,6,2,7]),
 (false,[0,4,1,6,3,5]),
 (true,[0,1,4,7,5,3]),
 (false,[0,4,2,5,3,7]),
 (false,[0,5,2,6,3,7]),
 (false,[1,4,3,6,2,5]),
 (false,[1,5,3,6,2,7])
]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
def Z229:DecisionTree:=(.br 55 (.br 38 (.br 54 (.br 53 (.br 52 (.br 39 (.br 70 (.tip 49) (.br 87 (.tip 53) (.br 86 (.tip 54) (.br 37 (.br 103 (.tip 51) (.br 69 (.tip 48) (.br 20 (.br 21 (.tip 82) (.br 5 (.br 7 (.tip 81) (.tip 71)) (.tip 9))) (.br 36 (.br 4 (.br 7 (.tip 80) (.br 23 (.br 21 (.tip 83) (.tip 71)) (.tip 19))) (.tip 3)) (.tip 2))))) (.br 21 (.br 23 (.tip 83) (.tip 70)) (.tip 7)))))) (.br 23 (.br 21 (.br 20 (.br 103 (.tip 41) (.br 22 (.br 86 (.tip 39) (.br 70 (.tip 40) (.br 87 (.tip 46) (.br 5 (.br 71 (.tip 43) (.br 4 (.tip 78) (.tip 21))) (.tip 23))))) (.tip 75))) (.br 36 (.br 4 (.br 71 (.br 5 (.tip 37) (.br 87 (.br 22 (.tip 46) (.br 6 (.br 103 (.br 19 (.tip 44) (.br 37 (.tip 51) (.tip 6))) (.tip 75)) (.tip 14))) (.tip 23))) (.tip 62)) (.tip 3)) (.tip 2))) (.br 37 (.br 5 (.br 103 (.tip 51) (.br 22 (.br 71 (.tip 43) (.br 20 (.br 4 (.tip 78) (.tip 21)) (.tip 62))) (.tip 75))) (.tip 9)) (.tip 7))) (.tip 17))) (.br 36 (.br 4 (.br 39 (.br 69 (.tip 47) (.br 37 (.br 103 (.tip 51) (.br 86 (.tip 52) (.br 87 (.tip 53) (.br 7 (.tip 80) (.br 23 (.br 21 (.tip 83) (.tip 71)) (.tip 19)))))) (.tip 56))) (.br 23 (.br 71 (.br 5 (.tip 37) (.br 21 (.br 87 (.br 22 (.tip 46) (.br 6 (.br 103 (.br 19 (.tip 44) (.br 37 (.tip 51) (.tip 6))) (.tip 75)) (.tip 14))) (.tip 23)) (.tip 9))) (.tip 61)) (.tip 17))) (.tip 0)) (.tip 1))) (.br 37 (.br 5 (.br 7 (.tip 81) (.br 23 (.br 52 (.br 20 (.br 103 (.tip 41) (.br 21 (.tip 82) (.br 87 (.br 2 (.br 4 (.tip 36) (.br 69 (.br 39 (.tip 48) (.br 22 (.br 71 (.tip 43) (.tip 21)) (.tip 75))) (.tip 55))) (.tip 8)) (.tip 71)))) (.br 36 (.br 4 (.br 71 (.br 39 (.tip 32) (.br 87 (.tip 36) (.tip 68))) (.tip 63)) (.tip 3)) (.tip 2))) (.br 36 (.br 4 (.br 22 (.br 39 (.br 71 (.tip 32) (.br 20 (.tip 76) (.tip 63))) (.br 87 (.br 71 (.br 2 (.tip 31) (.br 21 (.tip 46) (.tip 8))) (.tip 61)) (.tip 68))) (.br 6 (.br 70 (.tip 30) (.br 39 (.br 71 (.tip 32) (.br 20 (.tip 76) (.tip 63))) (.br 103 (.br 87 (.br 71 (.br 2 (.tip 31) (.br 21 (.tip 28) (.tip 8))) (.tip 61)) (.tip 68)) (.tip 75)))) (.tip 14))) (.tip 0)) (.tip 1))) (.tip 19))) (.tip 4)) (.tip 5))) (.br 6 (.br 53 (.br 52 (.br 39 (.br 70 (.tip 49) (.br 36 (.br 4 (.br 69 (.tip 47) (.br 86 (.tip 54) (.br 37 (.br 21 (.br 103 (.tip 51) (.br 7 (.tip 80) (.tip 72))) (.tip 24)) (.tip 64)))) (.tip 57)) (.tip 58))) (.br 23 (.br 37 (.br 103 (.tip 51) (.br 7 (.br 22 (.br 87 (.tip 35) (.br 5 (.br 36 (.br 70 (.tip 30) (.br 4 (.tip 80) (.tip 57))) (.br 20 (.br 70 (.br 86 (.tip 39) (.br 21 (.tip 40) (.tip 24))) (.tip 58)) (.tip 2))) (.tip 23))) (.tip 75)) (.tip 72))) (.br 21 (.br 86 (.br 7 (.tip 29) (.br 103 (.br 5 (.tip 28) (.br 87 (.br 19 (.tip 45) (.tip 6)) (.tip 23))) (.tip 72))) (.tip 64)) (.tip 7))) (.tip 17))) (.br 36 (.br 4 (.br 39 (.br 69 (.tip 47) (.br 37 (.br 103 (.tip 51) (.br 7 (.tip 80) (.tip 72))) (.tip 56))) (.br 23 (.br 71 (.br 5 (.tip 37) (.br 21 (.br 87 (.br 103 (.br 37 (.tip 51) (.br 86 (.br 69 (.br 19 (.tip 45) (.tip 6)) (.tip 56)) (.tip 64))) (.br 7 (.br 22 (.br 86 (.tip 29) (.br 37 (.tip 35) (.tip 64))) (.tip 75)) (.tip 72))) (.tip 23)) (.tip 9))) (.tip 61)) (.tip 17))) (.tip 0)) (.tip 1))) (.br 37 (.br 5 (.br 52 (.br 39 (.br 69 (.tip 48) (.br 4 (.br 71 (.tip 32) (.br 87 (.tip 36) (.br 23 (.br 20 (.tip 76) (.tip 79)) (.tip 26)))) (.tip 55))) (.br 23 (.br 87 (.br 4 (.tip 36) (.br 20 (.br 71 (.br 70 (.br 69 (.br 36 (.tip 30) (.br 22 (.br 7 (.tip 35) (.br 103 (.tip 42) (.tip 72))) (.tip 60))) (.tip 55)) (.tip 57)) (.tip 21)) (.tip 3))) (.tip 68)) (.tip 17))) (.br 36 (.br 4 (.br 70 (.tip 30) (.br 39 (.br 71 (.tip 32) (.br 7 (.br 103 (.tip 34) (.br 87 (.tip 35) (.br 23 (.br 20 (.tip 76) (.tip 79)) (.tip 26)))) (.br 23 (.br 103 (.br 20 (.tip 76) (.tip 63)) (.tip 72)) (.tip 19)))) (.br 23 (.br 87 (.br 71 (.br 2 (.tip 31) (.br 21 (.br 103 (.tip 28) (.br 7 (.tip 35) (.tip 72))) (.tip 8))) (.tip 61)) (.tip 68)) (.tip 17)))) (.tip 0)) (.tip 1))) (.tip 4)) (.tip 5))) (.tip 10))) (.br 54 (.br 22 (.br 53 (.br 52 (.br 39 (.br 37 (.br 69 (.tip 48) (.br 103 (.tip 50) (.br 86 (.tip 52) (.br 21 (.br 5 (.br 70 (.tip 40) (.br 20 (.br 4 (.tip 78) (.tip 20)) (.tip 59))) (.tip 22)) (.tip 66))))) (.br 21 (.br 70 (.tip 40) (.br 20 (.br 4 (.br 86 (.tip 39) (.br 5 (.tip 78) (.tip 22))) (.tip 20)) (.tip 59))) (.tip 7))) (.br 23 (.br 71 (.tip 43) (.br 20 (.br 4 (.br 86 (.tip 39) (.br 21 (.br 5 (.tip 78) (.tip 22)) (.tip 66))) (.tip 21)) (.tip 62))) (.tip 17))) (.br 36 (.br 4 (.br 39 (.br 69 (.tip 47) (.br 37 (.br 103 (.tip 50) (.br 86 (.tip 52) (.br 21 (.br 5 (.br 71 (.tip 32) (.br 87 (.tip 46) (.br 20 (.tip 78) (.br 7 (.tip 80) (.tip 63))))) (.tip 22)) (.tip 66)))) (.tip 56))) (.br 23 (.br 71 (.br 5 (.tip 37) (.br 21 (.br 87 (.tip 46) (.tip 23)) (.tip 9))) (.tip 61)) (.tip 17))) (.tip 0)) (.tip 1))) (.br 37 (.br 5 (.br 86 (.br 39 (.tip 52) (.br 23 (.br 87 (.br 21 (.tip 46) (.br 2 (.br 52 (.br 4 (.tip 36) (.br 20 (.br 71 (.tip 43) (.tip 21)) (.tip 3))) (.br 36 (.br 4 (.br 71 (.tip 31) (.tip 61)) (.tip 0)) (.tip 1))) (.tip 8))) (.tip 68)) (.tip 17))) (.tip 65)) (.tip 4)) (.tip 5))) (.tip 13)) (.tip 11))) (.br 39 (.br 7 (.br 38 (.br 54 (.br 37 (.br 5 (.br 103 (.tip 34) (.br 22 (.br 6 (.br 87 (.tip 35) (.br 21 (.tip 77) (.tip 25))) (.tip 73)) (.tip 27))) (.br 53 (.br 21 (.br 87 (.tip 53) (.tip 67)) (.tip 9)) (.tip 4))) (.br 53 (.br 21 (.br 87 (.tip 53) (.br 5 (.br 23 (.tip 83) (.tip 70)) (.tip 67))) (.tip 7)) (.tip 5))) (.br 6 (.br 37 (.br 87 (.tip 35) (.br 21 (.br 5 (.br 103 (.tip 34) (.br 22 (.tip 77) (.tip 27))) (.tip 67)) (.tip 25))) (.br 53 (.br 21 (.br 86 (.br 23 (.tip 29) (.br 87 (.br 2 (.br 5 (.br 103 (.tip 33) (.br 22 (.tip 77) (.tip 27))) (.tip 69)) (.tip 18)) (.tip 70))) (.tip 64)) (.tip 7)) (.tip 5))) (.tip 10))) (.br 54 (.br 22 (.br 103 (.br 53 (.br 5 (.tip 38) (.br 21 (.br 87 (.br 86 (.br 19 (.tip 44) (.br 6 (.br 37 (.tip 50) (.tip 6)) (.tip 12))) (.tip 22)) (.tip 67)) (.tip 9))) (.br 37 (.br 5 (.br 86 (.br 2 (.tip 33) (.br 23 (.br 21 (.br 6 (.tip 28) (.br 19 (.br 87 (.tip 44) (.br 52 (.br 20 (.tip 41) (.br 36 (.br 4 (.br 70 (.br 71 (.tip 32) (.tip 79)) (.tip 59)) (.tip 3)) (.tip 2))) (.br 36 (.br 4 (.br 71 (.tip 32) (.br 20 (.tip 76) (.tip 79))) (.tip 0)) (.tip 1)))) (.tip 12))) (.tip 8)) (.tip 18))) (.tip 65)) (.tip 4)) (.tip 5))) (.tip 74)) (.tip 13)) (.tip 11))) (.tip 15)) (.tip 16)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z230 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(35,true),(3,true)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z219 8 5) w=true∧∀ l∈(Z216 true none) w,red l.1=l.2:=by
 apply certSound (Z219 8 5) (Z216 true none) Z228 [(1,true),(18,true),(35,true),(3,true)] Z229 _ red fixed
 decide
set_option maxHeartbeats 1600000 in
def Z231:Array Z212:=#[
 (true,[0,1,2,3,4,5]),
 (true,[0,1,2,3,5,4]),
 (true,[0,1,2,5,3,4]),
 (true,[0,1,3,2,5,4]),
 (true,[0,1,4,3,2,5]),
 (true,[0,1,5,2,3,4]),
 (true,[0,1,5,4,3,2]),
 (true,[0,2,1,5,3,4]),
 (true,[0,3,2,1,5,4]),
 (true,[0,4,1,2,3,5]),
 (true,[0,4,3,1,2,5]),
 (true,[0,4,3,2,1,5]),
 (true,[0,1,2,3,4,6]),
 (true,[0,1,2,3,6,4]),
 (true,[0,1,2,4,3,6]),
 (true,[0,1,2,6,3,4]),
 (true,[0,1,3,2,6,4]),
 (true,[0,1,6,2,3,4]),
 (true,[0,1,6,4,3,2]),
 (true,[0,2,1,6,3,4]),
 (true,[0,3,2,1,6,4]),
 (true,[0,4,3,1,2,6]),
 (true,[0,4,3,2,1,6]),
 (true,[0,1,2,3,4,7]),
 (true,[0,1,2,3,7,4]),
 (true,[0,1,2,4,3,7]),
 (true,[0,1,2,7,3,4]),
 (true,[0,1,2,7,4,3]),
 (true,[0,1,3,2,7,4]),
 (true,[0,1,4,3,2,7]),
 (true,[0,1,7,2,3,4]),
 (true,[0,1,7,4,3,2]),
 (true,[0,2,1,7,3,4]),
 (true,[0,3,2,1,7,4]),
 (true,[0,4,1,2,3,7]),
 (true,[0,4,3,2,1,7]),
 (true,[0,1,2,3,6,5]),
 (true,[0,1,2,3,5,7]),
 (true,[0,1,2,3,7,6]),
 (true,[0,1,2,5,7,4]),
 (true,[0,1,2,6,7,4]),
 (true,[0,1,2,7,6,4]),
 (false,[0,5,1,7,2,6]),
 (false,[0,6,1,5,2,7]),
 (true,[0,1,5,6,3,4]),
 (true,[0,1,7,5,3,4]),
 (true,[0,1,6,7,3,4]),
 (false,[0,3,7,6,1,5]),
 (false,[0,5,3,1,6,7]),
 (false,[0,5,3,1,7,6]),
 (false,[0,5,3,7,1,6]),
 (false,[0,6,3,1,5,7]),
 (false,[0,2,5,7,3,6]),
 (false,[0,2,6,7,3,5]),
 (false,[0,2,7,6,3,5]),
 (false,[0,5,2,6,3,7]),
 (false,[0,2,5,4,6,7]),
 (false,[0,2,7,4,5,6]),
 (false,[0,2,7,4,6,5]),
 (false,[0,5,4,6,2,7]),
 (false,[0,3,5,4,6,7]),
 (false,[0,3,7,4,5,6]),
 (false,[0,3,7,4,6,5]),
 (false,[0,5,3,7,4,6]),
 (true,[1,2,3,4,6,7]),
 (false,[1,4,5,2,6,7]),
 (false,[1,4,6,2,7,5]),
 (false,[1,5,2,4,6,7]),
 (false,[1,5,2,4,7,6]),
 (false,[1,5,2,7,4,6]),
 (false,[1,6,2,5,4,7]),
 (false,[1,3,5,4,7,6]),
 (false,[1,3,7,4,5,6]),
 (false,[1,3,7,4,6,5]),
 (false,[1,5,3,6,4,7]),
 (false,[1,5,4,6,3,7]),
 (false,[1,5,4,7,3,6]),
 (false,[1,6,4,5,3,7]),
 (false,[2,5,3,6,4,7]),
 (false,[2,6,3,5,4,7]),
 (true,[0,1,2,3,4,5,6]),
 (true,[0,1,2,3,4,6,5]),
 (true,[0,1,2,3,5,6,4]),
 (true,[0,1,2,3,6,5,4]),
 (true,[0,1,2,6,5,3,4]),
 (true,[0,1,2,3,4,7,5]),
 (true,[0,1,2,3,5,7,4]),
 (true,[0,1,2,5,7,3,4]),
 (true,[0,1,5,7,2,3,4]),
 (true,[0,1,2,3,4,6,7]),
 (true,[0,1,2,3,4,7,6]),
 (true,[0,1,2,3,6,7,4]),
 (true,[0,1,2,3,7,6,4]),
 (true,[0,1,2,6,7,3,4]),
 (true,[0,1,2,7,6,3,4])
]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
def Z232:DecisionTree:=(.br 71 (.br 70 (.br 53 (.br 69 (.br 55 (.br 54 (.br 39 (.br 37 (.tip 78) (.br 21 (.br 22 (.tip 76) (.br 38 (.tip 79) (.tip 17))) (.tip 5))) (.br 23 (.br 21 (.tip 74) (.br 37 (.br 5 (.br 87 (.br 6 (.tip 63) (.br 22 (.tip 77) (.tip 22))) (.tip 88)) (.tip 11)) (.tip 5))) (.tip 30))) (.br 38 (.br 39 (.br 37 (.br 23 (.br 22 (.tip 70) (.br 6 (.br 2 (.br 86 (.tip 57) (.br 21 (.br 5 (.tip 42) (.tip 36)) (.tip 44))) (.tip 19)) (.tip 22))) (.br 7 (.br 5 (.tip 59) (.br 21 (.br 86 (.br 19 (.tip 73) (.br 22 (.tip 69) (.br 6 (.br 2 (.tip 57) (.tip 19)) (.tip 22)))) (.tip 36)) (.tip 11))) (.tip 35))) (.br 21 (.br 23 (.br 22 (.tip 77) (.br 6 (.br 2 (.br 86 (.tip 57) (.br 5 (.tip 42) (.tip 36))) (.tip 19)) (.tip 22))) (.br 7 (.br 5 (.tip 59) (.br 86 (.br 20 (.br 19 (.tip 73) (.tip 10)) (.tip 4)) (.tip 36))) (.tip 35))) (.tip 5))) (.br 23 (.br 103 (.br 22 (.tip 77) (.br 6 (.br 2 (.br 5 (.tip 53) (.br 21 (.br 86 (.br 3 (.tip 61) (.br 19 (.tip 73) (.br 37 (.br 7 (.tip 56) (.br 20 (.tip 65) (.tip 29))) (.tip 10)))) (.tip 36)) (.tip 11))) (.tip 19)) (.tip 22))) (.tip 94)) (.tip 30))) (.tip 15))) (.br 39 (.br 54 (.br 37 (.tip 78) (.br 21 (.br 87 (.br 23 (.tip 74) (.br 7 (.br 2 (.br 38 (.tip 79) (.br 22 (.br 103 (.br 5 (.tip 54) (.br 20 (.br 19 (.tip 71) (.tip 10)) (.tip 4))) (.tip 93)) (.tip 17))) (.tip 32)) (.tip 35))) (.tip 87)) (.tip 5))) (.br 38 (.br 37 (.br 7 (.br 5 (.tip 59) (.br 21 (.br 86 (.br 22 (.tip 69) (.br 6 (.br 103 (.br 2 (.tip 57) (.tip 19)) (.tip 46)) (.tip 22))) (.tip 36)) (.tip 11))) (.br 23 (.br 36 (.br 20 (.br 103 (.tip 65) (.br 22 (.tip 70) (.tip 46))) (.tip 34)) (.tip 25)) (.tip 35))) (.br 21 (.br 87 (.br 20 (.tip 66) (.br 7 (.br 5 (.tip 59) (.tip 4)) (.tip 34))) (.tip 87)) (.tip 5))) (.tip 15))) (.tip 26))) (.br 5 (.br 55 (.br 6 (.tip 63) (.br 22 (.br 86 (.br 3 (.tip 62) (.br 21 (.br 19 (.tip 73) (.br 37 (.br 38 (.br 39 (.tip 69) (.br 23 (.br 54 (.tip 74) (.br 103 (.br 36 (.tip 68) (.tip 14)) (.tip 94))) (.tip 30))) (.tip 21)) (.tip 3))) (.tip 8))) (.tip 80)) (.tip 22))) (.br 39 (.br 54 (.br 37 (.tip 78) (.br 21 (.br 87 (.br 19 (.br 23 (.tip 74) (.br 7 (.br 2 (.br 103 (.tip 54) (.br 38 (.br 22 (.br 6 (.tip 51) (.tip 38)) (.tip 46)) (.tip 93))) (.tip 32)) (.tip 35))) (.tip 3)) (.tip 87)) (.tip 5))) (.br 38 (.br 86 (.br 2 (.tip 58) (.br 21 (.br 23 (.br 22 (.br 6 (.tip 42) (.br 103 (.br 36 (.br 37 (.tip 68) (.br 87 (.br 19 (.br 7 (.tip 48) (.br 20 (.tip 66) (.tip 34))) (.tip 3)) (.tip 87))) (.tip 14)) (.tip 38))) (.tip 19)) (.tip 32)) (.tip 6))) (.tip 83)) (.tip 15))) (.tip 26))) (.tip 0))) (.br 69 (.br 37 (.br 55 (.br 54 (.br 39 (.br 38 (.br 23 (.br 21 (.tip 75) (.br 5 (.br 2 (.br 86 (.tip 58) (.br 7 (.tip 55) (.br 87 (.br 6 (.tip 52) (.br 22 (.tip 70) (.tip 22))) (.tip 37)))) (.tip 7)) (.tip 11))) (.br 7 (.br 87 (.br 5 (.tip 55) (.br 21 (.br 20 (.tip 66) (.tip 9)) (.tip 11))) (.tip 45)) (.tip 35))) (.br 22 (.br 86 (.br 19 (.tip 72) (.br 6 (.br 2 (.tip 57) (.br 21 (.tip 69) (.tip 7))) (.tip 21))) (.tip 84)) (.tip 17))) (.br 23 (.br 21 (.tip 75) (.br 5 (.br 87 (.br 2 (.br 6 (.tip 52) (.br 22 (.br 38 (.tip 70) (.br 86 (.br 19 (.tip 72) (.tip 21)) (.tip 84))) (.tip 22))) (.tip 7)) (.tip 88)) (.tip 11))) (.tip 30))) (.br 38 (.br 39 (.br 23 (.br 22 (.tip 70) (.br 6 (.br 2 (.br 86 (.tip 57) (.br 21 (.br 5 (.tip 42) (.tip 36)) (.tip 44))) (.tip 19)) (.tip 22))) (.br 7 (.br 87 (.br 5 (.tip 59) (.br 21 (.br 86 (.br 20 (.tip 66) (.tip 9)) (.tip 36)) (.tip 11))) (.tip 45)) (.tip 35))) (.br 23 (.br 103 (.br 20 (.tip 65) (.br 5 (.br 7 (.br 2 (.tip 56) (.br 22 (.tip 70) (.tip 19))) (.tip 29)) (.tip 9))) (.tip 94)) (.tip 30))) (.tip 15))) (.br 39 (.br 38 (.br 23 (.br 22 (.tip 70) (.br 6 (.br 103 (.br 20 (.tip 65) (.br 7 (.br 5 (.tip 59) (.tip 9)) (.tip 34))) (.tip 46)) (.tip 22))) (.br 7 (.br 87 (.br 2 (.br 103 (.tip 56) (.br 22 (.br 6 (.br 86 (.tip 57) (.br 5 (.tip 59) (.br 21 (.tip 43) (.tip 11)))) (.tip 38)) (.tip 46))) (.tip 32)) (.tip 45)) (.tip 35))) (.br 54 (.br 22 (.br 103 (.br 86 (.br 21 (.tip 69) (.br 5 (.br 2 (.tip 58) (.tip 7)) (.tip 11))) (.tip 84)) (.tip 93)) (.tip 17)) (.tip 15))) (.tip 26))) (.tip 2)) (.tip 1))) (.br 54 (.br 6 (.br 69 (.br 55 (.br 53 (.br 39 (.br 38 (.tip 79) (.br 22 (.br 19 (.br 103 (.tip 71) (.br 23 (.br 7 (.br 5 (.tip 50) (.br 21 (.tip 76) (.tip 11))) (.tip 89)) (.tip 64))) (.tip 16)) (.tip 17))) (.br 23 (.br 103 (.br 22 (.br 5 (.tip 50) (.br 21 (.tip 76) (.tip 11))) (.br 38 (.br 3 (.br 2 (.br 5 (.tip 53) (.br 21 (.br 86 (.tip 61) (.tip 81)) (.tip 11))) (.tip 18)) (.tip 20)) (.tip 17))) (.tip 41)) (.tip 30))) (.br 37 (.br 86 (.br 3 (.tip 61) (.br 22 (.br 19 (.tip 72) (.br 38 (.br 21 (.tip 76) (.br 5 (.br 2 (.br 87 (.tip 52) (.br 23 (.tip 70) (.tip 45))) (.tip 7)) (.tip 11))) (.tip 16))) (.tip 20))) (.tip 82)) (.tip 2))) (.br 39 (.br 103 (.br 53 (.br 38 (.tip 79) (.br 22 (.br 19 (.tip 71) (.tip 16)) (.tip 17))) (.br 37 (.br 86 (.br 2 (.tip 57) (.br 22 (.br 23 (.br 21 (.br 7 (.tip 43) (.br 87 (.br 36 (.tip 68) (.tip 25)) (.tip 37))) (.tip 7)) (.tip 32)) (.tip 18))) (.tip 82)) (.tip 2))) (.tip 92)) (.tip 26))) (.br 53 (.br 5 (.br 55 (.br 39 (.br 22 (.br 23 (.tip 50) (.br 7 (.br 103 (.br 2 (.tip 54) (.br 21 (.br 3 (.tip 47) (.br 19 (.tip 48) (.br 38 (.br 37 (.tip 55) (.tip 3)) (.tip 16)))) (.tip 6))) (.tip 64)) (.tip 35))) (.br 38 (.br 3 (.br 2 (.br 103 (.tip 53) (.br 23 (.br 7 (.br 21 (.tip 42) (.br 37 (.tip 55) (.tip 5))) (.tip 89)) (.tip 64))) (.tip 18)) (.tip 20)) (.tip 17))) (.br 23 (.br 103 (.br 19 (.tip 49) (.br 38 (.br 37 (.br 2 (.tip 53) (.br 22 (.tip 50) (.tip 18))) (.tip 3)) (.tip 16))) (.tip 41)) (.tip 30))) (.br 39 (.br 103 (.br 2 (.tip 54) (.br 22 (.br 21 (.br 23 (.br 19 (.tip 49) (.br 38 (.tip 42) (.tip 16))) (.tip 32)) (.tip 6)) (.tip 18))) (.tip 92)) (.tip 26))) (.tip 0)) (.tip 1))) (.tip 12)) (.tip 13))) (.br 55 (.br 7 (.br 54 (.br 70 (.br 69 (.br 53 (.br 39 (.br 38 (.br 5 (.tip 59) (.br 21 (.br 87 (.br 20 (.tip 66) (.br 37 (.br 23 (.tip 75) (.br 3 (.br 2 (.br 6 (.tip 52) (.br 22 (.br 103 (.tip 56) (.tip 90)) (.tip 22))) (.tip 31)) (.tip 33))) (.tip 4))) (.tip 85)) (.tip 11))) (.br 22 (.br 103 (.br 3 (.tip 60) (.br 23 (.tip 77) (.tip 33))) (.tip 40)) (.tip 17))) (.br 23 (.br 19 (.br 3 (.br 103 (.tip 60) (.br 38 (.br 6 (.br 21 (.tip 75) (.br 37 (.br 5 (.tip 55) (.tip 11)) (.tip 5))) (.tip 90)) (.tip 40))) (.tip 27)) (.tip 28)) (.tip 30))) (.br 37 (.br 87 (.br 39 (.br 38 (.br 5 (.tip 55) (.br 21 (.br 20 (.tip 66) (.tip 9)) (.tip 11))) (.br 22 (.br 103 (.br 86 (.br 2 (.tip 56) (.br 23 (.br 21 (.tip 75) (.tip 7)) (.tip 31))) (.tip 84)) (.tip 40)) (.tip 17))) (.br 23 (.br 19 (.br 3 (.br 21 (.tip 75) (.br 5 (.br 2 (.br 6 (.tip 52) (.br 22 (.br 103 (.tip 56) (.tip 90)) (.tip 22))) (.tip 7)) (.tip 11))) (.tip 27)) (.tip 28)) (.tip 30))) (.tip 86)) (.tip 2))) (.br 53 (.br 5 (.br 39 (.br 38 (.br 37 (.tip 55) (.br 21 (.br 87 (.br 19 (.br 6 (.tip 51) (.br 22 (.br 103 (.tip 48) (.tip 90)) (.tip 22))) (.tip 3)) (.tip 39)) (.tip 5))) (.br 22 (.br 103 (.br 2 (.tip 54) (.br 23 (.br 21 (.br 3 (.tip 47) (.br 6 (.tip 50) (.br 86 (.br 19 (.tip 48) (.tip 21)) (.tip 80)))) (.tip 6)) (.tip 31))) (.tip 40)) (.tip 17))) (.br 23 (.br 19 (.br 3 (.br 22 (.br 6 (.tip 50) (.br 103 (.tip 48) (.tip 90))) (.br 38 (.br 6 (.br 103 (.tip 49) (.br 37 (.tip 55) (.br 21 (.br 87 (.tip 51) (.tip 39)) (.tip 5)))) (.tip 22)) (.tip 17))) (.tip 27)) (.tip 28)) (.tip 30))) (.tip 0)) (.tip 1))) (.br 6 (.br 53 (.br 5 (.br 39 (.br 22 (.br 23 (.tip 50) (.br 103 (.br 3 (.br 2 (.tip 54) (.tip 31)) (.tip 33)) (.tip 64))) (.br 38 (.br 3 (.br 2 (.br 103 (.tip 53) (.br 23 (.br 21 (.tip 42) (.br 37 (.tip 55) (.tip 5))) (.tip 64))) (.tip 18)) (.tip 20)) (.tip 17))) (.br 23 (.br 103 (.br 19 (.tip 49) (.tip 28)) (.tip 41)) (.tip 30))) (.br 69 (.br 21 (.br 87 (.br 86 (.br 19 (.tip 51) (.br 39 (.br 38 (.br 37 (.br 2 (.tip 52) (.br 23 (.br 22 (.tip 43) (.tip 18)) (.tip 31))) (.tip 10)) (.tip 16)) (.tip 28))) (.tip 81)) (.tip 85)) (.tip 11)) (.tip 0))) (.br 69 (.br 37 (.br 87 (.br 86 (.br 2 (.tip 52) (.br 23 (.br 22 (.br 21 (.br 19 (.tip 51) (.br 39 (.tip 43) (.tip 28))) (.tip 7)) (.tip 18)) (.tip 31))) (.tip 82)) (.tip 86)) (.tip 2)) (.tip 1))) (.tip 12))) (.br 70 (.br 38 (.br 103 (.br 69 (.br 53 (.br 3 (.tip 60) (.br 39 (.br 23 (.br 5 (.tip 59) (.br 21 (.br 87 (.br 86 (.br 20 (.tip 66) (.br 37 (.br 2 (.tip 56) (.br 22 (.tip 77) (.tip 19))) (.tip 4))) (.tip 36)) (.tip 85)) (.tip 11))) (.tip 33)) (.tip 27))) (.br 37 (.br 87 (.br 2 (.tip 56) (.br 23 (.br 22 (.br 21 (.br 20 (.tip 65) (.br 5 (.br 3 (.tip 47) (.br 39 (.tip 59) (.tip 27))) (.tip 9))) (.tip 7)) (.tip 19)) (.tip 31))) (.tip 86)) (.tip 2))) (.br 53 (.br 5 (.br 86 (.br 2 (.tip 53) (.br 23 (.br 21 (.br 22 (.br 3 (.tip 47) (.br 39 (.br 6 (.tip 42) (.br 36 (.br 19 (.tip 48) (.br 37 (.tip 67) (.tip 3))) (.tip 14))) (.tip 27))) (.tip 19)) (.tip 6)) (.tip 31))) (.tip 83)) (.tip 0)) (.tip 1))) (.tip 91)) (.tip 15)) (.tip 13))) (.tip 23)) (.tip 24)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z233 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(35,true),(52,true),(4,true)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z219 8 6) w=true∧∀ l∈(Z216 true none) w,red l.1=l.2:=by
 apply certSound (Z219 8 6) (Z216 true none) Z231 [(1,true),(18,true),(35,true),(52,true),(4,true)] Z232 _ red fixed
 decide
def Z234:Array Z212:=#[
 (true,[0,1,2,3,7,4]),
 (true,[0,1,2,5,3,4]),
 (true,[0,1,2,6,3,4]),
 (true,[0,1,2,7,3,4]),
 (true,[0,1,5,3,2,4]),
 (true,[0,1,5,7,3,4]),
 (true,[0,1,6,2,3,4]),
 (true,[0,1,6,7,3,4]),
 (true,[0,1,7,2,3,4]),
 (true,[0,1,7,5,3,4]),
 (false,[0,5,1,7,6,4]),
 (false,[0,5,2,7,6,4]),
 (false,[0,5,3,6,7,4]),
 (false,[0,5,3,7,6,4]),
 (false,[0,5,7,2,6,4]),
 (false,[0,5,7,3,6,4]),
 (false,[0,5,7,6,2,4]),
 (true,[0,1,2,6,7,3,4]),
 (true,[0,1,2,7,5,3,4]),
 (true,[0,1,2,7,6,3,4]),
 (true,[0,1,6,7,2,3,4]),
 (true,[0,1,6,7,5,3,4]),
 (true,[0,1,7,5,2,3,4]),
 (false,[0,5,1,6,2,7,4]),
 (false,[0,5,2,7,1,6,4]),
 (false,[0,5,2,7,3,6,4]),
 (false,[0,5,3,7,1,6,4]),
 (false,[0,5,3,7,2,6,4])
]
set_option maxRecDepth 32768 in
def Z235:DecisionTree:=(.br 55 (.br 54 (.br 87 (.tip 15) (.br 53 (.br 103 (.tip 13) (.br 39 (.br 37 (.tip 25) (.br 23 (.br 22 (.tip 26) (.br 38 (.tip 27) (.tip 6))) (.tip 22))) (.br 23 (.br 22 (.tip 26) (.tip 20)) (.tip 8)))) (.br 37 (.br 39 (.tip 25) (.tip 18)) (.tip 1)))) (.br 38 (.br 53 (.br 103 (.tip 13) (.br 39 (.tip 27) (.tip 19))) (.br 37 (.br 39 (.br 103 (.tip 11) (.br 87 (.tip 14) (.br 23 (.br 22 (.tip 24) (.tip 21)) (.tip 9)))) (.br 23 (.br 103 (.br 87 (.br 21 (.tip 10) (.br 36 (.tip 16) (.tip 4))) (.tip 18)) (.tip 19)) (.tip 8))) (.tip 1))) (.tip 2))) (.br 71 (.br 39 (.br 38 (.br 87 (.tip 14) (.br 21 (.br 22 (.tip 23) (.br 103 (.br 23 (.tip 10) (.br 53 (.br 37 (.tip 11) (.tip 22)) (.tip 9))) (.tip 7))) (.tip 5))) (.br 54 (.br 22 (.br 103 (.br 37 (.tip 11) (.br 53 (.tip 12) (.tip 1))) (.tip 17)) (.tip 6)) (.tip 2))) (.tip 3)) (.tip 0)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z236 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(35,true),(52,true),(5,false),(70,false)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z220 3 false) w=true∧∀ l∈(Z216 false none) w,red l.1=l.2:=by
 apply certSound (Z220 3 false) (Z216 false none) Z234 [(1,true),(18,true),(35,true),(52,true),(5,false),(70,false)] Z235 _ red fixed
 decide
def Z237:Array Z212:=#[
 (true,[0,1,2,3,4,6,5]),
 (true,[0,1,2,3,4,8,5]),
 (true,[0,1,2,3,6,4,5]),
 (true,[0,1,2,3,7,4,5]),
 (true,[0,1,2,3,8,4,5]),
 (true,[0,1,3,2,6,4,5]),
 (true,[0,1,3,2,7,4,5]),
 (true,[0,1,3,2,8,4,5]),
 (true,[0,1,4,3,2,8,5]),
 (true,[0,1,4,8,2,3,5]),
 (true,[0,1,6,2,3,4,5]),
 (true,[0,1,7,2,3,4,5]),
 (true,[0,1,7,3,2,4,5]),
 (true,[0,1,7,4,2,3,5]),
 (true,[0,1,7,4,3,2,5]),
 (true,[0,1,8,2,3,4,5]),
 (true,[0,1,8,3,2,4,5]),
 (true,[0,1,8,4,3,2,5]),
 (true,[0,2,3,1,7,4,5]),
 (false,[0,2,6,8,7,3,5]),
 (true,[0,3,2,1,6,4,5]),
 (true,[0,3,2,1,8,4,5]),
 (false,[0,3,6,7,8,2,5]),
 (false,[0,3,6,8,4,7,5]),
 (false,[0,6,1,8,3,7,5]),
 (false,[0,6,1,8,4,7,5]),
 (false,[0,6,2,4,8,7,5]),
 (false,[0,6,2,7,4,8,5]),
 (false,[0,6,2,8,3,7,5]),
 (false,[0,6,2,8,4,7,5]),
 (false,[0,6,3,1,8,7,5]),
 (false,[0,6,3,8,1,7,5]),
 (false,[0,6,3,8,2,7,5]),
 (false,[0,6,3,8,4,7,5]),
 (false,[0,6,4,1,8,7,5]),
 (false,[0,6,4,2,8,7,5]),
 (false,[0,6,4,7,1,8,5]),
 (false,[0,6,4,7,3,8,5]),
 (false,[0,6,4,7,8,2,5]),
 (false,[0,6,4,7,8,3,5]),
 (false,[0,6,4,8,1,7,5]),
 (false,[0,6,4,8,3,7,5]),
 (false,[0,6,4,8,7,2,5]),
 (false,[0,6,8,1,3,7,5]),
 (false,[0,6,8,2,4,7,5]),
 (false,[0,6,8,3,7,2,5]),
 (false,[0,6,8,4,1,7,5]),
 (true,[0,8,1,2,3,4,5]),
 (false,[0,8,1,7,2,6,5]),
 (true,[0,8,3,2,1,4,5]),
 (false,[0,8,4,6,1,7,5]),
 (false,[0,8,6,1,3,7,5]),
 (true,[0,1,2,3,7,6,4,5]),
 (true,[0,1,2,3,7,8,4,5]),
 (true,[0,1,2,3,8,6,4,5]),
 (true,[0,1,2,3,8,7,4,5]),
 (true,[0,1,6,8,2,3,4,5]),
 (true,[0,1,7,8,2,3,4,5]),
 (true,[0,1,8,6,2,3,4,5])
]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
def Z238:DecisionTree:=(.br 72 (.br 70 (.br 71 (.br 24 (.br 22 (.tip 25) (.br 38 (.br 23 (.tip 40) (.br 39 (.br 40 (.tip 29) (.br 120 (.br 104 (.br 20 (.tip 34) (.br 88 (.tip 27) (.tip 8))) (.tip 56)) (.tip 57))) (.tip 11))) (.tip 10))) (.br 40 (.br 8 (.br 38 (.tip 29) (.br 22 (.br 104 (.br 36 (.tip 44) (.br 56 (.br 54 (.tip 33) (.br 55 (.tip 41) (.br 23 (.tip 50) (.tip 12)))) (.tip 16))) (.tip 58)) (.tip 10))) (.tip 47)) (.tip 15))) (.br 55 (.br 56 (.tip 41) (.br 120 (.br 24 (.br 20 (.tip 34) (.br 8 (.br 23 (.tip 40) (.br 39 (.br 37 (.tip 42) (.tip 14)) (.tip 11))) (.tip 49))) (.br 40 (.br 8 (.br 36 (.tip 35) (.tip 16)) (.tip 47)) (.tip 15))) (.tip 55))) (.tip 3))) (.br 86 (.br 54 (.br 71 (.br 56 (.tip 33) (.br 104 (.br 3 (.tip 23) (.br 22 (.br 24 (.tip 25) (.br 40 (.br 8 (.br 36 (.tip 44) (.tip 16)) (.tip 47)) (.tip 15))) (.tip 20))) (.tip 54))) (.br 55 (.br 24 (.br 23 (.br 56 (.tip 31) (.br 120 (.br 104 (.br 19 (.tip 30) (.br 39 (.br 38 (.br 20 (.tip 46) (.br 8 (.tip 48) (.tip 49))) (.tip 5)) (.tip 6))) (.tip 54)) (.tip 55))) (.br 39 (.br 37 (.br 22 (.br 56 (.tip 24) (.br 120 (.br 104 (.br 19 (.tip 30) (.br 38 (.br 2 (.br 36 (.tip 26) (.br 53 (.tip 19) (.tip 13))) (.tip 18)) (.tip 5))) (.tip 54)) (.tip 55))) (.br 38 (.br 3 (.br 120 (.br 19 (.tip 30) (.br 2 (.br 36 (.tip 26) (.br 53 (.br 104 (.tip 19) (.br 56 (.br 40 (.tip 28) (.tip 56)) (.tip 54))) (.tip 13))) (.tip 18))) (.br 56 (.br 40 (.tip 28) (.tip 57)) (.tip 55))) (.tip 20)) (.tip 10))) (.tip 14)) (.tip 11))) (.br 40 (.br 8 (.br 23 (.br 38 (.br 56 (.tip 28) (.br 120 (.br 104 (.br 36 (.tip 26) (.tip 16)) (.tip 54)) (.tip 55))) (.br 22 (.br 104 (.br 19 (.tip 51) (.tip 5)) (.tip 58)) (.tip 10))) (.br 39 (.br 37 (.br 56 (.tip 32) (.br 120 (.br 104 (.br 36 (.br 38 (.tip 26) (.br 22 (.br 19 (.tip 51) (.tip 5)) (.tip 10))) (.tip 16)) (.tip 54)) (.tip 55))) (.tip 14)) (.tip 11))) (.tip 47)) (.tip 15))) (.tip 3))) (.tip 2)) (.tip 0))) (.br 88 (.br 56 (.br 70 (.br 71 (.br 55 (.tip 37) (.br 120 (.br 53 (.tip 39) (.br 24 (.br 20 (.tip 34) (.br 40 (.br 36 (.tip 35) (.br 23 (.tip 36) (.tip 12))) (.tip 9))) (.br 40 (.br 8 (.br 37 (.tip 38) (.tip 17)) (.tip 47)) (.tip 15)))) (.tip 53))) (.br 55 (.br 24 (.br 22 (.tip 24) (.br 38 (.br 40 (.tip 28) (.br 104 (.br 19 (.tip 43) (.tip 7)) (.tip 56))) (.tip 10))) (.br 40 (.br 8 (.br 37 (.br 3 (.br 38 (.tip 28) (.br 22 (.br 104 (.br 19 (.tip 51) (.br 39 (.tip 45) (.tip 6))) (.tip 58)) (.tip 10))) (.tip 21)) (.tip 17)) (.tip 47)) (.tip 15))) (.tip 3))) (.br 86 (.br 54 (.br 55 (.br 24 (.br 22 (.tip 24) (.br 38 (.br 3 (.br 23 (.tip 31) (.br 39 (.br 40 (.tip 28) (.br 120 (.br 104 (.br 19 (.tip 30) (.tip 7)) (.tip 56)) (.tip 57))) (.tip 11))) (.tip 20)) (.tip 10))) (.br 40 (.br 8 (.br 37 (.br 3 (.br 38 (.tip 28) (.br 22 (.br 104 (.br 19 (.tip 51) (.tip 5)) (.tip 58)) (.tip 10))) (.tip 21)) (.tip 17)) (.tip 47)) (.tip 15))) (.br 71 (.br 120 (.br 103 (.br 40 (.br 39 (.tip 32) (.br 23 (.br 24 (.tip 31) (.br 8 (.br 37 (.br 3 (.tip 22) (.tip 21)) (.tip 17)) (.tip 47))) (.tip 11))) (.br 24 (.br 19 (.tip 30) (.tip 7)) (.tip 15))) (.tip 52)) (.tip 53)) (.tip 3))) (.tip 2)) (.tip 0))) (.tip 4)) (.tip 1)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z239 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(52,true),(69,true),(6,false),(87,false)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z220 4 true) w=true∧∀ l∈(Z216 false (some 35)) w,red l.1=l.2:=by
 apply certSound (Z220 4 true) (Z216 false (some 35)) Z237 [(1,true),(18,true),(52,true),(69,true),(6,false),(87,false)] Z238 _ red fixed
 decide
def Z240:Array Z212:=#[
 (true,[0,1,9,2]),
 (true,[0,1,2,10,3]),
 (true,[0,1,2,3,8,4]),
 (true,[0,1,2,3,9,4]),
 (true,[0,1,2,3,10,4]),
 (true,[1,2,3,4,10,5]),
 (true,[1,2,9,4,3,8,5]),
 (false,[1,7,2,8,3,9]),
 (false,[1,7,2,8,3,10]),
 (false,[1,7,2,9,3,10]),
 (false,[1,7,2,8,4,9]),
 (false,[1,7,2,8,4,10]),
 (false,[1,7,2,10,4,9]),
 (false,[1,9,3,10,5,8])
]
set_option maxRecDepth 32768 in
def Z241:DecisionTree:=(.br 74 (.br 72 (.tip 11) (.br 56 (.br 57 (.tip 7) (.br 73 (.br 58 (.tip 8) (.br 42 (.tip 12) (.tip 1))) (.tip 3))) (.tip 2))) (.br 90 (.br 58 (.br 56 (.tip 8) (.br 72 (.br 73 (.tip 10) (.br 57 (.br 41 (.tip 9) (.br 25 (.br 88 (.tip 13) (.tip 6)) (.tip 0))) (.tip 3))) (.tip 2))) (.tip 4)) (.tip 5)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z242 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(23,false)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z221 1 6 5 false) w=true∧∀ l∈(Z216 false none) w,red l.1=l.2:=by
 apply certSound (Z221 1 6 5 false) (Z216 false none) Z240 [(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(23,false)] Z241 _ red fixed
 decide
def Z243:Array Z212:=#[
 (true,[0,1,9,2]),
 (true,[0,1,2,10,3]),
 (true,[0,1,2,3,8,4]),
 (true,[0,1,2,3,9,4]),
 (true,[0,1,2,3,10,4]),
 (true,[0,8,3,2,10,4]),
 (true,[0,1,8,3,2,10,4]),
 (false,[0,8,1,9,3,10]),
 (false,[0,7,2,8,3,9]),
 (false,[0,7,2,8,3,10]),
 (false,[0,7,2,9,3,10]),
 (false,[0,7,2,10,3,9]),
 (false,[0,7,2,8,4,9]),
 (false,[0,7,2,8,4,10]),
 (false,[0,7,2,10,4,9])
]
set_option maxRecDepth 32768 in
def Z244:DecisionTree:=(.br 74 (.br 72 (.tip 13) (.br 56 (.br 57 (.tip 8) (.br 73 (.br 58 (.tip 9) (.br 42 (.tip 14) (.tip 1))) (.tip 3))) (.tip 2))) (.br 58 (.br 56 (.tip 9) (.br 72 (.br 73 (.tip 12) (.br 57 (.br 41 (.tip 10) (.br 25 (.br 42 (.tip 11) (.br 24 (.br 8 (.tip 7) (.tip 5)) (.tip 6))) (.tip 0))) (.tip 3))) (.tip 2))) (.tip 4)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z245 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(7,false)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z221 0 6 4 false) w=true∧∀ l∈(Z216 false none) w,red l.1=l.2:=by
 apply certSound (Z221 0 6 4 false) (Z216 false none) Z243 [(1,true),(18,true),(35,true),(52,true),(69,true),(86,true),(39,false),(40,false),(7,false)] Z244 _ red fixed
 decide
def Z246:Array Z212:=#[
 (true,[0,4,1]),
 (true,[0,5,1]),
 (true,[0,6,1]),
 (true,[0,7,1]),
 (true,[0,1,6,2]),
 (true,[0,1,2,7,3]),
 (true,[0,7,2,1,4,3]),
 (false,[6,0,4,2,5]),
 (false,[7,0,5,2,4]),
 (false,[4,1,5,2,6]),
 (false,[6,1,5,2,4]),
 (false,[6,1,7,2,4]),
 (false,[7,1,4,2,5]),
 (false,[5,2,4,3,7])
]
set_option maxRecDepth 32768 in
def Z247:DecisionTree:=(.br 39 (.br 22 (.br 21 (.tip 10) (.br 5 (.br 7 (.tip 8) (.br 23 (.tip 11) (.tip 3))) (.tip 1))) (.br 38 (.br 6 (.br 4 (.tip 7) (.br 20 (.br 23 (.tip 12) (.br 7 (.br 5 (.tip 8) (.br 21 (.tip 9) (.tip 1))) (.tip 3))) (.tip 0))) (.tip 2)) (.tip 4))) (.br 55 (.br 52 (.tip 13) (.br 22 (.br 21 (.tip 10) (.br 5 (.br 7 (.tip 8) (.br 23 (.br 20 (.tip 12) (.tip 6)) (.tip 3))) (.tip 1))) (.br 38 (.br 6 (.br 4 (.tip 7) (.br 20 (.br 23 (.tip 12) (.br 7 (.br 5 (.tip 8) (.br 21 (.tip 9) (.tip 1))) (.tip 3))) (.tip 0))) (.tip 2)) (.tip 4)))) (.tip 5)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
lemma Z248 (red:ℕ→ Bool) (fixed:∀ l∈([(1,true),(18,true),(35,true),(36,false),(37,false)]:List Z211),red l.1=l.2):
  ∃ w:Z212,(Z221 2 3 3 true) w=true∧∀ l∈(Z216 false none) w,red l.1=l.2:=by
 apply certSound (Z221 2 3 3 true) (Z216 false none) Z246 [(1,true),(18,true),(35,true),(36,false),(37,false)] Z247 _ red fixed
 decide
lemma Z249 {V:Type*} (S:Finset V) (n:ℕ) (room:n≤ S.card):
  ∃ Z:Fin n ↪ V,∀ i,Z i∈S:=by
 classical
 have he:Nonempty (Fin n ↪ ↥S):=Function.Embedding.nonempty_of_card_le (by simpa using room)
 obtain ⟨e⟩:=he
 exact ⟨e.trans (Function.Embedding.subtype _),fun i=>(e i).property⟩
lemma Z250 {V:Type*} [DecidableEq V] (S:Finset V) {l N:ℕ} (Z:Fin l ↪ V)
  (inside:∀ i,Z i∈S) (small:l≤ N) (room:N≤ S.card):
  ∃ f:Fin N ↪ V,(∀ i,f i∈S)∧∀ i:Fin l,f (i.castLE small)=Z i:=by
 classical
 let U:=Finset.univ.map Z
 have sub:U⊆S:=by intro w h; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; exact inside i
 have uc:U.card=l:=by simp [U]
 obtain ⟨B,rB⟩:=Z249 (S \ U) (N-l) (by rw [Finset.card_sdiff_of_subset sub,uc]; omega)
 let f (i:Fin N):V:=if h:i.val<l then Z ⟨i,h⟩ else B ⟨i.val-l,by have:=i.isLt; omega⟩
 have dis (i j):Z i≠B j:=fun eq=>
  (Finset.mem_sdiff.mp (rB j)).2 (eq ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
 have inj:Function.Injective f:=by
  intro i j e
  dsimp only [f] at e
  split at e <;> split at e
  ·exact Fin.ext (congrArg (fun i:Fin (l)=>i.val) (Z.injective e))
  ·exact (dis _ _ e).elim
  ·exact (dis _ _ e.symm).elim
  ·have eq:=congrArg Fin.val (B.injective e); apply Fin.ext; dsimp at eq; omega
 refine ⟨⟨f,inj⟩,?_,?_⟩
 ·intro i; change f i∈S; dsimp only [f]; split
  ·exact inside _
  ·exact (Finset.mem_sdiff.mp (rB _)).1
 ·intro i; change f (i.castLE small)=_; simp [f,i.isLt]
def Z251 {V:Type*} (G:SimpleGraph V) [DecidableRel G.Adj] (f:ℕ→ V) (e:ℕ):=
 decide (G.Adj (f (e/16)) (f (e%16)))
lemma Z252 {V:Type*} (G:SimpleGraph V) [DecidableRel G.Adj] (f:ℕ→ V) {a b:ℕ}
  (ha:a<16) (hb:b<16):
  Z251 G f (Z213 a b)=decide (G.Adj (f a) (f b)):=by
 by_cases h:a≤ b
 ·simp only [Z251,Z213,min_eq_left h,max_eq_right h]
  rw [show (16*a+b)/16=a by omega,show (16*a+b)%16=b by omega]
 ·have rev:b≤ a:=by omega
  simp only [Z251,Z213,min_eq_right rev,max_eq_left rev]
  rw [show (16*b+a)/16=b by omega,show (16*b+a)%16=a by omega]
  exact Bool.decide_congr (G.adj_comm _ _)
lemma Z253 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (S:Finset V) (n low:ℕ) (hn:n≤16) (hl:3≤ low)
  (f:ℕ→ V) (inside:∀ i<n,f i∈S) (fi:∀ i<n,∀ j<n,f i=f j→ i=j)
  (w:Z212) (ok:Z219 n low w=true)
  (good:∀ e∈Z216 true none w,Z251 G f e.1=e.2):
  ∃ L,low≤ L∧cycleOrder G (S:Set V) L:=by
 obtain ⟨conditions,all⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨nd,size⟩:=of_decide_eq_true conditions
 have small (i:Fin w.2.length):w.2.get i<n:=
  of_decide_eq_true ((List.all_eq_true.mp all) _ (List.get_mem _ _))
 let J:Fin w.2.length ↪ V:=⟨fun i=>f (w.2.get i),fun i j h=>
  (List.nodup_iff_injective_get.mp nd) (fi _ (small i) _ (small j) h)⟩
 have edge (i:Fin w.2.length):
   Z251 G f (Z213 (w.2.get i) (w.2.get (Z214 i)))=w.1:=by
  apply good (Z213 (w.2.get i) (w.2.get (Z214 i)),w.1)
  simp only [Z216,if_true,Option.some_ne_none,decide_false,
   Bool.and_false,Bool.not_false,List.filter_true,List.mem_map]
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
 have adj (i j:Fin w.2.length) (h:Z185 w.2.length 1 i j):
   decide (G.Adj (J i) (J j))=w.1∧J i≠J j:=by
  have hi:=i.isLt; have hj:=j.isLt
  have eq:Z214 i=j:=Fin.ext (by dsimp only [Z185] at h; dsimp only [Z214]; split <;> omega)
  have col:=edge i
  rw [eq,Z252 G f (by have:=small i;omega) (by have:=small j;omega)] at col
  refine ⟨col,fun e=>?_⟩
  have e':=congrArg Fin.val (J.injective e)
  dsimp only [Z185] at h; omega
 refine ⟨w.2.length,size,J,fun i=>inside _ (small i),?_⟩
 cases h:w.1
 ·right
  intro i j hij; obtain ⟨col,ne⟩:=adj i j hij
  exact ⟨ne,of_decide_eq_false (col.trans h)⟩
 ·left
  intro i j hij; exact of_decide_eq_true ((adj i j hij).1.trans h)
lemma Z254 {l:ℕ} (i:Fin l):Z185 l 1 i (Z214 i):=by
 have h:=i.isLt; dsimp only [Z185,Z214]; split <;> omega
set_option maxHeartbeats 1600000 in
lemma Z255 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (S:Finset V) (big:8≤ S.card) (l:ℕ) (hl:3≤ l) (bound:l≤5) (h:cycleOrder G (S:Set V) l):
  ∃ L,l+1≤ L∧cycleOrder G (S:Set V) L:=by
 classical
 have work (K:SimpleGraph V) (Z:Fin l ↪ V) (inside:∀ i,Z i∈S) (ch:Z186 K Z 1):
   ∃ L,l+1≤ L∧cycleOrder K (S:Set V) L:=by
  obtain ⟨F,inF,first⟩:=Z250 S Z inside (show l≤8 by omega) big
  let f (i:ℕ):=F (⟨i%8,Nat.mod_lt _ (by decide)⟩:Fin 8)
  have fS (i) (_:i<8):f i∈S:=inF _
  have fi (i) (hi:i<8) (j) (hj:j<8) (e:f i=f j):i=j:=by
   simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val (F.injective e)
  have zf (i:Fin l):f i=Z i:=by
   rw [←first i]; apply congrArg F; apply Fin.ext; simp [Nat.mod_eq_of_lt (by have:=i.isLt; omega:i.val<8)]
  let red:=Z251 K f
  have r i j (hi:i<l) (hj:j<l) (e:Z185 l 1 i j):
    red (Z213 i j)=true:=by
   rw [show red _=decide (K.Adj (f i) (f j)) from Z252 K f (by omega) (by omega)]
   apply decide_eq_true
   simpa only [zf ⟨i,hi⟩,zf ⟨j,hj⟩] using ch ⟨i,hi⟩ ⟨j,hj⟩ e
  interval_cases l
  all_goals
   first
   |obtain ⟨w,ok,c⟩:=Z227 red (by
     intro l hl; simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
     rcases hl with rfl|rfl|rfl
     all_goals first | exact r 0 1 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 1 2 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 2 0 (by decide) (by decide) (by dsimp [Z185]; omega))
    exact Z253 K S 8 4 (by decide) (by decide) f fS fi w ok c
   |obtain ⟨w,ok,c⟩:=Z230 red (by
     intro l hl; simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
     rcases hl with rfl|rfl|rfl|rfl
     all_goals first | exact r 0 1 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 1 2 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 2 3 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 3 0 (by decide) (by decide) (by dsimp [Z185]; omega))
    exact Z253 K S 8 5 (by decide) (by decide) f fS fi w ok c
   |obtain ⟨w,ok,c⟩:=Z233 red (by
     intro l hl; simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
     rcases hl with rfl|rfl|rfl|rfl|rfl
     all_goals first | exact r 0 1 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 1 2 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 2 3 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 3 4 (by decide) (by decide) (by dsimp [Z185]; omega)
                     | exact r 4 0 (by decide) (by decide) (by dsimp [Z185]; omega))
    exact Z253 K S 8 6 (by decide) (by decide) f fS fi w ok c
 obtain ⟨Z,inZ,c|c⟩:=h
 ·exact work G Z inZ c
 ·obtain ⟨L,hL,cc⟩:=work Gᶜ Z inZ c
  exact ⟨L,hL,(Z188 G _ _).mp cc⟩
lemma Z256 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (S:Finset V) (room:8≤ S.card):
  cycleOrder G (S:Set V) 6:=by
 classical
 obtain ⟨F,inF⟩:=Z249 S 6 (by omega)
 let f (i:ℕ):=F ⟨i%6,Nat.mod_lt _ (by decide)⟩
 obtain ⟨w,ok,mark⟩:=Z224 (Z251 G f) (by simp)
 have fi (i) (hi:i<6) (j) (hj:j<6) (e:f i=f j):i=j:=by
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val (F.injective e)
 obtain ⟨L,hL,c⟩:=Z253 G S 6 3 (by decide) (by decide) f (fun i _=>inF _) fi w ok mark
 have finish (d:ℕ):∀ l,6-l=d→3≤ l→ cycleOrder G (S:Set V) l→ cycleOrder G (S:Set V) 6:=by
  induction d using Nat.strong_induction_on with
  | h d ih=>
   intro l eq low cyc
   by_cases sz:6≤ l
   ·exact shortenCycle G _ 3 l (by decide) sz cyc
   obtain ⟨L,up,cc⟩:=Z255 G S room l low (by omega) cyc
   exact ih (6-L) (by omega) L rfl (by omega) cc
 exact finish (6-L) L rfl hL c
def Z257 {V:Type*} {l:ℕ} (G:SimpleGraph V) (P:Fin (l+1) ↪ V):Prop:=
 ∀ i j:Fin (l+1),i.val+1=j.val→ G.Adj (P i) (P j)
lemma Z258 {V:Type*} {G:SimpleGraph V} {S:Set V} {q r:ℕ}
  (qp:0<q) (rp:0<r) (A:Fin (q+1) ↪ V) (B:Fin (r+1) ↪ V)
  (pa:Z257 G A) (pb:Z257 G B)
  (aS:∀ i,A i∈S) (bS:∀ i,B i∈S) (h0:A 0=B 0) (hl:A (Fin.last q)=B (Fin.last r))
  (sep:∀ i j,0<j.val→ j.val<r→ A i≠B j):cycleOrder G S (q+r):=by
 let f (i:Fin (q+r)):=if h:i.val≤ q then A ⟨i.val,by omega⟩ else B ⟨q+r-i.val,by have:=i.isLt; omega⟩
 have inj:Function.Injective f:=by
  intro i j e
  have hi:=i.isLt; have hj:=j.isLt
  dsimp only [f] at e
  split at e <;> split at e
  ·exact Fin.ext (congrArg (fun i:Fin (q+1)=>i.val) (A.injective e))
  ·exact (sep _ _ (by dsimp; omega) (by dsimp; omega) e).elim
  ·exact (sep _ _ (by dsimp; omega) (by dsimp; omega) e.symm).elim
  ·have eq:=congrArg Fin.val (B.injective e); dsimp at eq; apply Fin.ext; omega
 let e:Fin (q+r) ↪ V:=⟨f,inj⟩
 refine ⟨e,?_,Or.inl ?_⟩
 ·intro i; change f i∈S; dsimp only [f]; split
  ·exact aS _
  ·exact bS _
 intro i j edge
 have hi:=i.isLt; have hj:=j.isLt
 dsimp only [Z185] at edge
 change G.Adj (f i) (f j)
 dsimp only [f]
 split <;> split
 ·rcases edge with h|h
  ·exact pa _ _ h
  ·have il:(⟨i.val,by omega⟩:Fin (q+1))=Fin.last q:=Fin.ext (by dsimp;omega)
   have j0:(⟨j.val,by omega⟩:Fin (q+1))=0:=Fin.ext (by dsimp;omega)
   rw [il,j0,hl,h0]
   exact (pb 0 (Fin.last r) (by dsimp;omega)).symm
 ·have il:(⟨i.val,by omega⟩:Fin (q+1))=Fin.last q:=Fin.ext (by dsimp;omega)
  rw [il,hl]
  exact (pb _ (Fin.last r) (by dsimp;omega)).symm
 ·have j0:(⟨j.val,by omega⟩:Fin (q+1))=0:=Fin.ext (by dsimp;omega)
  rw [j0,h0]
  exact (pb 0 _ (by dsimp;omega)).symm
 ·exact (pb _ _ (by dsimp;omega)).symm
lemma Z259 {V:Type*} {G:SimpleGraph V} {S:Set V} {n d q:ℕ}
  (Z:Fin n ↪ V) (inside:∀ i,Z i∈S) (cycle:Z186 G Z 1)
  (hd:0<d) (hn:d<n) (qh:d<q) (P:Fin (q+1) ↪ V) (path:Z257 G P)
  (pS:∀ i,P i∈S) (head:P 0=Z ⟨0,by omega⟩) (last:P (Fin.last q)=Z ⟨d,hn⟩)
  (off:∀ i j,P i=Z j→ j.val≤ d):∃ L,n<L∧cycleOrder G S L:=by
 let r:=n-d
 let b (i:Fin (r+1)):Fin n:=⟨if i.val=0 then 0 else n-i.val,by
  have:=i.isLt; dsimp only [r] at *; split <;> omega⟩
 have binj:Function.Injective b:=by
  intro i j e
  have hi:=i.isLt; have hj:=j.isLt
  have eq:=congrArg Fin.val e
  dsimp only [b,r] at *; split_ifs at eq <;> apply Fin.ext <;> omega
 let B:=(⟨b,binj⟩:Fin (r+1) ↪ Fin n).trans Z
 have rev:Z257 G B:=by
  intro i j ij
  apply (cycle (b j) (b i) ?_).symm
  have hi:=i.isLt; have hj:=j.isLt
  dsimp only [Z185,b,r] at *; split_ifs <;> omega
 refine ⟨q+r,by dsimp [r]; omega,Z258 (by omega) (by dsimp [r]; omega) P B path rev
  pS (fun i=>inside _) ?_ ?_ ?_⟩
 ·rw [head]; apply congrArg Z; apply Fin.ext; simp [B,b]
 ·rw [last]; apply congrArg Z; apply Fin.ext; dsimp [B,b,r]; split <;> omega
 ·intro i j hj h' eq
  have h:=off i (b j) eq
  dsimp only [b,r] at *; split at h <;> omega
def Z260 {n:ℕ} (a i:Fin n):Fin n:=
 ⟨if a.val+i.val<n then a.val+i.val else a.val+i.val-n,by
  have:=a.isLt; have:=i.isLt; split <;> omega⟩
lemma Z261 {n:ℕ} (a:Fin n):Function.Injective (Z260 a):=by
 intro i j e
 have ha:=a.isLt; have hi:=i.isLt; have hj:=j.isLt
 have eq:=congrArg Fin.val e; dsimp only [Z260] at eq
 split_ifs at eq <;> apply Fin.ext <;> omega
lemma Z262 {V:Type*} {n:ℕ} {G:SimpleGraph V} (Z:Fin n ↪ V)
  (cycle:Z186 G Z 1) (a:Fin n):
  Z186 G ((⟨Z260 a,Z261 a⟩:Fin n ↪ Fin n).trans Z) 1:=by
 intro i j ij
 have ha:=a.isLt; have hi:=i.isLt; have hj:=j.isLt
 apply cycle (Z260 a i) (Z260 a j)
 dsimp only [Z185,Z260] at ij ⊢; split_ifs <;> omega
lemma Z263 {V:Type*} {G:SimpleGraph V} {S:Set V} {n q:ℕ}
  (Z:Fin n ↪ V) (inside:∀ i,Z i∈S) (cycle:Z186 G Z 1)
  (a b:Fin n) (ab:a.val<b.val) (qh:b.val-a.val<q) (P:Fin (q+1) ↪ V) (path:Z257 G P)
  (pS:∀ i,P i∈S) (head:P 0=Z a) (last:P (Fin.last q)=Z b)
  (off:∀ i j,P i=Z j→ a.val≤ j.val∧j.val≤ b.val):∃ L,n<L∧cycleOrder G S L:=by
 let d:=b.val-a.val
 have ha:=a.isLt; have hb:=b.isLt
 let rot:=(⟨Z260 a,Z261 a⟩:Fin n ↪ Fin n).trans Z
 apply Z259 (d:=d) rot (fun i=>inside _) (Z262 _ cycle a)
  (by dsimp [d];omega) (by dsimp [d];omega) qh P path pS
 ·rw [head]; apply congrArg Z; apply Fin.ext; dsimp [rot,Z260]; split <;> omega
 ·rw [last]; apply congrArg Z; apply Fin.ext; dsimp [rot,Z260,d]; split <;> omega
 ·intro i j eq
  have h:=off i (Z260 a j) eq
  have hj:=j.isLt
  dsimp only [Z260,d] at h ⊢; split at h <;> omega
lemma Z264 {V:Type*} {G:SimpleGraph V} {S:Set V} {n:ℕ}
  (Z:Fin n ↪ V) (inside:∀ i,Z i∈S) (cycle:Z186 G Z 1) (a b:Fin n) (ab:a.val < b.val)
  (P:List V) (long:b.val-a.val+2≤ P.length) (nd:P.Nodup) (ch:P.IsChain G.Adj)
  (sub:∀ v∈P,v∈S) (head:P.head?=some (Z a)) (last:P.getLast?=some (Z b))
  (off:∀ j,Z j∈P→ a.val≤ j.val∧j.val≤ b.val):∃ L,n < L∧cycleOrder G S L:=by
 let q:=P.length-1
 have len:q+1=P.length:=by dsimp [q]; omega
 let A:Fin (q+1) ↪ V:=⟨fun i=>P.get (Fin.cast len i),fun i j e=>
  Fin.ext (congrArg (fun v:Fin P.length=>v.val) (List.nodup_iff_injective_get.mp nd e))⟩
 have pa:Z257 G A:=by
  intro i j ij
  have jj:j.val < P.length:=by have h:=j.isLt; omega
  have h:=List.isChain_iff_getElem.mp ch i.val (by omega)
  change G.Adj (P.get ⟨i.val,by omega⟩) (P.get ⟨j.val,jj⟩)
  simpa only [List.get_eq_getElem,ij] using h
 apply Z263 Z inside cycle a b ab (show b.val-a.val < q by dsimp [q];omega) A pa
  (fun i=>sub _ (List.get_mem _ _))
 ·change P[0]'(by omega)=Z a
  simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega:0 < P.length),Option.some.injEq] using head
 ·change P[q]'(by omega)=Z b
  simpa only [q,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega:P.length-1 < P.length),Option.some.injEq] using last
 ·intro i j e
  exact off j (e ▸ List.get_mem P (Fin.cast len i))
lemma Z265 {V:Type*} (G:SimpleGraph V) [DecidableRel G.Adj] (f:ℕ→ V)
  (w:Z212) (bridge:Option ℕ) (good:∀ l∈Z216 false bridge w,Z251 G f l.1=l.2)
  {a b:ℕ} (ha:a < 16) (hb:b < 16) (e:Z213 a b∈Z215 w.2)
  (real:w.1=false∨some (Z213 a b)≠bridge):
  decide (G.Adj (f a) (f b))=w.1:=by
 rw [←Z252 G f ha hb]
 apply good (Z213 a b,w.1)
 dsimp only [Z216,if_false]
 apply List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨e,?_⟩,rfl⟩
 rcases real with h|h <;> simp [h]
lemma Z266 {V:Type*} (G:SimpleGraph V) [DecidableRel G.Adj] (f:ℕ→ V)
  (w:Z212) (bound:∀ a∈w.2,a < 16) (nd:(w.2.map f).Nodup)
  (good:∀ l∈Z216 false none w,Z251 G f l.1=l.2):
  (w.2.map f).IsChain (if w.1 then G.Adj else Gᶜ.Adj):=by
 apply List.isChain_iff_getElem.mpr
 intro i hi
 have h:i+1 < w.2.length:=by simpa using hi
 let j:Fin (w.2.length-1):=⟨i,by omega⟩
 have e:Z213 w.2[i] w.2[i+1]∈Z215 w.2:=List.mem_ofFn.mpr ⟨j,rfl⟩
 have col:=Z265 G f w none good (bound _ (List.getElem_mem ..)) (bound _ (List.getElem_mem ..)) e (Or.inr (by simp))
 simp only [List.getElem_map]
 cases eq:w.1
 ·simp only [Bool.false_eq_true,if_false]
  refine ⟨?_,of_decide_eq_false (col.trans eq)⟩
  intro same
  have eq:=List.nodup_iff_injective_get.mp nd (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩)
   (by simpa using same)
  have h:=congrArg Fin.val eq; dsimp at h; omega
 ·simp only [if_true]
  exact of_decide_eq_true (col.trans eq)
lemma Z267 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (S:Finset V) {N:ℕ} (Z:Fin N ↪ V) (inside:∀ i,Z i∈S) (cycle:Z186 G Z 1)
  (maximal:∀ l,cycleOrder G (S:Set V) l→ l≤ N)
  (start k:ℕ) (endLt:start+k < N) (bound:k+5≤16) (f:ℕ→ V) (fS:∀ i < k+5,f i∈S)
  (fi:∀ i < k+5,∀ j < k+5,f i=f j→ i=j)
  (order:∀ i,∀ h:i≤ k,f i=Z ⟨start+i,by omega⟩)
  (outside:∀ i,k < i→ i < k+5→∀ j,f i≠Z j)
  (w:Z212) (red:w.1=true) (all:∀ i∈w.2,i < k+5) (nd:w.2.Nodup)
  (i j:ℕ) (ij:i < j) (jk:j≤ k) (h:w.2.head?=some i) (l:w.2.getLast?=some j)
  (len:j-i+2≤ w.2.length) (locality:∀ y∈w.2,i≤ y∧y≤ j∨k < y)
  (good:∀ l∈Z216 false none w,Z251 G f l.1=l.2):False:=by
 let P:=w.2.map f
 have simple:P.Nodup:=nd.map_on (fun a ha b hb=>fi a (all _ ha) b (all _ hb))
 have path:=Z266 G f w (fun a ha=>lt_of_lt_of_le (all a ha) bound) simple good
 simp only [red,if_true] at path
 let a:Fin N:=⟨start+i,by omega⟩
 let b:Fin N:=⟨start+j,by omega⟩
 obtain ⟨L,greater,hL⟩:=Z264 Z inside cycle a b (by dsimp [a,b];omega) P
   (by dsimp only [P,a,b]; rw [List.length_map]; omega) simple path
   (fun v hv=>by obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact fS x (all x hx))
   (by simp [P,h,a,order i (by omega)]) (by simp [P,l,b,order j jk]) (by
    intro u hu
    obtain ⟨x,hx,eq⟩:=List.mem_map.mp hu
    rcases locality x hx with hl|beyond
    ·rw [order x (by omega)] at eq
     have e:=congrArg Fin.val (Z.injective eq)
     dsimp [a,b] at *; omega
    ·exact (outside x beyond (all x hx) u eq).elim)
 exact (not_lt_of_ge (maximal L hL)) greater
def Z268 {V:Type*} (B:SimpleGraph V) (C:ℕ→ V) (D:Finset V) (L s:ℕ)
  (U:ℕ→ V) (p:ℕ→ℕ):Prop:=
 (∀ i < s,U i∈D)∧(∀ i < s,∀ j < s,U i=U j→ i=j)∧p 0=1∧
 (∀ i,i+1 < s→ i+1≤ p i∧p i≤2*i+1∧p i+3≤ L)∧
 (∀ i,i+2 < s→ p i < p (i+1)∧p (i+1)≤ p i+2)∧
 ∀ i,i+1 < s→ B.Adj (U i) (C (p i))∧B.Adj (U (i+1)) (C (p i))
def Z269 {V:Type*} (B:SimpleGraph V) (C:ℕ→ V) (D:Finset V) (L s:ℕ):Prop:=
 ∃ U p,Z268 B C D L s U p
def Z270 {V:Type*} {L:ℕ} (Z:Fin L ↪ V) (pos:0 < L) (i:ℕ):V:=Z ⟨i%L,Nat.mod_lt _ pos⟩
set_option maxHeartbeats 1600000 in
lemma Z271 {V:Type*} [DecidableEq V] (D:Finset V) (s:ℕ) (hs:2≤ s) (room:s+2≤ D.card)
  (U:ℕ→ V) (inside:∀ i < s,U i∈D) (inj:∀ i < s,∀ j < s,U i=U j→ i=j):
  ∃ E:ℕ→ V,E 0=U (s-2)∧E 1=U (s-1)∧(∀ i < 4,E i∈D)∧
   (∀ i < 4,∀ j < 4,E i=E j→ i=j)∧∀ i < 4,∀ j < s-2,E i≠U j:=by
 classical
 let F:Fin s ↪ V:=⟨fun i=>U i,fun i j h=>Fin.ext (inj _ i.isLt _ j.isLt h)⟩
 let used:=Finset.univ.map F
 have sub:used⊆D:=by
  intro v h; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; exact inside _ i.isLt
 have card:used.card=s:=by simp [used]
 obtain ⟨X,hX⟩:=Z249 (D \ used) 2 (by rw [Finset.card_sdiff_of_subset sub,card]; omega)
 have fresh (i:Fin 2) (j:ℕ) (hj:j < s):X i≠U j:=fun h=>
  (Finset.mem_sdiff.mp (hX i)).2 (h ▸ Finset.mem_map.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩)
 let E (i:ℕ):=if i=0 then U (s-2) else if i=1 then U (s-1) else if i=2 then X 0 else X 1
 refine ⟨E,by simp [E],by simp [E],?_,?_,?_⟩
 ·intro i hi; dsimp only [E]; split <;> try split <;> try split
  all_goals first | exact inside _ (by omega) | exact (Finset.mem_sdiff.mp (hX _)).1
 ·intro i hi j hj eq
  have diff:U (s-2)≠U (s-1):=fun h=>by have:=inj _ (by omega) _ (by omega) h; omega
  have xx:X 0≠X 1:=fun h=>(by decide:(0:Fin 2)≠1) (X.injective h)
  interval_cases i <;> interval_cases j
  all_goals first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim | exact (xx eq).elim | exact (xx eq.symm).elim
                  | exact (fresh 0 (s-2) (by omega) eq).elim | exact (fresh 0 (s-1) (by omega) eq).elim
                  | exact (fresh 1 (s-2) (by omega) eq).elim | exact (fresh 1 (s-1) (by omega) eq).elim
                  | exact (fresh 0 (s-2) (by omega) eq.symm).elim | exact (fresh 0 (s-1) (by omega) eq.symm).elim
                  | exact (fresh 1 (s-2) (by omega) eq.symm).elim | exact (fresh 1 (s-1) (by omega) eq.symm).elim
 ·intro i hi j hj e; dsimp only [E] at e
  split at e
  ·have:=inj _ (by omega) _ (by omega) e; omega
  split at e
  ·have:=inj _ (by omega) _ (by omega) e; omega
  split at e <;> exact fresh _ _ (by omega) e
set_option maxHeartbeats 1600000 in
lemma Z272 {V:Type*} {B:SimpleGraph V} {C:ℕ→ V} {D:Finset V} {L s:ℕ}
  {U:ℕ→ V} {p:ℕ→ℕ} (old:Z268 B C D L s U p) (hs:3≤ s)
  (a b c:V) (ad:a∈D) (bd:b∈D) (cd:c∈D) (ab:a≠b) (bc:b≠c) (ac:a≠c)
  (fresh:∀ i < s-2,U i≠a∧U i≠b∧U i≠c)
  (x y:ℕ) (hx:p (s-3) < x) (xgap:x≤ p (s-3)+2) (hy:x < y) (ygap:y≤ x+2) (limit:y+3≤ L)
  (ea:B.Adj a (C (p (s-3)))) (ax:B.Adj a (C x)) (bx:B.Adj b (C x))
  (by':B.Adj b (C y)) (cy:B.Adj c (C y)):Z269 B C D L (s+1):=by
 obtain ⟨inside,inj,first,pos,steps,edges⟩:=old
 let U' (i:ℕ):=if i < s-2 then U i else if i=s-2 then a else if i=s-1 then b else c
 let p' (i:ℕ):=if i < s-2 then p i else if i=s-2 then x else y
 have pre (i) (h:i < s-2):U' i=U i:=by simp [U',h]
 have pp (i) (h:i < s-2):p' i=p i:=by simp [p',h]
 have ra:U' (s-2)=a:=by simp [U']
 have rb:U' (s-1)=b:=by dsimp only [U']; split_ifs <;> first | rfl | omega
 have rc:U' s=c:=by dsimp only [U']; split_ifs <;> first | rfl | omega
 have x':p' (s-2)=x:=by simp [p']
 have y':p' (s-1)=y:=by dsimp only [p']; split_ifs <;> first | rfl | omega
 have hp:=pos (s-3) (by omega)
 refine ⟨U',p',?_,?_,?_,?_,?_,?_⟩
 ·intro i hi
  by_cases small:i < s-2
  ·rw [pre _ small]; exact inside _ (by omega)
  rcases (show i=s-2∨i=s-1∨i=s by omega) with ie|ie|ie <;> subst i <;> simp only [ra,rb,rc] <;> assumption
 ·intro i hi j hj e
  by_cases im:i < s-2
  ·rw [pre _ im] at e
   by_cases jm:j < s-2
   ·rw [pre _ jm] at e; exact inj _ (by omega) _ (by omega) e
   obtain ⟨fa,fb,fc⟩:=fresh i im
   rcases (show j=s-2∨j=s-1∨j=s by omega) with rfl|rfl|rfl <;> simp only [ra,rb,rc] at e <;> contradiction
  by_cases jm:j < s-2
  ·rw [pre _ jm] at e; obtain ⟨fa,fb,fc⟩:=fresh j jm
   rcases (show i=s-2∨i=s-1∨i=s by omega) with ie|ie|ie <;> subst i <;> simp only [ra,rb,rc] at e <;> first | exact (fa e.symm).elim | exact (fb e.symm).elim | exact (fc e.symm).elim
  rcases (show i=s-2∨i=s-1∨i=s by omega) with ie|ie|ie <;> subst i <;>
   rcases (show j=s-2∨j=s-1∨j=s by omega) with rfl|rfl|rfl <;> first | rfl | simp only [ra,rb,rc] at e; first | contradiction | exact (ab e.symm).elim | exact (bc e.symm).elim | exact (ac e.symm).elim
 ·rw [pp 0 (by omega),first]
 ·intro i hi
  by_cases small:i < s-2
  ·rw [pp _ small]; exact pos i (by omega)
  rcases (show i=s-2∨i=s-1 by omega) with rfl|rfl
  ·rw [x']; omega
  ·rw [y']; omega
 ·intro i hi
  by_cases small:i+1 < s-2
  ·rw [pp i (by omega),pp (i+1) small]; exact steps _ (by omega)
  rcases (show i=s-3∨i=s-2 by omega) with rfl|rfl
  ·rw [pp _ (by omega),show s-3+1=s-2 by omega,x']; exact ⟨hx,xgap⟩
  ·rw [x',show s-2+1=s-1 by omega,y']; exact ⟨hy,ygap⟩
 ·intro i hi
  by_cases small:i+1 < s-2
  ·rw [pre i (by omega),pp i (by omega),pre (i+1) small]; exact edges _ (by omega)
  rcases (show i=s-3∨i=s-2∨i=s-1 by omega) with rfl|rfl|rfl
  ·rw [pre _ (by omega),pp _ (by omega),show s-3+1=s-2 by omega,ra]
   exact ⟨(edges (s-3) (by omega)).1,ea⟩
  ·rw [ra,x',show s-2+1=s-1 by omega,rb]; exact ⟨ax,bx⟩
  ·rw [rb,y',show s-1+1=s by omega,rc]; exact ⟨by',cy⟩
set_option maxHeartbeats 1600000 in
lemma Z273 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (S:Finset V) {N:ℕ} (Z:Fin N ↪ V) (inside:∀ i,Z i∈S) (cy:Z186 G Z 1)
  (mx:∀ l,cycleOrder G (S:Set V) l→ l≤ N)
  (start h last bd:ℕ) (cap:start+last < N) (size:last+5≤16) (f:ℕ→ V)
  (fS:∀ i < last+5,f i∈S) (fi:∀ i < last+5,∀ j < last+5,f i=f j→ i=j)
  (ord:∀ i,∀ h:i≤ last,f i=Z ⟨start+i,by omega⟩)
  (ex:∀ i,last < i→ i < last+5→∀ j,f i≠Z j)
  (cert:∃ w:Z212,Z221 h last bd false w=true∧
   ∀ e∈Z216 false none w,Z251 G f e.1=e.2):
  ∃ u x v y w:ℕ,last < u∧u < last+5∧last < v∧v < last+5∧last < w∧w < last+5∧
   u≠v∧u≠w∧v≠w∧h < x∧x≤ h+2∧x < y∧y≤ x+2∧y≤ bd∧
   Gᶜ.Adj (f u) (f h)∧Gᶜ.Adj (f u) (f x)∧Gᶜ.Adj (f v) (f x)∧
   Gᶜ.Adj (f v) (f y)∧Gᶜ.Adj (f w) (f y):=by
 classical
 obtain ⟨⟨red,P⟩,shape,good⟩:=cert
 cases red with
 | true=>
  cases hd:P.head? with
  | none=>simp [Z221,hd] at shape
  | some i=>
   cases tl:P.getLast? with
   | none=>simp [Z221,hd,tl] at shape
   | some j=>
    simp [Z221,hd,tl] at shape
    apply False.elim
    apply Z267 G S Z inside cy mx start last cap size f fS fi ord ex (true,P) rfl
     shape.1.2 shape.1.1 i j shape.2.1.1 shape.2.1.2.1 hd tl _ shape.2.2 good
    change j-i+2≤ P.length
    have less:=shape.2.1.1
    have len:=shape.2.1.2.2
    omega
 | false=>
  obtain ⟨a,u,x,v,y,w,rfl⟩:∃ a u x v y w,P=[a,u,x,v,y,w]:=by
   rcases P with _|⟨a,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨u,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨x,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨v,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨y,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨w,P⟩
   ·simp [Z221] at shape
   cases P with
   | nil=>exact ⟨a,u,x,v,y,w,rfl⟩
   | cons a xs=>simp [Z221] at shape
  have nd:[a,u,x,v,y,w].Nodup:=(of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1))
  have bounded (z) (mem:z∈[a,u,x,v,y,w]):z < last+5:=
   of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2 z mem)
  have ch:=Z266 G f (false,[a,u,x,v,y,w]) (fun z mem=>lt_of_lt_of_le (bounded z mem) size)
   (nd.map_on (fun z hz w hw=>fi _ (bounded _ hz) _ (bounded _ hw))) good
  simp [Z221] at shape
  simp only [List.map_cons,List.map_nil,List.isChain_cons_cons,List.isChain_singleton,and_true,Bool.false_eq_true,if_false] at ch
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,and_true,List.nodup_nil] at nd
  refine ⟨u,x,v,y,w,?_,bounded _ (by simp),?_,bounded _ (by simp),?_,bounded _ (by simp),?_⟩ <;> try tauto
  rcases ch with ⟨c0,c1,c2,c3,c4⟩
  have eq:a=h:=by tauto
  subst a
  have c0':=c0.symm; have c2':=c2.symm; have c4':=c4.symm
  tauto
lemma Z274 {V:Type*} [DecidableEq V] {N:ℕ} (Z:Fin N ↪ V)
  (S:Finset V) (inside:∀ i,Z i∈S) (start last:ℕ) (cap:start+last < N)
  (E:ℕ→ V) (es:∀ i < 4,E i∈S) (ei:∀ i < 4,∀ j < 4,E i=E j→ i=j)
  (dis:∀ i < 4,∀ j,E i≠Z j):
  ∃ f:ℕ→ V,(∀ i,∀ hi:i≤ last,f i=Z ⟨start+i,by omega⟩)∧
   (∀ i,last < i→ i < last+5→ f i=E (i-last-1))∧(∀ i < last+5,f i∈S)∧
   (∀ i < last+5,∀ j < last+5,f i=f j→ i=j)∧∀ i,last < i→ i < last+5→∀ j,f i≠Z j:=by
 let f (i:ℕ):=if h:i≤ last then Z ⟨start+i,by omega⟩ else E (i-last-1)
 refine ⟨f,fun i hi=>by simp [f,hi],fun i hi _=>by simp [f,show ¬i≤ last by omega],?_,?_,?_⟩
 ·intro i hi; dsimp only [f]; split
  ·exact inside _
  ·exact es _ (by omega)
 ·intro i hi j hj eq; dsimp only [f] at eq; split at eq <;> split at eq
  ·have e:=congrArg Fin.val (Z.injective eq); dsimp at e; omega
  ·exact (dis _ (by omega) _ eq.symm).elim
  ·exact (dis _ (by omega) _ eq).elim
  ·have e:=ei _ (by omega) _ (by omega) eq; omega
 ·intro i hi h j; simpa [f,show ¬i≤ last by omega] using dis (i-last-1) (by omega) j
set_option maxHeartbeats 1600000 in
lemma Z275 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  {N k s:ℕ} (hn:2*k-2≤ N) (sk:s < k-1) (hs:3≤ s)
  (S D:Finset V) (Z:Fin N ↪ V) (zS:∀ i,Z i∈S) (cy:Z186 G Z 1)
  (mx:∀ l,cycleOrder G (S:Set V) l→ l≤ N)
  (dS:D⊆S) (dis:∀ x∈D,∀ j,x≠Z j) (count:k≤ D.card)
  (alt:Z269 Gᶜ (Z270 Z (by omega)) D N s):
  Z269 Gᶜ (Z270 Z (by omega)) D N (s+1):=by
 classical
 obtain ⟨U,p,old⟩:=alt
 obtain ⟨inU,ui,p0,pos,step,edge⟩:=old
 let t:=p (s-2)
 let a:=p (s-3)
 have ap:=pos (s-3) (by omega)
 have tp:=pos (s-2) (by omega)
 have gap:=step (s-3) (by omega)
 have succ:s-3+1=s-2:=by omega
 have succ':s-2+1=s-1:=by omega
 rw [succ] at gap
 change a < t∧t≤ a+2 at gap
 change _≤ a∧a≤_∧a+3≤ N at ap
 change _≤ t∧t≤_∧t+3≤ N at tp
 let st:=t-2
 have endLt:st+6 < N:=by dsimp [st]; omega
 obtain ⟨E,e0,e1,eD,ei,fresh⟩:=Z271 D s (by omega) (by omega) U inU ui
 obtain ⟨f,ord,outer,fS,fi,off⟩:=Z274 Z S zS st 6 endLt E (fun i hi=>dS (eD i hi))
  ei (fun i hi=>dis _ (eD i hi))
 let C:=Z270 Z (show 0 < N by omega)
 have cpt (i) (h:i≤6):f i=C (st+i):=by
  rw [ord i h]; dsimp [C,Z270]; congr 2; simp [Nat.mod_eq_of_lt (by omega:st+i < N)]
 have rr (i:ℕ) (hi:i < 6):Z251 G f (Z213 i (i+1))=true:=by
  rw [Z252 G f (by omega) (by omega),ord i (by omega),ord (i+1) (by omega)]
  exact decide_eq_true (cy _ _ (Or.inl (by dsimp;omega)))
 have ea:=(edge (s-3) (by omega)).2
 rw [succ] at ea
 have tb:=edge (s-2) (by omega)
 rw [succ'] at tb
 have rows7:f 7=U (s-2):=(outer 7 (by decide) (by decide)).trans e0
 have rows8:f 8=U (s-1):=(outer 8 (by decide) (by decide)).trans e1
 have atT:f 2=C t:=by rw [cpt 2 (by decide)]; congr 1; dsimp [st];omega
 have blue (i j) (hi:i < 16) (hj:j < 16) (adj:Gᶜ.Adj (f i) (f j)):
   Z251 G f (Z213 i j)=false:=by
  rw [Z252 G f hi hj]; exact decide_eq_false adj.2
 have uT:=blue 2 7 (by decide) (by decide) (by rw [atT,rows7];exact tb.1.symm)
 have vT:=blue 2 8 (by decide) (by decide) (by rw [atT,rows8];exact tb.2.symm)
 have run (h bd:ℕ) (bd6:bd≤6) (hh:st+h=a) (hBd:st+bd+3≤ N)
   (cert:∃ w:Z212,Z221 h 6 bd false w=true∧
    ∀ e∈Z216 false none w,Z251 G f e.1=e.2):
   Z269 Gᶜ C D N (s+1):=by
  obtain ⟨u,x,v,y,w,lu,us,lv,vs,lw,ws,uv,uw,vw,hx,xh,xy,yx,yb,b0,b1,b2,b3,b4⟩:=
   Z273 G S Z zS cy mx st h 6 bd endLt (by decide) f fS fi ord off cert
  have hu:=outer u lu us; have hv:=outer v lv vs; have hw:=outer w lw ws
  have x6:x≤6:=by omega
  have y6:y≤6:=by omega
  have h6:h≤6:=by omega
  rw [cpt h h6,hh] at b0
  rw [cpt x x6] at b1 b2
  rw [cpt y y6] at b3 b4
  apply Z272 (U:=U) (p:=p) ⟨inU,ui,p0,pos,step,edge⟩ hs (f u) (f v) (f w)
   (hu.symm ▸ eD _ (by omega)) (hv.symm ▸ eD _ (by omega)) (hw.symm ▸ eD _ (by omega))
   (fun e=>uv (fi _ us _ vs e)) (fun e=>vw (fi _ vs _ ws e)) (fun e=>uw (fi _ us _ ws e)) _
   (st+x) (st+y) (by dsimp [a] at hh;omega) (by dsimp [a] at hh;omega) (by omega) (by omega) (by omega) b0 b1 b2 b3 b4
  intro i hi; rw [hu,hv,hw]
  exact ⟨Ne.symm (fresh _ (by omega) _ hi),Ne.symm (fresh _ (by omega) _ hi),Ne.symm (fresh _ (by omega) _ hi)⟩
 by_cases one:t=a+1
 ·have h1:st+1=a:=by dsimp [st];omega
  have ba:=blue 1 7 (by decide) (by decide) (by rw [cpt 1 (by decide),h1,rows7];exact ea.symm)
  apply run 1 5 (by decide) h1 (by dsimp [st];omega)
  apply Z242
  intro e mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact rr 0 (by decide) | exact rr 1 (by decide) | exact rr 2 (by decide)
                  | exact rr 3 (by decide) | exact rr 4 (by decide) | exact rr 5 (by decide) | exact ba | exact uT | exact vT
 ·have h0:st+0=a:=by dsimp [st];omega
  have ba:=blue 0 7 (by decide) (by decide) (by rw [cpt 0 (by decide),h0,rows7];exact ea.symm)
  apply run 0 4 (by decide) h0 (by dsimp [st];omega)
  apply Z245
  intro e mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact rr 0 (by decide) | exact rr 1 (by decide) | exact rr 2 (by decide)
                  | exact rr 3 (by decide) | exact rr 4 (by decide) | exact rr 5 (by decide) | exact ba | exact uT | exact vT
set_option maxHeartbeats 1600000 in
lemma Z276 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (S:Finset V) {N:ℕ} (Z:Fin N ↪ V) (inside:∀ i,Z i∈S) (cy:Z186 G Z 1)
  (mx:∀ l,cycleOrder G (S:Set V) l→ l≤ N) (st:ℕ) (cap:st+3 < N)
  (f:ℕ→ V) (fS:∀ i < 8,f i∈S) (fi:∀ i < 8,∀ j < 8,f i=f j→ i=j)
  (ord:∀ i,∀ h:i≤3,f i=Z ⟨st+i,by omega⟩)
  (ex:∀ i,3 < i→ i < 8→∀ j,f i≠Z j)
  (cert:∃ w:Z212,Z221 2 3 3 true w=true∧
   ∀ e∈Z216 false none w,Z251 G f e.1=e.2):
  ∃ u x v y w:ℕ,3 < u∧u < 8∧3 < v∧v < 8∧3 < w∧w < 8∧
   u≠v∧u≠w∧v≠w∧x < y∧y≤ x+2∧y≤3∧
   Gᶜ.Adj (f u) (f x)∧Gᶜ.Adj (f v) (f x)∧Gᶜ.Adj (f v) (f y)∧Gᶜ.Adj (f w) (f y):=by
 classical
 obtain ⟨⟨red,P⟩,shape,good⟩:=cert
 cases red with
 | true=>
  cases hd:P.head? with
  | none=>simp [Z221,hd] at shape
  | some i=>
   cases tl:P.getLast? with
   | none=>simp [Z221,hd,tl] at shape
   | some j=>
    simp [Z221,hd,tl] at shape
    apply False.elim
    apply Z267 G S Z inside cy mx st 3 cap (by decide) f fS fi ord ex (true,P) rfl
     shape.1.2 shape.1.1 i j shape.2.1.1 shape.2.1.2.1 hd tl _ shape.2.2 good
    change j-i+2≤ P.length
    have less:=shape.2.1.1
    have len:=shape.2.1.2.2
    omega
 | false=>
  obtain ⟨u,x,v,y,w,rfl⟩:∃ u x v y w,P=[u,x,v,y,w]:=by
   rcases P with _|⟨u,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨x,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨v,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨y,P⟩
   ·simp [Z221] at shape
   rcases P with _|⟨w,P⟩
   ·simp [Z221] at shape
   cases P with
   | nil=>exact ⟨u,x,v,y,w,rfl⟩
   | cons a xs=>simp [Z221] at shape
  have nd:[u,x,v,y,w].Nodup:=of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1)
  have bounded (z) (mem:z∈[u,x,v,y,w]):z < 8:=
   of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2 z mem)
  have ch:=Z266 G f (false,[u,x,v,y,w]) (fun z mem=>lt_trans (bounded z mem) (by decide:8 < 16))
   (nd.map_on (fun z hz w hw=>fi _ (bounded _ hz) _ (bounded _ hw))) good
  simp [Z221] at shape
  simp only [List.map_cons,List.map_nil,List.isChain_cons_cons,List.isChain_singleton,and_true,Bool.false_eq_true,if_false] at ch
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,and_true,List.nodup_nil] at nd
  rcases ch with ⟨c0,c1,c2,c3⟩
  have c1':=c1.symm; have c3':=c3.symm
  refine ⟨u,x,v,y,w,?_,bounded _ (by simp),?_,bounded _ (by simp),?_,bounded _ (by simp),?_⟩ <;> tauto
set_option maxHeartbeats 1600000 in
lemma Z277 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  {N:ℕ} (hn:6≤ N) (S D:Finset V) (Z:Fin N ↪ V) (zS:∀ i,Z i∈S) (cy:Z186 G Z 1)
  (mx:∀ l,cycleOrder G (S:Set V) l→ l≤ N)
  (dS:D⊆S) (dis:∀ x∈D,∀ j,x≠Z j) (count:4≤ D.card):
  ∃ Z':Fin N ↪ V,(∀ i,Z' i∈S)∧(∀ x∈D,∀ j,x≠Z' j)∧Z186 G Z' 1∧
   Z269 Gᶜ (Z270 Z' (by omega)) D N 3:=by
 classical
 let col (b:Bool):Fin N:=⟨if b then 3 else 2,by split <;> omega⟩
 have hit (x) (xd:x∈D):∃ b,Gᶜ.Adj x (Z (col b)):=by
  by_contra! none
  have red (b:Bool):G.Adj x (Z (col b)):=by
   by_contra h; exact none b ⟨dis _ xd _,h⟩
  let i:=col false
  let j:=col true
  obtain ⟨L,big,mono⟩:=Z264 Z zS cy i j (by change 2 < 3; decide)
   [Z i,x,Z j] (by change 3-2+2≤3; decide) (by simp [dis x xd,Ne.symm (dis x xd i),show Z i≠Z j from fun e=>
    (by decide:(2:ℕ)≠3) (congrArg Fin.val (Z.injective e))]) (by simpa [i,j] using And.intro (red false).symm (red true))
   (by intro v h; simp at h;rcases h with rfl|rfl|rfl <;> first | exact zS _ | exact dS xd)
   rfl rfl (by intro u h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
               rcases h with e|e|e
               ·have eq:=congrArg Fin.val (Z.injective e); dsimp [i,j,col] at *;omega
               ·exact (dis x xd u e.symm).elim
               ·have eq:=congrArg Fin.val (Z.injective e); dsimp [i,j,col] at *;omega)
  exact (not_lt_of_ge (mx L mono)) big
 obtain ⟨X,inX⟩:=Z249 D 3 (by omega)
 have seed (i j:Fin 3) (ij:i≠j) (b:Bool) (a0:Gᶜ.Adj (X i) (Z (col b))) (a1:Gᶜ.Adj (X j) (Z (col b))):
   ∃ st u v,st≤1∧u∈D∧v∈D∧u≠v∧Gᶜ.Adj u (Z270 Z (by omega) (st+2))∧Gᶜ.Adj v (Z270 Z (by omega) (st+2)):=by
  cases b
  ·refine ⟨0,X i,X j,by decide,inX i,inX j,fun e=>ij (X.injective e),?_,?_⟩ <;> simpa [Z270,col,Nat.mod_eq_of_lt (by omega:2 < N)] using (by first | exact a0 | exact a1)
  ·refine ⟨1,X i,X j,by decide,inX i,inX j,fun e=>ij (X.injective e),?_,?_⟩ <;> simpa [Z270,col,Nat.mod_eq_of_lt (by omega:3 < N)] using (by first | exact a0 | exact a1)
 have starts:=Z71 (G:=Gᶜ) (X 0) (X 1) (X 2) (fun b=>Z (col b))
  (hit _ (inX 0)) (hit _ (inX 1)) (hit _ (inX 2))
 obtain ⟨st,u,v,st1,ud,vd,uv,ub,vb⟩:=starts.elim
  (fun ⟨b,e,e'⟩=>seed 0 1 (by decide) b e e')
  (fun alt=>alt.elim (fun ⟨b,e,e'⟩=>seed 0 2 (by decide) b e e') (fun ⟨b,e,e'⟩=>seed 1 2 (by decide) b e e'))
 let U (i:ℕ):=if i=0 then u else v
 obtain ⟨E,e0,e1,eD,ei,_⟩:=Z271 D 2 (by decide) count U
  (by intro i hi; dsimp [U];split <;> assumption)
  (by intro i hi j hj e; interval_cases i <;> interval_cases j <;> first | rfl | exact (uv e).elim | exact (uv e.symm).elim)
 obtain ⟨f,ord,outer,fS,fi,off⟩:=Z274 Z S zS st 3 (by omega) E (fun i hi=>dS (eD i hi))
  ei (fun i hi=>dis _ (eD i hi))
 have rr (i:ℕ) (hi:i < 3):Z251 G f (Z213 i (i+1))=true:=by
  rw [Z252 G f (by omega) (by omega),ord i (by omega),ord (i+1) (by omega)]
  exact decide_eq_true (cy _ _ (Or.inl (by dsimp;omega)))
 have ef4:f 4=u:=(outer 4 (by decide) (by decide)).trans e0
 have ef5:f 5=v:=(outer 5 (by decide) (by decide)).trans e1
 have b4:Z251 G f (Z213 2 4)=false:=by
  rw [Z252 G f (by decide) (by decide),ord 2 (by decide),ef4]; apply decide_eq_false; simpa [Z270,Nat.mod_eq_of_lt (by omega:st+2 < N)] using ub.symm.2
 have b5:Z251 G f (Z213 2 5)=false:=by
  rw [Z252 G f (by decide) (by decide),ord 2 (by decide),ef5]; apply decide_eq_false; simpa [Z270,Nat.mod_eq_of_lt (by omega:st+2 < N)] using vb.symm.2
 have cert:=Z248 (Z251 G f) (by
  intro e mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals first | exact rr 0 (by decide) | exact rr 1 (by decide) | exact rr 2 (by decide) | exact b4 | exact b5)
 obtain ⟨a,x,b,y,c,la,ha,lb,hb,lc,hc,ab,ac,bc,xy,yg,y3,ax,bx,by',cy'⟩:=Z276
  G S Z zS cy mx st (by omega) f fS fi ord off cert
 let origin:Fin N:=⟨if st+x=0 then N-1 else st+x-1,by split <;> omega⟩
 let Z':=(⟨Z260 origin,Z261 origin⟩:Fin N ↪ Fin N).trans Z
 let C:=Z270 Z' (by omega:0 < N)
 have points (i:ℕ) (lo:x≤ i) (hi:i≤ y):C (1+i-x)=f i:=by
  rw [ord i (by omega)]
  apply congrArg Z; apply Fin.ext
  change (Z260 origin ⟨(1+i-x)%N,Nat.mod_lt _ (by omega)⟩).val=st+i
  dsimp only [Z260,origin]
  have md:(1+i-x)%N=1+i-x:=Nat.mod_eq_of_lt (by omega)
  split_ifs <;> omega
 have cx:C 1=f x:=by simpa using points x le_rfl xy.le
 have yy:=points y xy.le le_rfl
 let U' (i:ℕ):=if i=0 then f a else if i=1 then f b else f c
 let p (i:ℕ):=if i=0 then 1 else 1+y-x
 refine ⟨Z',fun i=>zS _,fun w wd j=>dis w wd _,Z262 Z cy origin,U',p,?_,?_,by simp [p],?_,?_,?_⟩
 ·have ins (q) (l:3 < q) (h:q < 8):f q∈D:=by rw [outer q l h];exact eD _ (by omega)
  intro i hi; interval_cases i <;> simp [U',ins a la ha,ins b lb hb,ins c lc hc]
 ·have dab:f a≠f b:=fun e=>ab (fi _ ha _ hb e)
  have dac:f a≠f c:=fun e=>ac (fi _ ha _ hc e)
  have dbc:f b≠f c:=fun e=>bc (fi _ hb _ hc e)
  intro i hi j hj e; interval_cases i <;> interval_cases j <;> first | rfl | exact (dab e).elim | exact (dac e).elim | exact (dbc e).elim | exact (dab e.symm).elim | exact (dac e.symm).elim | exact (dbc e.symm).elim
 ·intro i hi; have:i≤1:=by omega
  interval_cases i <;> simp [p] <;> omega
 ·intro i hi; have:i=0:=by omega
  subst i; simp [p];omega
 ·intro i hi; have:i≤1:=by omega
  interval_cases i
  ·change Gᶜ.Adj (f a) (C 1)∧Gᶜ.Adj (f b) (C 1)
   rw [cx]; exact ⟨ax,bx⟩
  ·change Gᶜ.Adj (f b) (C (1+y-x))∧Gᶜ.Adj (f c) (C (1+y-x))
   rw [yy]; exact ⟨by',cy'⟩
lemma Z278 {s:ℕ} (p:ℕ→ℕ) (step:∀ i,i+2 < s→ p i < p (i+1)):
  ∀ j,j+1 < s→∀ i,i < j→ p i < p j:=by
 intro j; induction j with
 | zero=>omega
 | succ j ih=>
  intro small i ij
  have h:=step j (by omega)
  by_cases eq:i=j
  ·simpa [eq] using h
  ·exact (ih (by omega) i (by omega)).trans h
set_option maxHeartbeats 1600000 in
lemma Z279 {V:Type*} {B:SimpleGraph V} {S D:Finset V} {L s:ℕ}
  (C:ℕ→ V) (hs:3≤ s) (cS:∀ i < L,C i∈S) (ci:∀ i < L,∀ j < L,C i=C j→ i=j)
  (dS:D⊆S) (dis:∀ x∈D,∀ i < L,x≠C i) {U:ℕ→ V} {p:ℕ→ℕ}
  (alt:Z268 B C D L s U p):
  ∃ P:Fin (2*(s-2)+1) ↪ V,Z257 B P∧(∀ i,P i∈S)∧P 0=C 1∧
   P (Fin.last (2*(s-2)))=C (p (s-2))∧
   ∀ i,(∃ j,j+1 < s∧P i=C (p j))∨(∃ j,0 < j∧j < s-1∧P i=U j):=by
 obtain ⟨ud,ui,first,pos,steps,edges⟩:=alt
 have inc:=Z278 p (fun i hi=>(steps i hi).1)
 have pi (i j:ℕ) (hi:i+1 < s) (hj:j+1 < s) (eq:p i=p j):i=j:=by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  ·exact (ne_of_lt (inc j hj i h)) eq
  ·exact (ne_of_gt (inc i hi j h)) eq
 let N:=2*(s-2)
 let f (i:Fin (N+1)):=if i.val%2=0 then C (p (i.val/2)) else U (i.val/2+1)
 have ib (i:Fin (N+1)):i.val/2+1 < s:=by have hh:=i.isLt; dsimp only [N] at hh;omega
 have cb (i:Fin (N+1)):p (i.val/2) < L:=by have h:=pos _ (ib i);omega
 have inj:Function.Injective f:=by
  intro i j e
  dsimp only [f] at e
  split at e <;> split at e
  ·have h:=pi _ _ (ib i) (ib j) (ci _ (cb i) _ (cb j) e)
   apply Fin.ext;omega
  ·exact (dis _ (ud _ (ib j)) _ (cb i) e.symm).elim
  ·exact (dis _ (ud _ (ib i)) _ (cb j) e).elim
  ·have h:=ui _ (ib i) _ (ib j) e; apply Fin.ext;omega
 let P:Fin (N+1) ↪ V:=⟨f,inj⟩
 refine ⟨P,?_,?_,?_,?_,?_⟩
 ·intro i j ij; change B.Adj (f i) (f j)
  dsimp only [f]
  split <;> split
  ·omega
  ·have h:=(edges (i.val/2) (ib i)).2.symm
   simpa only [show j.val/2=i.val/2 by omega] using h
  ·have h:=(edges (j.val/2) (ib j)).1
   simpa only [show i.val/2+1=j.val/2 by omega] using h
  ·omega
 ·intro i; change f i∈S; dsimp only [f]; split
  ·exact cS _ (cb i)
  ·exact dS (ud _ (ib i))
 ·change f 0=C 1; simp [f,first]
 ·change f (Fin.last N)=C (p (s-2)); simp [f,N]
 ·intro i; change (∃ j,j+1 < s∧f i=C (p j))∨∃ j,0 < j∧j < s-1∧f i=U j
  dsimp only [f]; split
  ·exact Or.inl ⟨_,ib i,rfl⟩
  ·exact Or.inr ⟨i.val/2+1,by omega,by have:=i.isLt; try dsimp only [N] at *;omega,rfl⟩
set_option maxHeartbeats 1600000 in
lemma Z280 {V:Type*} {G:SimpleGraph V} {S:Set V} {q r j:ℕ}
  (jq:j < q) (rp:0 < r) (P:Fin (q+1) ↪ V) (T:Fin (r+1) ↪ V)
  (tp:Z257 G T) (line:∀ a b:Fin (q+1),a.val+1=b.val→ a.val≠j→ G.Adj (P a) (P b))
  (head:T 0=P ⟨j,by omega⟩) (last:T (Fin.last r)=P ⟨j+1,by omega⟩)
  (ps:∀ i,P i∈S) (ts:∀ i,T i∈S) (dis:∀ i a,0 < a.val→ a.val < r→ P i≠T a):
  ∃ X:Fin (q+r-1+1) ↪ V,Z257 G X∧(∀ i,X i∈S)∧X 0=P 0∧
   X (Fin.last (q+r-1))=P (Fin.last q)∧
   ∀ i,(∃ a,X i=P a)∨∃ a,0 < a.val∧a.val < r∧X i=T a:=by
 let N:=q+r-1
 let f (i:Fin (N+1)):=
  if a:i.val≤ j then P ⟨i.val,by omega⟩
  else if b:i.val < j+r then T ⟨i.val-j,by omega⟩
  else P ⟨i.val+1-r,by have:=i.isLt; try dsimp only [N] at *;omega⟩
 have inj:Function.Injective f:=by
  intro i k e
  have hi:=i.isLt; have hk:=k.isLt
  dsimp only [N] at hi hk
  dsimp only [f] at e
  split at e <;> (try split at e) <;> (try split at e) <;> (try split at e)
  all_goals first
   | exact (dis _ _ (by dsimp;omega) (by dsimp;omega) e).elim
   | exact (dis _ _ (by dsimp;omega) (by dsimp;omega) e.symm).elim
   | have h:=congrArg Fin.val (P.injective e); try dsimp at h; apply Fin.ext;omega
   | have h:=congrArg Fin.val (T.injective e); try dsimp at h; apply Fin.ext;omega
 let X:Fin (N+1) ↪ V:=⟨f,inj⟩
 refine ⟨X,?_,?_,?_,?_,?_⟩
 ·intro i k ik; change G.Adj (f i) (f k)
  have hi:=i.isLt; have hk:=k.isLt; try dsimp only [N] at *
  dsimp only [f]
  split
  next ij=>
   split
   next kj=>exact line _ _ ik (by dsimp;omega)
   next kj=>
    split
    next kr=>
     have ii:(⟨i.val,by omega⟩:Fin (q+1))=⟨j,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [ii,←head]; exact tp 0 _ (by dsimp;omega)
    next kr=>
     have ii:(⟨i.val,by omega⟩:Fin (q+1))=⟨j,by omega⟩:=Fin.ext (by dsimp;omega)
     have kk:(⟨k.val+1-r,by omega⟩:Fin (q+1))=⟨j+1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [ii,kk,←head,←last]; exact tp 0 (Fin.last r) (by dsimp;omega)
  next ij=>
   split
   next ir=>
    split
    next kj=>omega
    next kj=>
     split
     next kr=>exact tp _ _ (by dsimp;omega)
     next kr=>
      have kk:(⟨k.val+1-r,by omega⟩:Fin (q+1))=⟨j+1,by omega⟩:=Fin.ext (by dsimp;omega)
      rw [kk,←last]; exact tp _ (Fin.last r) (by dsimp;omega)
   next ir=>
    split
    next kj=>omega
    next kj=>
     split
     next kr=>omega
     next kr=>exact line _ _ (by dsimp;omega) (by dsimp;omega)
 ·intro i; change f i∈S; dsimp only [f];split <;> try split
  all_goals first | exact ps _ | exact ts _
 ·change f 0=P 0; simp [f]
 ·change f (Fin.last N)=P (Fin.last q)
  dsimp only [f,Fin.val_last,N];split
  next=>omega
  next=>
   split
   next=>omega
   next=>apply congrArg P;apply Fin.ext;dsimp;omega
 ·intro i; change (∃ a,f i=P a)∨(∃ a,0 < a.val∧a.val < r∧f i=T a)
  dsimp only [f]; split
  next=>exact Or.inl ⟨_,rfl⟩
  next=>
   split
   next=>exact Or.inr ⟨_,by dsimp;omega,by dsimp;omega,rfl⟩
   next=>exact Or.inl ⟨_,rfl⟩
lemma Z281 {a b:ℕ} (ha:a < 16) (hb:b < 16)
  (e:Z213 a b=Z213 2 3):a=2∧b=3∨a=3∧b=2:=by
 by_cases h:a≤ b
 ·simp [Z213,min_eq_left h,max_eq_right h] at e;omega
 ·have rev:b≤ a:=by omega
  simp [Z213,min_eq_right rev,max_eq_left rev] at e;omega
lemma Z282 {V:Type*} {G:SimpleGraph V} {r:ℕ} (T:Fin (r+1) ↪ V)
  (line:Z257 G T):Z257 G ((Fin.revPerm:Equiv.Perm (Fin (r+1))).toEmbedding.trans T):=by
 intro i j ij
 apply (line j.rev i.rev ?_).symm
 have hi:=i.isLt; have hj:=j.isLt
 simp only [Fin.val_rev];omega
def Z283 (p:List ℕ) (pos:0 < p.length) (i:Fin (p.length-1+1)):ℕ:=
 p.get ⟨i.val,by have h:=i.isLt;omega⟩
lemma Z284 (p:List ℕ) (pos:0 < p.length) (i j:Fin (p.length-1+1))
  (ij:i.val+1=j.val):Z213 (Z283 p pos i) (Z283 p pos j)∈Z215 p:=by
 let v:Fin (p.length-1):=⟨i.val,by have h:=j.isLt;omega⟩
 refine List.mem_ofFn.mpr ⟨v,?_⟩
 dsimp only [v,Z283,List.get_eq_getElem]
 simp only [ij]
lemma Z285 (p:List ℕ) (pos:0 < p.length)
  (hit:Z213 2 3∈Z215 p):
  ∃ j:ℕ,∃ h:j < p.length-1,
   Z213 (Z283 p pos ⟨j,by omega⟩)
    (Z283 p pos ⟨j+1,by omega⟩)=Z213 2 3:=by
 obtain ⟨j,eq⟩:=List.mem_ofFn.mp hit
 exact ⟨j.val,j.isLt,eq⟩
set_option maxHeartbeats 1600000 in
lemma Z286 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (f:ℕ→ V) (M:ℕ) (small:M≤16) (fi:∀ i < M,∀ j < M,f i=f j→ i=j) (p:List ℕ)
  (nd:p.Nodup) (mem:∀ i∈p,i < M) (a b:ℕ) (ha:p.head?=some a) (hb:p.getLast?=some b)
  (hit:Z213 2 3∈Z215 p)
  (good:∀ e∈Z216 false (some (Z213 2 3)) (true,p),Z251 G f e.1=e.2)
  (r:ℕ) (rp:0 < r) (T:Fin (r+1) ↪ V) (line:Z257 G T)
  (th:T 0=f 2) (tl:T (Fin.last r)=f 3)
  (off:∀ i < M,∀ j,0 < j.val→ j.val < r→ f i≠T j):
  ∃ q:ℕ,q=p.length-1+r-1∧∃ X:Fin (q+1) ↪ V,Z257 G X∧X 0=f a∧X (Fin.last q)=f b∧
   ∀ i,(∃ z < M,X i=f z)∨(∃ j,0 < j.val∧j.val < r∧X i=T j):=by
 classical
 have pos:0 < p.length:=by cases p <;> simp_all
 let q:=p.length-1
 let atI:=Z283 p pos
 have bounded (i:Fin (q+1)):atI i < M:=mem _ (List.get_mem _ _)
 have ainj:Function.Injective atI:=fun i j e=>Fin.ext (congrArg (fun z:Fin p.length=>z.val) (List.nodup_iff_injective_get.mp nd e))
 let P:Fin (q+1) ↪ V:=⟨fun i=>f (atI i),fun i j e=>ainj (fi _ (bounded i) _ (bounded j) e)⟩
 have first:atI 0=a:=by
  change p[0]'pos=a
  simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem pos,Option.some.injEq] using ha
 have last:atI (Fin.last q)=b:=by
  change p[p.length-1]'(by omega)=b
  simpa only [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega:p.length-1 < p.length),Option.some.injEq] using hb
 obtain ⟨j,jq,edge⟩:=Z285 p pos hit
 change j < q at jq
 let i0:Fin (q+1):=⟨j,by omega⟩
 let i1:Fin (q+1):=⟨j+1,by omega⟩
 change Z213 (atI i0) (atI i1)=_ at edge
 have dirs:=Z281 (by have:=bounded i0;omega) (by have:=bounded i1;omega) edge
 have rest (i k:Fin (q+1)) (ik:i.val+1=k.val) (ne:i.val≠j):G.Adj (P i) (P k):=by
  have different:Z213 (atI i) (atI k)≠Z213 2 3:=by
   intro same
   have dirs':=Z281 (by have:=bounded i;omega) (by have:=bounded k;omega) same
   rcases dirs with ⟨e0,e1⟩|⟨e0,e1⟩ <;> rcases dirs' with ⟨ie,ke⟩|⟨ie,ke⟩
   all_goals first
    | exact ne (congrArg Fin.val (ainj (ie.trans e0.symm)))
    |have i':=congrArg Fin.val (ainj (ie.trans e1.symm))
     have k':=congrArg Fin.val (ainj (ke.trans e0.symm))
     dsimp [i0,i1] at i' k';omega
  exact of_decide_eq_true (Z265 G f (true,p) (some (Z213 2 3)) good
   (by have:=bounded i;omega) (by have:=bounded k;omega) (Z284 p pos i k ik) (Or.inr (fun eq=>different (Option.some.inj eq))))
 let H:Set V:={v | (∃ z < M,v=f z)∨∃ j:Fin (r+1),0 < j.val∧j.val < r∧v=T j}
 have ps (i):P i∈H:=Or.inl ⟨atI i,bounded i,rfl⟩
 have done (T':Fin (r+1) ↪ V) (line':Z257 G T') (h:T' 0=P i0) (l:T' (Fin.last r)=P i1)
   (sub:∀ i,T' i∈H) (dis:∀ i u,0 < u.val→ u.val < r→ P i≠T' u):
   ∃ X:Fin (q+r-1+1) ↪ V,Z257 G X∧X 0=f a∧X (Fin.last (q+r-1))=f b∧∀ i,X i∈H:=by
  obtain ⟨X,path,ins,head,last',_⟩:=Z280 jq rp P T' line' rest h l ps sub dis
  exact ⟨X,path,head.trans (congrArg f first),last'.trans (congrArg f last),ins⟩
 have tS (j:Fin (r+1)):T j∈H:=by
  by_cases h:j.val=0
  ·have eq:j=0:=Fin.ext h
   rw [eq,th]; exact Or.inl ⟨2,by rcases dirs with ⟨a,_⟩|⟨_,a⟩ <;> first | simpa [a] using bounded i0 | simpa [a] using bounded i1,rfl⟩
  by_cases l:j.val=r
  ·have eq:j=Fin.last r:=Fin.ext l
   rw [eq,tl]; exact Or.inl ⟨3,by rcases dirs with ⟨_,a⟩|⟨a,_⟩ <;> first | simpa [a] using bounded i0 | simpa [a] using bounded i1,rfl⟩
  ·exact Or.inr ⟨j,by omega,by have:=j.isLt;omega,rfl⟩
 refine ⟨q+r-1,rfl,?_⟩
 rcases dirs with ⟨e0,e1⟩|⟨e0,e1⟩
 ·exact done T line (th.trans (congrArg f e0).symm) (tl.trans (congrArg f e1).symm)
   tS (fun i u hu hl=>off _ (bounded i) u hu hl)
 ·let T':=(Fin.revPerm:Equiv.Perm (Fin (r+1))).toEmbedding.trans T
  refine done T' (Z282 T line) ?_ ?_ ?_ ?_
  ·change T (Fin.rev 0)=_; rw [Fin.rev_zero,tl];exact (congrArg f e0).symm
  ·change T (Fin.last r).rev=_; rw [Fin.rev_last,th];exact (congrArg f e1).symm
  ·exact fun i=>tS _
  ·intro i u hu hl
   have u0:0 < u.val:=hu
   have ur:u.val < r:=hl
   exact off _ (bounded i) u.rev (by change 0 < r+1-(u.val+1);omega) (by change r+1-(u.val+1) < r;omega)
lemma Z287 {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (f:ℕ→ V) (M:ℕ) (small:M≤16) (fi:∀ i < M,∀ j < M,f i=f j→ i=j) (p:List ℕ)
  (nd:p.Nodup) (mem:∀ i∈p,i < M) (a b:ℕ) (ha:p.head?=some a) (hb:p.getLast?=some b)
  (color:Bool) (bridge:Option ℕ) (real:color=false∨bridge=none)
  (good:∀ e∈Z216 false bridge (color,p),Z251 G f e.1=e.2):
  ∃ Y:Fin (p.length-1+1) ↪ V,Z257 (if color then G else Gᶜ) Y∧Y 0=f a∧
   Y (Fin.last (p.length-1))=f b∧∀ i,∃ z < M,Y i=f z:=by
 have pos:0 < p.length:=by cases p <;> simp_all
 let atI:=Z283 p pos
 have bounded (i):atI i < M:=mem _ (List.get_mem _ _)
 have ainj:Function.Injective atI:=fun i j e=>Fin.ext (congrArg (fun z:Fin p.length=>z.val) (List.nodup_iff_injective_get.mp nd e))
 let Y:Fin (p.length-1+1) ↪ V:=⟨fun i=>f (atI i),fun i j e=>ainj (fi _ (bounded i) _ (bounded j) e)⟩
 refine ⟨Y,?_,?_,?_,fun i=>⟨_,bounded i,rfl⟩⟩
 ·intro i j ij
  have col:=Z265 G f (color,p) bridge good (lt_of_lt_of_le (bounded i) small) (lt_of_lt_of_le (bounded j) small)
   (Z284 p pos i j ij) (real.imp_right (fun h=>by simp [h]))
  cases h:color
  ·refine ⟨fun eq=>?_,of_decide_eq_false (col.trans h)⟩
   have e:=congrArg Fin.val (Y.injective eq);omega
  ·change G.Adj (f (atI i)) (f (atI j))
   exact of_decide_eq_true (col.trans h)
 ·apply congrArg f;change p[0]'pos=a
  simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem pos,Option.some.injEq] using ha
 ·apply congrArg f
  change p[p.length-1]'(by omega)=b
  simpa only [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega:p.length-1 < p.length),Option.some.injEq] using hb
def Z288 (N t m i:ℕ):=
 if i=0 then 1 else if i=1 then 0 else if i=2 then N-1 else t+(m+1-i)
set_option maxHeartbeats 1600000 in
lemma closeAlternating {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
  {N k s:ℕ} (hn:2*k-2≤ N) (small:N < 2*k) (smax:s=k-1) (hs:3≤ s)
  (S D:Finset V) (Z:Fin N ↪ V) (zS:∀ i,Z i∈S) (cy:Z186 G Z 1)
  (mx:∀ l,cycleOrder G (S:Set V) l→ l≤ N)
  (dS:D⊆S) (dis:∀ x∈D,∀ j,x≠Z j) (count:k≤ D.card)
  (alt:Z269 Gᶜ (Z270 Z (by omega)) D N s):False:=by
 classical
 let C:=Z270 Z (by omega:0 < N)
 obtain ⟨U,p,old⟩:=alt
 obtain ⟨ud,ui,p0,pos,steps,edge⟩:=old
 let t:=p (s-2)
 have tp:=pos (s-2) (by omega)
 change s-2+1≤ t∧t≤2*(s-2)+1∧t+3≤ N at tp
 have t2:2≤ t:=by omega
 have cmap (i) (h:i < N):C i=Z ⟨i,h⟩:=by dsimp [C,Z270];apply congrArg Z;apply Fin.ext;simp [Nat.mod_eq_of_lt h]
 have cS (i) (h:i < N):C i∈S:=by rw [cmap i h];exact zS _
 have ci (i) (hi:i < N) (j) (hj:j < N) (e:C i=C j):i=j:=by
  rw [cmap i hi,cmap j hj] at e;exact congrArg Fin.val (Z.injective e)
 have sep (x) (xd:x∈D) (i) (h:i < N):x≠C i:=by rw [cmap i h]; exact dis x xd _
 have red (i j) (hi:i < N) (hj:j < N) (step:i+1=j∨i+1=j+N∨j+1=i∨j+1=i+N):G.Adj (C i) (C j):=by
  rw [cmap i hi,cmap j hj]
  rcases step with a|a|a|a
  ·exact cy _ _ (Or.inl a)
  ·exact cy _ _ (Or.inr a)
  ·exact (cy _ _ (Or.inl a)).symm
  ·exact (cy _ _ (Or.inr a)).symm
 let F:Fin s ↪ V:=⟨fun i=>U i,fun i j e=>Fin.ext (ui _ i.isLt _ j.isLt e)⟩
 let used:=Finset.univ.map F
 have sub:used⊆D:=by intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; exact ud i i.isLt
 have usedc:used.card=s:=by simp [used]
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(D \ used).card by rw [Finset.card_sdiff_of_subset sub,usedc];omega)
 obtain ⟨zd,zout⟩:=Finset.mem_sdiff.mp hz
 have zU (i) (h:i < s):z≠U i:=fun e=>zout (e ▸ Finset.mem_map.mpr ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩)
 have inc:=Z278 p (fun i hi=>(steps i hi).1)
 have cols (i) (h:i+1 < s):1≤ p i∧p i≤ t:=by
  have bounds:=pos i h
  by_cases eq:i=s-2
  ·subst i;omega
  ·have less:=inc (s-2) (by omega) i (by omega);dsimp [t];omega
 obtain ⟨B,blueCore,bS,bh,bl,pool⟩:=Z279 C hs cS ci dS sep ⟨ud,ui,p0,pos,steps,edge⟩
 let A:Fin (t-1+1) ↪ V:=⟨fun i=>C (i.val+1),fun i j e=>Fin.ext (by
  have hi:=i.isLt; have hj:=j.isLt;have eq:=ci _ (by omega) _ (by omega) e;omega)⟩
 have redCore:Z257 G A:=by
  intro i j ij; have hi:=i.isLt;have hj:=j.isLt
  apply red _ _ (by omega) (by omega);omega
 have aS (i:Fin (t-1+1)):A i∈S:=cS _ (by have h:=i.isLt;omega)
 have ah:A 0=C 1:=rfl
 have al:A (Fin.last (t-1))=C t:=by change C (t-1+1)=C t;congr 1;omega
 let m:=if N=t+3 then 3 else 4
 have regime:(m=3∧N=t+3)∨(m=4∧t+4≤ N):=by dsimp [m];split <;> omega
 have m3:3≤ m:=by omega
 have m4:m≤4:=by omega
 let atC:=Z288 N t m
 have cBound (i) (hi:i≤ m+1):atC i < N:=by dsimp [atC,Z288];split_ifs <;> omega
 have cInject (i) (hi:i≤ m+1) (j) (hj:j≤ m+1) (eq:atC i=atC j):i=j:=by
  dsimp only [atC,Z288] at eq; split_ifs at eq <;> omega
 have cGap (i) (hi:i≤ m+1):atC i=1∨atC i=0∨t≤ atC i:=by
  dsimp only [atC,Z288];split_ifs <;> omega
 let E (i:ℕ):=if i=0 then U 0 else if i=1 then U (s-1) else z
 have ed (i):E i∈D:=by
  dsimp only [E]
  split
  ·exact ud 0 (by omega)
  ·split
   ·exact ud (s-1) (by omega)
   ·exact zd
 have ei (i) (hi:i < 3) (j) (hj:j < 3) (eq:E i=E j):i=j:=by
  dsimp only [E] at eq;split_ifs at eq
  all_goals first | omega | have h:=ui _ (by omega) _ (by omega) eq;omega
                  | exact (zU _ (by omega) eq).elim | exact (zU _ (by omega) eq.symm).elim
 let f (i:ℕ):=if i≤ m+1 then C (atC i) else E (i-(m+2))
 have fcol (i) (hi:i≤ m+1):f i=C (atC i):=by simp [f,hi]
 have fex (i) (hi:m+1 < i):f i=E (i-(m+2)):=by simp [f,show ¬i≤ m+1 by omega]
 have fS (i) (h:i < m+5):f i∈S:=by
  by_cases cp:i≤ m+1
  ·rw [fcol i cp];exact cS _ (cBound i cp)
  ·rw [fex i (by omega)];exact dS (ed _)
 have fi (i) (hi:i < m+5) (j) (hj:j < m+5) (eq:f i=f j):i=j:=by
  dsimp only [f] at eq;split at eq <;> split at eq
  ·exact cInject i (by omega) j (by omega) (ci _ (cBound i (by omega)) _ (cBound j (by omega)) eq)
  ·exact (sep _ (ed _) _ (cBound i (by omega)) eq.symm).elim
  ·exact (sep _ (ed _) _ (cBound j (by omega)) eq).elim
  ·have h:=ei _ (by omega) _ (by omega) eq;omega
 have f0:f 0=C 1:=by simp [f,atC,Z288]
 have fB:f (m+1)=C t:=by rw [fcol _ (by omega)];congr 1;dsimp [atC,Z288];split_ifs <;> omega
 have leftE:f (m+2)=U 0:=by rw [fex _ (by omega)];simp [E]
 have rightE:f (m+3)=U (s-1):=by rw [fex _ (by omega),show m+3-(m+2)=1 by omega];rfl
 have fOff (i) (hi:i < m+5) (j) (jh:1 < j) (jt:j < t):f i≠C j:=by
  by_cases cp:i≤ m+1
  ·rw [fcol _ cp];intro eq
   have e:=ci _ (cBound i cp) _ (by omega) eq; have gap:=cGap i cp;omega
  ·rw [fex _ (by omega)];exact sep _ (ed _) _ (by omega)
 have blueOff (i) (hi:i < m+5) (j:Fin (2*(s-2)+1)) (jh:0 < j.val) (jt:j.val < 2*(s-2)):
   f i≠B j:=by
  intro eq
  have nh:B j≠C 1:=fun h=>by have e:=congrArg Fin.val (B.injective (h.trans bh.symm));dsimp at e;omega
  have nb:B j≠C t:=fun h=>by have e:=congrArg Fin.val (B.injective (h.trans bl.symm));dsimp [t] at e;omega
  rcases pool j with ⟨l,lh,where'⟩|⟨l,lp,lh,where'⟩
  ·have lr:=cols l lh
   have lo:1 < p l:=by by_contra h;exact nh (where'.trans (congrArg C (by omega)))
   have up:p l < t:=by by_contra h;exact nb (where'.trans (congrArg C (by omega)))
   exact fOff _ hi _ lo up (eq.trans where')
  ·by_cases cp:i≤ m+1
   ·rw [fcol _ cp] at eq
    exact sep _ (ud _ (by omega)) _ (cBound i cp) (eq.trans where').symm
   rw [fex _ (by omega)] at eq
   have e:=eq.trans where'
   dsimp only [E] at e;split at e
   ·have h:=ui _ (by omega) _ (by omega) e;omega
   split at e
   ·have h:=ui _ (by omega) _ (by omega) e;omega
   ·exact zU l (by omega) e
 have conn (i) (hi:i≤ m) (actual:i≠2∨m=3):G.Adj (f i) (f (i+1)):=by
  rw [fcol _ (by omega),fcol _ (by omega)]
  apply red _ _ (cBound _ (by omega)) (cBound _ (by omega))
  have ub:i≤4:=by omega
  rcases regime with ⟨mval,mh⟩|⟨mval,mh⟩ <;> interval_cases i <;>
   simp [atC,Z288,mval] <;> omega
 have rr (i) (hi:i≤ m) (h:i≠2∨m=3):Z251 G f (Z213 i (i+1))=true:=by
  rw [Z252 G f (by omega) (by omega)];exact decide_eq_true (conn i hi h)
 have left:Z251 G f (Z213 0 (m+2))=false:=by
  rw [Z252 G f (by decide) (by omega),f0,leftE]
  have e:=(edge 0 (by omega)).1.symm.2
  simpa only [p0] using decide_eq_false e
 have right:Z251 G f (Z213 (m+1) (m+3))=false:=by
  rw [Z252 G f (by omega) (by omega),fB,rightE]
  have e:=(edge (s-2) (by omega)).2.symm.2
  rw [show s-2+1=s-1 by omega] at e
  exact decide_eq_false e
 let stretch:=decide (m=4)
 let bridge:=if stretch then some (Z213 2 3) else none
 have cert:∃ w:Z212,Z220 m stretch w=true∧
   ∀ l∈Z216 false bridge w,Z251 G f l.1=l.2:=by
  rcases regime with ⟨m',h⟩|⟨m',h⟩
  ·simp only [m',stretch,bridge] at left right ⊢
   apply Z236
   intro e mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
   all_goals first | exact rr 0 (by omega) (by omega) | exact rr 1 (by omega) (by omega)
                   | exact rr 2 (by omega) (by omega) | exact rr 3 (by omega) (by omega) | exact left | exact right
  ·simp only [m',stretch,bridge] at left right ⊢
   apply Z239
   intro e mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
   all_goals first | exact rr 0 (by omega) (by omega) | exact rr 1 (by omega) (by omega)
                   | exact rr 3 (by omega) (by omega) | exact rr 4 (by omega) (by omega) | exact left | exact right
 obtain ⟨⟨col,P⟩,ok,good⟩:=cert
 have specs:P.Nodup∧P.head?=some 0∧P.getLast?=some (m+1):=
  of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
 have bound (i) (hi:i∈P):i < m+5:=of_decide_eq_true
  (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 _ hi)
 obtain ⟨nd,ph,pl⟩:=specs
 have finishRed (q:ℕ) (len:N < q+(t-1)) (Y:Fin (q+1) ↪ V) (path:Z257 G Y)
   (yy:∀ i,Y i∈S) (h:Y 0=f 0) (l:Y (Fin.last q)=f (m+1))
   (apart:∀ i j,1 < j→ j < t→ Y i≠C j):False:=by
  have mon:=Z258 (by omega:0 < q) (by omega:0 < t-1) Y A path redCore yy aS
   ((h.trans f0).trans ah.symm) ((l.trans fB).trans al.symm) (fun i j j0 j1=>apart i (j.val+1) (by omega) (by omega))
  exact (not_lt_of_ge (mx _ mon)) len
 cases col with
 | false=>
  obtain ⟨Y,path,h,l,inY⟩:=Z287 G f (m+5) (by omega) fi P nd bound 0 (m+1) ph pl
   false bridge (Or.inl rfl) good
  have ln:P.length=7∨m=3∧P.length=6:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have len:N < P.length-1+2*(s-2):=by omega
  have mon:=Z258 (by omega:0 < P.length-1) (by omega:0 < 2*(s-2)) Y B path blueCore
   (fun i=>by obtain ⟨z,hz,e⟩:=inY i;rw [e];exact fS z hz) bS
   ((h.trans f0).trans bh.symm) ((l.trans fB).trans bl.symm) (by
    intro i j j0 j1;obtain ⟨z,hz,e⟩:=inY i;rw [e];exact blueOff z hz j j0 j1)
  exact (not_lt_of_ge (mx _ ((Z188 G _ _).mp mon))) len
 | true=>
  obtain ⟨lg,virt⟩:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have lg:m+3≤ P.length:=of_decide_eq_true lg
  rcases regime with ⟨m',real⟩|⟨m',stretched⟩
  ·have br:bridge=none:=by simp [bridge,stretch,m']
   obtain ⟨Y,path,h,l,inY⟩:=Z287 G f (m+5) (by omega) fi P nd bound 0 (m+1) ph pl
    true bridge (Or.inr br) good
   refine finishRed _ (by omega) Y path ?_ h l ?_
   ·intro i;obtain ⟨v,hv,e⟩:=inY i;rw [e];exact fS v hv
   ·intro i j lo up; obtain ⟨v,hv,e⟩:=inY i;rw [e];exact fOff v hv j lo up
  ·have br:bridge=some (Z213 2 3):=by simp [bridge,stretch,m']
   rw [br] at good
   have found:Z213 2 3∈Z215 P:=by simpa [stretch,m'] using virt
   let r:=N-t-3
   have rp:0 < r:=by dsimp [r];omega
   let T:Fin (r+1) ↪ V:=⟨fun i=>C (N-1-i.val),fun i j e=>Fin.ext (by
    have hi:=i.isLt;have hj:=j.isLt
    have e:=ci _ (by omega) _ (by omega) e
    dsimp only [r] at *;omega)⟩
   have path:Z257 G T:=by
    intro i j ij;have hi:=i.isLt;have hj:=j.isLt
    apply red _ _ (by omega) (by omega);dsimp only [r] at *;omega
   have head:T 0=f 2:=by rw [fcol _ (by omega)];change C (N-1-0)=C (N-1); rfl
   have tail:T (Fin.last r)=f 3:=by
    rw [fcol _ (by omega)];change C (N-1-r)=C (atC 3);congr 1
    simp [atC,Z288,m',r];omega
   have off (i) (hi:i < m+5) (j:Fin (r+1)) (j0:0 < j.val) (j1:j.val < r):f i≠T j:=by
    by_cases cp:i≤ m+1
    ·rw [fcol _ cp];intro eq
     have e:=ci _ (cBound i cp) _ (by omega) eq
     dsimp only [atC,Z288,r] at *;split_ifs at e <;> omega
    ·rw [fex _ (by omega)];exact sep _ (ed _) _ (by omega)
   obtain ⟨q,qLen,Y,yp,y0,yL,inY⟩:=Z286 G f (m+5) (by omega) fi P nd bound 0 (m+1) ph pl found good r rp T path head tail off
   refine finishRed q (by dsimp only [r] at *;omega) Y yp ?_ y0 yL ?_
   ·intro i;rcases inY i with ⟨v,hv,e⟩|⟨j,j0,j1,e⟩
    ·rw [e];exact fS v hv
    ·rw [e];exact cS (N-1-j.val) (by omega)
   ·intro i j lo up;rcases inY i with ⟨v,hv,e⟩|⟨v,v0,v1,e⟩
    ·rw [e];exact fOff v hv j lo up
    ·rw [e];intro eq;have ci':=ci _ (by omega) _ (by omega) eq
     dsimp only [r] at *;omega
lemma maximalCycle {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (k N:ℕ) (hk:4≤ k) (hn:2*k-2≤ N) (small:N < 2*k) (S:Finset V)
  (room:3*k-1≤ S.card) (Z:Fin N ↪ V) (zS:∀ i,Z i∈S) (cy:Z186 G Z 1)
  (mx:∀ l,cycleOrder G (S:Set V) l→ l≤ N):False:=by
 classical
 let used:=Finset.univ.map Z
 have sub:used⊆S:=by
  intro x hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  exact zS i
 let D:=S \ used
 have dS:D⊆S:=Finset.sdiff_subset
 have dis (x) (xd:x∈D) (j):x≠Z j:=by
  rintro rfl
  exact (Finset.mem_sdiff.mp xd).2 (Finset.mem_map_of_mem Z (Finset.mem_univ j))
 have usedCard:used.card=N:=by simp [used]
 have count:k≤ D.card:=by
  rw [show D=S \ used from rfl,Finset.card_sdiff_of_subset sub,usedCard]
  omega
 obtain ⟨T,tS,off,red,start⟩:=
  Z277 G (by omega) S D Z zS cy mx dS dis (by omega)
 let C:=Z270 T (by omega:0 < N)
 let heights:=(Finset.Icc 3 (k-1)).filter (Z269 Gᶜ C D N)
 have mem (s):s∈heights↔(3≤ s∧s≤ k-1)∧Z269 Gᶜ C D N s:=by
  simp [heights]
 obtain ⟨s,sh,top⟩:=heights.exists_max_image id
  ⟨3,(mem 3).mpr ⟨⟨le_rfl,by omega⟩,start⟩⟩
 obtain ⟨⟨hs,sk⟩,alt⟩:=(mem s).mp sh
 by_cases eq:s=k-1
 ·exact closeAlternating G hn small eq hs S D T tS red mx dS off count alt
 have grows:=Z275 G hn (by omega:s < k-1) hs S D T tS red mx dS off count alt
 have contra:s+1≤ s:=top _ ((mem _).mpr ⟨⟨by omega,by omega⟩,grows⟩)
 omega
lemma Z291 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
  (k:ℕ) (hk:3≤ k):∀ (S:Finset V),3*k-1≤ S.card→ cycleOrder G (S:Set V) (2*k):=by
 classical
 induction k,hk using Nat.le_induction with
 | base=>
  intro S room
  exact Z256 G S room
 | succ k hk ih=>
  intro S room
  have prev:=ih S (by omega)
  let lengths:=(Finset.range (S.card+1)).filter (cycleOrder G (S:Set V))
  have mem (l) (cy:cycleOrder G (S:Set V) l):l∈lengths:=by
   obtain ⟨Z,inside,col⟩:=cy
   have sub:Finset.univ.map Z⊆S:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
    exact inside i
   have bound:l≤ S.card:=by simpa using Finset.card_le_card sub
   exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨Z,inside,col⟩⟩
  obtain ⟨N,member,mx⟩:=lengths.exists_max_image id ⟨_,mem _ prev⟩
  have cyc:cycleOrder G (S:Set V) N:=(Finset.mem_filter.mp member).2
  have longest (l) (cy:cycleOrder G (S:Set V) l):l≤ N:=mx l (mem l cy)
  by_cases large:2*(k+1)≤ N
  ·exact shortenCycle G _ _ _ (by omega) large cyc
  have hn:2*(k+1)-2≤ N:=by have h:=longest _ prev; omega
  exfalso
  obtain ⟨Z,inside,red|blue⟩:=cyc
  ·exact maximalCycle G _ _ (by omega) hn (by omega) S room Z inside red longest
  ·exact maximalCycle Gᶜ _ _ (by omega) hn (by omega) S room Z inside blue
    (fun l cy=>longest l ((Z188 G _ _).mp cy))
theorem evenCycleUpper {V:Type*} [DecidableEq V]
  (G:SimpleGraph V) (k:ℕ) (hk:3≤ k) (S:Finset V) (hS:3*k-1≤ S.card):
  ∃ Z:Fin (2*k) ↪ V,Finset.univ.map Z⊆S∧
   ((∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i)))):=by
 obtain ⟨Z,inside,col⟩:=Z291 G k hk S hS
 refine ⟨Z,?_,col.imp (fun h i=>h i _ (Z189 _ i)) (fun h i=>h i _ (Z189 _ i))⟩
 intro x hx
 obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
 exact inside i

-- 不交星与短路径
def starPair {V:Type*} (G:SimpleGraph V) (s t:ℕ):Prop:=
 ∃ (u v:V) (A B:Finset V),u≠v∧Disjoint A B∧u∉A∧u∉B∧v∉A∧v∉B∧
  A.card=s∧B.card=t∧(∀ a∈A,G.Adj u a)∧∀ b∈B,G.Adj v b
noncomputable def Z294 {V:Type*} [Fintype V] (G:SimpleGraph V) (u:V):Finset V:=
 by classical exact Finset.univ.filter (G.Adj u)
lemma Z295 {V:Type*} [Fintype V] (G:SimpleGraph V) (u v:V):
  v∈Z294 G u↔ G.Adj u v:=by classical simp [Z294]
lemma Z296 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V) {u v:V} (uv:u≠v)
  (s t:ℕ) (L R:Finset V) (left:L⊆(Z294 G u).erase v) (right:R⊆(Z294 G v).erase u)
  (lc:s≤ L.card) (rc:t≤ R.card) (joint:s+t≤(L∪R).card):starPair G s t:=by
 obtain ⟨B,br,bc,room⟩:=Z18 L R s t lc rc joint
 obtain ⟨A,al,ac⟩:=Finset.exists_subset_card_eq room
 have la (x) (h:x∈A):=Finset.mem_erase.mp (left (Finset.mem_sdiff.mp (al h)).1)
 have rb (x) (h:x∈B):=Finset.mem_erase.mp (right (br h))
 exact ⟨u,v,A,B,uv,Finset.disjoint_left.mpr (fun x h h'=>(Finset.mem_sdiff.mp (al h)).2 h'),
  fun h=>((Z295 ..).mp (la u h).2).ne rfl,fun h=>(rb u h).1 rfl,fun h=>(la v h).1 rfl,
  fun h=>((Z295 ..).mp (rb v h).2).ne rfl,ac,bc,
  fun x h=>(Z295 ..).mp (la x h).2,fun x h=>(Z295 ..).mp (rb x h).2⟩
lemma Z297 {V:Type*} [Fintype V] (G:SimpleGraph V) (u:V):
  Disjoint (Z294 G u) (Z294 Gᶜ u):=
 Finset.disjoint_left.mpr fun x r b=>((Z295 ..).mp b).2 ((Z295 ..).mp r)
lemma Z298 {V:Type*} [Fintype V] (G:SimpleGraph V) (u:V):
  (Z294 G u).card+(Z294 Gᶜ u).card+1=Fintype.card V:=by
 classical
 have eq:insert u (Z294 G u∪Z294 Gᶜ u)=Finset.univ:=by
  ext x
  simp only [Finset.mem_insert,Finset.mem_union,Z295,Finset.mem_univ,iff_true,compl_adj]
  by_cases e:x=u
  ·exact Or.inl e
  ·exact Or.inr (Classical.em _ |>.imp_right (fun h=>⟨Ne.symm e,h⟩))
 have ne:u∉Z294 G u∪Z294 Gᶜ u:=by simp [Z295]
 have card:=congrArg Finset.card eq
 rwa [Finset.card_insert_of_notMem ne,Finset.card_union_of_disjoint (Z297 G u),Finset.card_univ] at card
lemma Z299 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V) (u x:V):
  ((Z294 G x)∩(Z294 G u)).card+((Z294 G x)∩(Z294 Gᶜ u)).card=((Z294 G x).erase u).card:=by
 have d:=(Z297 G u).mono (Finset.inter_subset_right (s₁:=Z294 G x)) (Finset.inter_subset_right (s₁:=Z294 G x))
 rw [←Finset.card_union_of_disjoint d]
 congr 1
 ext y
 simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_erase,Z295,compl_adj]
 constructor
 ·rintro (⟨xy,uy⟩|⟨xy,uy,_⟩)
  ·exact ⟨uy.ne.symm,xy⟩
  ·exact ⟨Ne.symm uy,xy⟩
 ·rintro ⟨yu,xy⟩
  by_cases uy:G.Adj u y
  ·exact Or.inl ⟨xy,uy⟩
  ·exact Or.inr ⟨xy,Ne.symm yu,uy⟩
lemma Z300 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t:ℕ} (none:¬starPair G s t) {u x:V} (ux:u≠x)
  (left:s≤((Z294 G u).erase x).card) (right:t≤((Z294 G x).erase u).card):
  ((Z294 G u).erase x).card+((Z294 G x)∩(Z294 Gᶜ u)).card < s+t:=by
 classical
 let L:=(Z294 G u).erase x
 let R:=(Z294 G x).erase u
 let Y:=Z294 Gᶜ u
 have sub:L∪(Z294 G x∩Y)⊆L∪R:=by
  apply Finset.union_subset_union_right
  intro y h
  obtain ⟨xy,uy⟩:=Finset.mem_inter.mp h
  exact Finset.mem_erase.mpr ⟨((Z295 ..).mp uy).ne.symm,xy⟩
 have disj:Disjoint L (Z294 G x∩Y):=(Z297 G u).mono (Finset.erase_subset ..) Finset.inter_subset_right
 have low:=Finset.card_le_card sub
 rw [Finset.card_union_of_disjoint disj] at low
 exact lt_of_not_ge fun h=>none (Z296 G ux s t L R (fun _ a=>a) (fun _ a=>a) left right (h.trans low))
lemma Z301 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V) (X Y:Finset V):
  (∑ x∈X,((Z294 G x)∩Y).card)=∑ y∈Y,((Z294 G y)∩X).card:=by
 classical
 have filt (x:V) (S:Finset V):Z294 G x∩S=S.filter (G.Adj x):=by ext v; simp [Z295,and_comm]
 have filt' (y:V):Z294 G y∩X=X.filter (fun x=>G.Adj x y):=by ext x;simp [Z295,adj_comm,and_comm]
 simp_rw [filt' _]
 simp_rw [filt]
 exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
lemma Z302 {s t d e q h:ℕ} (ht:3≤ t) (qs:s≤ q) (qt:2*t-1≤ q)
  (de:d=s+h) (qe:q=e+h) (hp:1≤ h) (small:h<t) (cut:e*(q-t+1)≤ d*(t-h)):
  h=1∧q=s∧s=2*t-1:=by
 have z:q-t+1+t=q+1:=by omega
 have a:h+(t-h)=t:=by omega
 have u:2*t-1+(q-(2*t-1))=q:=by omega
 have b:q-s+s=q:=by omega
 have c:h-1+1=h:=by omega
 have tt:2*t-1+1=2*t:=by omega
 have id:e*(q-t+1)+0=d*(t-h)+q*(q-(2*t-1))+h*(h-1)+(q-s)*(t-h):=by
  zify
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
   Nat.cast_sub (by omega:t≤ q),Nat.cast_sub (by omega:h≤ t),Nat.cast_sub qt,
   Nat.cast_sub (by omega:1≤2*t),Nat.cast_sub hp,Nat.cast_sub qs]
  have hq:(q:ℤ)=(e:ℤ)+(h:ℤ):=by exact_mod_cast qe
  have hd:(d:ℤ)=(s:ℤ)+(h:ℤ):=by exact_mod_cast de
  rw [hq,hd];ring
 have eq1:h*(h-1)=0:=by omega
 have eq2:q*(q-(2*t-1))=0:=by omega
 have eq3:(q-s)*(t-h)=0:=by omega
 rcases Nat.mul_eq_zero.mp eq1 with h1|h1 <;>
  rcases Nat.mul_eq_zero.mp eq2 with h2|h2 <;>
  rcases Nat.mul_eq_zero.mp eq3 with h3|h3 <;> omega
set_option maxHeartbeats 1600000 in
lemma Z303 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  (H:Finset V) {s t:ℕ} (ht:3≤ t) (st:t≤ s) (size:s+2*t-1≤ H.card)
  (sparse:∀ x∈H,((Z294 G x)∩H).card≤ t-1):starPair Gᶜ s t:=by
 classical
 let R:=fun x=>Z294 G x∩H
 obtain ⟨a,ah⟩:=Finset.card_pos.mp (show 0<H.card by omega)
 obtain ⟨C,cr,cc⟩:=Finset.exists_subset_card_eq (s:=R a) (min_le_right 2 _)
 let bad:=insert a (C.biUnion R)
 have small:=Finset.card_biUnion_le_card_mul C R (t-1) (fun x hx=>sparse x (Finset.mem_inter.mp (cr hx)).2)
 have badsmall:=Finset.card_insert_le a (C.biUnion R)
 have c2:C.card≤2:=cc.trans_le (min_le_left ..)
 have ban:bad.card < H.card:=by
  have:=Nat.mul_le_mul_right (t-1) c2
  dsimp [bad]; omega
 obtain ⟨b,hb⟩:=Finset.sdiff_nonempty_of_card_lt_card ban
 obtain ⟨bh,good⟩:=Finset.mem_sdiff.mp hb
 have ba:b≠a:=fun h=>good (h ▸ Finset.mem_insert_self ..)
 have common:R a∩R b⊆R a \ C:=by
  intro x hx
  obtain ⟨ax,bx⟩:=Finset.mem_inter.mp hx
  apply Finset.mem_sdiff.mpr
  exact ⟨ax,fun cx=>good (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,cx,
   Finset.mem_inter.mpr ⟨(Z295 ..).mpr ((Z295 ..).mp (Finset.mem_inter.mp bx).1).symm,bh⟩⟩))⟩
 have commonSmall:=Finset.card_le_card common
 rw [Finset.card_sdiff_of_subset cr,cc] at commonSmall
 have asmall:=sparse a ah
 change (R a).card≤ t-1 at asmall
 have bsmall:=sparse b bh
 change (R b).card≤ t-1 at bsmall
 let P:=(H.erase a).erase b
 let L:=P \ R a
 let T:=P \ R b
 have pc:P.card+2=H.card:=by
  have h₁:=Finset.card_erase_add_one ah
  have h₂:=Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ba,bh⟩:b∈H.erase a)
  dsimp [P];omega
 have unionEq:L∪T=P\(R a∩R b):=by ext x;simp [L,T];tauto
 have missing (S:Finset V):P.card≤(P\S).card+S.card:=by
  rw [Finset.card_sdiff]
  have:=Finset.card_le_card (Finset.inter_subset_left:S∩P⊆S)
  omega
 have memb (x:V) (px:x∈P):x≠a∧x≠b∧x∈H:=by
  obtain ⟨xb,xa⟩:=Finset.mem_erase.mp px
  obtain ⟨xa,h⟩:=Finset.mem_erase.mp xa
  exact ⟨xa,xb,h⟩
 apply Z296 Gᶜ ba.symm s t L T
 ·intro x hx
  obtain ⟨px,rx⟩:=Finset.mem_sdiff.mp hx
  obtain ⟨xa,xb,xh⟩:=memb _ px
  exact Finset.mem_erase.mpr ⟨xb,(Z295 ..).mpr ⟨Ne.symm xa,fun e=>rx (Finset.mem_inter.mpr ⟨(Z295 ..).mpr e,xh⟩)⟩⟩
 ·intro x hx
  obtain ⟨px,rx⟩:=Finset.mem_sdiff.mp hx
  obtain ⟨xa,xb,xh⟩:=memb _ px
  exact Finset.mem_erase.mpr ⟨xa,(Z295 ..).mpr ⟨Ne.symm xb,fun e=>rx (Finset.mem_inter.mpr ⟨(Z295 ..).mpr e,xh⟩)⟩⟩
 ·have:=missing (R a)
  dsimp [L];omega
 ·have:=missing (R b)
  dsimp [T];omega
 ·rw [unionEq]
  have:=missing (R a∩R b)
  omega
lemma Z304 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t:ℕ} (ht:3≤ t) (st:t≤ s) (sz:s+2*t≤ Fintype.card V) (u:V)
  (big:s+t+1≤(Z294 G u).card) (none:¬starPair G s t):starPair Gᶜ s t:=by
 classical
 let H:=Finset.univ.erase u
 have hcard:H.card+1=Fintype.card V:=by simpa [H] using (Finset.card_erase_add_one (Finset.mem_univ u))
 apply Z303 G H ht st (by omega)
 intro x hx
 have xu:=(Finset.mem_erase.mp hx).1
 have eq:Z294 G x∩H=(Z294 G x).erase u:=by ext v;simp [H,and_comm]
 rw [eq]
 by_contra! large
 have ll:=Finset.pred_card_le_card_erase (s:=Z294 G u) (a:=x)
 have hcut:=Z300 G none (Ne.symm xu) (by omega) (by omega)
 omega
lemma Z305 {V:Type*} [DecidableEq V] [Fintype V]
  (G:SimpleGraph V) (x:V) (Y:Finset V) (away:x∉Y):
  (Z294 G x∩Y).card+(Z294 Gᶜ x∩Y).card=Y.card:=by
 have dis:=(Z297 G x).mono (Finset.inter_subset_left (s₂:=Y)) (Finset.inter_subset_left (s₂:=Y))
 rw [←Finset.card_union_of_disjoint dis]
 congr 1
 ext y
 simp only [Finset.mem_union,Finset.mem_inter,Z295,compl_adj]
 constructor
 ·rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
 ·intro h
  by_cases e:G.Adj x y
  ·exact Or.inl ⟨e,h⟩
  ·exact Or.inr ⟨⟨fun eq=>away (eq ▸ h),e⟩,h⟩
lemma Z306 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t:ℕ} {u y:V} (hy:y∈Z294 Gᶜ u) (none:¬starPair G s t)
  (dl:s≤(Z294 G u).card) (degree:t≤(Z294 G y).card):
  (Z294 G u).card+((Z294 G y)∩(Z294 Gᶜ u)).card < s+t:=by
 have e:=(Z295 ..).mp hy
 have uy:u∉Z294 G y:=fun h=>e.2 ((Z295 ..).mp h).symm
 have yu:y∉Z294 G u:=fun h=>e.2 ((Z295 ..).mp h)
 have h:=Z300 G none e.1
 simpa only [Finset.erase_eq_of_notMem yu,Finset.erase_eq_of_notMem uy] using
  h (by simpa [yu] using dl) (by simpa [uy] using degree)
lemma Z307 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d e:ℕ} {u y:V} (hy:y∈Z294 Gᶜ u) (none:¬starPair G s t)
  (dc:(Z294 G u).card=d) (dl:s≤ d) (et:t≤ e) (deg:e≤(Z294 G y).card):
  e+d+1≤((Z294 G y)∩(Z294 G u)).card+s+t:=by
 have bounded:=Z306 G hy none (dc.trans_ge dl) (et.trans deg)
 have spl:=Z299 G u y
 have uy:u∉Z294 G y:=fun h=>((Z295 ..).mp hy).2 ((Z295 ..).mp h).symm
 rw [Finset.erase_eq_of_notMem uy] at spl
 omega
lemma Z308 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t:ℕ} (ht:3≤ t) (bound:s+2*t≤ Fintype.card V) (other:2*s+1≤ Fintype.card V)
  (u:V) (cap:∀ x,(Z294 G x).card≤ s∧(Z294 Gᶜ x).card≤ s)
  (red:¬starPair G s t) (blue:¬starPair Gᶜ s t):False:=by
 classical
 have reg (x:V):(Z294 G x).card=s∧(Z294 Gᶜ x).card=s:=by
  have eq:=Z298 G x
  obtain ⟨l,r⟩:=cap x
  omega
 have rel:2*t-1≤ s:=by
  have eq:=Z298 G u
  obtain ⟨l,r⟩:=reg u
  omega
 let X:=Z294 G u
 let Y:=Z294 Gᶜ u
 have xc:X.card=s:=(reg u).1
 have yc:Y.card=s:=(reg u).2
 have lower (y:V) (hy:y∈Y):s-t+1≤(Z294 G y∩X).card:=by
  have:=Z307 G hy red xc (le_refl s) (by omega:t≤ s) (reg y).1.ge
  dsimp [X];omega
 have upper (x:V) (hx:x∈X):(Z294 G x∩Y).card≤ t-1:=by
  have hx':x∈Z294 Gᶜᶜ u:=by simpa using hx
  have low:=Z307 Gᶜ hx' blue yc (le_refl s) (by omega:t≤ s) (reg x).2.ge
  have eq:=Z305 G x Y (fun hy=>Finset.disjoint_left.mp (Z297 G u) hx hy)
  change s+s+1≤(Z294 Gᶜ x∩Y).card+s+t at low
  omega
 have a:=Finset.card_nsmul_le_sum Y (fun y=>(Z294 G y∩X).card) (s-t+1) lower
 have b:=Finset.sum_le_card_nsmul X (fun x=>(Z294 G x∩Y).card) (t-1) upper
 rw [Z301 G X Y] at b
 simp only [nsmul_eq_mul,xc,yc,Nat.cast_id] at a b
 have:=Nat.mul_lt_mul_of_pos_left (by omega:t-1<s-t+1) (by omega:0<s)
 omega
lemma Z309 {V:Type*} [Fintype V] (G:SimpleGraph V) {d e:ℕ}
  (order:Fintype.card V=d+e+1) (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (x:V):e≤(Z294 G x).card∧e≤(Z294 Gᶜ x).card:=by
 have:=Z298 G x
 obtain ⟨r,b⟩:=cap x
 omega
set_option maxHeartbeats 1600000 in
lemma Z310 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d e q h:ℕ} (ht:3≤ t) (qs:s≤ q) (qt:2*t-1≤ q) (de:d=s+h) (qe:q=e+h)
  (hp:1≤ h) (small:h<t) (room:t+1≤ e) (u:V) (uc:(Z294 G u).card=d)
  (order:Fintype.card V=d+e+1) (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (none:¬starPair G s t):
  h=1∧s=2*t-1∧q=s∧∀ y∈Z294 Gᶜ u,
   (Z294 G y).card=e∧(Z294 G y∩Z294 Gᶜ u).card=t-2:=by
 classical
 let X:=Z294 G u
 let Y:=Z294 Gᶜ u
 have xc:X.card=d:=uc
 have yc:Y.card=e:=by have:=Z298 G u;dsimp [Y];omega
 have lower (y:V) (hy:y∈Y):q-t+1≤(Z294 G y∩X).card:=by
  have:=Z307 G hy none uc (by omega) (by omega:t≤ e) (Z309 G order cap y).1
  dsimp [X];omega
 have upper (x:V) (hx:x∈X):(Z294 G x∩Y).card≤ t-h:=by
  have ux:=(Z295 ..).mp hx
  have xu:u∈Z294 G x:=(Z295 ..).mpr ux.symm
  have a:=Finset.card_erase_add_one hx
  have b:=Finset.card_erase_add_one xu
  have minD:=(Z309 G order cap x).1
  change ((Z294 G u).erase x).card+1=(Z294 G u).card at a
  have cut:=Z300 G none ux.ne (by omega) (by omega)
  dsimp [Y];omega
 have a:=Finset.card_nsmul_le_sum Y (fun y=>(Z294 G y∩X).card) (q-t+1) lower
 have b:=Finset.sum_le_card_nsmul X (fun x=>(Z294 G x∩Y).card) (t-h) upper
 rw [Z301 G X Y] at b
 simp only [nsmul_eq_mul,xc,yc,Nat.cast_id] at a b
 obtain ⟨h1,q1,s1⟩:=Z302 ht qs qt de qe hp small (a.trans b)
 refine ⟨h1,s1,q1,?_⟩
 have d1:d=2*t:=by omega
 have e1:e=2*(t-1):=by omega
 have q2:q-t+1=t:=by omega
 have bnd:d*(t-h)=e*(q-t+1):=by rw [h1,d1,e1,q2];ring
 rw [bnd] at b
 intro y hy
 have cross:(Z294 G y∩X).card=q-t+1:=by
  apply le_antisymm _ (lower y hy)
  by_contra! bigger
  have lt:=Finset.sum_lt_sum lower ⟨y,hy,bigger⟩
  simp only [Finset.sum_const,nsmul_eq_mul,yc,Nat.cast_id] at lt
  omega
 have minD:=(Z309 G order cap y).1
 have cut:=Z306 G hy none (by omega) (by omega)
 have sep:=Z299 G u y
 have uy:u∉Z294 G y:=fun m=>((Z295 ..).mp hy).2 ((Z295 ..).mp m).symm
 rw [Finset.erase_eq_of_notMem uy] at sep
 dsimp [X] at cross
 omega
lemma Z311 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d e q h:ℕ} (ht:3≤ t) (qs:s≤ q) (qt:2*t-1≤ q) (de:d=s+h) (qe:q=e+h)
  (hp:1≤ h) (small:h<t) (room:t+1≤ e) (u:V) (uc:(Z294 G u).card=d)
  (order:Fintype.card V=d+e+1) (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (red:¬starPair G s t) (blue:¬starPair Gᶜ s t):False:=by
 classical
 obtain ⟨h1,s1,q1,prof⟩:=Z310 G ht qs qt de qe hp small room u uc order cap red
 have yc:(Z294 Gᶜ u).card=e:=by have:=Z298 G u;omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<(Z294 Gᶜ u).card by omega)
 obtain ⟨yd,internal⟩:=prof y hy
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(Z294 G y∩Z294 Gᶜ u).card by omega)
 obtain ⟨yz,uz⟩:=Finset.mem_inter.mp hz
 have zb:=(prof z uz).1
 have ym:(Z294 Gᶜ y).card=d:=by have:=Z298 G y;omega
 have alt:=(Z310 Gᶜ ht qs qt de qe hp small room y ym order
  (fun v=>by simpa using (cap v).symm) blue).2.2.2 z (by simpa using yz)
 have:=Z298 G z
 omega
lemma Z312 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d:ℕ} (ht:3≤ t) (de:d=s+t-1) (order:Fintype.card V=d+t+1)
  (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (none:¬starPair G s t) (u:V) (uc:(Z294 G u).card=d):
  ∀ y∈Z294 Gᶜ u,Z294 G y∩Z294 Gᶜ u=∅:=by
 intro y hy
 have bound:=Z306 G hy none (by omega) (Z309 G order cap y).1
 apply Finset.card_eq_zero.mp
 omega
set_option maxHeartbeats 1600000 in
lemma Z313 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d:ℕ} (ht:3≤ t) (small:s≤2*t-1) (de:d=s+t-1) (order:Fintype.card V=d+t+1)
  (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (red:¬starPair G s t) (blue:¬starPair Gᶜ s t) (u:V) (uc:(Z294 G u).card=d):False:=by
 classical
 let X:=Z294 G u
 let Y:=Z294 Gᶜ u
 have xc:X.card=d:=uc
 have yc:Y.card=t:=by have:=Z298 G u;dsimp [Y];omega
 have clique:=Z312 G ht de order cap red u uc
 have upper (x:V) (hx:x∈X):(Z294 G x∩Y).card≤1:=by
  by_contra! high
  have ex:=(Z295 ..).mp hx
  have xu:u∈Z294 G x:=(Z295 ..).mpr ex.symm
  have l:=Finset.card_erase_add_one hx
  have r:=Finset.card_erase_add_one xu
  change ((Z294 G u).erase x).card+1=(Z294 G u).card at l
  have low:(Z294 G x).card≤ t:=by
   by_contra! big
   have bound:=Z300 G red ex.ne (by omega) (by omega)
   dsimp [Y] at high;omega
  have minD:=(Z309 G order cap x).1
  have xmax:(Z294 Gᶜ x).card=d:=by have:=Z298 G x;omega
  obtain ⟨y,hy,z,hz,yz⟩:=Finset.one_lt_card.mp high
  obtain ⟨xy,uy⟩:=Finset.mem_inter.mp hy
  obtain ⟨xz,uz⟩:=Finset.mem_inter.mp hz
  have non:¬G.Adj y z:=by
   intro e
   have mem:=Finset.mem_inter.mpr ⟨(Z295 ..).mpr e,uz⟩
   exact Finset.notMem_empty z (clique y uy ▸ mem)
  have blueEdge:Gᶜ.Adj y z:=⟨yz,non⟩
  have cli:=Z312 Gᶜ ht de order (fun v=>by simpa using (cap v).symm) blue x xmax
  have eq:=cli y (by simpa using xy)
  have bad:z∈Z294 Gᶜ y∩Z294 Gᶜᶜ x:=
   Finset.mem_inter.mpr ⟨(Z295 ..).mpr blueEdge,by simpa using xz⟩
  rw [eq] at bad
  exact Finset.notMem_empty z bad
 have lower (y:V) (hy:y∈Y):t≤(Z294 G y∩X).card:=by
  have spl:=Z299 G u y
  have uy:u∉Z294 G y:=fun m=>((Z295 ..).mp hy).2 ((Z295 ..).mp m).symm
  rw [clique y hy,Finset.card_empty,Nat.add_zero,Finset.erase_eq_of_notMem uy] at spl
  exact spl ▸ (Z309 G order cap y).1
 have a:=Finset.card_nsmul_le_sum Y (fun y=>(Z294 G y∩X).card) t lower
 have b:=Finset.sum_le_card_nsmul X (fun x=>(Z294 G x∩Y).card) 1 upper
 rw [Z301 G X Y] at b
 simp only [nsmul_eq_mul,xc,yc,Nat.cast_id,Nat.mul_one] at a b
 have big:=Nat.mul_le_mul_right t ht
 omega
lemma Z314 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d e:ℕ} (ht:3≤ t) (de:d=s+t) (et:e+1=t) (order:Fintype.card V=d+e+1)
  (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (none:¬starPair G s t) (u:V) (uc:(Z294 G u).card=d) {y:V} (hy:y∈Z294 Gᶜ u):
  (Z294 G y).card=e∧(Z294 Gᶜ y).card=d:=by
 have low:(Z294 G y).card<t:=by
  by_contra! large
  have:=Z306 G hy none (by omega) large
  omega
 have lim:=(Z309 G order cap y).1
 have eq:=Z298 G y
 omega
lemma Z315 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t d e:ℕ} (ht:3≤ t) (st:t≤ s) (de:d=s+t) (et:e+1=t) (order:Fintype.card V=d+e+1)
  (cap:∀ x,(Z294 G x).card≤ d∧(Z294 Gᶜ x).card≤ d)
  (red:¬starPair G s t) (blue:¬starPair Gᶜ s t) (u:V) (uc:(Z294 G u).card=d):False:=by
 classical
 have yc:(Z294 Gᶜ u).card=e:=by have:=Z298 G u;omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<(Z294 Gᶜ u).card by omega)
 obtain ⟨yr,yb⟩:=Z314 G ht de et order cap red u uc hy
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(Z294 G y).card by omega)
 have ym:=(Z295 ..).mp hy
 have zy:=((Z295 ..).mp hz).symm
 have uz:u≠z:=fun eq=>ym.2 (eq ▸ zy)
 have zpair:=Z314 Gᶜ ht de et order (fun v=>by simpa using (cap v).symm) blue y yb (y:=z) (by simpa using hz)
 have zmax:(Z294 G z).card=d:=by simpa using zpair.2
 have l:=Finset.pred_card_le_card_erase (s:=Z294 G u) (a:=z)
 have r:=Finset.pred_card_le_card_erase (s:=Z294 G z) (a:=u)
 have bound:=Z300 G red uz (by omega) (by omega)
 have more:=Finset.card_pos.mpr (⟨y,Finset.mem_inter.mpr ⟨(Z295 ..).mpr zy,hy⟩⟩:
  (Z294 G z∩Z294 Gᶜ u).Nonempty)
 omega
set_option maxHeartbeats 1600000 in
lemma Z316 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t:ℕ} (ht:3≤ t) (st:t≤ s) (sz:s+2*t≤ Fintype.card V) (dbl:2*s+1≤ Fintype.card V)
  (u:V) (cap:∀ x,(Z294 G x).card≤(Z294 G u).card∧(Z294 Gᶜ x).card≤(Z294 G u).card):
  starPair G s t∨starPair Gᶜ s t:=by
 classical
 by_contra absent
 have red:¬starPair G s t:=fun h=>absent (Or.inl h)
 have blue:¬starPair Gᶜ s t:=fun h=>absent (Or.inr h)
 let d:=(Z294 G u).card
 let e:=(Z294 Gᶜ u).card
 have order:Fintype.card V=d+e+1:=(Z298 G u).symm
 have ed:e≤ d:=(cap u).2
 let h:=d-s
 let q:=e+h
 have de:d=s+h:=by dsimp [h];omega
 have qe:q=e+h:=rfl
 have qs:s≤ q:=by omega
 have qt:2*t-1≤ q:=by omega
 by_cases z:h=0
 ·have ds:(Z294 G u).card=s:=by change d=s;omega
  exact Z308 G ht sz dbl u (fun x=>by simpa [ds] using cap x) red blue
 by_cases hi:s+t+1≤ d
 ·exact blue (Z304 G ht st sz u hi red)
 by_cases room:t+1≤ e
 ·by_cases lt:h<t
  ·exact Z311 G ht qs qt de qe (by omega) lt room u rfl order cap red blue
  ·obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<(Z294 Gᶜ u).card from (by change 0<e;omega))
   have minD:=(Z309 G order cap y).1
   have impossible:=Z306 G hy red (by change s≤ d;omega) (by omega)
   change d+_ < s+t at impossible
   omega
 by_cases last:h=t
 ·by_cases more:t≤ e
  ·obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<(Z294 Gᶜ u).card from (by change 0<e;omega))
   have minD:=(Z309 G order cap y).1
   have impossible:=Z306 G hy red (by change s≤ d;omega) (more.trans minD)
   change d+_ < s+t at impossible
   omega
  ·exact Z315 G ht st (by omega) (by omega) order cap red blue u rfl
 ·have et:e=t:=by omega
  exact Z313 G ht (by omega) (by omega) (by omega) cap red blue u rfl
lemma starForest {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  {s t:ℕ} (ht:3≤ t) (st:t≤ s) (sz:s+2*t≤ Fintype.card V) (dbl:2*s+1≤ Fintype.card V):
  starPair G s t∨starPair Gᶜ s t:=by
 classical
 have n:Nonempty V:=Fintype.card_pos_iff.mp (by omega)
 let f:=fun x=>max (Z294 G x).card (Z294 Gᶜ x).card
 obtain ⟨u,_,hi⟩:=Finset.univ.exists_max_image f (Finset.univ_nonempty_iff.mpr n)
 have cap (x:V):(Z294 G x).card≤ f u∧(Z294 Gᶜ x).card≤ f u:=
  ⟨(le_max_left ..).trans (hi x (Finset.mem_univ _)),(le_max_right ..).trans (hi x (Finset.mem_univ _))⟩
 by_cases red:(Z294 Gᶜ u).card≤(Z294 G u).card
 ·have c:f u=(Z294 G u).card:=max_eq_left red
  exact Z316 G ht st sz dbl u (fun x=>by simpa [c] using cap x)
 ·have c:f u=(Z294 Gᶜ u).card:=max_eq_right (le_of_lt (lt_of_not_ge red))
  simpa using (Z316 Gᶜ ht st sz dbl u (fun x=>by simpa [c] using (cap x).symm)).symm
lemma Z318 {V:Type*} (G:SimpleGraph V) {s t:ℕ} (p:starPair G s t):starPair G t s:=by
 obtain ⟨u,v,A,B,ne,dis,ua,ub,va,vb,ac,bc,adjA,adjB⟩:=p
 exact ⟨v,u,B,A,ne.symm,dis.symm,vb,va,ub,ua,bc,ac,adjB,adjA⟩
lemma disjointStars (N s t:ℕ) (hs:3≤ s) (ht:3≤ t)
  (bound:max (2*max s t+1) (max s t+2*min s t)≤ N) (G:SimpleGraph (Fin N)):
  let pair:=fun (K:SimpleGraph (Fin N))=>
   ∃ (u v:Fin N) (A B:Finset (Fin N)),u≠v∧Disjoint A B∧u∉A∧u∉B∧v∉A∧v∉B∧
    A.card=s∧B.card=t∧(∀ a∈A,K.Adj u a)∧∀ b∈B,K.Adj v b
  pair G∨pair Gᶜ:=by
 classical
 change starPair G s t∨starPair Gᶜ s t
 rcases le_total t s with st|ts
 ·apply starForest G ht st <;> rw [Fintype.card_fin] <;> omega
 ·have h:=starForest G hs ts (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];omega)
  exact h.imp (Z318 G) (Z318 Gᶜ)
lemma Z320 {V:Type*} [DecidableEq V] (G:SimpleGraph V) {n m:ℕ}
  (u a b v:V) (nu:[u,a,b,v].Nodup) (ua:G.Adj u a) (ab:G.Adj a b) (bv:G.Adj b v)
  (L R:Finset V) (szL:n≤ L.card) (szR:m≤ R.card) (dis:Disjoint L R)
  (l:∀ z∈L,z∉[u,a,b,v]∧G.Adj u z) (r:∀ z∈R,z∉[u,a,b,v]∧G.Adj v z):
  (Link 2 n m).IsContained G:=by
 let P:Fin (2*2) ↪ V:=⟨[u,a,b,v].get,List.nodup_iff_injective_get.mp nu⟩
 have outside (z:V) (hz:z∉[u,a,b,v]):z∉Set.range P:=by
  rintro ⟨i,rfl⟩
  exact hz (List.get_mem _ _)
 apply attachLeaves G 2 n m (by decide) P _ L R szL szR
  (by rw [Finset.card_union_of_disjoint dis];omega) (fun z hz=>⟨outside z (l z hz).1,(l z hz).2⟩)
  (fun z hz=>⟨outside z (r z hz).1,(r z hz).2⟩)
 intro i j eq
 fin_cases i <;> fin_cases j <;> first | exact ua | exact ab | exact bv | contradiction | norm_num at eq
set_option maxHeartbeats 1600000 in
lemma Z321 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  (n m:ℕ) (hm:2≤ m) (hmn:m≤ n) (size:n+2*m+5≤ Fintype.card V)
  (stars:starPair G (n+1) (m+2)):
  (Link 2 n m).IsContained G∨(Link 2 n m).IsContained Gᶜ:=by
 classical
 obtain ⟨u,v,A,B,uv,dis,uA,uB,vA,vB,ac,bc,ua,vb⟩:=stars
 have splitAB:=Finset.disjoint_left.mp dis
 have splitBA:=Finset.disjoint_left.mp dis.symm
 by_cases red:∃ a∈A,∃ b∈B,G.Adj a b
 ·obtain ⟨a,ha,b,hb,ab⟩:=red
  left
  refine Z320 G u a b v ?_ (ua _ ha) ab (vb _ hb).symm (A.erase a) (B.erase b)
   (by rw [Finset.card_erase_of_mem ha];omega) (by rw [Finset.card_erase_of_mem hb];omega)
   (dis.mono (Finset.erase_subset ..) (Finset.erase_subset ..)) ?_ ?_
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
   grind
  ·intro z hz
   obtain ⟨ne,hz⟩:=Finset.mem_erase.mp hz
   refine ⟨?_,ua _ hz⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
  ·intro z hz
   obtain ⟨ne,hz⟩:=Finset.mem_erase.mp hz
   refine ⟨?_,vb _ hz⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
 have blue (a) (ha:a∈A) (b) (hb:b∈B):Gᶜ.Adj a b:=
  ⟨fun e=>by subst b; exact splitAB ha hb,fun h=>red ⟨a,ha,b,hb,h⟩⟩
 let W:=(insert u (insert v (A∪B)))ᶜ
 have wmem (w:V):w∈W↔ w≠u∧w≠v∧w∉A∧w∉B:=by simp [W]
 have wc:m≤ W.card:=by
  have h:=Finset.card_compl_add_card (insert u (insert v (A∪B)))
  rw [Finset.card_insert_of_notMem (by simp [uv,uA,uB]),Finset.card_insert_of_notMem (by simp [vA,vB]),Finset.card_union_of_disjoint dis] at h
  change m≤(insert u (insert v (A∪B)))ᶜ.card
  omega
 by_cases ext:∃ b∈B,∃ w∈insert u W,Gᶜ.Adj b w
 ·right
  obtain ⟨b,hb,w,hw,bw⟩:=ext
  have wa:w∉A:=by rcases Finset.mem_insert.mp hw with rfl|h; exact uA; exact ((wmem _).mp h).2.2.1
  have wb:w∉B:=by rcases Finset.mem_insert.mp hw with rfl|h; exact uB; exact ((wmem _).mp h).2.2.2
  obtain ⟨c,hc⟩:=Finset.card_pos.mp (show 0<(B.erase b).card by rw [Finset.card_erase_of_mem hb];omega)
  obtain ⟨cb,hc⟩:=Finset.mem_erase.mp hc
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨d,hd⟩:=Finset.card_pos.mp (show 0<(A.erase a).card by rw [Finset.card_erase_of_mem ha];omega)
  obtain ⟨da,hd⟩:=Finset.mem_erase.mp hd
  let L:=insert w ((A.erase a).erase d)
  let R:=(B.erase b).erase c
  have lm (x):x∈L↔ x=w∨x≠d∧x≠a∧x∈A:=by simp [L,and_assoc]
  have rm (x):x∈R↔ x≠c∧x≠b∧x∈B:=by simp [R,and_assoc]
  refine Z320 Gᶜ b a c d ?_ (blue _ ha _ hb).symm (blue _ ha _ hc) (blue _ hd _ hc).symm L R ?_ ?_ ?_ ?_ ?_
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true];grind
  ·dsimp only [L];rw [Finset.card_insert_of_notMem (by simp [wa]),Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨da,hd⟩),Finset.card_erase_of_mem ha];omega
  ·dsimp only [R];rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨cb,hc⟩),Finset.card_erase_of_mem hb];omega
  ·apply Finset.disjoint_left.mpr
   intro x hx hy; have:=(lm x).mp hx;have:=(rm x).mp hy;grind
  ·intro x hx
   rcases (lm x).mp hx with rfl|⟨cd,ca,xa⟩
   ·refine ⟨?_,bw⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
   ·refine ⟨?_,(blue _ xa _ hb).symm⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
  ·intro x hx
   obtain ⟨xc,xb,xB⟩:=(rm x).mp hx
   refine ⟨?_,blue _ hd _ xB⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
 have all (b) (hb:b∈B) (w) (hw:w∈insert u W):G.Adj b w:=by
  have notmem:w∉B:=by rcases Finset.mem_insert.mp hw with rfl|wh;exact uB;exact ((wmem _).mp wh).2.2.2
  by_contra neg
  exact ext ⟨b,hb,w,hw,(show Gᶜ.Adj b w from ⟨fun e=>by subst w; exact notmem hb,neg⟩)⟩
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<B.card by omega)
 obtain ⟨c,hc⟩:=Finset.card_pos.mp (show 0<(B.erase b).card by rw [Finset.card_erase_of_mem hb];omega)
 obtain ⟨cb,hc⟩:=Finset.mem_erase.mp hc
 left
 refine Z320 G u c v b ?_ (all _ hc u (Finset.mem_insert_self ..)).symm (vb _ hc).symm (vb _ hb) A W (by omega) wc ?_ ?_ ?_
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true];grind
 ·apply Finset.disjoint_left.mpr;intro x hx hw;exact ((wmem _).mp hw).2.2.1 hx
 ·intro x hx
  refine ⟨?_,ua _ hx⟩; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
 ·intro x hx
  have bounds:=(wmem _).mp hx
  refine ⟨?_,all _ hb _ (Finset.mem_insert_of_mem hx)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
lemma Z322
  (forest:∀ (N s t:ℕ),3≤ s→3≤ t→
   max (2*max s t+1) (max (max s t+2*min s t) (s+t+3))≤ N→
   ∀ G:SimpleGraph (Fin N),
   let pair:=fun (K:SimpleGraph (Fin N))=>
    ∃ (u v:Fin N) (A B:Finset (Fin N)),u≠v∧Disjoint A B∧u∉A∧u∉B∧v∉A∧v∉B∧
     A.card=s∧B.card=t∧(∀ a∈A,K.Adj u a)∧∀ b∈B,K.Adj v b
   pair G∨pair Gᶜ)
  (n m:ℕ) (hm:2≤ m) (hmn:m≤ n):
  rnum (Link 2 n m) (Link 2 n m)=
   max (2*n+3) (n+2*m+5):=by
 classical
 apply le_antisymm
 ·let N:=max (2*n+3) (n+2*m+5)
  change rnum _ _≤ N
  apply Nat.sInf_le
  refine ⟨by dsimp [N];omega,?_⟩
  intro G
  specialize forest N (n+1) (m+2) (by omega) (by omega) (by dsimp [N];omega) G
  have size:n+2*m+5≤ Fintype.card (Fin N):=by rw [Fintype.card_fin];exact le_max_right .. 
  rcases forest with stars|stars
  ·exact Z321 G n m hm hmn size stars
  ·simpa using (Z321 Gᶜ n m hm hmn size stars).symm
 ·have low:=lowerBound 2 n m hmn (by decide)
  omega
lemma fourSpine (n m:ℕ) (hm:2≤ m) (hmn:m≤ n):
  rnum (Link 2 n m) (Link 2 n m)=
   max (2*n+3) (n+2*m+5):=by
 apply Z322 _ n m hm hmn
 intro N s t hs ht h G
 exact disjointStars N s t hs ht (by omega) G
structure Scene {V:Type*} [DecidableEq V] (G:SimpleGraph V) (n m:ℕ) where
 u:V
 v:V
 A:Finset V
 B:Finset V
 W:Finset V
 tag:V→ℕ
 ta:∀ x∈A,tag x=0
 tb:∀ x∈B,tag x=1
 tw:∀ x∈W,tag x=2
 tu:tag u=3
 tv:tag v=4
 ac:A.card=n+2
 bc:B.card=m+3
 wc:m+1≤ W.card
 wl:n≤ W.card+m+2
 hm:2≤ m
 hn:m≤ n
 au:∀ x∈A,G.Adj u x
 bv:∀ x∈B,G.Adj v x
 noR:¬(Link 3 n m).IsContained G
 noB:¬(Link 3 n m).IsContained Gᶜ
lemma Z325 {V:Type*} [DecidableEq V] (S:Finset V) (L:List V)
  (h:L.length<S.card):∃ x∈S,x∉L:=by
 obtain ⟨x,hx⟩:=Finset.sdiff_nonempty_of_card_lt_card ((List.toFinset_card_le (l:=L)).trans_lt h)
 obtain ⟨hs,hl⟩:=Finset.mem_sdiff.mp hx
 exact ⟨x,hs,fun h=>hl (List.mem_toFinset.mpr h)⟩
lemma Z326 {V:Type*} [DecidableEq V] (S:Finset V) (L:List V) (n:ℕ)
  (h:n+L.length≤ S.card):n≤(S\L.toFinset).card:=by
 rw [Finset.card_sdiff]
 have hi:=Finset.card_le_card (Finset.inter_subset_left:L.toFinset∩S⊆L.toFinset)
 have:=List.toFinset_card_le (l:=L)
 omega
lemma Z327 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (n m:ℕ)
  (a b c d e f:V) (L R:Finset V) (D E:List V)
  (nd:[a,b,c,d,e,f].Nodup) (ch:[a,b,c,d,e,f].IsChain G.Adj)
  (sc:n+D.length≤ L.card) (tc:m+E.length≤ R.card) (dis:Disjoint L R)
  (left:∀ x∈L,x∉D→ x∉[a,b,c,d,e,f]∧G.Adj a x)
  (right:∀ x∈R,x∉E→ x∉[a,b,c,d,e,f]∧G.Adj f x):(Link 3 n m).IsContained G:=by
 apply Z22 G 3 n m (by decide) [a,b,c,d,e,f] rfl nd ch a f rfl rfl
  (L\D.toFinset) (R\E.toFinset) (Z326 _ _ _ sc) (Z326 _ _ _ tc)
  (dis.mono Finset.sdiff_subset Finset.sdiff_subset)
 ·intro x hx;obtain ⟨hl,hd⟩:=Finset.mem_sdiff.mp hx
  exact left x hl (fun h=>hd (List.mem_toFinset.mpr h))
 ·intro x hx;obtain ⟨hr,he⟩:=Finset.mem_sdiff.mp hx
  exact right x hr (fun h=>he (List.mem_toFinset.mpr h))
set_option maxHeartbeats 1600000 in
lemma Z328 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (A B:Finset V)
  (ac:3≤ A.card) (bc:3≤ B.card)
  (nored:∀ a∈A,∀ c∈A,a≠c→∀ b∈B,∀ d∈B,b≠d→ G.Adj a b→ G.Adj c b→¬G.Adj c d)
  (apart:Disjoint A B):
  ∃ a∈A,∃ c∈A,a≠c∧∃ b∈B,∃ d∈B,b≠d∧Gᶜ.Adj a b∧Gᶜ.Adj c b∧Gᶜ.Adj c d:=by
 classical
 obtain ⟨x,hx,_⟩:=Z325 A [] (by simp only [List.length_nil,List.length_cons];omega)
 obtain ⟨y,hy,yx⟩:=Z325 A [x] (by simp only [List.length_nil,List.length_cons];omega)
 obtain ⟨z,hz,zxy⟩:=Z325 A [x,y] (by simp only [List.length_nil,List.length_cons];omega)
 obtain ⟨b,hb,_⟩:=Z325 B [] (by simp only [List.length_nil,List.length_cons];omega)
 obtain ⟨d,hd,db⟩:=Z325 B [b] (by simp only [List.length_nil,List.length_cons];omega)
 obtain ⟨e,he,ebd⟩:=Z325 B [b,d] (by simp only [List.length_nil,List.length_cons];omega)
 simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at yx zxy db ebd
 have sep:=Finset.disjoint_left.mp apart
 have color (a) (ha:a∈A) (b) (hb:b∈B):G.Adj a b∨Gᶜ.Adj a b:=
  (Classical.em _).imp_right (fun no=>⟨fun eq=>by subst b;exact sep ha hb,no⟩)
 by_contra absent
 have no:∀ a∈A,∀ c∈A,a≠c→∀ b∈B,∀ d∈B,b≠d→ Gᶜ.Adj a b→ Gᶜ.Adj c b→¬Gᶜ.Adj c d:=
  fun a ha c hc ac b hb d hd bd ab cb cd=>absent ⟨a,ha,c,hc,ac,b,hb,d,hd,bd,ab,cb,cd⟩
 have row (b d:V) (hb:b∈B) (hd:d∈B) (bd:b≠d):¬(G.Adj x b↔ G.Adj x d):=by
  intro same
  have force (K:SimpleGraph V)
    (ban:∀ a∈A,∀ c∈A,a≠c→∀ b∈B,∀ d∈B,b≠d→ K.Adj a b→ K.Adj c b→¬K.Adj c d)
    (xb:K.Adj x b) (xd:K.Adj x d) (a) (ha:a∈A) (ax:a≠x):
    ¬K.Adj a b∧¬K.Adj a d:=
   ⟨fun ab=>ban a ha x hx ax b hb d hd bd ab xb xd,fun ad=>ban a ha x hx ax d hd b hb bd.symm ad xd xb⟩
  by_cases xb:G.Adj x b
  ·obtain ⟨nyb,nyd⟩:=force G nored xb (same.mp xb) y hy yx
   obtain ⟨nzb,nzd⟩:=force G nored xb (same.mp xb) z hz zxy.1
   exact no z hz y hy zxy.2 b hb d hd bd ((color z hz b hb).resolve_left nzb)
    ((color y hy b hb).resolve_left nyb) ((color y hy d hd).resolve_left nyd)
  ·have blue:∀ a∈A,∀ c∈A,a≠c→∀ b∈B,∀ d∈B,b≠d→ Gᶜ.Adj a b→ Gᶜ.Adj c b→¬Gᶜ.Adj c d:=no
   have hxb:=(color x hx b hb).resolve_left xb
   have hxd:=(color x hx d hd).resolve_left (fun h=>xb (same.mpr h))
   obtain ⟨nyb,nyd⟩:=force Gᶜ blue hxb hxd y hy yx
   obtain ⟨nzb,nzd⟩:=force Gᶜ blue hxb hxd z hz zxy.1
   exact nored z hz y hy zxy.2 b hb d hd bd ((color z hz b hb).resolve_right nzb)
    ((color y hy b hb).resolve_right nyb) ((color y hy d hd).resolve_right nyd)
 have h₁:=row b d hb hd (Ne.symm db)
 have h₂:=row b e hb he (Ne.symm ebd.1)
 have h₃:=row d e hd he (Ne.symm ebd.2)
 tauto
lemma Z329 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (a c b d:V) (ha:a∈s.A) (hc:c∈s.A) (hb:b∈s.B) (hd:d∈s.B)
  (acx:a≠c) (bdx:b≠d) (ab:G.Adj a b) (cb:G.Adj c b) (cd:G.Adj c d):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 apply s.noR
 apply Z327 G n m s.u a b c d s.v s.A s.B [a,c] [b,d]
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
 ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
 ·simp only [List.length_cons,List.length_nil];omega
 ·simp only [List.length_cons,List.length_nil];omega
 ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z330 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (a a' b b':V) (ha:a∈s.A) (hc:a'∈s.A) (hb:b∈s.B) (hd:b'∈s.B)
  (aa:G.Adj a a') (ab:G.Adj a b) (bb:G.Adj b b'):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 have nea:=aa.ne
 have neb:=bb.ne
 apply s.noR
 apply Z327 G n m s.u a' a b b' s.v s.A s.B [a,a'] [b,b']
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
 ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
 ·simp only [List.length_cons,List.length_nil];omega
 ·simp only [List.length_cons,List.length_nil];omega
 ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z331 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (A' B':Finset V) (asub:A'⊆s.A) (bsub:B'⊆s.B) (a3:3≤ A'.card) (b3:3≤ B'.card):
  ∃ a∈A',∃ c∈A',a≠c∧∃ b∈B',∃ d∈B',b≠d∧Gᶜ.Adj a b∧Gᶜ.Adj c b∧Gᶜ.Adj c d:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 apply Z328 G A' B' a3 b3
 ·intro a ha c hc ac b hb d hd bd ab cb cd
  exact Z329 s a c b d (asub ha) (asub hc) (bsub hb) (bsub hd) ac bd ab cb cd
 ·apply Finset.disjoint_left.mpr;intro x h h'
  have:=ta x (asub h);have:=tb x (bsub h');omega
set_option maxHeartbeats 1600000 in
lemma Z332 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (cross:∀ a∈s.A,∀ b∈s.B,Gᶜ.Adj a b):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 by_cases ex:∃ b∈s.B,∃ w∈insert s.u s.W,Gᶜ.Adj b w
 ·obtain ⟨b,hb,w,hw,bw⟩:=ex
  have sepw:w∉s.A∧w∉s.B:=by simp only [Finset.mem_insert] at hw;grind
  obtain ⟨c,hc,dc⟩:=Z325 s.B [b] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
  obtain ⟨d,hd,dd⟩:=Z325 s.B [b,c] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
  obtain ⟨a,ha,da⟩:=Z325 s.A [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨f,hf,df⟩:=Z325 s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at df
  obtain ⟨g,hg,dg⟩:=Z325 s.A [a,f] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dg
  apply s.noB
  apply Z327 Gᶜ n m b a c f d g (insert w s.A) s.B [a,f,g] [b,c,d]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·rw [Finset.card_insert_of_notMem (by grind:w∉s.A)];simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h; grind
  ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·have all (b) (hb:b∈s.B) (w) (hw:w∈insert s.u s.W):G.Adj b w:=by
   by_contra no
   apply ex
   exact ⟨b,hb,w,hw,⟨by simp only [Finset.mem_insert] at hw;grind,no⟩⟩
  have bu (b) (hb:b∈s.B):=all b hb s.u (Finset.mem_insert_self ..)
  have bw (b) (hb:b∈s.B) (w) (hw:w∈s.W):=all b hb w (Finset.mem_insert_of_mem hw)
  obtain ⟨b,hb,db⟩:=Z325 s.B [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨c,hc,dc⟩:=Z325 s.B [b] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
  obtain ⟨d,hd,dd⟩:=Z325 s.B [b,c] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
  obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
  apply s.noR
  apply Z327 G n m s.u b s.v c w d s.A s.W [] [w]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z333 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m):
  ∃ a∈s.A,∃ b∈s.B,G.Adj a b:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 by_contra! no
 apply Z332 s
 intro a ha b hb
 exact ⟨by grind,no a ha b hb⟩
lemma Z334 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (a b:V) (ha:a∈s.A) (hb:b∈s.B)
  (aedge:∃ t∈s.A,G.Adj a t) (bedge:∃ t∈s.B,G.Adj b t):
  Gᶜ.Adj a b:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 obtain ⟨x,hx,ax⟩:=aedge
 obtain ⟨y,hy,byx⟩:=bedge
 exact ⟨by grind,fun ab=>Z330 s a x b y ha hx hb hy ax ab byx⟩
set_option maxHeartbeats 1600000 in
lemma Z335 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (x y:V) (hx:x∈s.A) (hy:y∈s.B)
  (xi:∀ a∈s.A,x≠a→ Gᶜ.Adj x a) (yi:∀ b∈s.B,y≠b→ Gᶜ.Adj y b):
  ∀ w∈insert s.v s.W,G.Adj x w:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 intro w hw
 by_contra neg
 have xw:Gᶜ.Adj x w:=⟨by simp only [Finset.mem_insert] at hw;grind,neg⟩
 have wout:w∉s.A∧w∉s.B:=by simp only [Finset.mem_insert] at hw;grind
 obtain ⟨a,ha,c,hc,ac',b,hb,d,hd,bd,ab,cb,cd⟩:=Z331 s (s.A.erase x) (s.B.erase y) (Finset.erase_subset ..) (Finset.erase_subset ..) (by rw [Finset.card_erase_of_mem hx];omega) (by rw [Finset.card_erase_of_mem hy];omega)
 simp only [Finset.mem_erase] at ha hc hb hd
 apply s.noB
 apply Z327 Gᶜ n m x a b c d y (insert w s.A) s.B [x,a,c] [y,b,d]
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
 ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
 ·rw [Finset.card_insert_of_notMem (by grind:w∉s.A)];simp only [List.length_cons,List.length_nil];omega
 ·simp only [List.length_cons,List.length_nil];omega
 ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h; grind
 ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z336 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (x w b:V) (hx:x∈s.A) (hw:w∈s.W) (hb:b∈s.B) (xw:G.Adj x w)
  (active:∃ t∈s.B,G.Adj b t):
  Gᶜ.Adj w b:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 refine ⟨by grind,?_⟩
 intro wb
 obtain ⟨d,hd,bd⟩:=active
 have ne:=bd.ne
 apply s.noR
 apply Z327 G n m s.u x w b d s.v s.A s.B [x] [b,d]
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
 ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
 ·simp only [List.length_cons,List.length_nil];omega
 ·simp only [List.length_cons,List.length_nil];omega
 ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
set_option maxHeartbeats 1600000 in
lemma Z337 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (x y:V) (hx:x∈s.A) (hy:y∈s.B)
  (xi:∀ a∈s.A,x≠a→ Gᶜ.Adj x a) (yi:∀ b∈s.B,y≠b→ Gᶜ.Adj y b):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 have xany:=Z335 s x y hx hy xi yi
 have xw (w) (hw:w∈s.W):=xany w (Finset.mem_insert_of_mem hw)
 by_cases bactive:∃ b∈s.B,∃ d∈s.B,G.Adj b d
 ·obtain ⟨b,hb,d,hd,bd⟩:=bactive
  have bdne:=bd.ne
  have byne:b≠y:=by intro e;subst b; exact (yi d hd bdne).2 bd
  have dyne:d≠y:=by intro e;subst d; exact (yi b hb bdne.symm).2 bd.symm
  by_cases aactive:∃ a∈s.A,∃ c∈s.A,G.Adj a c
  ·obtain ⟨a,ha,c,hc,ar⟩:=aactive
   have ax:a≠x:=by intro e;subst a;exact (xi c hc ar.ne).2 ar
   have ab:=Z334 s a b ha hb ⟨c,hc,ar⟩ ⟨d,hd,bd⟩
   obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
   have wb:=Z336 s x w b hx hw hb (xw w hw) ⟨d,hd,bd⟩
   have wd:=Z336 s x w d hx hw hd (xw w hw) ⟨b,hb,bd.symm⟩
   apply s.noB
   apply Z327 Gᶜ n m x a b w d y s.A s.B [x,a] [b,d,y]
   ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
   ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
   ·simp only [List.length_cons,List.length_nil];omega
   ·simp only [List.length_cons,List.length_nil];omega
   ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·have iso (a) (ha:a∈s.A) (c) (hc:c∈s.A) (ne:a≠c):Gᶜ.Adj a c:=⟨ne,fun h=>aactive ⟨a,ha,c,hc,h⟩⟩
   have aw (a) (ha:a∈s.A) (w) (hw:w∈s.W):=Z335 s a y ha hy (iso a ha) yi w (Finset.mem_insert_of_mem hw)
   obtain ⟨a,ha,f,hf,af⟩:=Z333 s
   obtain ⟨c,hc,dc⟩:=Z325 s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
   obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
   apply s.noR
   apply Z327 G n m s.u c w a f s.v s.A s.B [a,c] [f]
   ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
   ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
   ·simp only [List.length_cons,List.length_nil];omega
   ·simp only [List.length_cons,List.length_nil];omega
   ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·have iso (a) (ha:a∈s.B) (c) (hc:c∈s.B) (ne:a≠c):Gᶜ.Adj a c:=⟨ne,fun h=>bactive ⟨a,ha,c,hc,h⟩⟩
  obtain ⟨a,ha,c,hc,ac',q,hq,r,hr,qr,aq,cq,cr⟩:=Z331 s (s.A.erase x) s.B (Finset.erase_subset ..) (fun _ h=>h) (by rw [Finset.card_erase_of_mem hx];omega) (by omega)
  simp only [Finset.mem_erase] at ha hc
  have all (b) (hb:b∈s.B) (bq:b≠q) (w) (hw:w∈s.W):G.Adj b w:=by
   by_contra no
   have bw:Gᶜ.Adj b w:=⟨by grind,no⟩
   obtain ⟨d,hd,dd⟩:=Z325 s.B [b,q] (by simp only [List.length_nil,List.length_cons];omega)
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
   obtain ⟨e,he,de⟩:=Z325 s.B [b,q,d] (by simp only [List.length_nil,List.length_cons];omega)
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at de
   apply s.noB
   apply Z327 Gᶜ n m x a q d e b s.A (insert w s.B) [x,a] [q,d,e,b]
   ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
   ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
   ·simp only [List.length_cons,List.length_nil];omega
   ·rw [Finset.card_insert_of_notMem (by grind:w∉s.B)];simp only [List.length_cons,List.length_nil];omega
   ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
   ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  obtain ⟨b,hb,db⟩:=Z325 s.B [q] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at db
  obtain ⟨d,hd,dd⟩:=Z325 s.B [q,b] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
  obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨z,hz,dz⟩:=Z325 s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dz
  apply s.noR
  apply Z327 G n m s.u x w b z d s.A (insert s.v s.W) [x] [w,z]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·rw [Finset.card_insert_of_notMem (by grind:s.v∉s.W)];simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z338 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (I J:List V) (ai:3+I.length≤ s.A.card) (bj:3+J.length≤ s.B.card):
  ∃ a c b d,a∈s.A∧c∈s.A∧b∈s.B∧d∈s.B∧a∉I∧c∉I∧b∉J∧d∉J∧a≠c∧b≠d∧Gᶜ.Adj a b∧Gᶜ.Adj c b∧Gᶜ.Adj c d:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 obtain ⟨a,ha,c,hc,ac',b,hb,d,hd,bd,ab,cb,cd⟩:=Z331 s (s.A\I.toFinset) (s.B\J.toFinset) Finset.sdiff_subset Finset.sdiff_subset (Z326 _ _ _ ai) (Z326 _ _ _ bj)
 simp only [Finset.mem_sdiff,List.mem_toFinset] at ha hc hb hd
 exact ⟨a,c,b,d,ha.1,hc.1,hb.1,hd.1,ha.2,hc.2,hb.2,hd.2,ac',bd,ab,cb,cd⟩
set_option maxHeartbeats 1600000 in
lemma Z339 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (x z f:V) (hx:x∈s.A) (hz:z∈s.B) (hf:f∈s.B) (zf:G.Adj z f)
  (xi:∀ a∈s.A,x≠a→ Gᶜ.Adj x a) (zi:∀ b∈s.B,z≠b→ f≠b→ Gᶜ.Adj z b)
  (active:∀ b∈s.B,∃ t∈s.B,G.Adj b t):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 have zne:=zf.ne
 have common (w) (hw:w∈s.W) (xw:G.Adj x w) (zw:G.Adj z w):False:=by
  apply s.noR
  apply Z327 G n m s.u x w z f s.v s.A s.B [x] [z,f]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 have separate (w t) (hw:w∈s.W) (ht:t∈s.W) (wt:w≠t) (xw:Gᶜ.Adj x w) (zt:Gᶜ.Adj z t):False:=by
  obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩:=Z338 s [x] [z,f] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
  apply s.noB
  apply Z327 Gᶜ n m x a b c d z (insert w s.A) (insert t s.B) [x,a,c] [z,f,b,d]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·rw [Finset.card_insert_of_notMem (by grind:w∉s.A)];simp only [List.length_cons,List.length_nil];omega
  ·rw [Finset.card_insert_of_notMem (by grind:t∉s.B)];simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h; simp only [Finset.mem_insert] at h'; grind
  ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 by_cases redall:∀ w∈s.W,G.Adj x w
 ·have wb (w) (hw:w∈s.W) (b) (hb:b∈s.B):=Z336 s x w b hx hw hb (redall w hw) (active b hb)
  obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩:=Z338 s [x] [z,f] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
  obtain ⟨g,hg,dg⟩:=Z325 s.B [z,f,b] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dg
  obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨t,ht,dt⟩:=Z325 s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dt
  apply s.noB
  apply Z327 Gᶜ n m x a b w g z s.A (insert t s.B) [x,a] [z,f,b,g]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·rw [Finset.card_insert_of_notMem (by grind:t∉s.B)];simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·push_neg at redall
  obtain ⟨w,hw,nx⟩:=redall
  have xb:Gᶜ.Adj x w:=⟨by grind,nx⟩
  have total (t) (ht:t∈s.W):G.Adj z t:=by
   by_contra nz
   have zt:Gᶜ.Adj z t:=⟨by grind,nz⟩
   have same:w=t:=by by_contra ne;exact separate w t hw ht ne xb zt
   obtain ⟨k,hk,dk⟩:=Z325 s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dk
   by_cases xr:G.Adj x k
   ·by_cases zr:G.Adj z k
    ·exact common k hk xr zr
    ·exact separate w k hw hk (Ne.symm dk) xb ⟨by grind,zr⟩
   ·exact separate k t hk ht (by grind) ⟨by grind,xr⟩ zt
  have aw (a) (ha:a∈s.A) (j) (hj:j∈s.W):Gᶜ.Adj a j:=by
   refine ⟨by grind,?_⟩
   intro aj
   apply s.noR
   apply Z327 G n m s.u a j z f s.v s.A s.B [a] [z,f]
   ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
   ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
   ·simp only [List.length_cons,List.length_nil];omega
   ·simp only [List.length_cons,List.length_nil];omega
   ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
   ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩:=Z338 s [] [z,f] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
  obtain ⟨a',ha',da'⟩:=Z325 s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da'
  obtain ⟨j,hj,dj⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨k,hk,dk⟩:=Z325 s.W [j] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dk
  apply s.noB
  apply Z327 Gᶜ n m k a' j a b z s.A s.B [a,a'] [z,f,b]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z340 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (x:V) (hx:x∈s.A) (xi:∀ a∈s.A,x≠a→ Gᶜ.Adj x a)
  (active:∀ b∈s.B,∃ t∈s.B,G.Adj b t):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 obtain ⟨a,ha,b,hb,ab⟩:=Z333 s
 obtain ⟨f,hf,bf⟩:=active b hb
 have bn:=bf.ne
 apply Z339 s x f b hx hf hb bf.symm xi _ active
 intro d hd fd bd
 refine ⟨fd,?_⟩
 intro red
 apply s.noR
 apply Z327 G n m s.u a b f d s.v s.A s.B [a] [b,f,d]
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
 ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
 ·simp only [List.length_cons,List.length_nil];omega
 ·simp only [List.length_cons,List.length_nil];omega
 ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
set_option maxHeartbeats 1600000 in
lemma Z341 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (b y:V) (hb:b∈s.B) (hy:y∈s.B) (byne:b≠y) (P:Finset V) (pa:P⊆s.A)
  (bp:∀ x∈P,Gᶜ.Adj b x) (size:n+3≤ P.card+s.W.card)
  (yi:∀ z∈s.B,y≠z→ Gᶜ.Adj y z) (wb:∀ w∈s.W,∀ z∈s.B,Gᶜ.Adj w z):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 obtain ⟨c,hc,dc⟩:=Z325 s.B [b,y] (by simp only [List.length_nil,List.length_cons];omega)
 simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
 obtain ⟨d,hd,dd⟩:=Z325 s.B [b,y,c] (by simp only [List.length_nil,List.length_cons];omega)
 simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
 obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
 obtain ⟨z,hz,dz⟩:=Z325 s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
 simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dz
 obtain ⟨t,ht,dt⟩:=Z325 s.W [w,z] (by simp only [List.length_nil,List.length_cons];omega)
 simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dt
 let L:=P∪s.W.erase t
 have lp (a):a∈L↔ a∈P∨(a≠t∧a∈s.W):=by simp [L]
 have ptag (a) (ha:a∈P):=ta a (pa ha)
 have dis:Disjoint P (s.W.erase t):=by apply Finset.disjoint_left.mpr;intro x h1 h2;have hh:=Finset.mem_erase.mp h2;grind
 have lc:n+2≤ L.card:=by dsimp [L];rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem ht];omega
 apply s.noB
 apply Z327 Gᶜ n m b w c z d y L (insert t s.B) [w,z] [b,c,d,y]
 ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
 ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
 ·simp only [List.length_cons,List.length_nil];omega
 ·rw [Finset.card_insert_of_notMem (by grind:t∉s.B)];simp only [List.length_cons,List.length_nil];omega
 ·apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
 ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
set_option maxHeartbeats 1600000 in
lemma Z342 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (y:V) (hy:y∈s.B) (yi:∀ b∈s.B,y≠b→ Gᶜ.Adj y b)
  (active:∀ a∈s.A,∃ x∈s.A,G.Adj a x) (wb:∀ w∈s.W,∀ z∈s.B,Gᶜ.Adj w z):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 by_cases red:∃ b∈s.B,∃ d∈s.B,G.Adj b d
 ·obtain ⟨b,hb,d,hd,bd⟩:=red
  have byne:b≠y:=by intro e;subst b;exact (yi d hd bd.ne).2 bd
  apply Z341 s b y hb hy byne s.A (fun _ h=>h) _ (by omega) yi wb
  intro a ha
  exact (Z334 s a b ha hb (active a ha) ⟨d,hd,bd⟩).symm
 have complete (b) (hb:b∈s.B) (d) (hd:d∈s.B) (ne:b≠d):Gᶜ.Adj b d:=⟨ne,fun e=>red ⟨b,hb,d,hd,e⟩⟩
 let P:=fun b=>s.A.filter (fun a=>¬G.Adj b a)
 let R:=fun b=>s.A.filter (G.Adj b)
 have sum (b):(R b).card+(P b).card=s.A.card:=Finset.card_filter_add_card_filter_not ..
 have low (b) (hb:b∈s.B):(P b).card+s.W.card<n+3:=by
  by_contra! size
  obtain ⟨d,hd,dd⟩:=Z325 s.B [b] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
  apply Z341 s b d hb hd (Ne.symm dd) (P b) (Finset.filter_subset ..) _ size (complete d hd) wb
  intro x hx
  obtain ⟨ha,neg⟩:=Finset.mem_filter.mp hx
  exact ⟨by grind,neg⟩
 have red3 (b) (hb:b∈s.B):3≤(R b).card:=by have:=sum b;have:=low b hb;omega
 have dis {b d} (hb:b∈s.B) (hd:d∈s.B) (bd:b≠d):Disjoint (R b) (R d):=by
  apply Finset.disjoint_left.mpr
  intro a ha had
  obtain ⟨aa,ba⟩:=Finset.mem_filter.mp ha
  obtain ⟨_,da⟩:=Finset.mem_filter.mp had
  obtain ⟨c,hc,cn⟩:=Z325 (R b) [a] (by have:=red3 b hb;simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨ca,bc'⟩:=Finset.mem_filter.mp hc
  have ne:c≠a:=by simpa using cn
  exact Z329 s c a b d ca aa hb hd ne bd bc'.symm ba.symm da.symm
 let T:=s.B.erase y
 have lower:=Finset.card_nsmul_le_sum T (fun b=>(R b).card) 3 (fun b h=>red3 b (Finset.mem_erase.mp h).2)
 have un:(T.biUnion R).card=∑ b∈T,(R b).card:=Finset.card_biUnion (by
  intro b hb d hd bd
  exact dis (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hd).2 bd)
 have sub:T.biUnion R⊆P y:=by
  intro a ha
  obtain ⟨b,hb,ab⟩:=Finset.mem_biUnion.mp ha
  obtain ⟨byne,bh⟩:=Finset.mem_erase.mp hb
  obtain ⟨aa,ba⟩:=Finset.mem_filter.mp ab
  exact Finset.mem_filter.mpr ⟨aa,fun ya=>Finset.disjoint_left.mp (dis bh hy byne) ab (Finset.mem_filter.mpr ⟨aa,ya⟩)⟩
 have tc:T.card+1=s.B.card:=Finset.card_erase_add_one hy
 have le:=Finset.card_le_card sub
 have wl:=s.wl
 have bound:=low y hy
 simp only [nsmul_eq_mul,Nat.cast_id] at lower
 omega
set_option maxHeartbeats 1600000 in
lemma Z343 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m) (y:V) (hy:y∈s.B) (yi:∀ b∈s.B,y≠b→ Gᶜ.Adj y b) (active:∀ a∈s.A,∃ x∈s.A,G.Adj a x):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 have avoid (a w b:V) (ha:a∈s.A) (hw:w∈s.W) (hb:b∈s.B) (aw:G.Adj a w) (wb:G.Adj w b):False:=by
  obtain ⟨c,hc,ca⟩:=active a ha
  have ne:=ca.ne
  apply s.noR
  apply Z327 G n m s.u c a w b s.v s.A s.B [a,c] [b]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 by_cases left:∀ w∈s.W,∀ a∈s.A,Gᶜ.Adj w a
 ·
  obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩:=Z338 s [] [y] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
  obtain ⟨f,hf,df⟩:=Z325 s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at df
  obtain ⟨w,hw,dw⟩:=Z325 s.W [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨t,ht,dt⟩:=Z325 s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dt
  apply s.noB
  apply Z327 Gᶜ n m w f t a b y s.A s.B [f,a] [b,y]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
 ·push_neg at left
  obtain ⟨w,hw,f,hf,nblue⟩:=left
  have fw:G.Adj f w:=by by_contra neg;exact nblue ⟨by grind,fun e=>neg e.symm⟩
  have wb (b) (hb:b∈s.B):Gᶜ.Adj w b:=⟨by grind,fun e=>avoid f w b hf hw hb fw e⟩
  apply Z342 s y hy yi active
  intro t ht g hg
  refine ⟨by grind,?_⟩
  intro tg
  have twne:t≠w:=by rintro rfl;exact (wb g hg).2 tg
  have ta' (a) (ha:a∈s.A):Gᶜ.Adj t a:=⟨by grind,fun h=>avoid a t g ha ht hg h.symm tg⟩
  obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩:=Z338 s [] [] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
  apply s.noB
  apply Z327 Gᶜ n m t a b c d w s.A s.B [a,c] [b,d]
  ·simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  ·simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  ·simp only [List.length_cons,List.length_nil];omega
  ·simp only [List.length_cons,List.length_nil];omega
  ·apply Finset.disjoint_left.mpr;intro zL h h'; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  ·intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
lemma Z344 {V:Type*} [DecidableEq V] {G:SimpleGraph V} {n m:ℕ}
  (s:Scene G n m):
  False:=by
 classical
 have ta:=s.ta
 have tb:=s.tb
 have tw:=s.tw
 have tu:=s.tu
 have tv:=s.tv
 have ac:=s.ac
 have bc:=s.bc
 have wc:=s.wc
 have hm:=s.hm
 have hn:=s.hn
 have au:=s.au
 have bv:=s.bv
 have rs {x y:V} (h:G.Adj x y):=h.symm
 have bs {x y:V} (h:Gᶜ.Adj x y):=h.symm
 by_cases ai:∃ x∈s.A,∀ a∈s.A,x≠a→ Gᶜ.Adj x a
 ·obtain ⟨x,hx,xi⟩:=ai
  by_cases bi:∃ y∈s.B,∀ b∈s.B,y≠b→ Gᶜ.Adj y b
  ·obtain ⟨y,hy,yi⟩:=bi;exact Z337 s x y hx hy xi yi
  ·apply Z340 s x hx xi
   intro b hb
   by_contra! no
   exact bi ⟨b,hb,fun y hy ne=>⟨ne,no y hy⟩⟩
 ·have active (a) (ha:a∈s.A):∃ x∈s.A,G.Adj a x:=by
   by_contra! no
   exact ai ⟨a,ha,fun x hx ne=>⟨ne,no x hx⟩⟩
  by_cases bi:∃ y∈s.B,∀ b∈s.B,y≠b→ Gᶜ.Adj y b
  ·obtain ⟨y,hy,yi⟩:=bi;exact Z343 s y hy yi active
  ·apply Z332 s
   intro a ha b hb
   apply Z334 s a b ha hb (active a ha)
   by_contra! no
   exact bi ⟨b,hb,fun y hy ne=>⟨ne,no y hy⟩⟩
lemma Z345 {V:Type*} [DecidableEq V] [Fintype V] (G:SimpleGraph V)
  (n m:ℕ) (hm:2≤ m) (hn:m≤ n) (h1:n+2*m+8≤ Fintype.card V) (h2:2*n+5≤ Fintype.card V)
  (stars:starPair G (n+2) (m+3)):
  (Link 3 n m).IsContained G∨(Link 3 n m).IsContained Gᶜ:=by
 classical
 by_contra absent
 have red:¬(Link 3 n m).IsContained G:=fun h=>absent (Or.inl h)
 have blue:¬(Link 3 n m).IsContained Gᶜ:=fun h=>absent (Or.inr h)
 obtain ⟨u,v,A,B,uv,dis,uA,uB,vA,vB,ac,bc,au,bv⟩:=stars
 let W:=(insert u (insert v (A∪B)))ᶜ
 have wmem (w:V):w∈W↔ w≠u∧w≠v∧w∉A∧w∉B:=by simp [W]
 have wc:=Finset.card_compl_add_card (insert u (insert v (A∪B)))
 rw [Finset.card_insert_of_notMem (by simp [uv,uA,uB]),Finset.card_insert_of_notMem (by simp [vA,vB]),
  Finset.card_union_of_disjoint dis] at wc
 change W.card+_=Fintype.card V at wc
 let tag (x:V):ℕ:=if x∈A then 0 else if x∈B then 1 else if x=u then 3 else if x=v then 4 else 2
 have ts (x:V) (ha:x∈B):tag x=1:=by
  have na:=Finset.disjoint_left.mp dis.symm ha
  simp [tag,ha,na]
 have tw (x:V) (ha:x∈W):tag x=2:=by
  obtain ⟨xu,xv,xa,xb⟩:=(wmem x).mp ha
  simp [tag,xu,xv,xa,xb]
 apply Z344 (G:=G) (n:=n) (m:=m)
 exact ⟨u,v,A,B,W,tag,fun x h=>by simp [tag,h],ts,tw,by simp [tag,uA,uB],
  by simp [tag,vA,vB,Ne.symm uv],ac,bc,by omega,by omega,hm,hn,au,bv,red,blue⟩
lemma Z346
  (forest:∀ (N s t:ℕ),3≤ s→3≤ t→ max (2*max s t+1) (max s t+2*min s t)≤ N→
   ∀ G:SimpleGraph (Fin N),
   let pair:=fun (K:SimpleGraph (Fin N))=>
    ∃ (u v:Fin N) (A B:Finset (Fin N)),u≠v∧Disjoint A B∧u∉A∧u∉B∧v∉A∧v∉B∧
     A.card=s∧B.card=t∧(∀ a∈A,K.Adj u a)∧∀ b∈B,K.Adj v b
   pair G∨pair Gᶜ)
  (n m:ℕ) (hm:2≤ m) (hmn:m≤ n):
  rnum (Link 3 n m) (Link 3 n m)=
   max (2*n+5) (n+2*m+8):=by
 classical
 apply le_antisymm
 ·let N:=max (2*n+5) (n+2*m+8)
  change rnum _ _≤ N
  apply Nat.sInf_le
  refine ⟨by dsimp [N];omega,?_⟩
  intro G
  specialize forest N (n+2) (m+3) (by omega) (by omega) (by dsimp [N];omega) G
  have h1:n+2*m+8≤ Fintype.card (Fin N):=by rw [Fintype.card_fin];exact le_max_right ..
  have h2:2*n+5≤ Fintype.card (Fin N):=by rw [Fintype.card_fin];exact le_max_left ..
  rcases forest with stars|stars
  ·exact Z345 G n m hm hmn h1 h2 stars
  ·simpa using (Z345 Gᶜ n m hm hmn h1 h2 stars).symm
 ·have low:=lowerBound 3 n m hmn (by decide)
  omega
lemma sixSpine (n m:ℕ) (hm:2≤ m) (hmn:m≤ n):
  rnum (Link 3 n m) (Link 3 n m)=
   max (2*n+5) (n+2*m+8):=by
 apply Z346 _ n m hm hmn
 intro N s t hs ht h G
 exact disjointStars N s t hs ht (by omega) G

-- 二部图交替路径
def Z348 {α β:Type*} (R:α→β→ Prop):β⊕α→β⊕α→ Prop
 | .inl y,.inr x=>R x y
 | .inr x,.inl y=>R x y
 | _,_=>False
lemma Z349 {α β:Type*} (R:α→β→ Prop) {a b} (h:Z348 R a b):
  Z348 R b a:=by cases a <;> cases b <;> exact h
def Z350 {α β:Type*} (R:α→β→ Prop) (d:β) (P:List (β⊕α)):Prop:=
 P.head?=some (.inl d)∧(∃ x,P.getLast?=some (.inr x))∧P.Nodup∧P.IsChain (Z348 R)
def Z351 {α β:Type*} (L:List (β×α)):List (β⊕α):=
 L.flatMap (fun e=>[Sum.inl e.1,Sum.inr e.2])
lemma Z352 {α β:Type*} {R:α→β→ Prop} (y:β) (P:List (β⊕α))
  (last:∃ x,(Sum.inl y::P).getLast?=some (.inr x))
  (chain:(Sum.inl y::P).IsChain (Z348 R)):
  ∃ L:List (β×α),Z351 L=Sum.inl y::P:=by
 cases P with
 | nil=>obtain ⟨x,h⟩:=last; simp at h
 | cons a P=>
  cases a with
  | inl v=>exact False.elim (List.isChain_cons_cons.mp chain).1
  | inr x=>
   cases P with
   | nil=>exact ⟨[(y,x)],rfl⟩
   | cons b tail=>
    cases b with
    | inr a=>exact False.elim (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
    | inl w=>
     obtain ⟨L,h⟩:=Z352 w tail (by simpa using last) (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).2
     refine ⟨(y,x)::L,?_⟩
     change Sum.inl y::Sum.inr x::Z351 L=_
     rw [h]
termination_by P.length
lemma Z353 {α β:Type*} (L:List (β×α)) (y:β):
  Sum.inl y∈Z351 L↔ y∈L.map Prod.fst:=by
 induction L with
 | nil=>simp [Z351]
 | cons e L ih=>
  change (Sum.inl y∈Sum.inl e.1::Sum.inr e.2::Z351 L)↔_
  simp [ih]
lemma Z354 {α β:Type*} (L:List (β×α)) (x:α):
  Sum.inr x∈Z351 L↔ x∈L.map Prod.snd:=by
 induction L with
 | nil=>simp [Z351]
 | cons e L ih=>
  change (Sum.inr x∈Sum.inl e.1::Sum.inr e.2::Z351 L)↔_
  simp [ih]
lemma Z355 {α β:Type*} {L:List (β×α)} (nd:(Z351 L).Nodup):
  (L.map Prod.fst).Nodup∧(L.map Prod.snd).Nodup:=by
 induction L with
 | nil=>simp
 | cons e L ih=>
  change (Sum.inl e.1::Sum.inr e.2::Z351 L).Nodup at nd
  obtain ⟨cy,nd⟩:=List.nodup_cons.mp nd
  obtain ⟨cx,nd⟩:=List.nodup_cons.mp nd
  obtain ⟨ay,ax⟩:=ih nd
  simp only [List.map_cons,List.nodup_cons]
  exact ⟨⟨fun h=>cy (List.mem_cons_of_mem _ ((Z353 L _).mpr h)),ay⟩,
   fun h=>cx ((Z354 L _).mpr h),ax⟩
lemma Z356 {α β:Type*} [Fintype α] [Fintype β] (R:α→β→ Prop) (d:β)
  (x:α) (h:R x d):∃ P,Z350 R d P∧∀ Q,Z350 R d Q→ Q.length≤ P.length:=by
 classical
 let lengths:=(Finset.range (Fintype.card (β⊕α)+1)).filter (fun l=>∃ P,Z350 R d P∧P.length=l)
 have member (P) (hp:Z350 R d P):P.length∈lengths:=by
  have sz:=(List.toFinset_card_of_nodup hp.2.2.1).symm.trans_le P.toFinset.card_le_univ
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),P,hp,rfl⟩
 let base:List (β⊕α):=[.inl d,.inr x]
 have ok:Z350 R d base:=⟨rfl,⟨x,rfl⟩,by simp [base],by simpa [base,Z348] using h⟩
 obtain ⟨l,hl,maxi⟩:=lengths.exists_max_image id ⟨_,member base ok⟩
 obtain ⟨P,hp,eq⟩:=(Finset.mem_filter.mp hl).2
 exact ⟨P,hp,fun Q hq=>eq ▸ maxi Q.length (member Q hq)⟩
lemma Z357 {α β:Type*} [DecidableEq α] [DecidableEq β]
  {R:α→β→ Prop} {d:β} {P Q:List (β⊕α)} (hp:Z350 R d P)
  (maxi:∀ T,Z350 R d T→ T.length≤ P.length)
  (z:α) (c:β) (zr:Sum.inr z∉P) (cc:Sum.inl c∉P)
  (head:Q.head?=P.head?) (last:Q.getLast?=P.getLast?) (ch:Q.IsChain (Z348 R))
  (len:Q.length=P.length+2) (seteq:Q.toFinset=insert (Sum.inr z) (insert (Sum.inl c) P.toFinset)):False:=by
 have nd:Q.Nodup:=by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(Q:Multiset (β⊕α)))).mp
  change Q.toFinset.card=Q.length
  rw [seteq,Finset.card_insert_of_notMem (by simp [zr]),Finset.card_insert_of_notMem (by simpa using cc),
   List.toFinset_card_of_nodup hp.2.2.1,len]
 have too:=maxi Q ⟨head.trans hp.1,last ▸ hp.2.1,nd,ch⟩
 omega
lemma Z358 {α β:Type*} [DecidableEq α] [DecidableEq β]
  {R:α→β→ Prop} {d y h:β} {x z:α} (A D:List (β⊕α))
  (hp:Z350 R d (A++(.inl y)::(.inr x)::D))
  (maxi:∀ T,Z350 R d T→ T.length≤(A++(.inl y)::(.inr x)::D).length)
  (zr:Sum.inr z∉A++(.inl y)::(.inr x)::D) (hh:Sum.inl h∉A++(.inl y)::(.inr x)::D)
  (zy:R z y) (zh:R z h) (xh:R x h):False:=by
 let Q:=A++(Sum.inl y)::(Sum.inr z)::(Sum.inl h)::(Sum.inr x)::D
 apply Z357 (Q:=Q) hp maxi z h zr hh
 ·cases A <;> rfl
 ·simp [Q,List.getLast?_append_of_ne_nil,List.cons_ne_nil]
 ·have ⟨start,_,rest⟩:=List.isChain_append_cons_cons.mp hp.2.2.2
  exact List.isChain_append_cons_cons.mpr ⟨start,zy,List.isChain_cons_cons.mpr ⟨zh,List.isChain_cons_cons.mpr ⟨xh,rest⟩⟩⟩
 ·simp [Q]; omega
 ·ext a; simp [Q]; tauto
set_option maxHeartbeats 1600000 in
lemma Z359 {α β:Type*} [DecidableEq α] [DecidableEq β]
  {R:α→β→ Prop} {d y v h:β} {x b z:α} (A M D:List (β⊕α))
  (hp:Z350 R d (A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D)))
  (maxi:∀ T,Z350 R d T→ T.length≤(A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D)).length)
  (zr:Sum.inr z∉A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D))
  (hh:Sum.inl h∉A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D))
  (zy:R z y) (zv:R z v) (xh:R x h) (bh:R b h):False:=by
 let left:=A++[Sum.inl y]
 let middle:=(Sum.inr x)::M
 let right:=(Sum.inr b)::D
 let Q:=(A++[Sum.inl y,Sum.inr z,Sum.inl v])++(middle.reverse++Sum.inl h::right)
 apply Z357 (Q:=Q) hp maxi z h zr hh
 ·cases A <;> rfl
 ·have rhs:A++Sum.inl y::Sum.inr x::(M++Sum.inl v::Sum.inr b::D)=
    (A++[Sum.inl y,Sum.inr x]++M++[Sum.inl v])++right:=by simp [right,List.append_assoc]
  have lhs:Q=(A++[Sum.inl y,Sum.inr z,Sum.inl v]++middle.reverse++[Sum.inl h])++right:=by
   simp [Q,List.append_assoc]
  rw [rhs,lhs,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _:right≠[]),
   List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _:right≠[])]
 ·have big:(left++(middle++Sum.inl v::right)).IsChain (Z348 R):=by
   simpa [left,middle,right,List.append_assoc] using hp.2.2.2
  have old:=big.right_of_append
  have mc:=old.left_of_append
  have rc:=old.right_of_append
  have rev:=List.isChain_reverse.mpr (mc.imp (fun _ _ e=>Z349 R e))
  have tail:(Sum.inl h::right).IsChain (Z348 R):=List.isChain_cons_cons.mpr ⟨bh,rc.tail⟩
  have center:(middle.reverse++Sum.inl h::right).IsChain (Z348 R):=rev.append tail (by
   intro a ha b hb
   have ax:a=Sum.inr x:=Eq.symm (by simpa [middle] using ha)
   have bc:b=Sum.inl h:=Eq.symm (by simpa using hb)
   simpa [ax,bc,Z348] using xh)
  have lch:(A++[Sum.inl y,Sum.inr z,Sum.inl v]).IsChain (Z348 R):=
   List.isChain_append_cons_cons.mpr ⟨big.left_of_append,zy,by simpa [Z348] using zv⟩
  apply lch.append center
  intro a ha b hb
  have av:a=Sum.inl v:=Eq.symm (by simpa using ha)
  have bLast:b∈middle.getLast?:=by
   rw [List.head?_append_of_ne_nil middle.reverse (by simp [middle]:middle.reverse≠[]),List.head?_reverse] at hb
   exact hb
  have e:=(List.isChain_append.mp old).2.2 b bLast (Sum.inl v) (by simp)
  exact av ▸ Z349 R e
 ·simp [Q,left,middle,right]; omega
 ·ext a; simp [Q,left,middle,right]; tauto
lemma Z360 {α β:Type*} (A D:List (β×α)):
  Z351 (A++D)=Z351 A++Z351 D:=List.flatMap_append ..
lemma Z361 {γ:Type*} [DecidableEq γ] {a b:γ} (L:List γ) (ha:a∈L)
  (hb:b∈L) (ne:a≠b):
  ∃ U M D,L=U++a::(M++b::D)∨L=U++b::(M++a::D):=by
 induction L with
 | nil=>simp at ha
 | cons c L ih=>
  by_cases ca:c=a
  ·subst c
   obtain ⟨M,D,eq⟩:=List.mem_iff_append.mp ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))
   exact ⟨[],M,D,Or.inl (by simp [eq])⟩
  by_cases cb:c=b
  ·subst c
   obtain ⟨M,D,eq⟩:=List.mem_iff_append.mp ((List.mem_cons.mp ha).resolve_left ne)
   exact ⟨[],M,D,Or.inr (by simp [eq])⟩
  obtain ⟨U,M,D,e|e⟩:=ih ((List.mem_cons.mp ha).resolve_left (Ne.symm ca)) ((List.mem_cons.mp hb).resolve_left (Ne.symm cb))
  ·exact ⟨c::U,M,D,Or.inl (by simp [e])⟩
  ·exact ⟨c::U,M,D,Or.inr (by simp [e])⟩
set_option maxHeartbeats 1600000 in
lemma rowOrder {α β:Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (R:α→β→ Prop) [DecidableRel R] (d:β) (univD:∀ x,R x d) (a:α) (δ:ℕ)
  (ns:Fintype.card α≤δ) (nc:Fintype.card β+2≤2*δ)
  (deg:∀ x,δ≤(Finset.univ.filter (R x)).card):
  ∃ L:List (β×α),Z350 R d (Z351 L)∧L.length=Fintype.card α:=by
 classical
 obtain ⟨P,hp,maxi⟩:=Z356 R d a (univD a)
 have rep:∃ L:List (β×α),Z351 L=P:=by
  cases P with
  | nil=>have h:=hp.1; simp at h
  | cons v P=>
   have eq:v=Sum.inl d:=by simpa using hp.1
   subst v
   exact Z352 d P hp.2.1 hp.2.2.2
 obtain ⟨L,rfl⟩:=rep
 refine ⟨L,hp,?_⟩
 have ⟨hnc,hnr⟩:=Z355 hp.2.2.1
 let C:=(L.map Prod.fst).toFinset
 let S:=(L.map Prod.snd).toFinset
 have cs:C.card=L.length:=by simpa [C] using List.toFinset_card_of_nodup hnc
 have ss:S.card=L.length:=by simpa [S] using List.toFinset_card_of_nodup hnr
 have le:=S.card_le_univ
 rw [ss] at le
 by_contra diff
 have short:L.length < Fintype.card α:=lt_of_le_of_ne le diff
 obtain ⟨z,hz⟩:∃ z:α,z∉S:=by
  by_contra! all
  have eq:S=Finset.univ:=Finset.eq_univ_iff_forall.mpr all
  simp [eq] at ss; omega
 let N (x:α):Finset β:=Finset.univ.filter (R x)
 let T:=L.toFinset.filter (fun e=>R z e.1)
 let O (e:β×α):=N e.2 \ C
 have zfresh:Sum.inr z∉Z351 L:=fun h=>hz (List.mem_toFinset.mpr ((Z354 L z).mp h))
 have fresh {y:β} (h:y∉C):Sum.inl y∉Z351 L:=
  fun hy=>h (List.mem_toFinset.mpr ((Z353 L y).mp hy))
 have inside {e:β×α} (he:e∈T):e∈L:=List.mem_toFinset.mp (Finset.mem_filter.mp he).1
 have single {e:β×α} (he:e∈T) {y:β} (outside:y∉C) (nz:R z y) (nr:R e.2 y):False:=by
  obtain ⟨A,D,rep⟩:=List.mem_iff_append.mp (inside he)
  have eq:Z351 L=Z351 A++(.inl e.1)::(.inr e.2)::Z351 D:=by
   rw [rep,Z360]; rfl
  exact Z358 (Z351 A) (Z351 D) (eq ▸ hp) (eq ▸ maxi) (eq ▸ zfresh) (eq ▸ fresh outside)
   (Finset.mem_filter.mp he).2 nz nr
 have distinct:(T:Set (β×α)).PairwiseDisjoint O:=by
  intro e he f hf nef
  apply Finset.disjoint_left.mpr
  intro y ey fy
  obtain ⟨en,out⟩:=Finset.mem_sdiff.mp ey
  obtain ⟨fn,_⟩:=Finset.mem_sdiff.mp fy
  have surgery {e f:β×α} (he:e∈T) (hf:f∈T) (en:y∈N e.2) (fn:y∈N f.2)
    (A M D:List (β×α)) (rep:L=A++e::(M++f::D)):False:=by
   have eq:Z351 L=Z351 A++(.inl e.1)::(.inr e.2)::(Z351 M++(.inl f.1)::(.inr f.2)::Z351 D):=by
    simp [rep,Z351]
   exact Z359 (Z351 A) (Z351 M) (Z351 D)
    (eq ▸ hp) (eq ▸ maxi) (eq ▸ zfresh) (eq ▸ fresh out) (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
    (Finset.mem_filter.mp en).2 (Finset.mem_filter.mp fn).2
  obtain ⟨A,M,D,eq|eq⟩:=Z361 L (inside he) (inside hf) nef
  ·exact surgery he hf en fn A M D eq
  ·exact surgery hf he fn en A M D eq
 have cover:T.biUnion O⊆(C∪N z)ᶜ:=by
  intro y hy
  obtain ⟨e,he,ey⟩:=Finset.mem_biUnion.mp hy
  obtain ⟨en,out⟩:=Finset.mem_sdiff.mp ey
  apply Finset.mem_compl.mpr
  intro bad
  exact (Finset.mem_union.mp bad).elim out (fun nz=>single he out (Finset.mem_filter.mp nz).2 (Finset.mem_filter.mp en).2)
 have hsum:=Finset.card_le_card cover
 rw [Finset.card_biUnion distinct] at hsum
 have fi:T.image Prod.fst=C∩N z:=by
  ext y
  simp [T,C,N]
 have inj:Set.InjOn Prod.fst (T:Set (β×α)):=by
  intro e he f hf eq
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnc)).mp hnc e (inside he) f (inside hf) eq
 have common:(C∩N z).card=T.card:=by rw [←fi,Finset.card_image_of_injOn inj]
 have dmem:d∈C:=List.mem_toFinset.mpr ((Z353 L d).mp (List.mem_of_mem_head? (by simp [hp.1])))
 have tp:1≤ T.card:=by
  rw [←common]
  exact Finset.card_pos.mpr ⟨d,Finset.mem_inter.mpr ⟨dmem,Finset.mem_filter.mpr ⟨Finset.mem_univ _,univD z⟩⟩⟩
 let q:=δ-L.length-1
 have delta:δ=L.length+1+q:=by dsimp [q]; omega
 have each (e:β×α) (_:e∈T):1+q≤(O e).card:=by
  have s:=Finset.card_le_card_sdiff_add_card (s:=N e.2) (t:=C)
  have h:=deg e.2
  change δ≤(N e.2).card at h
  change _≤((N e.2)\C).card
  omega
 have lower:T.card+T.card*q≤∑ e∈T,(O e).card:=by
  calc
   _=∑ _∈T,(1+q):=by simp [Nat.mul_add]
   _≤_:=Finset.sum_le_sum each
 have mult:q≤ T.card*q:=by simpa using Nat.mul_le_mul_right q tp
 have all:=Finset.card_compl_add_card (C∪N z)
 have split:=Finset.card_inter_add_card_union C (N z)
 have nz:=deg z
 change δ≤(N z).card at nz
 omega
lemma Z363 {α β:Type*} {R:α→β→ Prop} (L:List (β×α)) (ch:(Z351 L).IsChain (Z348 R)):
  (∀ e∈L,R e.2 e.1)∧L.IsChain (fun e f=>R e.2 f.1):=by
 induction L with
 | nil=>simp
 | cons e L ih=>
  change (Sum.inl e.1::Sum.inr e.2::Z351 L).IsChain _ at ch
  obtain ⟨self,rest⟩:=List.isChain_cons_cons.mp ch
  obtain ⟨others,steps⟩:=ih rest.tail
  refine ⟨?_,?_⟩
  ·intro f hf; rcases List.mem_cons.mp hf with rfl|h; exact self; exact others _ h
  ·cases L with
   | nil=>simp
   | cons f L=>
    exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp rest).1,steps⟩
set_option maxHeartbeats 1600000 in
lemma rowCover {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (k δ:ℕ)
  (S H:Finset V) (dis:Disjoint S H) (hs:S.card=k+1) (d:k+1≤δ) (h:H.card+1≤2*δ)
  (deg:∀ s∈S,δ≤(H.filter (G.Adj s)).card):
  ∃ X:Fin (k+1) ↪ V,∃ Y:Fin k ↪ V,(∀ i,X i∈S)∧(∀ i,Y i∈H)∧
   ∀ i,G.Adj (X i.castSucc) (Y i)∧G.Adj (X i.succ) (Y i):=by
 classical
 let R (x:↥S) (y:Option ↥H):=y.elim True (fun v=>G.Adj x.val v.val)
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < S.card by omega)
 have minrow (x:↥S):δ+1≤(Finset.univ.filter (R x)).card:=by
  let A:=(Finset.univ:Finset ↥H).filter (fun y=>G.Adj x.val y.val)
  have cardA:A.card=(H.filter (G.Adj x.val)).card:=by
   change (H.attach.filter (fun y:↥H=>G.Adj x.val y.val)).card=_
   rw [Finset.filter_attach]; simp
  let f:↥H ↪ Option ↥H:=⟨some,Option.some_injective _⟩
  have iso:(Finset.univ.filter (R x))=insert none (A.map f):=by
   ext y; cases y <;> simp [R,A,f]
  rw [iso,Finset.card_insert_of_notMem (by simp [f]),Finset.card_map,cardA]
  have:=deg x x.property; omega
 obtain ⟨L,ok,sz⟩:=rowOrder R none (fun _=>trivial) ⟨a,ha⟩ (δ+1)
  (by simpa [hs] using (show k+1≤δ+1 by omega)) (by simp; omega) minrow
 have size:L.length=k+1:=by simpa [hs] using sz
 let e (i:Fin (k+1)):=L.get ⟨i.val,by rw [size]; exact i.isLt⟩
 have ⟨nc,nr⟩:=Z355 ok.2.2.1
 have rinj:Function.Injective (fun i=>(e i).2):=by
  intro i j eq
  let a:Fin (L.map Prod.snd).length:=⟨i.val,by rw [List.length_map,size];exact i.isLt⟩
  let b:Fin (L.map Prod.snd).length:=⟨j.val,by rw [List.length_map,size];exact j.isLt⟩
  have ab:(L.map Prod.snd).get a=(L.map Prod.snd).get b:=by simpa [a,b,e,List.get_eq_getElem] using eq
  have same:=congrArg (fun z:Fin (L.map Prod.snd).length=>z.val) ((List.nodup_iff_injective_get.mp nr) ab)
  exact Fin.ext same
 have cinj:Function.Injective (fun i=>(e i).1):=by
  intro i j eq
  let a:Fin (L.map Prod.fst).length:=⟨i.val,by rw [List.length_map,size];exact i.isLt⟩
  let b:Fin (L.map Prod.fst).length:=⟨j.val,by rw [List.length_map,size];exact j.isLt⟩
  have ab:(L.map Prod.fst).get a=(L.map Prod.fst).get b:=by simpa [a,b,e,List.get_eq_getElem] using eq
  have same:=congrArg (fun z:Fin (L.map Prod.fst).length=>z.val) ((List.nodup_iff_injective_get.mp nc) ab)
  exact Fin.ext same
 have start:(e 0).1=none:=by
  have head:=ok.1
  cases L with
  | nil=>simp at size
  | cons f D=>simpa [e,Z351] using head
 have col (i:Fin k):((e i.succ).1).isSome:=by
  apply Option.isSome_iff_ne_none.mpr
  intro bad; have eq:=cinj (bad.trans start.symm)
  have v:=congrArg Fin.val eq; simp at v
 let y (i:Fin k):=(e i.succ).1.get (col i)
 have sy (i:Fin k):some (y i)=(e i.succ).1:=Option.some_get _
 let X:Fin (k+1) ↪ V:=⟨fun i=>(e i).2.val,fun _ _ eq=>rinj (Subtype.ext eq)⟩
 let Y:Fin k ↪ V:=⟨fun i=>(y i).val,by
  intro i j eq
  have same:=congrArg some (Subtype.ext eq:y i=y j)
  rw [sy,sy] at same
  exact Fin.succ_inj.mp (cinj same)⟩
 have ⟨self,steps⟩:=Z363 L ok.2.2.2
 refine ⟨X,Y,fun i=>(e i).2.property,fun i=>(y i).property,?_⟩
 intro i
 have next:R (e i.castSucc).2 (e i.succ).1:=(List.isChain_iff_getElem.mp steps) i.val (by rw [size]; omega)
 have here:=self (e i.succ) (List.get_mem ..)
 rw [←sy i] at next here
 exact ⟨next,here⟩
lemma cycleBound (k:ℕ) (hk:3≤ k)
  (order:∀ G:SimpleGraph (Fin (3*k-1)),∃ Z:Fin (2*k) ↪ Fin (3*k-1),
   (∀ i,G.Adj (Z i) (Z (finRotate _ i)))∨(∀ i,Gᶜ.Adj (Z i) (Z (finRotate _ i)))):
  rnum (cycleGraph (2*k)) (cycleGraph (2*k))≤3*k-1:=by
 have adj {q:ℕ} (hq:2≤ q) (i j:Fin q) (h:(cycleGraph q).Adj i j):
   finRotate q i=j∨finRotate q j=i:=by
  cases q with
  | zero=>omega
  | succ q=>
   cases q with
   | zero=>omega
   | succ q=>
    simp only [finRotate_apply]
    rcases cycleGraph_adj.mp h with e|e
    ·right; simpa only [add_comm] using (sub_eq_iff_eq_add.mp e).symm
    ·left; simpa only [add_comm] using (sub_eq_iff_eq_add.mp e).symm
 have copy (K:SimpleGraph (Fin (3*k-1))) (Z:Fin (2*k) ↪ Fin (3*k-1))
   (cycle:∀ i,K.Adj (Z i) (Z (finRotate _ i))):(cycleGraph (2*k)).IsContained K:=by
  refine ⟨⟨⟨Z,?_⟩,Z.injective⟩⟩
  intro i j e
  rcases adj (by omega) i j e with h|h
  ·exact h ▸ cycle i
  ·exact h ▸ (cycle j).symm
 apply Nat.sInf_le
 refine ⟨by omega,?_⟩
 intro G
 obtain ⟨Z,red|blue⟩:=order G
 ·exact Or.inl (copy G Z red)
 ·exact Or.inr (copy Gᶜ Z blue)
lemma fromBaseCases
  (four:∀ n m:ℕ,2≤ m→ m≤ n→
   rnum (Link 2 n m) (Link 2 n m)=
    max (2*n+3) (n+2*m+5))
  (six:∀ n m:ℕ,2≤ m→ m≤ n→
   rnum (Link 3 n m) (Link 3 n m)=
    max (2*n+5) (n+2*m+8))
  (p n m:ℕ) (hp:2≤ p) (hm:2≤ m) (hmn:m≤ n):
  rnum (Link p n m) (Link p n m)=
   max (2*n+2*p-1) (n+2*m+3*p-1):=by
 classical
 apply reduction _ _ _ _ p n m hp hm hmn
 ·intro k hk
  apply cycleBound k hk
  intro G
  obtain ⟨Z,_,col⟩:=evenCycleUpper G k hk Finset.univ (by simp)
  exact ⟨Z,col⟩
 ·intro q a b hq hb hba small
  have eq:q=2∨q=3:=by omega
  rcases eq with rfl|rfl
  ·convert four a b hb hba using 1 <;> congr 1 <;> omega
  ·convert six a b hb hba using 1 <;> congr 1 <;> omega
 ·intro N k G _ S H δ dis hs d h deg
  exact rowCover G k δ S H dis hs d h deg
 ·intro N t ht W G _ D cyc
  exact markedDegree G D t ht cyc
theorem formula
  (p n m:ℕ) (hp:2≤ p) (hm:2≤ m) (hnm:m≤ n):
  rnum (Link p n m)
   (Link p n m)=
   max (2 * n+2 * p - 1) (n+2 * m+3 * p - 1):=by
 exact fromBaseCases
  fourSpine
  sixSpine p n m hp hm hnm

open OMA.S_ramsey_number_even_linked_double_stars

lemma link_eq (n m p : ℕ) : evenLinkedDoubleStar n m p = Link p n m := by
  ext x y
  rcases x with i | l | r <;> rcases y with j | s | t <;>
    simp [evenLinkedDoubleStar, Link, SimpleGraph.fromRel_adj, pathGraph_adj] <;>
    grind

end LinkedStars

open LinkedStars OMA.S_ramsey_number_even_linked_double_stars

theorem OMA.solution : type_of% @OMA.S_ramsey_number_even_linked_double_stars.main := by
  intro n m p hmn hm hp
  rw [link_eq]
  let T := Link p n m
  have eq := formula p n m hp hm hmn
  rw [← eq]
  refine ⟨⟨?_, forces_at_rnum T⟩, ?_⟩
  · omega
  · exact fun _ h => Nat.sInf_le (s := ramseyOrders T) h
