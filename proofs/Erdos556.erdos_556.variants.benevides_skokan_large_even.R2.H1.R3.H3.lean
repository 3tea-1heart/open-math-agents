import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R3
import Mathlib

/-!
# Unbalanced EC3 absorption: the exact R1.H3 statement

Credit: @fqlx for the three graph lemmas, the H3 correction, and integration.
This reuses the conditional reduction proposed by @tgg6956g2z-bot in PR14987.
Its original H3 omits the necessary hypothesis `12 * Q.card ≤ A.card`.
Here that hypothesis is added and proved at the reduction's call site from
`Q ⊆ M` and the existing bound `12 * M.card ≤ A''.card`.

The dense-join proof reuses accepted R2 helpers by @abduljaleel and accepted
R2.H2 Hall absorption by @steveDOTdigital (PR7465).
The closure development is extracted from the accepted odd-cycle proof by
@hananzlt (PR7761, commit df069abd4765cd0d5ad58f4161be516d73c3c6f5),
which reuses plby/lean-proofs commit8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
The original Shuhao Song and Yury Kudryashov copyright notices are retained.
This proves the EC3 absorption input, not the full large-even-cycle theorem.
-/



section dK
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song, Yury Kudryashov
-/
namespace Erdos556.Function
open Filter _root_.Function
variable {α:Type*} [PartialOrder α] [hα:WellFoundedGT α] {f:α → α}
lemma Monotone.eventuallyConst_atTop {ι:Type*}
    [SemilatticeSup ι] [Nonempty ι] {g:ι → α} (hg:Monotone g) :
    EventuallyConst g atTop:=by
  rw [Filter.eventuallyConst_atTop]
  obtain ⟨x,hx⟩ : ∃ x,g x=_:=hα.wf.min_mem _ (Set.range_nonempty _)
  refine ⟨x,fun z hz ↦ ?_⟩
  have hxz:g x ≤ g z:=hg hz
  have hnlt: ¬g x < g z:=by
    simpa [hx] using hα.wf.not_lt_min (Set.range g) (Set.mem_range_self z)
  exact (eq_of_le_of_not_lt hxz hnlt).symm
lemma rH (hf:id ≤ f) (x:α) :
    EventuallyConst (fun n ↦ f^[n] x) atTop:=
  Monotone.eventuallyConst_atTop (fun _ _ h ↦ monotone_iterate_of_id_le hf h x)
noncomputable def ai {f:ℕ → α} (hf:EventuallyConst f atTop) :=
  (eventuallyConst_atTop.mp hf).choose
noncomputable def rT (hf:id ≤ f) (x:α) : ℕ:=
  ai (rH hf x)
lemma wK (hf:id ≤ f) (x:α) :
    ∀ m ≥ rT hf x,
      f^[m] x =f^[rT hf x] x :=
  (eventuallyConst_atTop.mp (rH hf x)).choose_spec
noncomputable def v3 (hf:id ≤ f) (x:α) :=
  f^[rT hf x] x
lemma t0 (hf:id ≤ f) (x:α) :
    IsFixedPt f (v3 hf x) :=by
  unfold IsFixedPt
  simp only [v3,← iterate_succ_apply']
  apply wK
  simp
lemma tJ (hf:id ≤ f) (x:α) : x ≤ v3 hf x :=by
  simp only [v3]
  conv_lhs=> rw [← iterate_zero_apply f x]
  apply f.monotone_iterate_of_id_le hf
  simp
end Erdos556.Function
end dK
section d0
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song
-/
/-
# Bondy--Chvátal theorem
This is the proved Mathlib development by Shuhao Song from commit
`c83689ab8f` of the `meow-sister/BondyChvatal_PR` branch, vendored here
because the theorem is not part of the Mathlib v4.33.0 module set.
-/
namespace SimpleGraph
open Walk Function Erdos556.Function
open scoped List
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
def rO:=by
  classical
  exact { (u,v) : V × V | G.degree u +G.degree v ≥ (Fintype.card V) ∧ u ≠ v ∧ ¬G.Adj u v}
noncomputable def qg:SimpleGraph V :=by
  classical
  exact if h : (rO G).Nonempty then
    G ⊔ edge h.some.1 h.some.2
  else
    G
omit [DecidableEq V] in
lemma s6:G ≤ qg G :=by
  classical
  unfold qg
  split_ifs with h
  repeat simp
noncomputable def qE:=Erdos556.Function.v3 s6 G
omit [DecidableEq V] in
lemma sa: (qg G \ G).edgeSet.Subsingleton:=by
  classical
  unfold qg
  split_ifs with h
  · simp only [sup_sdiff_left_self,edgeSet_sdiff]
    apply Set.Subsingleton.anti (t:= (edge h.some.1 h.some.2).edgeSet)
    · have:h.some.1 ≠ h.some.2:=h.some_mem.2.1
      simp [edgeSet_edge_of_ne this]
    · apply Set.sdiff_subset
  · simp
omit [DecidableEq V] in
lemma xx {u v :V} (huv: ¬G.Adj u v)
    (huv':G.qg.Adj u v) :
    G.qg.deleteEdges {s(u,v)} = G:=by
  classical
  rw [← edgeSet_inj]
  ext e
  simp only [edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff]
  apply Iff.intro
  · rintro ⟨he₁,he₂⟩
    by_contra he₃
    have mem₁:e ∈ (qg G \ G).edgeSet:=by simpa using ⟨he₁,he₃⟩
    have mem₂:s(u,v) ∈ (qg G \ G).edgeSet:=by simpa using ⟨huv',huv⟩
    exact he₂ <| (sa G) mem₁ mem₂
  · intro he
    apply And.intro (edgeSet_mono (s6 G) he)
    intro he'
    simp only [he',mem_edgeSet] at he
    exact huv he
omit [DecidableEq V] in
lemma uY:
    qg G =G ↔ rO G = ∅ :=by
  classical
  unfold qg
  split_ifs with h
  · have: (G ⊔ edge h.some.1 h.some.2=G) ↔ False:=by
      rw [sup_eq_left,iff_false]
      intro hle
      have hedge: (edge h.some.1 h.some.2).Adj h.some.1 h.some.2:=
        (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h.some_mem.2.1⟩
      exact h.some_mem.2.2 (hle hedge)
    simp only [this,false_iff]
    simpa [← Set.not_nonempty_iff_eq_empty] using h
  · simpa [← Set.not_nonempty_iff_eq_empty] using h
omit [DecidableEq V] in
open Classical in
lemma zF:qg G =G ↔
    ∀ {u} {v},u ≠ v → G.degree u +G.degree v ≥ (Fintype.card V) → G.Adj u v:=by
  classical
  rw [uY]
  constructor
  · intro hempty u v huv hdeg
    by_contra hadj
    have hmem: (u,v) ∈ rO G := ⟨hdeg,huv,hadj⟩
    rw [hempty] at hmem
    exact hmem
  · intro h
    ext ⟨u,v⟩
    constructor
    · intro huv
      exact (huv.2.2 (h huv.2.1 huv.1)).elim
    · intro hfalse
      exact hfalse.elim
omit [DecidableEq V] in
open Classical in
lemma zr {u v :V} (huv: ¬G.Adj u v)
    (huv':G.qg.Adj u v) :
    G.degree u +G.degree v ≥ (Fintype.card V) :=by
  classical
  have ne: (rO G).Nonempty:=by
    by_contra h
    simp only [Set.nonempty_iff_ne_empty,← uY,Decidable.not_not] at h
    rw [h] at huv'
    exact huv huv'
  let w :=ne.some
  have prop₁:G.degree w.1+G.degree w.2 ≥ (Fintype.card V) :=ne.some_mem.1
  have mem₁:s(u,v) ∈ (qg G \ G).edgeSet:=by simpa using ⟨huv',huv⟩
  have mem₂:s(w.1,w.2) ∈ (qg G \ G).edgeSet:=by
    have prop₂:w.1 ≠ w.2:=ne.some_mem.2.1
    have prop₃: ¬G.Adj w.1 w.2:=ne.some_mem.2.2
    have G_eq:G.qg=G ⊔ edge w.1 w.2:=by simp [qg,ne,w]
    simpa [-Prod.mk.eta,G_eq,edge_adj] using And.intro prop₂ prop₃
  have edge_eq:= (sa G mem₁ mem₂).symm
  simp only [Prod.mk.eta,Sym2.eq,Sym2.rel_iff'] at edge_eq
  rcases edge_eq with h | h
  · rw [h] at prop₁
    simpa using prop₁
  · rw [h] at prop₁
    rw [add_comm]
    simpa using prop₁
omit [DecidableEq V] in
lemma rs:G ≤ qE G :=by
  classical
  rw [qE]
  apply Erdos556.Function.tJ
omit [DecidableEq V] in
open Classical in
lemma rK: ∀ {u} {v},u ≠ v →
    G.qE.degree u +G.qE.degree v ≥ (Fintype.card V) →
      G.qE.Adj u v:=by
  classical
  have:qg (qE G) = qE G :=
    t0 s6 G
  rwa [zF] at this
variable {G}
namespace Walk
variable {a:V} {p:G.Walk a a}
omit [Fintype V] in
protected theorem IsHamiltonianCycle.aC [Finite V] (hp:p.IsHamiltonianCycle)
    {H:SimpleGraph V} (h: ∀ e ∈ p.edges,e ∈ H.edgeSet) :
    (p.transfer H h).IsHamiltonianCycle:=by
  classical
  let:=Fintype.ofFinite V
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hp.isCycle.transfer h,by simpa using hp.length_eq⟩
omit [DecidableEq V] [Fintype V] in
private lemma IsCycle.rB (hp:p.IsCycle)
    {d e :G.Dart} (hd:d ∈ p.darts) (he:e ∈ p.darts)
    (hfst:d.fst=e.fst) : d=e:=by
  classical
  obtain ⟨i,hi,rfl⟩ :=List.getElem_of_mem hd
  obtain ⟨j,hj,rfl⟩ :=List.getElem_of_mem he
  have hget:p.getVert i =p.getVert j :=by
    simpa [p.darts_getElem_eq_getVert i hi,p.darts_getElem_eq_getVert j hj] using hfst
  have hi':i ≤ p.length-1:=by
    have hi_len:i < p.length:=by simpa using hi
    omega
  have hj':j ≤ p.length-1:=by
    have hj_len:j < p.length:=by simpa using hj
    omega
  have hij:=hp.getVert_injOn' hi' hj' hget
  subst j
  rfl
omit [DecidableEq V] [Fintype V] in
private lemma IsCycle.zU (hp:p.IsCycle)
    {d e :G.Dart} (hd:d ∈ p.darts) (he:e ∈ p.darts)
    (hsnd:d.snd=e.snd) : d=e:=by
  classical
  obtain ⟨i,hi,rfl⟩ :=List.getElem_of_mem hd
  obtain ⟨j,hj,rfl⟩ :=List.getElem_of_mem he
  have hget:p.getVert (i+1) = p.getVert (j+1) :=by
    simpa [p.darts_getElem_eq_getVert i hi,p.darts_getElem_eq_getVert j hj] using hsnd
  have hi':i < p.length:=by simpa using hi
  have hj':j < p.length:=by simpa using hj
  have hij:=hp.getVert_injOn
    (show 1 ≤ i +1 ∧ i+1 ≤ p.length by omega)
    (show 1 ≤ j +1 ∧ j+1 ≤ p.length by omega) hget
  have:i=j:=Nat.add_right_cancel hij
  subst j
  rfl
omit [DecidableEq V] [Fintype V] in
private lemma uj {u v :V}
    {r:G.Walk u v} (hnodup:r.support.dropLast.Nodup)
    {d e :G.Dart} (hd:d ∈ r.darts) (he:e ∈ r.darts)
    (hfst:d.fst=e.fst) : d=e:=by
  classical
  obtain ⟨i,hi,rfl⟩ :=List.getElem_of_mem hd
  obtain ⟨j,hj,rfl⟩ :=List.getElem_of_mem he
  have hi':i < r.support.dropLast.length:=by simpa using hi
  have hj':j < r.support.dropLast.length:=by simpa using hj
  have hget:r.support.dropLast[i]'hi'=r.support.dropLast[j]'hj':=by
    simpa [r.fst_darts_getElem hi,r.fst_darts_getElem hj] using hfst
  have hij:= (List.Nodup.getElem_inj_iff hnodup).mp hget
  subst j
  rfl
private theorem rV
    (hp:p.length=Fintype.card V) (hV:3 ≤ Fintype.card V)
    (hsupport:p.support.tail.toFinset=Finset.univ) :
    p.IsHamiltonianCycle:=by
  classical
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_,hp⟩
  rw [isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_,by omega⟩
  apply IsPath.mk'
  rw [support_tail_of_not_nil p (by rw [not_nil_iff_lt_length,hp];omega)]
  have hcard:p.support.tail.toFinset.card=p.support.tail.length:=by
    rw [hsupport]
    simp [hp]
  have hmulti: ((p.support.tail:Multiset V).toFinset.card=
      (p.support.tail:Multiset V).card) :=by simpa using hcard
  simpa using Multiset.toFinset_card_eq_card_iff_nodup.mp hmulti
namespace IsHamiltonianCycle
omit [Fintype V]
variable (b:V)
private lemma yk (hp:p.IsHamiltonianCycle) : b ∈ p.support.tail:=by
  classical
  rw [← support_tail_of_not_nil p hp.not_nil]
  exact hp.isHamiltonian_tail.mem_support b
private lemma zj (hp:p.IsHamiltonianCycle) :
    b ∈ p.support.dropLast:=by
  classical
  have hb:b ∈ p.tail.support:=by
    simpa [support_tail_of_not_nil p hp.not_nil] using hp.yk b
  have hb':b ∈ p.dropLast.support:=
    (List.Perm.mem_iff (support_tail_perm_support_dropLast p)).mp hb
  simpa [support_dropLast hp.not_nil] using hb'
noncomputable def zf (hp:p.IsHamiltonianCycle) : G.Dart:=
  Exists.choose <| show ∃ d ∈ p.darts,d.fst=b by
    simpa [← Walk.map_fst_darts] using hp.zj b
noncomputable def qk (hp:p.IsHamiltonianCycle) : V:=
  (hp.zf b).snd
lemma qH (hp:p.IsHamiltonianCycle) :
    ∃ d ∈ p.darts,d.fst=b ∧ d.snd=hp.qk b :=by
  classical
  unfold qk zf
  generalize_proofs hd
  have hspec:=hd.choose_spec
  set d :=hd.choose
  exact ⟨d,hspec.1,hspec.2,rfl⟩
lemma xe (hp:p.IsHamiltonianCycle) : Function.Injective hp.qk:=by
  classical
  intro v₁ v₂ hnext
  obtain ⟨d₁,hd₁,hd₁fst,hd₁snd⟩ :=hp.qH v₁
  obtain ⟨d₂,hd₂,hd₂fst,hd₂snd⟩ :=hp.qH v₂
  have heq:d₁=d₂:=hp.isCycle.zU hd₁ hd₂ <| by
    rw [hd₁snd,hd₂snd]
    exact hnext
  rw [← hd₁fst,← hd₂fst,heq]
lemma uE (hp:p.IsHamiltonianCycle)
    {i:ℕ} (hi:i < p.length) (hi':p.getVert i =b) :
    p.getVert (i+1) = hp.qk b :=by
  classical
  have hiD:i < p.darts.length:=by simpa using hi
  have hdi:p.darts[i] ∈ p.darts:=List.getElem_mem hiD
  obtain ⟨d,hd,hdfst,hdsnd⟩ :=hp.qH b
  have hfst:p.darts[i].fst=d.fst:=by
    rw [p.darts_getElem_eq_getVert i hiD,hdfst]
    exact hi'
  have heq:=hp.isCycle.rB hdi hd hfst
  have hsnd:=congrArg (fun z :G.Dart ↦ z.snd) heq
  rw [p.darts_getElem_eq_getVert i hiD,hdsnd] at hsnd
  exact hsnd
lemma tX (hp:p.IsHamiltonianCycle) (hb:b ∈ p.support) (c:V) :
    ((hp.rotate hb).qk c) = hp.qk c :=by
  classical
  obtain ⟨d₁,hd₁,hd₁fst,hd₁snd⟩ := (hp.rotate hb).qH c
  obtain ⟨d₂,hd₂,hd₂fst,hd₂snd⟩ :=hp.qH c
  have hd₁':d₁ ∈ p.darts:=by
    simpa using (List.IsRotated.mem_iff (rotate_darts p b hb)).mp hd₁
  have heq:d₁=d₂:=hp.isCycle.rB hd₁' hd₂ <| by
    rw [hd₁fst,hd₂fst]
  rw [← hd₁snd,← hd₂snd,heq]
variable {b}
theorem t7 (hp:p.IsHamiltonianCycle) : hp.qk b ≠ b :=by
  classical
  obtain ⟨d,-,hdfst,hdsnd⟩ :=hp.qH b
  intro h
  exact d.adj.ne (hdfst.trans (hdsnd.trans h).symm)
theorem tL (hp:p.IsHamiltonianCycle) :
    hp.qk (hp.qk b) ≠ b:=by
  classical
  have hb:b ∈ p.support:=hp.mem_support b
  let q :=p.rotate b hb
  have hq:q.IsHamiltonianCycle:=hp.rotate hb
  have hlen:3 ≤ q.length:=hq.isCycle.three_le_length
  have hq0:q.getVert 0 =b:=by simp [q]
  have hq1:q.getVert 1 =hq.qk b :=
    hq.uE b (i:=0) (by omega) hq0
  have hq2:q.getVert 2 =hq.qk (hq.qk b) :=
    hq.uE (hq.qk b) (i:=1) (by omega) hq1
  have hrot: ∀ c,hq.qk c =hp.qk c :=by
    intro c
    change (hp.rotate hb).qk c =hp.qk c
    exact IsHamiltonianCycle.tX b hp hb c
  simp only [hrot] at hq1 hq2
  intro h
  have h02:q.getVert 0 =q.getVert 2 :=by rw [hq0,hq2,h]
  have:=hq.isCycle.getVert_injOn'
    (show 0 ≤ q.length-1 by omega)
    (show 2 ≤ q.length-1 by omega) h02
  omega
end IsHamiltonianCycle
end Walk
private theorem zi
    {u u' v v':V} {p:G.Walk u u'}
    (hV: (Fintype.card V) ≥ 3) (hp:p.support ~ Finset.univ.toList)
    (ne:v ≠ u') (vu':G.Adj v u') (v'u:G.Adj v' u)
    (d:G.Dart) (hd:d ∈ p.darts) (hd₁:d.fst=v) (hd₂:d.snd=v') :
    IsHamiltonian G :=by
  classical
  have hv:v ∈ p.support:=by simp [List.Perm.mem_iff hp]
  have not_nil: ¬(p.dropUntil v hv).Nil:=not_nil_of_ne ne
  have snd_eq_v': (p.dropUntil v hv).getVert 1 =v':=by
    have hsupport:p.support.Nodup:=by
      rw [List.Perm.nodup_iff hp]
      apply Finset.nodup_toList
    have hdrop:p.support.dropLast.Nodup:=p.support.dropLast_prefix.nodup hsupport
    have hfirst: (p.dropUntil v hv).firstDart not_nil ∈ p.darts:=
      p.darts_dropUntil_subset_darts hv
        ((p.dropUntil v hv).firstDart_mem_darts not_nil)
    have heq: (p.dropUntil v hv).firstDart not_nil=d:=
      uj hdrop hfirst hd (by simp [hd₁])
    have hsnd:=congrArg (fun z :G.Dart ↦ z.snd) heq
    simpa [hd₂] using hsnd
  let q := (p.takeUntil _ hv)
    |>.append vu'.toWalk
    |>.append (p.dropUntil v hv |>.tail |>.reverse.copy rfl snd_eq_v')
    |>.append v'u.toWalk
  suffices q.IsHamiltonianCycle from fun _ ↦ ⟨u,q,this⟩
  apply rV
  · have hsum: (p.takeUntil v hv).length+ (p.dropUntil v hv).length=p.length:=by
      have hwalk:=congrArg Walk.length (p.take_spec hv)
      simpa only [Walk.length_append] using hwalk
    have:=calc
      p.length+1=p.support.length:=by simp
      _=Finset.univ.toList.length:=by apply List.Perm.length_eq hp
      _= (Fintype.card V) :=by simp
    have:=Walk.length_tail_add_one not_nil
    simp [q,add_assoc]
    omega
  · assumption
  · simp only [tail_support_append,support_cons,support_nil,List.tail_cons,support_copy,
      support_reverse,List.append_assoc,
      List.cons_append,List.toFinset_append,List.toFinset_cons,
      List.toFinset_nil,insert_empty_eq,Finset.union_insert,Finset.eq_univ_iff_forall,
      Finset.mem_insert,Finset.mem_union,List.mem_toFinset,Finset.mem_singleton,
      Finset.notMem_empty,false_or,q]
    intro w
    by_contra hw
    simp only [not_or] at hw
    rcases hw with ⟨hw₁,hw₂,hw₃,hw₄⟩
    have mem_tail:w ∈ p.support.tail:=by
      have mem:w ∈ p.support:=by simp [List.Perm.mem_iff hp]
      rw [← Walk.cons_tail_support] at mem
      simp only [List.mem_cons] at mem
      exact mem.resolve_left hw₄
    have not_mem_drop:w ∉ (p.dropUntil v hv).support.tail:=by
      have tail_not_nil: (p.dropUntil v hv).support.tail ≠ [] :=by
        have hpos:0 < (p.dropUntil v hv).length:=
          not_nil_iff_lt_length.mp not_nil
        apply List.ne_nil_of_length_pos
        rw [List.length_tail,length_support]
        omega
      have: (p.dropUntil v hv).support.tail.getLast tail_not_nil=u':=by
        rw [List.getLast_tail,getLast_support]
      have hw_dropLast:
          w ∉ (p.dropUntil v hv).support.tail.dropLast:=by
        simpa only [List.tail_reverse,List.mem_reverse,
          support_tail_of_not_nil _ not_nil] using hw₃
      intro hwmem
      rw [← List.dropLast_append_getLast tail_not_nil,this,
        List.mem_append,List.mem_singleton] at hwmem
      exact hwmem.elim hw_dropLast hw₁
    have append:p.support.tail=
        (p.takeUntil v hv).support.tail++ (p.dropUntil v hv).support.tail:=by
      rw [← tail_support_append,take_spec]
    simp only [append,List.mem_append] at mem_tail
    rcases mem_tail with h | h
    · exact hw₂ h
    · exact not_mem_drop h
open Classical in
private theorem xN
    {u v :V} {q:G.qg.Walk u u} (hq:q.IsHamiltonianCycle)
    (hV: (Fintype.card V) ≥ 3) (huv:G.degree u +G.degree v ≥ (Fintype.card V))
    (hv:v=hq.qk u) (not_adj: ¬G.Adj u v) :
    ∃ w w' d,G.Adj w v ∧ G.Adj w' u ∧ d ∈ q.darts ∧ d.fst=w' ∧ d.snd=w:=by
  classical
  let X := (hq.qk ·) '' {w | G.Adj u w} \ {u}
  let Y := {w | G.Adj v w} \ {hq.qk v}
  have cardX:G.degree u -1 ≤ X.toFinset.card:=calc
    _= (G.neighborFinset u).card-1:=by simp
    _= (Finset.univ.filter (G.Adj u)).card-1:=by rw [neighborFinset_eq_filter]
    _ ≤ ((Finset.univ.filter (G.Adj u)).image (hq.qk ·)).card-
        ({u} : Finset _).card:=by
      simp [Finset.card_image_of_injective _ hq.xe]
    _ ≤ (((Finset.univ.filter (G.Adj u)).image (hq.qk ·)) \ {u}).card:=by
      apply Finset.le_card_sdiff
    _=_:=by simp [X]
  have cardY:G.degree v -1 ≤ Y.toFinset.card:=calc
    _= (G.neighborFinset v).card-1:=by simp
    _ ≤ (Finset.univ.filter (G.Adj v)).card- ({hq.qk v} : Finset _).card:=by
      simp [neighborFinset_eq_filter]
    _ ≤ (Finset.univ.filter (G.Adj v) \ {hq.qk v}).card:=by
      apply Finset.le_card_sdiff
    _=_:=by simp [Y]
  have card_union: (X ∪ Y).toFinset.card ≤ (Fintype.card V) - 3:=calc
    _ ≤ ({v,hq.qk v,u}ᶜ:Finset _).card:=by
      apply Finset.card_le_card
      rw [Finset.subset_compl_comm]
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton,Set.toFinset_union,
        Set.toFinset_sdiff,Set.toFinset_image,Set.toFinset_ofPred,Set.toFinset_singleton,
        Finset.compl_union,Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff,
        Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,not_and,
        Decidable.not_not,forall_exists_index,and_imp,X,Y] at hw ⊢
      apply And.intro
      · intro w' adj qk
        rcases hw with hw | hw | hw
        · rw [hw,hv] at qk
          rw [hq.xe qk] at adj
          simp at adj
        · rw [hw] at qk
          rw [hq.xe qk] at adj
          exact False.elim (not_adj adj)
        · exact hw
      · intro adj
        rcases hw with hw | hw | hw
        · rw [hw] at adj
          simp at adj
        · exact hw
        · rw [hw] at adj
          exact False.elim (not_adj adj.symm)
    _=_:=by
      suffices ({v,hq.qk v,u} : Finset _).card=3 by rw [Finset.card_compl,this]
      rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem]
      · simp
      · simpa [hv] using hq.tL
      · simpa [hv] using And.intro hq.t7.symm hq.t7
  have non_empty: (X ∩ Y).toFinset.card ≠ 0:=fun h ↦ by
    suffices (Fintype.card V) - 2 ≤ (Fintype.card V) - 3 by omega
    calc
      _ ≤ (G.degree u +G.degree v) - 2:=Nat.sub_le_sub_right huv _
      _ ≤ (G.degree u -1) + (G.degree v -1) :=by omega
      _ ≤ X.toFinset.card+Y.toFinset.card:=add_le_add cardX cardY
      _= (X ∪ Y).toFinset.card+ (X ∩ Y).toFinset.card:=by
        simpa [-Set.toFinset_card] using (Finset.card_union_add_card_inter _ _).symm
      _ ≤ (Fintype.card V) - 3+0:=add_le_add card_union (le_of_eq h)
      _= (Fintype.card V) - 3:=by simp
  obtain ⟨w,hw⟩ :=Finset.card_ne_zero.mp non_empty
  simp only [Set.toFinset_inter,Set.toFinset_sdiff,Set.toFinset_image,
    Set.toFinset_ofPred,Set.toFinset_singleton,Finset.mem_inter,Finset.mem_sdiff,
    Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
    X,Y] at hw
  rcases hw with ⟨⟨⟨w',hw'₁,hw'₂⟩,-⟩,hw₂,-⟩
  obtain ⟨d,hd₁,hd₂⟩ :=hq.qH w'
  rw [hw'₂] at hd₂
  exact ⟨w,w',d,hw₂.symm,hw'₁.symm,hd₁,hd₂⟩
theorem yp (hG:IsHamiltonian (qg G)) :
    IsHamiltonian G :=by
  classical
  by_cases trivial:Fintype.card V =1
  · exact absurd trivial
  · by_contra nonHamiltonian
    obtain ⟨a,p,hp⟩ :=hG trivial
    obtain ⟨d,hd,hd'⟩ : ∃ d ∈ p.darts,¬G.Adj d.fst d.snd:=by
      by_contra h
      simp only [not_exists,not_and,Decidable.not_not] at h
      have edgeSubset (e) (he:e ∈ p.edges) : e ∈ G.edgeSet:=by
        simp only [edges,List.mem_map] at he
        obtain ⟨d,hd,hd'⟩ :=he
        rw [← hd']
        exact h _ hd
      let q :=p.transfer G edgeSubset
      suffices q.IsHamiltonianCycle from nonHamiltonian (fun _ ↦ ⟨a,q,this⟩)
      exact hp.aC edgeSubset
    set u :=d.fst
    set v :=d.snd
    have hu:u ∈ p.support:=Walk.dart_fst_mem_support_of_mem_darts _ hd
    let q :=p.rotate u hu
    have hq:q.IsHamiltonianCycle:=hp.rotate hu
    have hd_q:d ∈ q.darts:=by
      simpa [q] using List.IsRotated.mem_iff (rotate_darts p u hu) |>.mpr hd
    have q_not_nil: ¬q.Nil:=by
      erw [nil_rotate]
      exact hp.1.not_nil
    have next_u_eq_v:q.getVert 1 =v:=by
      have heq:q.firstDart q_not_nil=d:=
        hq.isCycle.rB (q.firstDart_mem_darts q_not_nil) hd_q (by simp [u])
      have hsnd:=congrArg (fun z :G.qg.Dart ↦ z.snd) heq
      simpa [v] using hsnd
    have uv_not_edge:s(u,v) ∉ q.tail.edges:=by
      have:q=cons (q.adj_snd q_not_nil) q.tail:=by
        exact (q.cons_tail_eq q_not_nil).symm
      have:q.edges=s(u,v) ::q.tail.edges:=by
        simp only [this,edges_cons]
        simp [next_u_eq_v]
      intro h
      have nodup:=hq.1.edges_nodup
      rw [this] at nodup
      exact List.not_nodup_cons_of_mem h nodup
    have G_closure_del:G.qg.deleteEdges {s(u,v)} = G:=by
      exact xx _ hd' d.adj
    let q':=q.tail
      |>.toDeleteEdge s(u,v) uv_not_edge
      |>.transfer G (by
        simp (config:= {singlePass:=true}) only [← G_closure_del]
        exact edges_subset_edgeSet _)
      |>.copy next_u_eq_v rfl
    have perm_q':q'.support ~ Finset.univ.toList:=by
      rw [isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one] at hq
      simp only [transfer_transfer,support_copy,support_transfer,
        List.perm_iff_count,q']
      intro a
      rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
      simpa [support_tail_of_not_nil _ q_not_nil] using hq.2 _
    have hV: (Fintype.card V) ≥ 3:=hq.length_eq ▸ hq.isCycle.three_le_length
    have deg_sum:=zr G hd' d.adj
    have next_u:v=hq.qk u :=by
      obtain ⟨d',hd'₁,hd'₂,hd'₃⟩ :=hq.qH u
      have heq:d=d':=
        hq.isCycle.rB hd_q hd'₁ (by simpa [u] using hd'₂.symm)
      change d.snd=hq.qk u
      rw [← hd'₃]
      exact congrArg (fun z :G.qg.Dart ↦ z.snd) heq
    obtain ⟨w,w',d',hw,hw',d'_mem,hd'₁,hd'₂⟩ :=
      xN hq hV deg_sum next_u hd'
    have q'_support:q'.support=q.support.tail:=by
      simp [q',support_tail_of_not_nil _ q_not_nil]
    obtain ⟨i,i_lt,hi⟩ :=List.getElem_of_mem d'_mem
    simp only [length_darts] at i_lt
    have hi_darts:i < q.darts.length:=by simpa using i_lt
    rw [← hi,q.darts_getElem_eq_getVert i hi_darts] at hd'₂
    rw [← hi,q.darts_getElem_eq_getVert i hi_darts] at hd'₁
    change q.getVert i =w' at hd'₁
    change q.getVert (i+1) = w at hd'₂
    have i_nz:i ≠ 0:=by
      rintro rfl
      have huw':u=w':=by simpa using hd'₁
      exact G.loopless.irrefl _ (huw' ▸ hw'.symm)
    have i_min_1:i-1 < q'.darts.length:=by
      have q'_length:q'.length=q.length-1:=by
        simp [transfer_transfer,length_copy,length_transfer,q']
      simp [q'_length]
      omega
    have hd''₁: (q'.darts[i-1]).fst=w':=by
      rw [q'.darts_getElem_eq_getVert (i-1) i_min_1]
      change q'.getVert (i-1) = w'
      rw [show q'.getVert (i-1) = q.tail.getVert (i-1) by
        simp only [Walk.getVert_eq_getD_support,support_copy,support_transfer,q']]
      rw [q.getVert_tail,show i -1+1=i by omega,hd'₁]
    have hd''₂: (q'.darts[i-1]).snd=w:=by
      rw [q'.darts_getElem_eq_getVert (i-1) i_min_1]
      change q'.getVert (i-1+1) = w
      rw [show q'.getVert (i-1+1) = q.tail.getVert (i-1+1) by
        simp only [Walk.getVert_eq_getD_support,support_copy,support_transfer,q']]
      rw [q.getVert_tail,show i -1+1+1=i+1 by omega,hd'₂]
    have w'_ne_u:w' ≠ u:=fun eq ↦ by simp [eq] at hw'
    have Hamiltonian:=
      zi hV perm_q' w'_ne_u hw' hw q'.darts[i-1]
      (List.getElem_mem i_min_1) hd''₁ hd''₂
    exact nonHamiltonian Hamiltonian
private theorem yt {n} (hG: ¬IsHamiltonian G) :
    ¬IsHamiltonian (qg^[n] G) :=by
  classical
  induction n with
  | zero=> simpa
  | succ m ih=>
    rw [add_comm]
    contrapose ih
    simp only [iterate_add_apply,iterate_one] at ih ⊢
    exact yp ih
theorem sI:IsHamiltonian (qE G) ↔ IsHamiltonian G :=by
  classical
  apply Iff.intro <;> intro hG
  · unfold qE Erdos556.Function.v3 at hG
    contrapose hG
    exact yt hG
  · exact IsHamiltonian.mono (rs _) hG
private theorem wg (hV:3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsHamiltonian:=by
  classical
  obtain ⟨r,hr⟩ : ∃ r,Fintype.card V =r+3:=
    ⟨Fintype.card V -3,by omega⟩
  let e :Fin (r+3) ≃ V:=by
    simpa [hr] using (Fintype.equivFin V).symm
  let f :cycleGraph (r+3) →g (⊤ : SimpleGraph V) :=
    ⟨fun x ↦ e x,fun {a b} hab ↦ by
      simp only [top_adj,ne_eq]
      exact e.injective.ne hab.ne⟩
  let p := (cycleGraph.cycle r).map f
  intro _
  refine ⟨f 0,p,?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_,?_⟩
  · exact cycleGraph.isCycle_cycle.map e.injective
  · simp [p,hr]
theorem x3 [DecidableRel G.Adj] (hV: (Fintype.card V) ≥ 3)
    (hG: ∀ u,2*G.degree u ≥ (Fintype.card V)) : G.IsHamiltonian:=by
  classical
  suffices G.qE= (⊤ : SimpleGraph V) from
    sI.mp (this ▸ wg hV)
  rw [eq_top_iff]
  intro u v ne
  simp only [top_adj,ne_eq] at ne
  apply rK G ne
  calc
    (Fintype.card V) ≤ G.degree u +G.degree v :=by
      have:=hG u
      have:=hG v
      omega
    _ ≤ G.qE.degree u +G.qE.degree v :=
      add_le_add (G.degree_le_of_le (v:=u) (rs G))
        (G.degree_le_of_le (v:=v) (rs G))
end SimpleGraph
end d0


namespace FourBlockPaths

/-- Extend a finite embedding while preserving its original initial segment. -/
theorem extend_fin_embedding {A : Type*} [Fintype A] {k l : ℕ}
    (hkl : k ≤ l) (f : Fin k ↪ A) (hsize : l ≤ Fintype.card A) :
    ∃ g : Fin l ↪ A, ∀ i : Fin k, g (Fin.castLE hkl i) = f i := by
  classical
  revert hsize
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _
    exact ⟨f, fun _ => rfl⟩
  | succ n hkn ih =>
    intro hsize
    obtain ⟨g, hg⟩ := ih (by omega)
    have hnot : ¬ Function.Surjective g := by
      intro h
      have hb := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at hb
      omega
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ Set.range g := by
      simpa only [Function.Surjective, Set.mem_range, not_forall, not_exists] using hnot
    refine ⟨Fin.Embedding.snoc g hx, ?_⟩
    intro i
    change Fin.Embedding.snoc g hx (Fin.castLE hkn i).castSucc = f i
    rw [Fin.Embedding.snoc_castSucc, hg]


end FourBlockPaths


/-
Cycle construction for a cyclic sequence of singleton and two-vertex path segments.
New proof for the EC3 matching-absorption step of Erdos556, developed by @fqlx.
-/

open SimpleGraph Finset

namespace MatchingSplice

theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b)
    (x z : Fin b ↪ V) (y : Fin b → V)
    (hy : ∀ i j, i.val < k → j.val < k → y i = y j → i = j)
    (hxy : ∀ i j, j.val < k → x i ≠ y j)
    (hxz : ∀ i j, x i ≠ z j)
    (hyz : ∀ i j, i.val < k → y i ≠ z j)
    (hmatch : ∀ i, i.val < k → G.Adj (x i) (y i))
    (hsingle : ∀ i, k ≤ i.val → G.Adj (x i) (z i))
    (hdouble : ∀ i, i.val < k → G.Adj (y i) (z i))
    (hnext : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  classical
  let ix (a : Fin (2*b+k)) : Fin b :=
    ⟨if a.val < 3*k then a.val / 3 else k + (a.val - 3*k) / 2, by
      have := a.isLt
      split <;> omega⟩
  let isX (a : Fin (2*b+k)) : Prop :=
    (a.val < 3*k ∧ a.val % 3 = 0) ∨
      (3*k ≤ a.val ∧ (a.val - 3*k) % 2 = 0)
  let isY (a : Fin (2*b+k)) : Prop := a.val < 3*k ∧ a.val % 3 = 1
  let f (a : Fin (2*b+k)) : V :=
    if isX a then x (ix a) else if isY a then y (ix a) else z (ix a)
  have xrep (a) (ha : isX a) :
      (a.val = 3 * (ix a).val ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX] at *
    split <;> omega
  have yrep (a) (ha : isY a) :
      a.val = 3 * (ix a).val + 1 ∧ (ix a).val < k := by
    dsimp only [ix, isY] at *
    split <;> omega
  have zrep (a) (ha : ¬ isX a) (ha' : ¬ isY a) :
      (a.val = 3 * (ix a).val + 2 ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k + 1 ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX, isY] at *
    split <;> omega
  have hinj : Function.Injective f := by
    intro a c hac
    by_cases ha : isX a
    · by_cases hc : isX c
      · have he := congrArg Fin.val (x.injective (by simpa only [f, if_pos ha, if_pos hc] using hac))
        have ha' := xrep a ha
        have hc' := xrep c hc
        apply Fin.ext
        omega
      · by_cases hcy : isY c
        · exact (hxy _ _ (yrep c hcy).2 (by simpa only [f, if_pos ha, if_neg hc, if_pos hcy] using hac)).elim
        · exact (hxz _ _ (by simpa only [f, if_pos ha, if_neg hc, if_neg hcy] using hac)).elim
    · by_cases hay : isY a
      · by_cases hc : isX c
        · exact (hxy _ _ (yrep a hay).2 (by simpa only [f, if_neg ha, if_pos hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · have he := congrArg Fin.val (hy (ix a) (ix c) (yrep a hay).2 (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_pos hcy] using hac))
            have ha' := yrep a hay
            have hc' := yrep c hcy
            exact Fin.ext (by omega)
          · exact (hyz _ _ (yrep a hay).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy] using hac)).elim
      · by_cases hc : isX c
        · exact (hxz _ _ (by simpa only [f, if_neg ha, if_neg hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · exact (hyz _ _ (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_pos hcy] using hac.symm)).elim
          · have he := congrArg Fin.val (z.injective
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_neg hcy] using hac))
            have ha' := zrep a ha hay
            have hc' := zrep c hc hcy
            apply Fin.ext
            omega
  have rotval (i : Fin b) : (finRotate b i).val = (i.val+1)%b := by
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b)]
  have step (a c : Fin (2*b+k)) (hstep : (c-a).val = 1) : G.Adj (f a) (f c) := by
    have haLt := a.isLt
    have hcLt := c.isLt
    have hiaLt := (ix a).isLt
    have hicLt := (ix c).isLt
    rw [Fin.val_sub] at hstep
    have hac : c.val = a.val+1 ∨ (a.val+1 = 2*b+k ∧ c.val=0) := by
      by_cases hle : a.val ≤ c.val
      · rw [show 2*b+k-a.val+c.val = (2*b+k)+(c.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inr (by omega)
    by_cases ha : isX a
    · have har := xrep a ha
      have hc : ¬ isX c := by
        intro h
        have hcr := xrep c h
        omega
      by_cases hcy : isY c
      · have hcr := yrep c hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_pos ha, if_neg hc, if_pos hcy, he] using hmatch (ix c) hcr.2
      · have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        have hi : k ≤ (ix c).val := by omega
        simpa only [f, if_pos ha, if_neg hc, if_neg hcy, he] using hsingle (ix c) hi
    · by_cases hay : isY a
      · have har := yrep a hay
        have hc : ¬ isX c := by
          intro h
          have hcr := xrep c h
          omega
        have hcy : ¬ isY c := by
          intro h
          have hcr := yrep c h
          omega
        have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy, ← he] using hdouble (ix a) har.2
      · have har := zrep a ha hay
        have hc : isX c := by
          by_contra hn
          by_cases hyc : isY c
          · have hcr := yrep c hyc
            omega
          · have hcr := zrep c hn hyc
            omega
        have hcr := xrep c hc
        have he : finRotate b (ix a) = ix c := by
          apply Fin.ext
          rw [rotval]
          by_cases hlast : (ix a).val+1=b
          · rw [hlast, Nat.mod_self]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simpa only [f, if_neg ha, if_neg hay, if_pos hc, he] using hnext (ix a)
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a c hac
  rcases cycleGraph_adj'.mp hac with h | h
  · exact (step c a h).symm
  · exact step a c h

end MatchingSplice


/-
# Dense bipartite cycle with a bounded exceptional set

This independently proves the exact H1 statement proposed in PR14987,
Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1.
It does not prove that reduction's H2 or H3, or the original Ramsey theorem.

Credit: @fqlx for the interface and proof of the final lemma.
The cycle embedding is copied from accepted R2 (credit: @abduljaleel).
The Hall absorption helpers are copied from accepted R2.H2
(credit: @steveDOTdigital), with their mathematics unchanged.
The H1 statement is from PR14987 (credit: @tgg6956g2z-bot).
-/

open Finset SimpleGraph
namespace EC3DenseJoinProof

theorem cycle_rotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  haveI : NeZero m := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

theorem cycle_of_alternating_representatives {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) (U : Finset V) (x y : Fin m → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxu : ∀ i, x i ∉ U)
    (hmem : ∀ i, y i ∈ U ∧ G.Adj (x i) (y i) ∧ G.Adj (x (finRotate m i)) (y i)) :
    (cycleGraph (2 * m)).IsContained G := by
  have hxy (i j : Fin m) : x i ≠ y j := fun h => hxu i (by simpa only [h] using (hmem j).1)
  let half (a : Fin (2 * m)) : Fin m := ⟨a.val / 2, by have := a.isLt; omega⟩
  let f (a : Fin (2 * m)) := if a.val % 2 = 0 then x (half a) else y (half a)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · have he := congrArg Fin.val (hx (by simpa [f, ha, hb] using hab : x (half a) = x (half b)))
      dsimp [half] at he
      exact Fin.ext (by omega)
    · exact ((hxy _ _) (by simpa [f, ha, hb] using hab : x (half a) = y (half b))).elim
    · exact ((hxy _ _) (by simpa [f, ha, hb] using hab.symm : x (half b) = y (half a))).elim
    · have he := congrArg Fin.val (hy (by simpa [f, ha, hb] using hab : y (half a) = y (half b)))
      dsimp [half] at he
      exact Fin.ext (by omega)
  have step (a b : Fin (2 * m)) (hz : (b - a).val = 1) : G.Adj (f a) (f b) := by
    have hsize := a.isLt
    have hbsize := b.isLt
    rw [Fin.coe_sub] at hz
    have hab : b.val = a.val + 1 ∨ (a.val + 1 = 2 * m ∧ b.val = 0) := by
      by_cases hle : a.val ≤ b.val
      · rw [show 2 * m - a.val + b.val = 2 * m + (b.val - a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inr (by omega)
    rcases hab with h | ⟨haLast, hbZero⟩
    · by_cases ha : a.val % 2 = 0
      · have hb : b.val % 2 ≠ 0 := by omega
        have he : half a = half b := Fin.ext (by dsimp [half]; omega)
        simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.1
      · have hb : b.val % 2 = 0 := by omega
        have he : finRotate m (half a) = half b := by
          apply Fin.ext
          rw [cycle_rotate_val hm]
          dsimp [half]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.2.symm
    · have ha : a.val % 2 ≠ 0 := by omega
      have he : finRotate m (half a) = half b := by
        apply Fin.ext
        rw [cycle_rotate_val hm]
        dsimp [half]
        simp [show a.val / 2 + 1 = m by omega, hbZero]
      have hb : b.val % 2 = 0 := by omega
      simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.2.symm
  let hom : cycleGraph (2 * m) →g G := ⟨f, by
    intro a b hab
    rcases cycleGraph_adj'.mp hab with h | h
    · exact (step b a h).symm
    · exact step a b h⟩
  exact ⟨⟨hom, hinj⟩⟩

private def nb {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (G.Adj x)

private def holes {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (fun y => ¬ G.Adj x y)

private def both {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x y : V) := U.filter (fun z => G.Adj x z ∧ G.Adj y z)

private theorem part {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) : (nb G U x).card + (holes G U x).card = U.card :=
  card_filter_add_card_filter_not (G.Adj x)

private theorem common {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (a b : V) :
    (nb G U a).card ≤ (both G U a b).card + (holes G U b).card := by
  have sub : nb G U a ⊆ both G U a b ∪ holes G U b := by
    intro z hz
    obtain ⟨hu,ha⟩ := mem_filter.mp hz
    by_cases hb : G.Adj b z
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,ha,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hb⟩)
  exact (card_le_card sub).trans (card_union_le ..)

/-- Order a finite set with its exceptional entries in mutually nonconsecutive
cyclic slots. Extend the injection assigning those entries even positions. -/
private theorem separated_order {V : Type*} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (S P : Finset V) (hP : P ⊆ S) (hs : S.card=m) (hp : 2*P.card ≤ m) :
    ∃ x : Fin m → V, Function.Injective x ∧ (∀ i,x i ∈ S) ∧
      ∀ i, x i ∉ P ∨ x (finRotate m i) ∉ P := by
  classical
  let e := S.equivFinOfCardEq hs
  let b (w : P) : Fin m := e ⟨w.val,hP w.property⟩
  let k := P.equivFin
  let pos (w : P) : Fin m := ⟨2*(k w).val,by have := (k w).isLt; omega⟩
  have hb : Function.Injective b := by
    intro v w eq; exact Subtype.ext (congrArg (fun z : S => z.val) (e.injective eq))
  have hpos : Function.Injective pos := by
    intro v w eq; apply k.injective; apply Fin.ext
    have eq' := congrArg Fin.val eq
    change 2*_ = 2*_ at eq'; omega
  obtain ⟨φ,hφ⟩ := Equiv.Perm.exists_extending_pair b pos hb hpos
  let x (i : Fin m) := (e.symm (φ.symm i)).val
  have ispos (i : Fin m) (hi : x i ∈ P) : i=pos ⟨x i,hi⟩ := by
    rw [←hφ]
    have he : b ⟨x i,hi⟩=φ.symm i := by
      apply e.symm.injective; apply Subtype.ext
      simp [b,x]
    rw [he,φ.apply_symm_apply]
  refine ⟨x,Subtype.val_injective.comp (e.symm.injective.comp φ.symm.injective),
    fun i => (e.symm (φ.symm i)).property,?_⟩
  intro i
  by_contra! outside
  obtain ⟨hi,hj⟩ := outside
  have ei := congrArg Fin.val (ispos i hi)
  have ej := congrArg Fin.val (ispos (finRotate m i) hj)
  rw [cycle_rotate_val hm] at ej
  change i.val=2*(k ⟨x i,hi⟩).val at ei
  change (i.val+1)%m=2*(k ⟨x (finRotate m i),hj⟩).val at ej
  have lt := (k ⟨x i,hi⟩).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at ej
  omega

private theorem hall_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 2 ≤ m) (R : Finset V) (x : Fin m → V) (hx : Function.Injective x)
    (out : ∀ i,x i ∉ R)
    (hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion fun i => both G R (x i) (x (finRotate m i))).card)
    : cycleGraph (2*m) ⊑ G := by
  classical
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  obtain ⟨y,hy,ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact cycle_of_alternating_representatives G hm R x y hx hy out (fun i => mem_filter.mp (ht i))

/-- Fill the gaps by Hall. A gap touching an exceptional center needs only
enough neighbors to cover the at most twice as many exceptional gaps. -/
private theorem absorb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (R S P : Finset V) (sep : Disjoint S R) (hP : P ⊆ S)
    (hs : S.card=m) (hp : 2*P.card ≤ m)
    (one : ∀ a ∈ S, ∀ b ∈ S, a ∉ P ∨ b ∉ P → 2*P.card ≤ (both G R a b).card)
    (two : ∀ a ∈ S, ∀ b ∈ S, a ∉ P → b ∉ P → m ≤ (both G R a b).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨x,hx,hxS,hpos⟩ := separated_order hm S P hP hs hp
  apply hall_cycle G hm R x hx (fun i => Finset.disjoint_left.mp sep (hxS i))
  intro s
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  change s.card ≤ (s.biUnion t).card
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have le (j : Fin m) (hj : j ∈ s) : (t j).card ≤ (s.biUnion t).card :=
    card_le_card (fun z hz => mem_biUnion.mpr ⟨j,hj,hz⟩)
  by_cases good : ∃ j ∈ s,x j ∉ P ∧ x (finRotate m j) ∉ P
  · obtain ⟨j,hj,h₁,h₂⟩ := good
    exact (show s.card ≤ m by simpa using card_le_univ s).trans
      ((two _ (hxS j) _ (hxS _) h₁ h₂).trans (le j hj))
  · let bad (g : Fin m → V) := univ.filter (fun j => g j ∈ P)
    have cardBad (g : Fin m → V) (hg : Function.Injective g) : (bad g).card ≤ P.card :=
      card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) hg.injOn
    have sub : s ⊆ bad x ∪ bad (x ∘ finRotate m) := by
      intro j hj
      by_cases h : x j ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          by by_contra hn; exact good ⟨j,hj,h,hn⟩⟩)
    have hs' := (card_le_card sub).trans (card_union_le ..)
    have left := cardBad x hx
    have right := cardBad _ (hx.comp (finRotate m).injective)
    have low := (one _ (hxS i) _ (hxS _) (hpos i)).trans (le i hi)
    omega

/-- The exact single-colour hypothesis H1 of PR14987, unconditionally proved. -/
theorem dense_bipartite_cycle_with_exceptions
    (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A B₀ B : Finset (Fin (4 * m)))
    (hm : 2 ≤ m) (_hd : 1 ≤ d) (_hmd : 100 * d ≤ m)
    (hAB : Disjoint A B) (hB₀B : B₀ ⊆ B)
    (hA : m + 10 * d ≤ A.card) (hB : m ≤ B.card)
    (hB₀ : m ≤ B₀.card + m / 20)
    (hexcellent : ∀ x ∈ B₀, (A.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    (hmoderate : ∀ x ∈ B, A.card ≤ 4 * (A.filter (G.Adj x)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨S₀, hS₀B₀, hS₀⟩ := exists_subset_card_eq (min_le_right m B₀.card)
  obtain ⟨S, hS₀S, hSB, hS⟩ := exists_subsuperset_card_eq (hS₀B₀.trans hB₀B)
    (hS₀.trans_le (min_le_left ..)) hB
  let P := S \ S₀
  have hPS : P ⊆ S := sdiff_subset
  have hp : P.card ≤ m / 20 := by
    have h := card_sdiff_add_card_eq_card hS₀S
    change P.card + S₀.card = S.card at h
    omega
  have hsep : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxA
    exact Finset.disjoint_left.mp hAB hxA (hSB hxS)
  have good (x) (hx : x ∈ S) (hxp : x ∉ P) : (holes G A x).card ≤ d := by
    have hxS₀ : x ∈ S₀ := by
      by_contra h
      exact hxp (mem_sdiff.mpr ⟨hx, h⟩)
    exact hexcellent x (hS₀B₀ hxS₀)
  have moderate (x) (hx : x ∈ S) : A.card ≤ 4 * (nb G A x).card :=
    hmoderate x (hSB hx)
  apply absorb G hm A S P hsep hPS hS (by omega)
  · intro a ha b hb hab
    rcases hab with hagood | hbgood
    · have hcomm := common G A b a
      have hnb := moderate b hb
      have hholes := good a ha hagood
      have heq : both G A b a = both G A a b := by
        ext z
        simp only [both, mem_filter, and_comm]
      rw [heq] at hcomm
      omega
    · have hcomm := common G A a b
      have hnb := moderate a ha
      have hholes := good b hb hbgood
      omega
  · intro a ha b hb hagood hbgood
    have hpart := part G A a
    have hcomm := common G A a b
    have haholes := good a ha hagood
    have hbholes := good b hb hbgood
    omega

end EC3DenseJoinProof


/-
Matching-spliced dense bipartite cycle, the exact H2 proposed in PR14987.
The matching edges are kept as two-vertex segments. Hall's theorem assigns
the opposite part to the cyclic gaps between all segments.
Credit: @fqlx. The finite-embedding extension helper is from our separately
audited FourBlockPaths work; it depends only on Mathlib.
-/

open SimpleGraph Finset

namespace EC3Matching

theorem matching_spliced_cycle {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAB : Disjoint A B)
    (hb : B.card < m) (hb' : m ≤ B.card + m/20)
    (hsize : 2*m+10*d ≤ A.card+B.card)
    (hBA : ∀ z ∈ B, (A.filter (fun a => ¬ G.Adj z a)).card ≤ d)
    (hAb : ∀ a ∈ A, (B.filter (fun z => ¬ G.Adj a z)).card ≤ d)
    (hM : ∃ u v : Fin (2*(m-B.card)) → V,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧
      (∀ i j, u i ≠ v j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let b := B.card
  let k := 2*(m-b)
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b,k]; omega
  have hbk : b+k ≤ A.card := by dsimp [b,k]; omega
  have hbd : 4*d ≤ b := by dsimp [b]; omega
  have htotal : 2*b+k=2*m := by dsimp [b,k]; omega
  obtain ⟨u,v,hu,hv,huv,hdisj⟩ := hM
  change Fin k → V at u v
  let f (i : Fin (2*k)) : A :=
    if h : i.val < k then ⟨u ⟨i.val,h⟩,(huv _).1⟩
    else ⟨v ⟨i.val-k,by have := i.isLt; omega⟩,(huv _).2.1⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Subtype.val he
    dsimp only [f] at he'
    split at he' <;> split at he'
    · exact Fin.ext (congrArg (fun z : Fin k => z.val) (hu he'))
    · exact (hdisj _ _ he').elim
    · exact (hdisj _ _ he'.symm).elim
    · have h := congrArg (fun z : Fin k => z.val) (hv he')
      change i.val-k=j.val-k at h
      exact Fin.ext (by omega)
  obtain ⟨p,hp⟩ := FourBlockPaths.extend_fin_embedding
    (show 2*k ≤ b+k by omega) (⟨f,hf⟩ : Fin (2*k) ↪ A)
    (by simpa using hbk)
  have p_u (i : Fin k) : (p ⟨i.val,by have := i.isLt; omega⟩).val = u i := by
    have h := congrArg Subtype.val (hp ⟨i.val,by have := i.isLt; omega⟩)
    simpa [f, i.isLt] using h
  have p_v (i : Fin k) : (p ⟨i.val+k,by have := i.isLt; omega⟩).val = v i := by
    have h := congrArg Subtype.val (hp ⟨i.val+k,by have := i.isLt; omega⟩)
    have hlt : ¬ i.val+k < k := by omega
    simpa [f, hlt] using h
  let xi (i : Fin b) : Fin (b+k) :=
    ⟨if i.val < k then i.val else i.val+k, by have := i.isLt; split <;> omega⟩
  let yi (i : Fin b) : Fin (b+k) := ⟨i.val+k, by have := i.isLt; omega⟩
  have hxi : Function.Injective xi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [xi] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  have hyi : Function.Injective yi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [yi] at h
    exact Fin.ext (by omega)
  let x : Fin b ↪ V := ⟨fun i => (p (xi i)).val, Subtype.val_injective.comp (p.injective.comp hxi)⟩
  let y : Fin b ↪ V := ⟨fun i => (p (yi i)).val, Subtype.val_injective.comp (p.injective.comp hyi)⟩
  have hxA (i) : x i ∈ A := (p (xi i)).property
  have hyA (i) : y i ∈ A := (p (yi i)).property
  have hxy : ∀ i j : Fin b, j.val < k → x i ≠ y j := by
    intro i j hj he
    have h := congrArg Fin.val (p.injective (Subtype.ext he))
    dsimp only [xi,yi] at h
    split at h <;> omega
  have same (i : Fin b) (hi : k ≤ i.val) : x i = y i := by
    dsimp only [x,y,Function.Embedding.coeFn_mk]
    congr 2
    apply Fin.ext
    simp only [xi,yi,if_neg (by omega : ¬i.val<k)]
  have hedge (i : Fin b) (hi : i.val < k) : G.Adj (x i) (y i) := by
    have hu' : x i = u ⟨i.val,hi⟩ := by
      dsimp only [x,Function.Embedding.coeFn_mk,xi]
      simpa only [if_pos hi] using p_u ⟨i.val,hi⟩
    have hv' : y i = v ⟨i.val,hi⟩ := p_v ⟨i.val,hi⟩
    rw [hu',hv']
    exact (huv _).2.2
  let t (i : Fin b) : Finset V := B.filter
    (fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate b i)) z)
  have row (i : Fin b) : b ≤ (t i).card + 2*d := by
    let L := B.filter (fun z => ¬G.Adj (y i) z)
    let R := B.filter (fun z => ¬G.Adj (x (finRotate b i)) z)
    have sub : B ⊆ t i ∪ (L ∪ R) := by
      intro z hz
      by_cases h1 : G.Adj (y i) z
      · by_cases h2 : G.Adj (x (finRotate b i)) z
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,h1,h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h1⟩))
    have hL : L.card ≤ d := hAb _ (hyA i)
    have hR : R.card ≤ d := hAb _ (hxA _)
    have h := (card_le_card sub).trans (card_union_le ..)
    have h' := card_union_le L R
    dsimp [b]
    omega
  have column (z : V) (hz : z ∈ B) (w : Fin b ↪ V) (hw : ∀ i,w i ∈ A) :
      (univ.filter (fun i : Fin b => ¬G.Adj (w i) z)).card ≤ d := by
    apply (card_le_card_of_injOn w (t := A.filter (fun a => ¬G.Adj z a)) ?_ w.injective.injOn).trans (hBA z hz)
    intro i hi
    exact mem_filter.mpr ⟨hw i,fun h => (mem_filter.mp hi).2 h.symm⟩
  have hall : ∀ s : Finset (Fin b), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    by_cases hs : s.card ≤ 2*d
    · have hti : (t i).card ≤ (s.biUnion t).card := card_le_card
        (fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩)
      have hrow := row i
      omega
    · have hsub : B ⊆ s.biUnion t := by
        intro z hz
        by_contra hnot
        have h1 := column z hz y hyA
        let w : Fin b ↪ V := ⟨fun j => x (finRotate b j), x.injective.comp (finRotate b).injective⟩
        have h2 := column z hz w (fun j => hxA _)
        let L := univ.filter (fun j : Fin b => ¬G.Adj (y j) z)
        let R := univ.filter (fun j : Fin b => ¬G.Adj (x (finRotate b j)) z)
        have sub : s ⊆ L ∪ R := by
          intro j hj
          by_cases hL : G.Adj (y j) z
          · apply mem_union_right
            apply mem_filter.mpr
            refine ⟨mem_univ _,?_⟩
            intro hR
            exact hnot (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hz,hL,hR⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hL⟩)
        have hc := (card_le_card sub).trans (card_union_le ..)
        change L.card ≤ d at h1
        change R.card ≤ d at h2
        omega
      exact (show s.card ≤ b by simpa using card_le_univ s).trans (card_le_card hsub)
  obtain ⟨z,hz,hzt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let z' : Fin b ↪ V := ⟨z,hz⟩
  have hzB (i) : z' i ∈ B := (mem_filter.mp (hzt i)).1
  have hyz (i) : G.Adj (y i) (z' i) := (mem_filter.mp (hzt i)).2.1
  have hzx (i) : G.Adj (z' i) (x (finRotate b i)) := (mem_filter.mp (hzt i)).2.2.symm
  rw [←htotal]
  apply MatchingSplice.cycle_of_slots G hb2 hk x z' y
  · intro i j _ _ hij
    exact y.injective hij
  · exact hxy
  · intro i j he
    exact Finset.disjoint_left.mp hAB (hxA i) (he ▸ hzB j)
  · intro i j _ he
    exact Finset.disjoint_left.mp hAB (hyA i) (he ▸ hzB j)
  · exact hedge
  · intro i hi
    rw [same i hi]
    exact hyz i
  · intro i _
    exact hyz i
  · exact hzx

end EC3Matching


/-
Credit: @fqlx.
An unconditional Hamiltonicity lemma for the repaired PR14987.H3 configuration.
The missing smallness invariant `12 * Q.card ≤ A.card` is essential: the H3
statement in that PR without it has an explicit counterexample.

The imported closure proof was extracted and kernel-audited from the accepted
Łuczak proof by @hananzlt; its original Bondy--Chvátal development credits
Shuhao Song. This file is a scratch lemma, not a proof of the Ramsey target.
-/

open Finset SimpleGraph
namespace EC3RepairedHamiltonian

theorem hamiltonian_repaired_core {V : Type*} [Fintype V] [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100 * d ≤ m)
    (hcard : Fintype.card V = 2 * m)
    (hcover : ∀ x, x ∈ A ∨ x ∈ Q ∨ x ∈ D)
    (hsum : A.card + Q.card + D.card = 2 * m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀ ⊆ D) (hDsize : D.card ≤ D₀.card + 10 * d)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hAsize : 9 * m ≤ 10 * A.card)
    (hQsize : 12 * Q.card ≤ A.card)
    (hTsize : m + 10 * d ≤ A.card + Q.card)
    (hQdeg : ∀ q ∈ Q, A.card ≤ 3 * (A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬ G.Adj q y)).card ≤ d)
    (hD₀deg : ∀ x ∈ D₀, (Q.filter (fun y => ¬ G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    (hDdeg : ∀ x ∈ D, A.card ≤ 4 * (A.filter (G.Adj x)).card) :
    G.IsHamiltonian := by
  classical
  let H := G.qE
  have hGH : G ≤ H := SimpleGraph.rs G
  have closed (x y : V) (hne : x ≠ y)
      (hdeg : 2 * m ≤ H.degree x + H.degree y) : H.Adj x y :=
    SimpleGraph.rK G hne (by simpa only [hcard] using hdeg)
  have card_deg (X : Finset V) (x : V)
      (hx : ∀ y ∈ X, H.Adj x y) : X.card ≤ H.degree x := by
    exact card_le_card (show X ⊆ H.neighborFinset x from fun y hy => by
      simpa only [mem_neighborFinset] using hx y hy)
  have clique_deg (X : Finset V)
      (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → H.Adj x y)
      (x : V) (hx : x ∈ X) : X.card ≤ H.degree x + 1 := by
    have h := card_deg (X.erase x) x (by
      intro y hy
      rcases mem_erase.mp hy with ⟨hyx, hyX⟩
      exact hX x hx y hyX hyx.symm)
    have hc := card_erase_of_mem hx
    omega
  have part (X : Finset V) (x : V) :
      (X.filter (G.Adj x)).card + (X.filter (fun y => ¬ G.Adj x y)).card = X.card :=
    card_filter_add_card_filter_not (G.Adj x)
  have hA90 : 90 * d ≤ A.card := by omega
  have hAD₀ : Disjoint A D₀ := hAD.mono_right hD₀D
  have hQD₀ : Disjoint Q D₀ := hQD.mono_right hD₀D
  have hAcli : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y :=
    fun x hx y hy hne => hGH (hclique x hx y hy hne)
  have hAdeg (x : V) (hx : x ∈ A) : A.card ≤ H.degree x + 1 :=
    clique_deg A hAcli x hx
  have initial_union_degree (X Y : Finset V) (hXY : Disjoint X Y) (x : V) :
      (X.filter (G.Adj x)).card + (Y.filter (G.Adj x)).card ≤ H.degree x := by
    have h := card_deg ((X.filter (G.Adj x)) ∪ (Y.filter (G.Adj x))) x (by
      intro y hy
      rcases mem_union.mp hy with hy | hy <;> exact hGH (mem_filter.mp hy).2)
    rw [card_union_of_disjoint (hXY.mono (filter_subset ..) (filter_subset ..))] at h
    exact h
  have hAQedges : ∀ x ∈ A, ∀ q ∈ Q, H.Adj x q := by
    intro x hx q hq
    apply closed x q (fun h => Finset.disjoint_left.mp hAQ hx (h.symm ▸ hq))
    have ha := hAdeg x hx
    have hq1 := (hQdeg q hq).1
    have hq2 := (hQdeg q hq).2
    have hp := part D₀ q
    have hu := initial_union_degree A D₀ hAD₀ q
    omega
  have hQafter (q : V) (hq : q ∈ Q) : A.card + D₀.card ≤ H.degree q + d := by
    have h := card_deg (A ∪ (D₀.filter (G.Adj q))) q (by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (hAQedges x hx q hq).symm
      · exact hGH (mem_filter.mp hx).2)
    rw [card_union_of_disjoint (hAD₀.mono_right (filter_subset ..))] at h
    have hp := part D₀ q
    have hh := (hQdeg q hq).2
    omega
  have hQcli : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxdeg := hQafter x hx
    have hydeg := hQafter y hy
    omega
  let T := A ∪ Q
  have hTcard : T.card = A.card + Q.card := card_union_of_disjoint hAQ
  have hTcli : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hAcli x hx y hy hne
    · exact hAQedges x hx y hy
    · exact (hAQedges y hy x hx).symm
    · exact hQcli x hx y hy hne
  have hTD₀ : Disjoint T D₀ := disjoint_union_left.mpr ⟨hAD₀, hQD₀⟩
  have hD₀initial (x : V) (hx : x ∈ D₀) : T.card ≤ H.degree x + 2 * d := by
    have hu := initial_union_degree A Q hAQ x
    have ha := (hD₀deg x hx).2
    have hq := (hD₀deg x hx).1
    have hpa := part A x
    have hpq := part Q x
    omega
  have hTD₀edges : ∀ x ∈ T, ∀ y ∈ D₀, H.Adj x y := by
    intro x hx y hy
    apply closed x y (fun h => Finset.disjoint_left.mp hTD₀ hx (h.symm ▸ hy))
    have hxd := clique_deg T hTcli x hx
    have hyd := hD₀initial y hy
    omega
  have hD₀after (x : V) (hx : x ∈ D₀) : T.card ≤ H.degree x :=
    card_deg T x (fun y hy => (hTD₀edges y hy x hx).symm)
  have hD₀cli : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxd := hD₀after x hx
    have hyd := hD₀after y hy
    omega
  let C := T ∪ D₀
  let P := D \ D₀
  have hCcard : C.card = A.card + Q.card + D₀.card := by
    change (T ∪ D₀).card = A.card + Q.card + D₀.card
    rw [card_union_of_disjoint hTD₀, hTcard]
  have hPcard : P.card + D₀.card = D.card := card_sdiff_add_card_eq_card hD₀D
  have hPsmall : P.card ≤ 10 * d := by omega
  have hCPsum : C.card + P.card = 2 * m := by omega
  have hCcli : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hTcli x hx y hy hne
    · exact hTD₀edges x hx y hy
    · exact (hTD₀edges y hy x hx).symm
    · exact hD₀cli x hx y hy hne
  have hCPdis : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxP
    rcases mem_sdiff.mp hxP with ⟨hxD, hxnot⟩
    rcases mem_union.mp hxC with hxT | hxD₀
    · rcases mem_union.mp hxT with hxA | hxQ
      · exact Finset.disjoint_left.mp hAD hxA hxD
      · exact Finset.disjoint_left.mp hQD hxQ hxD
    · exact hxnot hxD₀
  have hPCedges : ∀ x ∈ P, ∀ y ∈ C, H.Adj x y := by
    intro x hx y hy
    apply closed x y (fun h => Finset.disjoint_left.mp hCPdis hy (h ▸ hx))
    have hyd := clique_deg C hCcli y hy
    have hxd := hDdeg x (mem_sdiff.mp hx).1
    have hsub := card_deg (A.filter (G.Adj x)) x (by
      intro z hz
      exact hGH (mem_filter.mp hz).2)
    omega
  have hPcli : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxd := card_deg C x (fun z hz => hPCedges x hx z hz)
    have hyd := card_deg C y (fun z hz => hPCedges y hy z hz)
    omega
  have hCPcover (x : V) : x ∈ C ∨ x ∈ P := by
    rcases hcover x with hxA | hxQ | hxD
    · exact Or.inl (mem_union_left _ (mem_union_left _ hxA))
    · exact Or.inl (mem_union_left _ (mem_union_right _ hxQ))
    · by_cases hxD₀ : x ∈ D₀
      · exact Or.inl (mem_union_right _ hxD₀)
      · exact Or.inr (mem_sdiff.mpr ⟨hxD, hxD₀⟩)
  have hall : ∀ x y : V, x ≠ y → H.Adj x y := by
    intro x y hne
    rcases hCPcover x with hx | hx <;> rcases hCPcover y with hy | hy
    · exact hCcli x hx y hy hne
    · exact (hPCedges y hy x hx).symm
    · exact hPCedges x hx y hy
    · exact hPcli x hx y hy hne
  apply SimpleGraph.sI.mp
  apply SimpleGraph.x3 (G := H) (by omega)
  intro x
  have h := clique_deg univ (fun u _ v _ hne => hall u v hne) x (mem_univ x)
  rw [card_univ] at h
  omega

end EC3RepairedHamiltonian


/-
# Finite subset selection for repaired EC3 absorption

Keep the complete block A and trim Q and D to obtain exactly 2m vertices.
Choose Q first, then preserve as many of the good D₀ vertices as possible.
The resulting exceptional D vertices still number at most 10d.
-/

open Finset

namespace EC3SubsetSelection

theorem exists_trimmed_blocks {V : Type*} [DecidableEq V]
    (m d : ℕ) (A Q D₀ D : Finset V)
    (hmd : 10 * d ≤ m) (hA : A.card < 2 * m)
    (hD₀D : D₀ ⊆ D)
    (htotal : 2 * m ≤ A.card + Q.card + D.card)
    (hleft : m + 10 * d ≤ A.card + Q.card)
    (hbad : D.card ≤ D₀.card + 10 * d) :
    ∃ Q' D₀' D' : Finset V,
      Q' ⊆ Q ∧ D₀' ⊆ D₀ ∧ D₀' ⊆ D' ∧ D' ⊆ D ∧
      A.card + Q'.card + D'.card = 2 * m ∧
      m + 10 * d ≤ A.card + Q'.card ∧
      D'.card ≤ D₀'.card + 10 * d := by
  obtain ⟨Q', hQ'Q, hQ'card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Q.card (2 * m - A.card))
  let r := 2 * m - A.card - Q'.card
  have hQ'bound : Q'.card ≤ 2 * m - A.card := by
    rw [hQ'card]
    exact Nat.min_le_right _ _
  have hrD : r ≤ D.card := by
    dsimp only [r]
    omega
  obtain ⟨D₀', hD₀'D₀, hD₀'card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left D₀.card r)
  have hD₀'r : D₀'.card ≤ r := by
    rw [hD₀'card]
    exact Nat.min_le_right _ _
  obtain ⟨D', hD₀'D', hD'D, hD'card⟩ :=
    Finset.exists_subsuperset_card_eq (hD₀'D₀.trans hD₀D) hD₀'r hrD
  refine ⟨Q', D₀', D', hQ'Q, hD₀'D₀, hD₀'D', hD'D, ?_, ?_, ?_⟩
  · dsimp only [r] at hD'card
    omega
  · omega
  · have hsize := Finset.card_le_card hD'D
    omega


end EC3SubsetSelection


/-
Finite-set transport and vertex selection for the repaired EC3 clique-absorption
lemma. The exact missing assumption is `12 * Q.card ≤ A.card`.
Credit: @fqlx; the repaired configuration and surrounding EC3 reduction are
based on PR14987 by @tgg6956g2z-bot, with its false original H3 corrected.
-/

open SimpleGraph Finset

namespace EC3RepairedAbsorption

theorem cycle_of_exact_core {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hsum : A.card+Q.card+D.card=2*m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀ ⊆ D) (hDsize : D.card ≤ D₀.card+10*d)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hAsize : 9*m ≤ 10*A.card) (hQsize : 12*Q.card ≤ A.card)
    (hTsize : m+10*d ≤ A.card+Q.card)
    (hQdeg : ∀ q ∈ Q, A.card ≤ 3*(A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬G.Adj q y)).card ≤ d)
    (hD₀deg : ∀ x ∈ D₀, (Q.filter (fun y => ¬G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬G.Adj x y)).card ≤ d)
    (hDdeg : ∀ x ∈ D, A.card ≤ 4*(A.filter (G.Adj x)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let S := A ∪ Q ∪ D
  have hAS : A ⊆ S := fun x hx => mem_union_left _ (mem_union_left _ hx)
  have hQS : Q ⊆ S := fun x hx => mem_union_left _ (mem_union_right _ hx)
  have hDS : D ⊆ S := fun x hx => mem_union_right _ hx
  have hD₀S : D₀ ⊆ S := hD₀D.trans hDS
  have hScard : S.card=2*m := by
    rw [show S.card=(A∪Q).card+D.card from card_union_of_disjoint (disjoint_union_left.mpr ⟨hAD,hQD⟩),
      card_union_of_disjoint hAQ,hsum]
  let lift (X : Finset V) : Finset S := X.subtype (fun x => x∈S)
  have mem_lift (X : Finset V) (x : S) : x∈lift X ↔ x.val∈X := by
    simp only [lift,Finset.mem_subtype]
  have card_lift (X : Finset V) (hX : X⊆S) : (lift X).card=X.card := by
    rw [Finset.card_subtype,filter_eq_self.mpr hX]
  have card_filter (X : Finset V) (hX : X⊆S) (P : V→Prop) [DecidablePred P] :
      ((lift X).filter (fun x : S => P x.val)).card=(X.filter P).card := by
    have he : (lift X).filter (fun x : S => P x.val)=lift (X.filter P) := by
      ext x
      simp only [mem_filter,mem_lift]
    rw [he,card_lift _ ((filter_subset ..).trans hX)]
  have disj_lift {X Y : Finset V} (h : Disjoint X Y) : Disjoint (lift X) (lift Y) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((mem_lift _ _).mp hx) ((mem_lift _ _).mp hy)
  let H := G.induce (S : Set V)
  have hcard : Fintype.card S=2*m := by simpa using hScard
  have hham : H.IsHamiltonian := by
    apply EC3RepairedHamiltonian.hamiltonian_repaired_core m d H
      (lift A) (lift Q) (lift D₀) (lift D) hm hd hmd hcard
    · intro x
      have hx : x.val∈S := x.property
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact Or.inl ((mem_lift _ _).mpr hx)
        · exact Or.inr (Or.inl ((mem_lift _ _).mpr hx))
      · exact Or.inr (Or.inr ((mem_lift _ _).mpr hx))
    · simpa only [card_lift A hAS,card_lift Q hQS,card_lift D hDS] using hsum
    · exact disj_lift hAQ
    · exact disj_lift hAD
    · exact disj_lift hQD
    · intro x hx
      exact (mem_lift _ _).mpr (hD₀D ((mem_lift _ _).mp hx))
    · simpa only [card_lift D hDS,card_lift D₀ hD₀S] using hDsize
    · intro x hx y hy hne
      exact hclique _ ((mem_lift _ _).mp hx) _ ((mem_lift _ _).mp hy)
        (fun he => hne (Subtype.ext he))
    · simpa only [card_lift A hAS] using hAsize
    · simpa only [card_lift A hAS,card_lift Q hQS] using hQsize
    · simpa only [card_lift A hAS,card_lift Q hQS] using hTsize
    · intro q hq
      have h := hQdeg q.val ((mem_lift _ _).mp hq)
      change (lift A).card ≤ 3*((lift A).filter (fun x => G.Adj q.val x.val)).card ∧
        ((lift D₀).filter (fun x => ¬G.Adj q.val x.val)).card ≤ d
      rw [card_lift A hAS,
        card_filter A hAS (fun y => G.Adj q.val y),
        card_filter D₀ hD₀S (fun y => ¬G.Adj q.val y)]
      exact h
    · intro x hx
      have h := hD₀deg x.val ((mem_lift _ _).mp hx)
      change ((lift Q).filter (fun y => ¬G.Adj x.val y.val)).card ≤ d ∧
        ((lift A).filter (fun y => ¬G.Adj x.val y.val)).card ≤ d
      rw [card_filter Q hQS (fun y => ¬G.Adj x.val y),
        card_filter A hAS (fun y => ¬G.Adj x.val y)]
      exact h
    · intro x hx
      have h := hDdeg x.val ((mem_lift _ _).mp hx)
      change (lift A).card ≤ 4*((lift A).filter (fun y => G.Adj x.val y.val)).card
      rw [card_lift A hAS,card_filter A hAS (fun y => G.Adj x.val y)]
      exact h
  obtain ⟨z,p,hp⟩ := hham (by change Fintype.card S ≠ 1; omega)
  have hc : cycleGraph (2*m) ⊑ H :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨z,p,hp.isCycle,hp.length_eq.trans hcard⟩
  exact hc.trans (Embedding.induce (G:=G) (S : Set V)).isContained

theorem repaired_clique_absorption {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀⊆D) (hDsize : D.card≤D₀.card+10*d)
    (hclique : ∀ x∈A,∀ y∈A,x≠y→G.Adj x y)
    (hAsize : 9*m≤10*A.card) (hQsize : 12*Q.card≤A.card)
    (htotal : 2*m≤A.card+Q.card+D.card)
    (hTsize : m+10*d≤A.card+Q.card)
    (hQdeg : ∀q∈Q,A.card≤3*(A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y=>¬G.Adj q y)).card≤d)
    (hD₀deg : ∀x∈D₀,(Q.filter (fun y=>¬G.Adj x y)).card≤d ∧
      (A.filter (fun y=>¬G.Adj x y)).card≤d)
    (hDdeg : ∀x∈D,A.card≤4*(A.filter (G.Adj x)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  by_cases ha : 2*m≤A.card
  · obtain ⟨e⟩ : Nonempty (Fin (2*m) ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
    let f : cycleGraph (2*m) →g G := ⟨fun i=>(e i).val,by
      intro i j hij
      exact hclique _ (e i).property _ (e j).property
        (fun he=>hij.ne (e.injective (Subtype.ext he)))⟩
    exact ⟨⟨f,Subtype.val_injective.comp e.injective⟩⟩
  · obtain ⟨Q',D₀',D',hQ',hD₀',hD₀D',hD',hsum,hleft,hbad⟩ :=
      EC3SubsetSelection.exists_trimmed_blocks m d A Q D₀ D
        (by omega) (by omega) hD₀D htotal hTsize hDsize
    apply cycle_of_exact_core m d G A Q' D₀' D' hm hd hmd hsum
      (hAQ.mono_right hQ') (hAD.mono_right hD') (hQD.mono hQ' hD')
      hD₀D' hbad hclique hAsize
    · exact (Nat.mul_le_mul_left 12 (card_le_card hQ')).trans hQsize
    · exact hleft
    · intro q hq
      have h := hQdeg q (hQ' hq)
      exact ⟨h.1,(card_le_card (filter_subset_filter _ hD₀')).trans h.2⟩
    · intro x hx
      have h := hD₀deg x (hD₀' hx)
      exact ⟨(card_le_card (filter_subset_filter _ hQ')).trans h.1,h.2⟩
    · intro x hx
      exact hDdeg x (hD' hx)

end EC3RepairedAbsorption


-- Reduction Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1
-- of step Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3
-- Credit: @tgg6956g2z-bot

/-
# Repaired EC3 absorption reduction

We discharge the 3-colour vertex cleaning, pigeonhole classification, maximal red/blue
matching extraction inside `A'`, and all EC3 block-size arithmetic directly in `main`,
reducing `R1.H3` to three standalone single-colour graph lemmas:

* `H1`: Dense bipartite cycle with bounded exceptions (Hall's theorem, as in `R2.H2`).
* `H2`: Greedy matching-spliced dense bipartite cycle.
* `H3`: Green clique + dense bipartite alternating-path absorption.
-/

open Filter SimpleGraph Finset

open OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R3 in
private lemma bad_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X Y : Finset (Fin N)) (d : ℕ) (δ : ℝ)
    (hδ : δ * X.card * Y.card ≤ d * d)
    (hd : (1 - δ) * X.card * Y.card ≤ ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) :
    (X.filter fun x => d < (Y.filter fun y => ¬ G.Adj x y).card).card ≤ d := by
  have hs : (∑ x ∈ X, (Y.filter (G.Adj x)).card) +
      ∑ x ∈ X, (Y.filter fun y => ¬ G.Adj x y).card = X.card * Y.card := by
    rw [← sum_add_distrib]
    simp [card_filter_add_card_filter_not]
  have hm : ∑ x ∈ X, (Y.filter fun y => ¬ G.Adj x y).card ≤ d * d := by
    have : (∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) +
        ∑ x ∈ X, ((Y.filter fun y => ¬ G.Adj x y).card : ℝ) = X.card * Y.card := by
      exact_mod_cast hs
    exact_mod_cast (by linarith : (∑ x ∈ X, ((Y.filter fun y => ¬ G.Adj x y).card : ℝ)) ≤ d * d)
  have hl : (X.filter fun x => d < (Y.filter fun y => ¬ G.Adj x y).card).card * (d + 1) ≤
      ∑ x ∈ X, (Y.filter fun y => ¬ G.Adj x y).card :=
    (by simp : _ = ∑ _x ∈ _, (d + 1)).le.trans <|
      (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans (sum_le_sum_of_subset (filter_subset _ _))
  by_contra! h
  have := (Nat.mul_le_mul_right (d + 1) h).trans (hl.trans hm)
  nlinarith

private lemma max_match {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (K : ℕ) :
    (∃ u v : Fin K → V, Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧ ∀ i j, u i ≠ v j) ∨
    (∃ M ⊆ A, M.card ≤ 2 * (K - 1) ∧ ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ G.Adj x y) := by
  have haux : ∀ k ≤ K,
      (∃ u v : Fin k → V, Function.Injective u ∧ Function.Injective v ∧
        (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧ ∀ i j, u i ≠ v j) ∨
      (∃ M ⊆ A, M.card ≤ 2 * (K - 1) ∧ ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ G.Adj x y) := by
    intro k; induction k with
    | zero => exact fun _ => Or.inl ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨u, v, hu, hv, huv, hdisj⟩ | hmax
      · let M := univ.image u ∪ univ.image v
        have hMA : M ⊆ A := union_subset
          (image_subset_iff.mpr fun i _ => (huv i).1)
          (image_subset_iff.mpr fun i _ => (huv i).2.1)
        have hMc : M.card ≤ 2 * k := by
          have : M.card ≤ (univ.image u).card + (univ.image v).card := card_union_le _ _
          have h1 : (univ.image u).card ≤ k := card_image_le.trans (by simp)
          have h2 : (univ.image v).card ≤ k := card_image_le.trans (by simp)
          omega
        by_cases he : ∃ x ∈ A \ M, ∃ y ∈ A \ M, G.Adj x y
        · obtain ⟨x, hx, y, hy, hxy⟩ := he
          obtain ⟨hxA, hxM⟩ := mem_sdiff.mp hx
          obtain ⟨hyA, hyM⟩ := mem_sdiff.mp hy
          refine Or.inl ⟨Fin.snoc u x, Fin.snoc v y, ?_, ?_, ?_, ?_⟩
          · intro a b; refine Fin.lastCases ?_ (fun a' => ?_) a <;>
              refine Fin.lastCases ?_ (fun b' => ?_) b <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
            · exact fun h => (hxM (mem_union_left _ (mem_image.mpr ⟨b', mem_univ _, h.symm⟩))).elim
            · exact fun h => (hxM (mem_union_left _ (mem_image.mpr ⟨a', mem_univ _, h⟩))).elim
            · exact fun h => hu h
          · intro a b; refine Fin.lastCases ?_ (fun a' => ?_) a <;>
              refine Fin.lastCases ?_ (fun b' => ?_) b <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
            · exact fun h => (hyM (mem_union_right _ (mem_image.mpr ⟨b', mem_univ _, h.symm⟩))).elim
            · exact fun h => (hyM (mem_union_right _ (mem_image.mpr ⟨a', mem_univ _, h⟩))).elim
            · exact fun h => hv h
          · intro i; refine Fin.lastCases ?_ (fun i' => ?_) i
            · simpa using ⟨hxA, hyA, hxy⟩
            · simpa using huv i'
          · intro a b; refine Fin.lastCases ?_ (fun a' => ?_) a <;>
              refine Fin.lastCases ?_ (fun b' => ?_) b <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
            · exact G.ne_of_adj hxy
            · intro h; exact hxM (mem_union_right _ (mem_image.mpr ⟨b', mem_univ _, h.symm⟩))
            · intro h; exact hyM (mem_union_left _ (mem_image.mpr ⟨a', mem_univ _, h⟩))
            · exact hdisj a' b'
        · push_neg at he; exact Or.inr ⟨M, hMA, by omega, he⟩
      · exact Or.inr hmax
  exact haux K le_rfl

set_option maxHeartbeats 4000000 in
open OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R3 in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R3.H3 := by
  classical
  refine ⟨1 / 100, by norm_num, fun μ hμp hμl => ⟨μ * μ / 10000000000, by positivity, ?_⟩⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (20000 / μ)
  filter_upwards [eventually_ge_atTop (2 * max M₀ 2000)] with n hn ⟨m, hm_eq⟩
  obtain rfl : n = 2 * m := by omega
  have hm2 : 2000 ≤ m := by omega
  have hμm : μ * m ≤ (m : ℝ) / 100 := by
    have := mul_le_mul_of_nonneg_right hμl (Nat.cast_nonneg m); linarith
  have hmmu : (20000 : ℝ) < μ * m := by
    have h1 : (20000 : ℝ) / μ < m := hM₀.trans_le (by exact_mod_cast (show M₀ ≤ m by omega))
    simpa [mul_comm] using (div_lt_iff₀ hμp).mp h1
  rw [show 2 * (2 * m) = 4 * m by omega]
  intro δ hδp hδl c hc f hsz hdn
  letI : ∀ i, DecidableRel (c i).Adj := fun i => Classical.decRel _
  let W : Fin 4 → Finset (Fin (4 * m)) := fun j => univ.filter (f · = j)
  have hdisW : ∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j) := fun i j hij =>
    disjoint_left.mpr fun x hx hy => hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hsumW : (W 0).card + (W 1).card + (W 2).card + (W 3).card = 4 * m := by
    have hu : univ = W 0 ∪ W 1 ∪ W 2 ∪ W 3 := by
      ext v; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff, W]
      generalize f v = j; fin_cases j <;> decide
    have hc4 : (univ : Finset (Fin (4 * m))).card = 4 * m := by simp
    rw [hu, card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisW 0 3 (by decide), hdisW 1 3 (by decide)⟩, hdisW 2 3 (by decide)⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisW 0 2 (by decide), hdisW 1 2 (by decide)⟩),
      card_union_of_disjoint (hdisW 0 1 (by decide))] at hc4
    exact hc4
  have hcardW (j : Fin 4) : Nat.card {v : Fin (4 * m) // f v = j} = (W j).card := by
    simp [W, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases hsz with ⟨hmin, ha3, hdom, ha03⟩
  simp only [hcardW, Nat.cast_mul, Nat.cast_ofNat] at hmin ha3 hdom ha03
  have ha0 : (1 - 4 / 5 * μ) * m ≤ (W 0).card := by
    have := hmin.trans (min_le_left _ _); linarith
  have ha1 : (1 - 4 / 5 * μ) * m ≤ (W 1).card := by
    have := hmin.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have ha2 : (1 - 4 / 5 * μ) * m ≤ (W 2).card := by
    have := hmin.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have ha0g1 : ((W 1).card : ℝ) + μ * m ≤ (W 0).card := by
    have := le_max_left ((W 1).card : ℝ) (max ((W 2).card : ℝ) ((W 3).card : ℝ)); linarith
  have ha0g2 : ((W 2).card : ℝ) + μ * m ≤ (W 0).card := by
    have := (le_max_left ((W 2).card : ℝ) ((W 3).card : ℝ)).trans (le_max_right ((W 1).card : ℝ) _); linarith
  have ha12 : (2 - 3 / 5 * μ) * m ≤ ((W 1).card : ℝ) + (W 2).card := by
    have : ((W 0).card : ℝ) + (W 1).card + (W 2).card + (W 3).card = 4 * m := by exact_mod_cast hsumW
    linarith
  let d := Nat.floor (μ * m / 1000)
  have hd_pos : 1 ≤ d := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ μ * m / 1000))
  have hd_up : (d : ℝ) ≤ μ * m / 1000 := Nat.floor_le (by positivity)
  have hd_lo : μ * m / 2000 ≤ d := by have := Nat.lt_floor_add_one (μ * m / 1000); linarith
  have h100d : 100 * d ≤ m := by exact_mod_cast (by linarith : (100 * d : ℝ) ≤ m)
  have hpd (k : Fin 3) (i j : Fin 4)
      (hm : (k, ({i} : Finset (Fin 4)), ({j} : Finset (Fin 4))) ∈
        ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))) :
      (1 - δ) * (W i).card * (W j).card ≤ ∑ x ∈ W i, (((W j).filter ((c k).Adj x)).card : ℝ) ∧
      (1 - δ) * (W j).card * (W i).card ≤ ∑ y ∈ W j, (((W i).filter ((c k).Adj y)).card : ℝ) := by
    have h0 := hdn k {i} {j} hm
    have hW (r : Fin 4) : Nat.card {v : Fin (4 * m) // f v ∈ ({r} : Finset (Fin 4))} = (W r).card := by
      simp [W, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hE : Nat.card {e : Fin (4 * m) × Fin (4 * m) //
        f e.1 ∈ ({i} : Finset (Fin 4)) ∧ f e.2 ∈ ({j} : Finset (Fin 4)) ∧ (c k).Adj e.1 e.2} =
        ∑ x ∈ W i, ((W j).filter ((c k).Adj x)).card := by
      simpa [W] using relation_count (W i) (W j) (c k).Adj
    rw [hW i, hW j, hE] at h0
    have hs : (∑ x ∈ W i, (((W j).filter ((c k).Adj x)).card : ℝ)) =
        ∑ y ∈ W j, (((W i).filter ((c k).Adj y)).card : ℝ) := by
      exact_mod_cast relation_count_symm (W i) (W j) (c k).Adj (fun _ _ h => h.symm)
    push_cast at h0
    exact ⟨h0, by linarith⟩
  have hδc (X Y : Finset (Fin (4 * m))) : δ * X.card * Y.card ≤ d * d := by
    have hX : (X.card : ℝ) ≤ 4 * m := by exact_mod_cast (by simpa using card_le_univ X : X.card ≤ 4 * m)
    have hY : (Y.card : ℝ) ≤ 4 * m := by exact_mod_cast (by simpa using card_le_univ Y : Y.card ≤ 4 * m)
    calc δ * X.card * Y.card ≤ (μ * μ / 10000000000) * (4 * m) * (4 * m) := by gcongr
      _ ≤ (μ * m / 2000) * (μ * m / 2000) := by linarith only [sq_nonneg (μ * m)]
      _ ≤ d * d := mul_self_le_mul_self (by positivity) hd_lo
  have hd01 := hpd 0 0 1 (by simp)
  have hd13 := hpd 1 0 3 (by simp)
  have hd22 := hpd 2 0 2 (by simp)
  let Ab1 := (W 0).filter fun x => d < ((W 1).filter fun y => ¬ (c 0).Adj x y).card
  let Ab2 := (W 0).filter fun x => d < ((W 2).filter fun y => ¬ (c 2).Adj x y).card
  let Ab3 := (W 0).filter fun x => d < ((W 3).filter fun y => ¬ (c 1).Adj x y).card
  have hAb1 : Ab1.card ≤ d := bad_le (c 0) (W 0) (W 1) d δ (hδc _ _) hd01.1
  have hAb2 : Ab2.card ≤ d := bad_le (c 2) (W 0) (W 2) d δ (hδc _ _) hd22.1
  have hAb3 : Ab3.card ≤ d := bad_le (c 1) (W 0) (W 3) d δ (hδc _ _) hd13.1
  let A' := W 0 \ (Ab1 ∪ Ab2 ∪ Ab3)
  have hA's : A' ⊆ W 0 := sdiff_subset
  have hA'c : (W 0).card ≤ A'.card + 3 * d := by
    have h1 := card_sdiff_add_card_inter (W 0) (Ab1 ∪ Ab2 ∪ Ab3)
    change A'.card + _ = _ at h1
    have h2 : (W 0 ∩ (Ab1 ∪ Ab2 ∪ Ab3)).card ≤ (Ab1 ∪ Ab2 ∪ Ab3).card := card_le_card inter_subset_right
    have h3 := (card_union_le (Ab1 ∪ Ab2) Ab3).trans (Nat.add_le_add_right (card_union_le Ab1 Ab2) _)
    omega
  have hgood (k : Fin 3) (j : Fin 4)
      (h : (1 - δ) * (W j).card * (W 0).card ≤ ∑ y ∈ W j, (((W 0).filter ((c k).Adj y)).card : ℝ)) :
      (W j).card ≤ ((W j).filter fun x => ((W 0).filter fun y => ¬ (c k).Adj x y).card ≤ d).card + d := by
    have hb := bad_le (c k) (W j) (W 0) d δ (hδc _ _) h
    have hs := card_filter_add_card_filter_not (s := W j)
      fun x => ((W 0).filter fun y => ¬ (c k).Adj x y).card ≤ d
    have hn : ((W j).filter fun x => ¬ ((W 0).filter fun y => ¬ (c k).Adj x y).card ≤ d).card ≤ d := by
      simpa only [not_le] using hb
    omega
  let B₀ := (W 1).filter fun x => ((W 0).filter fun y => ¬ (c 0).Adj x y).card ≤ d
  let C₀ := (W 2).filter fun x => ((W 0).filter fun y => ¬ (c 2).Adj x y).card ≤ d
  let D₀ := (W 3).filter fun x => ((W 0).filter fun y => ¬ (c 1).Adj x y).card ≤ d
  have hB0c : (W 1).card ≤ B₀.card + d := hgood 0 1 hd01.2
  have hC0c : (W 2).card ≤ C₀.card + d := hgood 2 2 hd22.2
  have hD0c : (W 3).card ≤ D₀.card + d := hgood 1 3 hd13.2
  have hA'm : m + 100 * d ≤ A'.card := by
    have : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
    exact_mod_cast (by linarith : (m : ℝ) + 100 * d ≤ A'.card)
  let outA := univ \ A'
  let Ball := outA.filter fun x => A'.card ≤ 3 * (A'.filter ((c 0).Adj x)).card
  let Call := outA.filter fun x => A'.card ≤ 3 * (A'.filter ((c 2).Adj x)).card
  let Dall := outA.filter fun x => A'.card ≤ 3 * (A'.filter ((c 1).Adj x)).card
  have hsub_all (k : Fin 3) (j : Fin 4) (hj : (0 : Fin 4) ≠ j) :
      ((W j).filter fun x => ((W 0).filter fun y => ¬ (c k).Adj x y).card ≤ d) ⊆
        outA.filter fun x => A'.card ≤ 3 * (A'.filter ((c k).Adj x)).card := fun x hx => by
    have hm : (A'.filter fun y => ¬ (c k).Adj x y).card ≤ d :=
      (card_le_card (filter_subset_filter _ hA's)).trans (mem_filter.mp hx).2
    have := card_filter_add_card_filter_not (s := A') ((c k).Adj x)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hA =>
      disjoint_left.mp (hdisW 0 j hj) (hA's hA) (mem_filter.mp hx).1⟩, by omega⟩
  have hB0B : B₀ ⊆ Ball := hsub_all 0 1 (by decide)
  have hC0C : C₀ ⊆ Call := hsub_all 2 2 (by decide)
  have hD0D : D₀ ⊆ Dall := hsub_all 1 3 (by decide)
  have hm20 {j : Fin 4} {S : Finset (Fin (4 * m))} (hj : (1 - 4 / 5 * μ) * m ≤ (W j).card)
      (hS : (W j).card ≤ S.card + d) : m ≤ S.card + m / 20 := by
    have : ((W j).card : ℝ) ≤ S.card + d := by exact_mod_cast hS
    have hN : 25 * m ≤ 25 * S.card + m := by
      exact_mod_cast (by linarith : 25 * (m : ℝ) ≤ 25 * S.card + m)
    omega
  have hB0m20 : m ≤ B₀.card + m / 20 := hm20 ha1 hB0c
  have hC0m20 : m ≤ C₀.card + m / 20 := hm20 ha2 hC0c
  have hcase1 (k : Fin 3) (j : Fin 4)
      (B₀' Ball' : Finset (Fin (4 * m)))
      (hB0def : B₀' = (W j).filter fun x => ((W 0).filter fun y => ¬ (c k).Adj x y).card ≤ d)
      (hBalldef : Ball' = outA.filter fun x => A'.card ≤ 3 * (A'.filter ((c k).Adj x)).card)
      (hsub : B₀' ⊆ Ball') (hm20' : m ≤ B₀'.card + m / 20) (hbig : m ≤ Ball'.card) :
      ∃ i, cycleGraph (2 * m) ⊑ c i := by
    subst hB0def; subst hBalldef
    refine ⟨k, EC3DenseJoinProof.dense_bipartite_cycle_with_exceptions m d (c k) A' _ _
      (by omega) hd_pos h100d (disjoint_sdiff.mono_right (filter_subset _ _)) hsub (by omega) hbig hm20'
      (fun x hx => (card_le_card (filter_subset_filter _ hA's)).trans (mem_filter.mp hx).2)
      (fun x hx => by have := (mem_filter.mp hx).2; omega)⟩
  by_cases hBall : m ≤ Ball.card
  · exact hcase1 0 1 B₀ Ball rfl rfl hB0B hB0m20 hBall
  by_cases hCall : m ≤ Call.card
  · exact hcase1 2 2 C₀ Call rfl rfl hC0C hC0m20 hCall
  push_neg at hBall hCall
  have hB0lt : B₀.card < m := (card_le_card hB0B).trans_lt hBall
  have hC0lt : C₀.card < m := (card_le_card hC0C).trans_lt hCall
  have hW1le : (W 1).card ≤ m + d := by omega
  have hW2le : (W 2).card ≤ m + d := by omega
  have ha0hi : (1 + 7 / 10 * μ) * m ≤ (W 0).card := by
    rcases le_total ((W 1).card : ℝ) (W 2).card with h | h <;> linarith
  have hsum2 {S : Finset (Fin (4 * m))} {j j' : Fin 4}
      (hS : (W j).card ≤ S.card + d) (hW' : (W j').card ≤ m + d)
      (hjj' : ((W 1).card : ℝ) + (W 2).card = ((W j).card : ℝ) + (W j').card) :
      2 * m + 10 * d ≤ A'.card + S.card := by
    have h1 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
    have h2 : ((W j).card : ℝ) ≤ S.card + d := by exact_mod_cast hS
    have h3 : ((W j').card : ℝ) ≤ m + d := by exact_mod_cast hW'
    exact_mod_cast (by linarith : 2 * (m : ℝ) + 10 * d ≤ A'.card + S.card)
  have hA'B0 : 2 * m + 10 * d ≤ A'.card + B₀.card := hsum2 hB0c hW2le rfl
  have hA'C0 : 2 * m + 10 * d ≤ A'.card + C₀.card := hsum2 hC0c hW1le (add_comm _ _)
  rcases max_match (c 0) A' (2 * (m - B₀.card)) with hm0 | ⟨M₀, hM0s, hM0c, hM0m⟩
  · refine ⟨0, EC3Matching.matching_spliced_cycle m d (c 0) A' B₀ (by omega) hd_pos h100d
      (disjoint_left.mpr fun x hxA hxB => disjoint_left.mp (hdisW 0 1 (by decide)) (hA's hxA) (mem_filter.mp hxB).1)
      hB0lt hB0m20 hA'B0
      (fun x hx => (card_le_card (filter_subset_filter _ hA's)).trans (mem_filter.mp hx).2)
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans <| by
        by_contra! hlt
        exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA's hx, hlt⟩)))) hm0⟩
  rcases max_match (c 2) A' (2 * (m - C₀.card)) with hm2 | ⟨M₂, hM2s, hM2c, hM2m⟩
  · refine ⟨2, EC3Matching.matching_spliced_cycle m d (c 2) A' C₀ (by omega) hd_pos h100d
      (disjoint_left.mpr fun x hxA hxC => disjoint_left.mp (hdisW 0 2 (by decide)) (hA's hxA) (mem_filter.mp hxC).1)
      hC0lt hC0m20 hA'C0
      (fun x hx => (card_le_card (filter_subset_filter _ hA's)).trans (mem_filter.mp hx).2)
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans <| by
        by_contra! hlt
        exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA's hx, hlt⟩)))) hm2⟩
  let M := M₀ ∪ M₂
  let A'' := A' \ M
  have hMs : M ⊆ A' := union_subset hM0s hM2s
  have hrBC : ((m - B₀.card : ℕ) : ℝ) + (m - C₀.card : ℕ) ≤ 3 / 5 * μ * m + 2 * d := by
    rw [Nat.cast_sub hB0lt.le, Nat.cast_sub hC0lt.le]
    have hB : ((W 1).card : ℝ) ≤ B₀.card + d := by exact_mod_cast hB0c
    have hC : ((W 2).card : ℝ) ≤ C₀.card + d := by exact_mod_cast hC0c
    linarith only [hB, hC, ha12]
  have hMc : (M.card : ℝ) ≤ 12 / 5 * μ * m + 8 * d := by
    have h1 : M.card ≤ 4 * (m - B₀.card) + 4 * (m - C₀.card) := by
      have : M.card ≤ M₀.card + M₂.card := card_union_le M₀ M₂
      omega
    have h2 : (M.card : ℝ) ≤ 4 * (m - B₀.card : ℕ) + 4 * (m - C₀.card : ℕ) := by exact_mod_cast h1
    linarith only [h2, hrBC]
  have hA''c : A''.card + M.card = A'.card := card_sdiff_add_card_eq_card hMs
  have hA''90 : 9 * m ≤ 10 * A''.card := by
    have h1 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
    have h2 : (A''.card : ℝ) + M.card = A'.card := by exact_mod_cast hA''c
    exact_mod_cast (by linarith : 9 * (m : ℝ) ≤ 10 * A''.card)
  let X₀ := M.filter fun x => A''.card ≤ 3 * (A''.filter ((c 0).Adj x)).card
  let X₂ := M.filter fun x => A''.card ≤ 3 * (A''.filter ((c 2).Adj x)).card
  let Q := M \ (X₀ ∪ X₂)
  have hsplice (k : Fin 3) (j : Fin 4)
      (B₀' Ball' X' : Finset (Fin (4 * m)))
      (hB0d : B₀' = (W j).filter fun x => ((W 0).filter fun y => ¬ (c k).Adj x y).card ≤ d)
      (hBalld : Ball' = outA.filter fun x => A'.card ≤ 3 * (A'.filter ((c k).Adj x)).card)
      (hXd : X' = M.filter fun x => A''.card ≤ 3 * (A''.filter ((c k).Adj x)).card)
      (hsub : B₀' ⊆ Ball') (hm20' : m ≤ B₀'.card + m / 20)
      (hdef : ((m - B₀'.card : ℕ) : ℝ) ≤ 3 / 5 * μ * m + 2 * d)
      (hbig : m ≤ Ball'.card + X'.card) :
      ∃ i, cycleGraph (2 * m) ⊑ c i := by
    obtain ⟨X'', hX''s, hX''c⟩ := exists_subset_card_eq (show m - Ball'.card ≤ X'.card by omega)
    have hX''A' : X'' ⊆ A' := hX''s.trans (hXd ▸ (filter_subset _ _).trans hMs)
    have hX''A'' : Disjoint X'' A'' :=
      disjoint_left.mpr fun x hx hA => (Finset.mem_sdiff.mp hA).2 (mem_filter.mp (hXd ▸ hX''s hx)).1
    have hdisj : Disjoint Ball' X'' :=
      disjoint_left.mpr fun x hxB hxX => (Finset.mem_sdiff.mp (mem_filter.mp (hBalld ▸ hxB)).1).2 (hX''A' hxX)
    have hX''le : (X''.card : ℝ) ≤ (m - B₀'.card : ℕ) := by
      have := card_le_card hsub; exact_mod_cast (show X''.card ≤ m - B₀'.card by omega)
    have hsubA := card_sdiff_add_card_eq_card hX''A'
    have hArem : m + 10 * d ≤ (A' \ X'').card := by
      have h1 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
      have h2 : ((A' \ X'').card : ℝ) + X''.card = A'.card := by exact_mod_cast hsubA
      exact_mod_cast (by linarith : (m : ℝ) + 10 * d ≤ (A' \ X'').card)
    refine ⟨k, EC3DenseJoinProof.dense_bipartite_cycle_with_exceptions m d (c k) (A' \ X'') B₀' (Ball' ∪ X'')
      (by omega) hd_pos h100d
      (disjoint_union_right.mpr ⟨hBalld.symm ▸ disjoint_sdiff.mono sdiff_subset (filter_subset _ _), sdiff_disjoint⟩)
      (hsub.trans subset_union_left) hArem
      (by rw [card_union_of_disjoint hdisj]; omega) hm20'
      (fun x hx => by rw [hB0d] at hx; exact (card_le_card (filter_subset_filter _ (sdiff_subset.trans hA's))).trans (mem_filter.mp hx).2)
      (fun x hx => ?_)⟩
    rcases mem_union.mp hx with hxB | hxX
    · have hdeg := (mem_filter.mp (hBalld ▸ hxB)).2
      have hdiff : (A'.filter ((c k).Adj x)).card ≤ ((A' \ X'').filter ((c k).Adj x)).card + X''.card :=
        (card_le_card fun y hy => by
          by_cases hyX : y ∈ X''
          · exact mem_union_right _ hyX
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hy).1, hyX⟩, (mem_filter.mp hy).2⟩)).trans
          (card_union_le _ _)
      have hX''sm : 12 * X''.card ≤ A'.card := by
        have h1 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
        exact_mod_cast (by linarith : 12 * (X''.card : ℝ) ≤ A'.card)
      omega
    · have hdeg := (mem_filter.mp (hXd ▸ hX''s hxX)).2
      have hmono : (A''.filter ((c k).Adj x)).card ≤ ((A' \ X'').filter ((c k).Adj x)).card :=
        card_le_card (filter_subset_filter _ (subset_sdiff.mpr ⟨sdiff_subset, hX''A''.symm⟩))
      have hA'le : 3 * (A' \ X'').card ≤ 4 * A''.card := by
        have h1 : ((A' \ X'').card : ℝ) ≤ A'.card := by exact_mod_cast card_le_card sdiff_subset
        have h2 : (A''.card : ℝ) + M.card = A'.card := by exact_mod_cast hA''c
        have h3 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
        exact_mod_cast (by linarith : 3 * ((A' \ X'').card : ℝ) ≤ 4 * A''.card)
      omega
  by_cases hBX0 : m ≤ Ball.card + X₀.card
  · exact hsplice 0 1 B₀ Ball X₀ rfl rfl rfl hB0B hB0m20
      (by linarith only [hrBC, Nat.cast_nonneg (α := ℝ) (m - C₀.card)]) hBX0
  by_cases hCX2 : m ≤ Call.card + X₂.card
  · exact hsplice 2 2 C₀ Call X₂ rfl rfl rfl hC0C hC0m20
      (by linarith only [hrBC, Nat.cast_nonneg (α := ℝ) (m - B₀.card)]) hCX2
  push_neg at hBX0 hCX2
  have hcov3 (S : Finset (Fin (4 * m))) (x : Fin (4 * m)) (hx : x ∉ S) :
      S.card ≤ (S.filter ((c 0).Adj x)).card + (S.filter ((c 2).Adj x)).card + (S.filter ((c 1).Adj x)).card :=
    (card_le_card fun y hy => by
      have he : (⊤ : SimpleGraph (Fin (4 * m))).Adj x y := fun h => hx (h ▸ hy)
      rw [hc.1, iSup_adj] at he; obtain ⟨k, hk⟩ := he
      fin_cases k
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, hk⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, hk⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, hk⟩))).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have houtA_cov : outA ⊆ Ball ∪ Call ∪ Dall := fun x hx => by
    have := hcov3 A' x (mem_sdiff.mp hx).2
    by_cases h0 : A'.card ≤ 3 * (A'.filter ((c 0).Adj x)).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h0⟩))
    by_cases h2 : A'.card ≤ 3 * (A'.filter ((c 2).Adj x)).card
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx, by omega⟩)
  have h4m : A'.card + outA.card = 4 * m := by
    have := card_sdiff_add_card_eq_card (subset_univ A')
    simpa [Nat.add_comm] using this
  have hQc : A'.card ≤ A''.card + Q.card + X₀.card + X₂.card := by
    have h1 := card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _) : X₀ ∪ X₂ ⊆ M)
    change Q.card + _ = _ at h1
    have h2 := card_union_le X₀ X₂
    omega
  have htot : 2 * m ≤ A''.card + Q.card + Dall.card := by
    have := (card_le_card houtA_cov).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have hAQ : m + 10 * d ≤ A''.card + Q.card := by
    have h1 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
    have h2 : (A'.card : ℝ) ≤ A''.card + Q.card + X₀.card + X₂.card := by exact_mod_cast hQc
    have hb := card_le_card hB0B
    have hc' := card_le_card hC0C
    have h3 : (X₀.card : ℝ) + X₂.card ≤ (m - B₀.card : ℕ) + (m - C₀.card : ℕ) := by
      exact_mod_cast (show X₀.card + X₂.card ≤ (m - B₀.card) + (m - C₀.card) by omega)
    exact_mod_cast (by linarith : (m : ℝ) + 10 * d ≤ A''.card + Q.card)
  have hDall : Dall.card ≤ D₀.card + 10 * d := by
    have hsub : Dall \ D₀ ⊆ (W 0 \ A') ∪ (W 1 \ B₀) ∪ (W 2 \ C₀) ∪ (W 3 \ D₀) := fun x hx => by
      obtain ⟨hxD, hxnD⟩ := mem_sdiff.mp hx
      obtain ⟨hxout, hdeg1⟩ := mem_filter.mp hxD
      have hxnA := (mem_sdiff.mp hxout).2
      have hcase : x ∈ W 0 ∨ x ∈ W 1 ∨ x ∈ W 2 ∨ x ∈ W 3 := by
        simp only [W, mem_filter, mem_univ, true_and]; generalize f x = j; fin_cases j <;> decide
      rcases hcase with h0 | h1 | h2 | h3
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h0, hxnA⟩)))
      · refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h1, fun hB => ?_⟩)))
        have hmiss := (card_le_card (filter_subset_filter _ hA's)).trans (mem_filter.mp hB).2
        have hle := card_le_card (show A'.filter ((c 1).Adj x) ⊆ A'.filter fun y => ¬ (c 0).Adj x y from
          fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, fun h0 =>
            SimpleGraph.disjoint_left.mp (hc.2 0 1 (by decide)) x y h0 (mem_filter.mp hy).2⟩)
        omega
      · refine mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h2, fun hC => ?_⟩))
        have hmiss := (card_le_card (filter_subset_filter _ hA's)).trans (mem_filter.mp hC).2
        have hle := card_le_card (show A'.filter ((c 1).Adj x) ⊆ A'.filter fun y => ¬ (c 2).Adj x y from
          fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, fun h2 =>
            SimpleGraph.disjoint_left.mp (hc.2 2 1 (by decide)) x y h2 (mem_filter.mp hy).2⟩)
        omega
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h3, hxnD⟩)
    have h1 := card_sdiff_add_card_eq_card hD0D
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have hs0 := card_sdiff_add_card_eq_card hA's
    have hs1 := card_sdiff_add_card_eq_card (filter_subset _ (W 1) : B₀ ⊆ W 1)
    have hs2 := card_sdiff_add_card_eq_card (filter_subset _ (W 2) : C₀ ⊆ W 2)
    have hs3 := card_sdiff_add_card_eq_card (filter_subset _ (W 3) : D₀ ⊆ W 3)
    change (W 1 \ B₀).card + B₀.card = (W 1).card at hs1
    change (W 2 \ C₀).card + C₀.card = (W 2).card at hs2
    change (W 3 \ D₀).card + D₀.card = (W 3).card at hs3
    omega
  have hMsm : 12 * M.card ≤ A''.card := by
    have h1 : ((W 0).card : ℝ) ≤ A'.card + 3 * d := by exact_mod_cast hA'c
    have h2 : (A''.card : ℝ) + M.card = A'.card := by exact_mod_cast hA''c
    exact_mod_cast (by linarith : 12 * (M.card : ℝ) ≤ A''.card)
  refine ⟨1, EC3RepairedAbsorption.repaired_clique_absorption m d (c 1) A'' Q D₀ Dall
    (by omega) hd_pos h100d
    (sdiff_disjoint.mono_right sdiff_subset)
    (disjoint_sdiff.mono sdiff_subset (filter_subset _ _))
    (disjoint_sdiff.mono (sdiff_subset.trans hMs) (filter_subset _ _))
    hD0D hDall ?_ hA''90
    ((Nat.mul_le_mul_left 12 (card_le_card (sdiff_subset : Q ⊆ M))).trans hMsm)
    htot hAQ ?_ ?_ ?_⟩
  · intro x hx y hy hne
    have hno0 := hM0m x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩)
      y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)⟩)
    have hno2 := hM2m x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)⟩)
      y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h)⟩)
    have he : (⊤ : SimpleGraph (Fin (4 * m))).Adj x y := hne
    rw [hc.1, iSup_adj] at he; obtain ⟨k, hk⟩ := he
    fin_cases k
    · exact (hno0 hk).elim
    · exact hk
    · exact (hno2 hk).elim
  · intro q hq
    obtain ⟨hqM, hqnot⟩ := mem_sdiff.mp hq
    have hqA' := hMs hqM
    have hsum := hcov3 A'' q fun h => (mem_sdiff.mp h).2 hqM
    have h0lt : 3 * (A''.filter ((c 0).Adj q)).card < A''.card := by
      by_contra! hge; exact hqnot (mem_union_left _ (mem_filter.mpr ⟨hqM, hge⟩))
    have h2lt : 3 * (A''.filter ((c 2).Adj q)).card < A''.card := by
      by_contra! hge; exact hqnot (mem_union_right _ (mem_filter.mpr ⟨hqM, hge⟩))
    have hqm : ((W 3).filter fun y => ¬ (c 1).Adj q y).card ≤ d := by
      by_contra! hlt
      exact (mem_sdiff.mp hqA').2 (mem_union_right _ (mem_filter.mpr ⟨hA's hqA', hlt⟩))
    exact ⟨by omega, (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hqm⟩
  · intro x hx
    have hm := (mem_filter.mp hx).2
    exact ⟨(card_le_card (filter_subset_filter _ ((sdiff_subset.trans hMs).trans hA's))).trans hm,
      (card_le_card (filter_subset_filter _ (sdiff_subset.trans hA's))).trans hm⟩
  · intro x hx
    have hdeg := (mem_filter.mp hx).2
    have hdiff : (A'.filter ((c 1).Adj x)).card ≤ (A''.filter ((c 1).Adj x)).card + M.card :=
      (card_le_card fun y hy => by
        by_cases hyM : y ∈ M
        · exact mem_union_right _ hyM
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hy).1, hyM⟩, (mem_filter.mp hy).2⟩)).trans
        (card_union_le _ _)
    omega
