import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3` (`n = 13`, `n_4 = 5`, `|L_3| = 10`, `|P| = 5`, `|Light| = 2`, `w 5 = 4`)

Proves `H3` under the `∑ w_c^2`-minimal coloring split of `N45.H1.R1.H2.R1.H1.R1.H1.R1.H2`.
We sort the given `∑ w_c^2`-minimal proper 6-coloring of `L_3`, build an adaptive `Phi`-minimal schedule
with `(cA, cAv) = (if w 5 = 3 then 20 else 22, 21)`, peel to a stuck core `R`, close `R` via Hall base matching,
and finish with `extremal_close_of_precover`.
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19N45K6Mid

private lemma mfp {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s.filter p):a∈s/\p a:=Finset.mem_filter.mp h
private lemma mfr {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s/\p a):a∈s.filter p:=Finset.mem_filter.mpr h
private lemma mep {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s.erase b):a≠b/\a∈s:=Finset.mem_erase.mp h
private lemma mer {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} (h:a≠b/\a∈s):a∈s.erase b:=Finset.mem_erase.mpr h
private lemma mdp {α:Type*} [DecidableEq α] {a:α} {s t:Finset α} (h:a∈s \ t):a∈s/\a∉t:=Finset.mem_sdiff.mp h
private lemma mdr {α:Type*} [DecidableEq α] {a:α} {s t:Finset α} (h:a∈s/\a∉t):a∈s \ t:=Finset.mem_sdiff.mpr h
private lemma mtp {α:Type*} [DecidableEq α] {a:α} {s t:Finset α} (h:a∈s∩t):a∈s/\a∈t:=Finset.mem_inter.mp h
private lemma mtr {α:Type*} [DecidableEq α] {a:α} {s t:Finset α} (h:a∈s/\a∈t):a∈s∩t:=Finset.mem_inter.mpr h
private lemma cpp {α:Type*} {s:Finset α} (h:0 < s.card):s.Nonempty:=Finset.card_pos.mp h
private lemma cpr_ {α:Type*} {s:Finset α} (h:s.Nonempty):0 < s.card:=Finset.card_pos.mpr h
private lemma clc {α:Type*} {s t:Finset α} (h:s⊆t):s.card<=t.card:=Finset.card_le_card h
private lemma eoscl {α:Type*} {s t:Finset α} (h:s⊆t) (hc:t.card<=s.card):s=t:=Finset.eq_of_subset_of_card_le h hc
private lemma cfacfn {α:Type*} {s:Finset α} (p:α->Prop) [DecidablePred p]:(s.filter p).card+(s.filter fun a=>¬ p a).card=s.card:=Finset.card_filter_add_card_filter_not p
private lemma csaci {α:Type*} [DecidableEq α] (s t:Finset α):(s \ t).card+(s∩t).card=s.card:=Finset.card_sdiff_add_card_inter s t
private lemma fs {α:Type*} (p:α->Prop) [DecidablePred p] (s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
private lemma cuod {α:Type*} [DecidableEq α] {s t:Finset α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
private lemma ceom {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (h:a∈s):(s.erase a).card=s.card - 1:=Finset.card_erase_of_mem h
private lemma csos {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card=t.card - s.card:=Finset.card_sdiff_of_subset h
private lemma dlp {α:Type*} {s t:Finset α} (h:∀ a,a∈s->a∉t):Disjoint s t:=Finset.disjoint_left.mpr h
private lemma mome {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s.erase b):a∈s:=Finset.mem_of_mem_erase h
private lemma cinm {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
private lemma csg {α:Type*} (a:α):({a}:Finset α).card=1:=Finset.card_singleton a
private lemma cpair {α:Type*} [DecidableEq α] {a b:α} (h:a≠b):({a,b}:Finset α).card=2:=Finset.card_pair h
private lemma cemp {α:Type*}:(∅:Finset α).card=0:=Finset.card_empty
private lemma nme {α:Type*} (a:α):a∉(∅:Finset α):=Finset.notMem_empty a
private lemma esub {α:Type*} (s:Finset α):∅⊆s:=Finset.empty_subset s
private lemma suniv {α:Type*} [Fintype α] (s:Finset α):s⊆Finset.univ:=Finset.subset_univ s
private lemma ssi {α:Type*} {a:α} {s:Finset α}:{a}⊆s<->a∈s:=Finset.singleton_subset_iff
private lemma mss {α:Type*} (a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
private lemma dsr {α:Type*} {s:Finset α} {a:α}:Disjoint s {a}<->a∉s:=Finset.disjoint_singleton_right
private lemma del {α:Type*} (s:Finset α):Disjoint ∅ s:=Finset.disjoint_empty_left s
private lemma usub {α:Type*} [DecidableEq α] {s₁ s₂ t:Finset α} (h₁:s₁⊆t) (h₂:s₂⊆t):s₁∪s₂⊆t:=Finset.union_subset h₁ h₂
private lemma isub {α:Type*} [DecidableEq α] {a:α} {s t:Finset α} (h₁:a∈t) (h₂:s⊆t):insert a s⊆t:=Finset.insert_subset h₁ h₂
private lemma cule {α:Type*} [DecidableEq α] (s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
private lemma eefn {α:Type*} {s:Finset α}:s=∅<->∀ x,x∉s:=Finset.eq_empty_iff_forall_notMem
private lemma oltc {α:Type*} {s:Finset α}:1 < s.card<->∃ a∈s,∃ b∈s,a≠b:=Finset.one_lt_card
private lemma cuniv {α:Type*} [Fintype α]:(Finset.univ:Finset α).card=Fintype.card α:=Finset.card_univ
private lemma fcf (n:ℕ):Fintype.card (Fin n)=n:=Fintype.card_fin n
private lemma ms_ {α:Type*} {a b:α}:a∈({b}:Finset α)<->a=b:=Finset.mem_singleton
private lemma mi_ {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s<->a=b\/a∈s:=Finset.mem_insert
private lemma mu_ {α:Type*} [Fintype α] (a:α):a∈(Finset.univ:Finset α):=Finset.mem_univ a
private lemma mn_ {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∪t<->a∈s\/a∈t:=Finset.mem_union
private lemma mf_ {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p<->a∈s/\p a:=Finset.mem_filter
private lemma mbu_ {α β:Type*} [DecidableEq β] {s:Finset α} {t:α->Finset β} {b:β}:b∈s.biUnion t<->∃ a∈s,b∈t a:=Finset.mem_biUnion
private lemma mat_ {α:Type*} (s:Finset α) (x:{a // a∈s}):x∈s.attach:=Finset.mem_attach s x
private lemma sls_ {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {s:Finset ι} {f g:ι->N} (h:∀ i∈s,f i<=g i):∑ i∈s,f i<=∑ i∈s,g i:=Finset.sum_le_sum h
private lemma sc_ {ι M:Type*} [AddCommMonoid M] {s t:Finset ι} {f g:ι->M} (h₁:s=t) (h₂:∀ x∈t,f x=g x):∑ x∈s,f x=∑ x∈t,g x:=Finset.sum_congr h₁ h₂
private lemma ase_ {ι M:Type*} [DecidableEq ι] [AddCommMonoid M] (s:Finset ι) (f:ι->M) {a:ι} (h:a∈s):f a+∑ x∈s.erase a,f x=∑ x∈s,f x:=Finset.add_sum_erase s f h
private lemma ce1_ {α:Type*} {s:Finset α}:s.card=1<->∃ a,s={a}:=Finset.card_eq_one
private lemma ta_ {p:Prop}:(True/\p)<->p:=by simp
private lemma me_ {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b<->a≠b/\a∈s:=Finset.mem_erase
private lemma md_ {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t<->a∈s/\a∉t:=Finset.mem_sdiff
private lemma mt_ {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∩t<->a∈s/\a∈t:=Finset.mem_inter
private lemma mim_ {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f<->∃ a∈s,f a=b:=Finset.mem_image
private lemma cioi {α β:Type*} [DecidableEq β] {f:α->β} (s:Finset α) (hf:Function.Injective f):(s.image f).card=s.card:=Finset.card_image_of_injective s hf
private lemma mis_ {α:Type*} [DecidableEq α] (a:α) (s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
private lemma miom {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h

private abbrev B13:=Finset (Fin 13)
private lemma card_le_card_erase_add_one {α:Type*} [DecidableEq α] (s:Finset α) (a:α) :
 s.card<=(s.erase a).card+1:=by
 by_cases h:a∈s
 . rw [ceom h];have:=cpr_ ⟨a,h⟩;omega
 . rw [erase_eq_of_notMem h];omega
private lemma ml3f {L L3:Finset B13} (hL3_def:L3=L.filter fun b=>3<=b.card)
 (A:↑L3):A.1∈L/\3<=A.1.card:=by
 have h:A.1∈L.filter fun b=>3<=b.card:=hL3_def▸A.2;exact mfp h
private lemma stm_ (E:Finset B13) (hE2:∀ e∈E,e.card=2) :
 ∀ (r:ℕ) (f:Fin r->Fin 13),
  Function.Injective f →
  (∀ i:Fin r,i.1+1<=(E.filter fun e=>f i∈e).card) →
  ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂->Disjoint e₁ e₂) ∧
   ∀ i:Fin r,∃ e∈M,f i∈e:=by
 intro r
 induction r with
 | zero =>
   intro f _ _
   exact ⟨∅,esub E,fun _ h=>absurd h (nme _),fun i=>Fin.elim0 i⟩
 | succ r ih =>
   intro f hfinj hdeg
   let f':Fin r->Fin 13:=fun i=>f ⟨i.1,by omega⟩
   have hf'inj:Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
   obtain ⟨M0,hM0E,hM0match,hM0cov⟩:=ih f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩
   let A':B13:=univ.image f'
   have hA'card:A'.card=r:=by rw [cioi _ hf'inj,cuniv,fcf]
   let M':Finset B13:=M0.filter fun e=>(e∩A').Nonempty
   have hM'E:M'⊆E:=(fs _ M0).trans hM0E
   have hM'match:∀ e₁∈M',∀ e₂∈M',e₁≠e₂->Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 =>
    hM0match e₁ (mfp h1).1 e₂ (mfp h2).1
   have hM'cov:∀ u∈A',∃ e∈M',u∈e:=fun u hu=>by
    obtain ⟨i,_,rfl⟩:=mim_.mp hu
    obtain ⟨e,heM0,hfe⟩:=hM0cov i
    exact ⟨e,mfr ⟨heM0,⟨f' i,mtr ⟨hfe,mem_image_of_mem f' (mu_ i)⟩⟩⟩,hfe⟩
   let v:Fin 13:=f ⟨r,by omega⟩
   by_cases hvcov:∃ e∈M',v∈e
   . refine ⟨M',hM'E,hM'match,fun i=>?_⟩
     by_cases hi:i.1 < r
     . exact hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mu_ _))
     . have hfeq:f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
       rw [hfeq];exact hvcov
   . push Not at hvcov
     let badPart (e : B13) : B13:=if e⊆A' then e else e \ A'
     let BAD:B13:=M'.biUnion badPart
     have hbad_le:BAD.card<=r:=by
      have h1:BAD.card<=∑ e∈M',(badPart e).card:=card_biUnion_le
      have h2:∑ e∈M',(badPart e).card=∑ e∈M',(e∩A').card:=by
       refine sc_ rfl fun e he=>?_
       have he2:e.card=2:=hE2 e (hM'E he);have hpos:1<=(e∩A').card:=cpr_ (mfp he).2;have hsplit:(e∩A').card+(e \ A').card=e.card:=card_inter_add_card_sdiff e A';dsimp only [badPart]
       split_ifs with hsub
       . rw [inter_eq_left.mpr hsub]
       . have hlt:(e∩A').card < 2:=by
          by_contra hge
          have heq:e∩A'=e:=eoscl inter_subset_left (by omega);exact hsub (heq▸inter_subset_right)
         omega
      have hpw:(M':Set B13).PairwiseDisjoint (fun e=>e∩A'):=fun e₁ h1 e₂ h2 hne =>
       (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
      have hsubA:M'.biUnion (fun e=>e∩A')⊆A':=biUnion_subset.mpr fun _ _=>inter_subset_right
      have h3:∑ e∈M',(e∩A').card<=r:=by
       rw [← card_biUnion hpw];exact (clc hsubA).trans (le_of_eq hA'card)
      omega
     let Ev:=E.filter fun e=>v∈e
     let Nv:B13:=Ev.biUnion fun e=>e.erase v
     have hNv_card:Nv.card=Ev.card:=by
      have hpw:(Ev:Set B13).PairwiseDisjoint (fun e=>e.erase v):=fun e₁ h1 e₂ h2 hne =>
       dlp fun w hw1 hw2=>by
        have he1:=hE2 e₁ (mfp h1).1;have he2:=hE2 e₂ (mfp h2).1;have hvw:v≠w:=(mep hw1).1.symm
        have h1eq:e₁={v,w}:=(eoscl
         (isub (mfp h1).2 (ssi.mpr (mep hw1).2))
         (by rw [cpair hvw,he1])).symm
        have h2eq:e₂={v,w}:=(eoscl
         (isub (mfp h2).2 (ssi.mpr (mep hw2).2))
         (by rw [cpair hvw,he2])).symm
        exact hne (h1eq.trans h2eq.symm)
      rw [card_biUnion hpw]
      calc ∑ e∈Ev,(e.erase v).card
        = ∑ _e∈Ev,1:=sc_ rfl fun e he=>by rw [ceom (mfp he).2,hE2 e (mfp he).1]
       _ = Ev.card:=by simp
     have hNv_ge:r+1<=Nv.card:=by rw [hNv_card];exact hdeg ⟨r,by omega⟩
     have hex_w:∃ w∈Nv,w∉BAD:=by
      by_contra hall;push Not at hall
      have:=clc (show Nv⊆BAD from hall);omega
     obtain ⟨w,hwNv,hwnotBAD⟩:=hex_w
     obtain ⟨evw,hevw_Ev,hw_er⟩:=mbu_.mp hwNv
     have hevw_E:evw∈E:=(mfp hevw_Ev).1;have hv_evw:v∈evw:=(mfp hevw_Ev).2;have hvw_ne:v≠w:=(mep hw_er).1.symm;have hw_evw:w∈evw:=(mep hw_er).2
     have hevw_eq:evw={v,w}:=(eoscl
      (isub hv_evw (ssi.mpr hw_evw))
      (by rw [cpair hvw_ne,hE2 evw hevw_E])).symm
     have hvw_E:({v,w}:B13)∈E:=hevw_eq▸hevw_E
     by_cases hwM':∃ e0∈M',w∈e0
     . obtain ⟨e0,he0M',hwe0⟩:=hwM'
       have hnot_sub:¬ (e0⊆A'):=fun hsub =>
        hwnotBAD (mbu_.mpr ⟨e0,he0M',by dsimp only [badPart];rw [if_pos hsub];exact hwe0⟩)
       have hwA':w∈A':=by
        by_contra hwnotA'
        exact hwnotBAD (mbu_.mpr ⟨e0,he0M',by
         dsimp only [badPart];rw [if_neg hnot_sub];exact mdr ⟨hwe0,hwnotA'⟩⟩)
       let M:Finset B13:=insert ({v,w}:B13) (M'.erase e0)
       have hME:M⊆E:=isub hvw_E ((erase_subset _ _).trans hM'E)
       have hdisj_new:∀ e∈M'.erase e0,Disjoint ({v,w}:B13) e:=fun e he =>
        dlp fun x hx hxe=>by
         simp only [mi_,ms_] at hx
         rcases hx with rfl|rfl
         . exact hvcov e (mome he) hxe
         . exact disjoint_left.mp (hM'match e0 he0M' e (mome he) (mep he).1.symm) hwe0 hxe
       have hMmatch:∀ e₁∈M,∀ e₂∈M,e₁≠e₂->Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
        rcases mi_.mp h1 with rfl|h1'<;>rcases mi_.mp h2 with rfl|h2'
        . exact absurd rfl hne
        . exact hdisj_new e₂ h2'
        . exact (hdisj_new e₁ h1').symm
        . exact hM'match e₁ (mome h1') e₂ (mome h2') hne
       refine ⟨M,hME,hMmatch,fun i=>?_⟩
       by_cases hi:i.1 < r
       . let u:=f' ⟨i.1,hi⟩
         have huA':u∈A':=mem_image_of_mem f' (mu_ _)
         by_cases huw:u=w
         . exact ⟨{v,w},mis_ _ _,by change u∈{v,w};rw [huw];simp⟩
         . obtain ⟨e,heM',hue⟩:=hM'cov u huA'
           have hene0:e≠e0:=fun heq=>by
            subst heq
            have hpair:({u,w}:B13)⊆e:=isub hue (ssi.mpr hwe0);have he_eq:e={u,w}:=(eoscl hpair (by rw [cpair huw,hE2 e (hM'E heM')])).symm;exact hnot_sub (he_eq▸isub huA' (ssi.mpr hwA'))
           exact ⟨e,miom (mer ⟨hene0,heM'⟩),hue⟩
       . have hfeq:f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
         exact ⟨{v,w},mis_ _ _,hfeq▸mis_ v {w}⟩
     . push Not at hwM'
       let M:Finset B13:=insert ({v,w}:B13) M'
       have hME:M⊆E:=isub hvw_E hM'E
       have hdisj_new:∀ e∈M',Disjoint ({v,w}:B13) e:=fun e he =>
        dlp fun x hx hxe=>by
         simp only [mi_,ms_] at hx
         rcases hx with rfl|rfl
         . exact hvcov e he hxe
         . exact hwM' e he hxe
       have hMmatch:∀ e₁∈M,∀ e₂∈M,e₁≠e₂->Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
        rcases mi_.mp h1 with rfl|h1'<;>rcases mi_.mp h2 with rfl|h2'
        . exact absurd rfl hne
        . exact hdisj_new e₂ h2'
        . exact (hdisj_new e₁ h1').symm
        . exact hM'match e₁ h1' e₂ h2' hne
       refine ⟨M,hME,hMmatch,fun i=>?_⟩
       by_cases hi:i.1 < r
       . obtain ⟨e,heM',hfe⟩:=hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mu_ _))
         exact ⟨e,miom heM',hfe⟩
       . have hfeq:f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
         exact ⟨{v,w},mis_ _ _,hfeq▸mis_ v {w}⟩
set_option maxHeartbeats 400000 in
private lemma emp_:∀ (k:ℕ) (f:Fin k->ℕ),
 ∃ e:Fin k ≃ Fin k,∀ i j:Fin k,i<=j->f (e i)<=f (e j)
 | 0,_=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
 | k+1,f=>by
   obtain ⟨cmin,_,hmin⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
   obtain ⟨e',he'⟩:=emp_ k (fun i=>f (cmin.succAbove i))
   let toFun:Fin (k+1)->Fin (k+1):=Fin.cases cmin (fun i=>cmin.succAbove (e' i))
   have hinj:Function.Injective toFun:=fun a b hab=>by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero=>rfl
      | succ j=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
    | succ i =>
      cases b using Fin.cases with
      | zero=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab (Fin.succAbove_ne cmin (e' i))
      | succ j=>simp only [toFun,Fin.cases_succ] at hab;exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
   refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj),fun i j hij=>?_⟩
   cases i using Fin.cases with
   | zero=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_zero];exact hmin (toFun j) (mu_ _)
   | succ i' =>
     cases j using Fin.cases with
     | zero=>exact absurd hij (by simp)
     | succ j'=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_succ];exact he' i' j' (Fin.succ_le_succ_iff.mp hij)
private lemma ese_ (At:B13) (score:Fin 13->ℕ)
 (hcnt:∀ b:ℕ,(At.filter fun v=>score v<=b).card<=b) :
 ∃ (r:ℕ) (f:Fin r->Fin 13),
  Function.Injective f/\At=Finset.univ.image f ∧
  ∀ i:Fin r,i.1+1<=score (f i):=by
 let e0:Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
 obtain ⟨perm,hmono⟩:=emp_ At.card (fun i=>score (e0 i).1)
 let f:Fin At.card->Fin 13:=fun i=>(e0 (perm i)).1
 have hf_inj:Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
 have hf_img:At=Finset.univ.image f:=by
  ext v;simp only [mim_,mu_,ta_,f]
  exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi▸(e0 (perm i)).2⟩
 refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
 by_contra hlt
 have hle:score (f i)<=i.1:=by omega
 let sub:B13:=(Finset.univ.filter fun j:Fin At.card=>j.1<=i.1).image f
 have hsub_le:sub⊆At.filter fun v=>score v<=i.1:=by
  intro v hv;obtain ⟨j,hj,rfl⟩:=mim_.mp hv
  exact mfr ⟨(e0 (perm j)).2,(hmono j i (mfp hj).2).trans hle⟩
 have hcard_sub:sub.card=i.1+1:=by
  rw [cioi _ hf_inj]
  refine (card_bij (fun j hj=>(⟨j.1,by have:=(mfp hj).2;omega⟩:Fin (i.1+1)))
   (fun _ _=>mu_ _)
   (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
   (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
    mfr ⟨mu_ _,show x.1<=i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
   (by rw [cuniv,fcf])
 have:=(clc hsub_le).trans (hcnt i.1);omega
private lemma epoc {k:ℕ} (CanLast:Finset (Fin k)->Fin k->Prop) :
 ∃ (R:Finset (Fin k)) (m:ℕ) (cols:Fin m->Fin k),
  Function.Injective cols ∧
  (∀ t:Fin m,cols t∉R) ∧
  (∀ c:Fin k,c∉R->∃ t:Fin m,cols t=c) ∧
  (∀ c∈R,¬ CanLast R c) ∧
  (∀ t:Fin m,CanLast (R∪(univ.filter fun t':Fin m=>t'.1<=t.1).image cols) (cols t)):=by
 suffices h:∀ (n:ℕ) (U:Finset (Fin k)),U.card=n →
  ∃ (R:Finset (Fin k)) (m:ℕ) (cols:Fin m->Fin k),
   R⊆U/\Function.Injective cols ∧
   (∀ t:Fin m,cols t∈U/\cols t∉R) ∧
   (∀ c∈U,c∉R->∃ t:Fin m,cols t=c) ∧
   (∀ c∈R,¬ CanLast R c) ∧
   (∀ t:Fin m,CanLast (R∪(univ.filter fun t':Fin m=>t'.1<=t.1).image cols) (cols t)) by
  obtain ⟨R,m,cols,_,hinj,hmem,hsurj,hstuck,hpeel⟩:=h k univ (by simp)
  exact ⟨R,m,cols,hinj,fun t=>(hmem t).2,fun c hc=>hsurj c (mu_ c) hc,hstuck,hpeel⟩
 intro n
 induction n with
 | zero =>
   intro U hU
   have hUe:U=∅:=card_eq_zero.mp hU
   subst hUe
   exact ⟨∅,0,Fin.elim0,subset_rfl,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
    fun _ h=>absurd h (nme _),fun _ h=>absurd h (nme _),fun i=>Fin.elim0 i⟩
 | succ n ih =>
   intro U hU
   by_cases hex:∃ c∈U,CanLast U c
   . obtain ⟨c₀,hc₀U,hcan⟩:=hex
     have hcard:(U.erase c₀).card=n:=by rw [ceom hc₀U];omega
     obtain ⟨R,m,cols,hRsub,hinj,hmem,hsurj,hstuck,hpeel⟩:=ih (U.erase c₀) hcard
     let cols' : Fin (m+1)->Fin k:=fun t=>if h : t.1 < m then cols ⟨t.1,h⟩ else c₀
     have hR_not_c0:c₀∉R:=fun h=>(mep (hRsub h)).1 rfl;have hcols_ne:∀ t:Fin m,cols t≠c₀:=fun t=>(mep (hmem t).1).1
     have hinj':Function.Injective cols':=by
      intro i j hij
      dsimp only [cols'] at hij
      split_ifs at hij with hi hj hj
      . exact Fin.ext (Fin.mk.inj (hinj hij))
      . exact absurd hij (hcols_ne _)
      . exact absurd hij.symm (hcols_ne _)
      . exact Fin.ext (by have:=i.2;have:=j.2;omega)
     refine ⟨R,m+1,cols',hRsub.trans (erase_subset c₀ U),hinj',?_,?_,hstuck,?_⟩
     . intro t;dsimp only [cols'];split_ifs with ht
       . exact ⟨erase_subset c₀ U (hmem ⟨t.1,ht⟩).1,(hmem ⟨t.1,ht⟩).2⟩
       . exact ⟨hc₀U,hR_not_c0⟩
     . intro c hcU hcR
       by_cases hcc:c=c₀
       . subst hcc;refine ⟨⟨m,by omega⟩,?_⟩;simp [cols']
       . obtain ⟨t,rfl⟩:=hsurj c (mer ⟨hcc,hcU⟩) hcR
         exact ⟨⟨t.1,by omega⟩,by simp [cols',t.2]⟩
     . intro t
       by_cases ht:t.1 < m
       . have heq:cols' t=cols ⟨t.1,ht⟩:=by simp [cols',ht]
         have hset:R∪(univ.filter fun t':Fin (m+1)=>t'.1<=t.1).image cols' =
          R∪(univ.filter fun t':Fin m=>t'.1<=t.1).image cols:=by
          congr 1;ext c;simp only [mim_,mf_,mu_,ta_]
          constructor
          . rintro ⟨t',ht',rfl⟩
            have ht'm:t'.1 < m:=by omega
            exact ⟨⟨t'.1,ht'm⟩,ht',by simp [cols',ht'm]⟩
          . rintro ⟨t',ht',rfl⟩
            exact ⟨⟨t'.1,by omega⟩,ht',by simp [cols',t'.2]⟩
         rw [heq,hset];exact hpeel ⟨t.1,ht⟩
       . have heq:cols' t=c₀:=by simp [cols',ht]
         have hset:R∪(univ.filter fun t':Fin (m+1)=>t'.1<=t.1).image cols'=U:=by
          ext c;simp only [mn_,mim_,mf_,mu_,ta_]
          constructor
          . rintro (hcR|⟨t',_,rfl⟩)
            . exact erase_subset c₀ U (hRsub hcR)
            . dsimp only [cols'];split_ifs with hlt
              . exact erase_subset c₀ U (hmem ⟨t'.1,hlt⟩).1
              . exact hc₀U
          . intro hcU
            by_cases hcR:c∈R
            . exact Or.inl hcR
            . right
              by_cases hcc:c=c₀
              . subst hcc;exact ⟨⟨m,by omega⟩,by have:=t.2;omega,by simp [cols']⟩
              . obtain ⟨t',rfl⟩:=hsurj c (mer ⟨hcc,hcU⟩) hcR
                exact ⟨⟨t'.1,by omega⟩,by have:=t'.2;omega,by simp [cols',t'.2]⟩
         rw [heq,hset];exact hcan
   . push Not at hex
     exact ⟨U,0,Fin.elim0,subset_rfl,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun _ h1 h2=>absurd h1 h2,hex,fun i=>Fin.elim0 i⟩
private lemma bpfb (L:Finset B13)
 {k m:ℕ} (S:Fin k->B13)
 (R:Finset (Fin k))
 (N_base:Fin k->Finset B13)
 (hNb_sub:∀ c,N_base c⊆L.filter fun e=>e.card=2)
 (hNb_match:∀ c,∀ e₁∈N_base c,∀ e₂∈N_base c,e₁≠e₂->Disjoint e₁ e₂)
 (hNb_disjS:∀ c,∀ e∈N_base c,Disjoint e (S c))
 (hNb_pdisj:∀ c₁ c₂,c₁≠c₂->Disjoint (N_base c₁) (N_base c₂))
 (hNb_out:∀ c,c∉R->N_base c=∅)
 (A_all:Fin k->B13)
 (hNb_cov:∀ c∈R,∀ v∈A_all c,∃ e∈N_base c,v∈e)
 (cols:Fin m->Fin k) (hcols_inj:Function.Injective cols)
 (hcols_out:∀ t:Fin m,cols t∉R)
 (need:Fin 13->ℕ)
 (hneed:∀ v:Fin 13,need v ≤
  (R.filter fun c=>v∈A_all c).card+(univ.filter fun t:Fin m=>v∈A_all (cols t)).card)
 (hstair:∀ t:Fin m,∃ (r:ℕ) (f:Fin r->Fin 13),
  Function.Injective f/\A_all (cols t)=univ.image f ∧
  ∀ i:Fin r,
   (i.1+1)+((R.filter fun c=>f i∈A_all c).card +
    (univ.filter fun t':Fin m=>t'.1 < t.1/\f i∈A_all (cols t')).card) ≤
   ((L.filter fun e=>e.card=2/\f i∈e).filter fun e=>Disjoint e (S (cols t))).card) :
 ∃ N0:Fin k->Finset B13,
  (∀ c,N0 c⊆L.filter fun e=>e.card=2) ∧
  (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂->Disjoint e₁ e₂) ∧
  (∀ c,∀ e∈N0 c,Disjoint e (S c)) ∧
  (∀ c₁ c₂,c₁≠c₂->Disjoint (N0 c₁) (N0 c₂)) ∧
  (∀ v:Fin 13,need v ≤
   ((L.filter fun e=>e.card=2/\v∈e)∩univ.biUnion N0).card):=by
 let L2:=L.filter fun e=>e.card=2
 let baseE:Finset B13:=R.biUnion N_base
 have hbase_cov:∀ v:Fin 13,
  (R.filter fun c=>v∈A_all c).card ≤
  ((L.filter fun e=>e.card=2/\v∈e)∩baseE).card:=by
  intro v
  let Rv:=R.filter fun c=>v∈A_all c
  have hex:∀ c∈Rv,∃ e∈N_base c,v∈e:=fun c hc =>
   hNb_cov c (mfp hc).1 v (mfp hc).2
  let f : Fin k->B13:=fun c=>if h : c∈Rv then (hex c h).choose else ∅
  have hf_sub:Rv.image f⊆(L.filter fun e=>e.card=2/\v∈e)∩baseE:=by
   intro e he
   obtain ⟨c,hcRv,rfl⟩:=mim_.mp he
   have hcR:c∈R:=(mfp hcRv).1;have hspec:=(hex c hcRv).choose_spec;have hf_eq:f c=(hex c hcRv).choose:=dif_pos hcRv;rw [hf_eq];have heL2:=hNb_sub c hspec.1
   exact mtr ⟨mfr ⟨(mfp heL2).1,(mfp heL2).2,hspec.2⟩,
    mbu_.mpr ⟨c,hcR,hspec.1⟩⟩
  have hf_inj:Set.InjOn f Rv:=by
   intro c₁ h1 c₂ h2 heq
   by_contra hne
   have h1s:=(hex c₁ h1).choose_spec.1;have h2s:=(hex c₂ h2).choose_spec.1;have hf1:f c₁=(hex c₁ h1).choose:=dif_pos h1;have hf2:f c₂=(hex c₂ h2).choose:=dif_pos h2;rw [hf1,hf2] at heq;exact disjoint_left.mp (hNb_pdisj c₁ c₂ hne) h1s (heq▸h2s)
  calc Rv.card=(Rv.image f).card:=(card_image_of_injOn hf_inj).symm
   _ ≤ ((L.filter fun e=>e.card = 2/\v∈e)∩baseE).card:=clc hf_sub
 suffices hstep:∀ (s:ℕ) (hs:s<=m),
  ∃ M:Fin s->Finset B13,
   (∀ i:Fin s,M i⊆L2) ∧
   (∀ i:Fin s,∀ e₁∈M i,∀ e₂∈M i,e₁≠e₂->Disjoint e₁ e₂) ∧
   (∀ i:Fin s,∀ e∈M i,Disjoint e (S (cols ⟨i.1,lt_of_lt_of_le i.2 hs⟩))) ∧
   (∀ i:Fin s,Disjoint (M i) baseE) ∧
   (∀ i j:Fin s,i≠j->Disjoint (M i) (M j)) ∧
   (∀ v:Fin 13,
    need v - (univ.filter fun t':Fin m=>s<=t'.1/\v∈A_all (cols t')).card ≤
    ((L.filter fun e=>e.card=2/\v∈e)∩(baseE∪univ.biUnion M)).card) by
  obtain ⟨M,hsub,hmatch,hdisjS,hdisjB,hpdisj,hcov⟩:=hstep m le_rfl
  let N0:Fin k->Finset B13:=fun c =>
   if h : ∃ i : Fin m,cols i=c then M h.choose else N_base c
  have hN0_col:∀ i:Fin m,N0 (cols i)=M i:=fun i=>by
   have hex:∃ j:Fin m,cols j=cols i:=⟨i,rfl⟩
   simp only [N0,dif_pos hex];exact congrArg M (hcols_inj hex.choose_spec)
  have hN0_R:∀ c∈R,N0 c=N_base c:=fun c hcR=>by
   have hnot:¬ ∃ i:Fin m,cols i=c:=by rintro ⟨i,rfl⟩;exact hcols_out i hcR
   simp [N0,hnot]
  have hbi_eq:univ.biUnion N0=baseE∪univ.biUnion M:=by
   ext e;simp only [mbu_,mu_,ta_,mn_,baseE]
   constructor
   . rintro ⟨c,hc⟩;dsimp only [N0] at hc;split_ifs at hc with hex
     . exact Or.inr ⟨hex.choose,hc⟩
     . by_cases hcR:c∈R
       . exact Or.inl ⟨c,hcR,hc⟩
       . rw [hNb_out c hcR] at hc;exact absurd hc (nme e)
   . rintro (⟨c,hcR,hc⟩|⟨i,hi⟩)
     . exact ⟨c,by rw [hN0_R c hcR];exact hc⟩
     . exact ⟨cols i,by rw [hN0_col i];exact hi⟩
  refine ⟨N0,?_,?_,?_,?_,?_⟩
  . intro c;dsimp only [N0];split_ifs with hex;exact hsub hex.choose;exact hNb_sub c
  . intro c;dsimp only [N0];split_ifs with hex;exact hmatch hex.choose;exact hNb_match c
  . intro c e he;dsimp only [N0] at he;split_ifs at he with hex
    . rw [← hex.choose_spec];exact hdisjS hex.choose e he
    . exact hNb_disjS c e he
  . intro c₁ c₂ hne;dsimp only [N0];split_ifs with h1 h2 h3
    . exact hpdisj h1.choose h2.choose (fun heq=>hne (h1.choose_spec.symm.trans (heq▸h2.choose_spec)))
    . by_cases hc2R:c₂∈R
      . exact (hdisjB h1.choose).mono_right (subset_biUnion_of_mem N_base hc2R)
      . rw [hNb_out c₂ hc2R];exact disjoint_empty_right _
    . by_cases hc1R:c₁∈R
      . exact (hdisjB h3.choose).symm.mono_left (subset_biUnion_of_mem N_base hc1R)
      . rw [hNb_out c₁ hc1R];exact del _
    . exact hNb_pdisj c₁ c₂ hne
  . intro v;rw [hbi_eq]
    have h0:(univ.filter fun t':Fin m=>m<=t'.1/\v∈A_all (cols t')).card=0:=by
     rw [card_eq_zero,eefn]
     intro t ht;have:=(mfp ht).2.1;omega
    have hc:=hcov v;rw [h0,Nat.sub_zero] at hc;exact hc
 intro s
 induction s with
 | zero =>
   intro _
   refine ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
    fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun v=>?_⟩
   have hfilt:(univ.filter fun t':Fin m=>0<=t'.1/\v∈A_all (cols t')) =
    (univ.filter fun t':Fin m=>v∈A_all (cols t')):=by ext t';simp
   have hbi0:(univ:Finset (Fin 0)).biUnion (Fin.elim0:Fin 0->Finset B13)=∅:=by simp
   rw [hfilt,hbi0,union_empty];have h1:=hneed v;have h2:=hbase_cov v;omega
 | succ s ih =>
   intro hsm
   obtain ⟨M,hsub,hmatch,hdisjS,hdisjB,hpdisj,hcov⟩:=ih (Nat.le_of_succ_le hsm)
   let t:Fin m:=⟨s,hsm⟩
   let usedE:Finset B13:=baseE∪univ.biUnion M
   let mdegPrev (v:Fin 13):ℕ:=((L.filter fun e=>e.card=2/\v∈e)∩usedE).card
   let fut (v:Fin 13):ℕ:=(univ.filter fun t':Fin m=>t.1 < t'.1/\v∈A_all (cols t')).card
   let Eavail:Finset B13:=(L2 \ usedE).filter fun e=>Disjoint e (S (cols t))
   have hEavail2:∀ e∈Eavail,e.card=2:=fun e he =>
    (mfp (mdp (mfp he).1).1).2
   obtain ⟨r,f,hfinj,hAeq,hdeg⟩:=hstair t
   let active:Finset (Fin r):=univ.filter fun i=>mdegPrev (f i) < need (f i) - fut (f i)
   have hEdeg_ge:∀ v:Fin 13,
    ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S (cols t))).card - mdegPrev v ≤
    (Eavail.filter fun e=>v∈e).card:=by
    intro v
    let Av:=(L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S (cols t))
    let Uv:=(L.filter fun e=>e.card=2/\v∈e)∩usedE
    have hsub_sdiff:Av \ Uv⊆Eavail.filter fun e=>v∈e:=by
     intro e he
     obtain ⟨heA,henotU⟩:=mdp he
     obtain ⟨heLv,heDisj⟩:=mfp heA
     obtain ⟨heL,he2,hve⟩:=mfp heLv
     have henotUsed:e∉usedE:=fun h=>henotU (mtr ⟨heLv,h⟩);exact mfr ⟨mfr ⟨mdr ⟨mfr ⟨heL,he2⟩,henotUsed⟩,heDisj⟩,hve⟩
    have h1:Av.card - Uv.card<=(Av \ Uv).card:=by
     have:=csaci Av Uv;have:=clc (inter_subset_right (s₁:=Av) (s₂:=Uv));omega
    exact h1.trans (clc hsub_sdiff)
   let r':=active.card
   let emb:Fin r' ↪o Fin r:=active.orderEmbOfFin rfl
   let g:Fin r'->Fin 13:=fun j=>f (emb j)
   have hginj:Function.Injective g:=fun j₁ j₂ h=>emb.injective (hfinj h)
   have hj_le_emb:∀ j:Fin r',j.1<=(emb j).1:=by
    intro j
    have hsub_lt:(univ.filter fun x:Fin r'=>x.1 < j.1).image (fun x=>(emb x).1) ⊆
     Finset.range (emb j).1:=by
     intro n hn
     obtain ⟨x,hx,rfl⟩:=mim_.mp hn
     exact mem_range.mpr (emb.strictMono (mfp hx).2)
    have hcard_l:((univ.filter fun x:Fin r'=>x.1 < j.1).image (fun x=>(emb x).1)).card=j.1:=by
     rw [cioi _ (fun x y h=>emb.injective (Fin.ext h))]
     have:(univ.filter fun x:Fin r'=>x.1 < j.1).image Fin.val=Finset.range j.1:=by
      ext n;simp only [mim_,mf_,mu_,ta_,mem_range]
      exact ⟨fun ⟨x,hx,hxn⟩=>hxn▸hx,fun hn=>⟨⟨n,lt_trans hn j.2⟩,hn,rfl⟩⟩
     rw [← cioi _ Fin.val_injective,this,card_range]
    have:=clc hsub_lt;rw [hcard_l,card_range] at this;exact this
   have hgdeg:∀ j:Fin r',j.1+1<=(Eavail.filter fun e=>g j∈e).card:=by
    intro j
    let i:Fin r:=emb j
    have hi_act:i∈active:=orderEmbOfFin_mem active rfl j;have hmdeg_lt:mdegPrev (f i) < need (f i) - fut (f i):=(mfp hi_act).2;have hfi_mem:f i∈A_all (cols t):=hAeq▸mem_image_of_mem f (mu_ i)
    have hpart_t:(univ.filter fun t':Fin m=>f i∈A_all (cols t')).card =
     (univ.filter fun t':Fin m=>t'.1 < t.1/\f i∈A_all (cols t')).card+1+fut (f i):=by
     let F:=univ.filter fun t':Fin m=>f i∈A_all (cols t')
     let Flt:=univ.filter fun t':Fin m=>t'.1 < t.1/\f i∈A_all (cols t')
     let Fgt:=univ.filter fun t':Fin m=>t.1 < t'.1/\f i∈A_all (cols t')
     have hu:F=Flt∪insert t Fgt:=by
      ext t';simp only [F,Flt,Fgt,mf_,mu_,ta_,mn_,mi_]
      constructor
      . intro h;rcases lt_trichotomy t'.1 t.1 with hlt|heq|hgt
        . exact Or.inl ⟨hlt,h⟩
        . exact Or.inr (Or.inl (Fin.ext heq))
        . exact Or.inr (Or.inr ⟨hgt,h⟩)
      . rintro (⟨_,h⟩|rfl|⟨_,h⟩);exact h;exact hfi_mem;exact h
     have hd1:Disjoint Flt (insert t Fgt):=dlp fun t' h1 h2=>by
      have hlt:=(mfp h1).2.1
      rcases mi_.mp h2 with rfl|hgt
      . omega
      . have:=(mfp hgt).2.1;omega
     have htnot:t∉Fgt:=fun h=>by have:=(mfp h).2.1;omega
     change F.card=Flt.card+1+Fgt.card
     rw [hu,cuod hd1,cinm htnot];omega
    have hneed_fi:=hneed (f i);have hdeg_i:=hdeg i;have hge:=hEdeg_ge (f i);have hjle:=hj_le_emb j
    change j.1+1<=(Eavail.filter fun e=>f i∈e).card
    omega
   obtain ⟨Mt,hMtE,hMt_match,hMt_cov⟩:=stm_ Eavail hEavail2 r' g hginj hgdeg
   have hMt_L2:Mt⊆L2:=fun e he=>(mdp (mfp (hMtE he)).1).1;have hMt_disjS:∀ e∈Mt,Disjoint e (S (cols t)):=fun e he=>(mfp (hMtE he)).2
   have hMt_disjUsed:Disjoint Mt usedE:=dlp fun e he1 he2 =>
    (mdp (mfp (hMtE he1)).1).2 he2
   let M' : Fin (s+1)->Finset B13:=fun i=>if h : i.1 < s then M ⟨i.1,h⟩ else Mt
   have hbi':baseE∪univ.biUnion M'=usedE∪Mt:=by
    ext e;simp only [mn_,mbu_,mu_,ta_,usedE]
    constructor
    . rintro (heB|⟨i,hi⟩)
      . exact Or.inl (Or.inl heB)
      . dsimp only [M'] at hi;split_ifs at hi with hlt
        . exact Or.inl (Or.inr ⟨⟨i.1,hlt⟩,hi⟩)
        . exact Or.inr hi
    . rintro ((heB|⟨i,hi⟩)|heM)
      . exact Or.inl heB
      . exact Or.inr ⟨⟨i.1,by omega⟩,by simp [M',i.2,hi]⟩
      . exact Or.inr ⟨⟨s,by omega⟩,by simp [M',heM]⟩
   refine ⟨M',?_,?_,?_,?_,?_,?_⟩
   . intro i;dsimp only [M'];split_ifs with hlt;exact hsub ⟨i.1,hlt⟩;exact hMt_L2
   . intro i;dsimp only [M'];split_ifs with hlt;exact hmatch ⟨i.1,hlt⟩;exact hMt_match
   . intro i e he;dsimp only [M'] at he;split_ifs at he with hlt
     . exact hdisjS ⟨i.1,hlt⟩ e he
     . have hteq:(⟨i.1,lt_of_lt_of_le i.2 hsm⟩:Fin m)=t:=Fin.ext (by have:=i.2;change i.1=s;omega)
       rw [hteq];exact hMt_disjS e he
   . intro i;dsimp only [M'];split_ifs with hlt
     . exact hdisjB ⟨i.1,hlt⟩
     . exact hMt_disjUsed.mono_right subset_union_left
   . intro i j hne;dsimp only [M'];split_ifs with hi hj hj
     . exact hpdisj ⟨i.1,hi⟩ ⟨j.1,hj⟩ (fun h=>hne (Fin.ext (Fin.mk.inj h)))
     . exact hMt_disjUsed.symm.mono_left (fun e he=>mem_union_right _ (mbu_.mpr ⟨⟨i.1,hi⟩,mu_ _,he⟩))
     . exact hMt_disjUsed.mono_right (fun e he=>mem_union_right _ (mbu_.mpr ⟨⟨j.1,hj⟩,mu_ _,he⟩))
     . exact absurd (Fin.ext (by have:=i.2;have:=j.2;omega)) hne
   . intro v
     rw [hbi']
     have hge_s:(univ.filter fun t':Fin m=>s<=t'.1/\v∈A_all (cols t')).card =
      (if v∈A_all (cols t) then 1 else 0)+fut v:=by
      let Fge:=univ.filter fun t':Fin m=>s<=t'.1/\v∈A_all (cols t')
      let Fgt:=univ.filter fun t':Fin m=>t.1 < t'.1/\v∈A_all (cols t')
      have htnot:t∉Fgt:=fun h=>by have:=(mfp h).2.1;omega
      by_cases hvAt:v∈A_all (cols t)
      . have heq:Fge=insert t Fgt:=by
         ext t';simp only [Fge,Fgt,mf_,mu_,ta_,mi_]
         constructor
         . rintro ⟨hle,hv⟩;by_cases hteq:t'=t;exact Or.inl hteq
           exact Or.inr ⟨by have:t'.1≠s:=fun h=>hteq (Fin.ext h);change s < t'.1;omega,hv⟩
         . rintro (rfl|⟨hlt,hv⟩);exact ⟨le_rfl,hvAt⟩;exact ⟨by change s < t'.1 at hlt;omega,hv⟩
        change Fge.card=(if v∈A_all (cols t) then 1 else 0)+Fgt.card
        rw [if_pos hvAt,heq,cinm htnot];omega
      . have heq:Fge=Fgt:=by
         ext t';simp only [Fge,Fgt,mf_,mu_,ta_]
         constructor
         . rintro ⟨hle,hv⟩;exact ⟨by
            have hne:t'.1≠s:=fun h=>hvAt (by have:t'=t:=Fin.ext h;exact this▸hv)
            change s < t'.1;omega,hv⟩
         . rintro ⟨hlt,hv⟩;exact ⟨by change s < t'.1 at hlt;omega,hv⟩
        change Fge.card=(if v∈A_all (cols t) then 1 else 0)+Fgt.card
        rw [if_neg hvAt,zero_add,heq]
     have hfut_eq:(univ.filter fun t':Fin m=>s+1<=t'.1/\v∈A_all (cols t')).card=fut v:=rfl;rw [hfut_eq]
     have hprev : need v - ((if v∈A_all (cols t) then 1 else 0)+fut v)<=mdegPrev v:=by
      have h0:=hcov v;rw [hge_s] at h0;exact h0
     have hcard_union:((L.filter fun e=>e.card=2/\v∈e)∩(usedE∪Mt)).card =
      mdegPrev v+((L.filter fun e=>e.card=2/\v∈e)∩Mt).card:=by
      rw [inter_union_distrib_left];exact cuod (hMt_disjUsed.symm.mono inter_subset_right inter_subset_right)
     rw [hcard_union]
     by_cases hvAt:v∈A_all (cols t)
     . by_cases hlt:mdegPrev v < need v - fut v
       . have hvImg:v∈univ.image f:=hAeq▸hvAt
         obtain ⟨i,_,rfl⟩:=mim_.mp hvImg
         have hi_act:i∈active:=mfr ⟨mu_ i,hlt⟩
         have hi_rng:i∈Set.range emb:=by
          have:=range_orderEmbOfFin active rfl;rw [this];exact hi_act
         obtain ⟨j,hj⟩:=hi_rng
         obtain ⟨e,heMt,hve⟩:=hMt_cov j
         have hve':f i∈e:=by rwa [show g j=f i from congrArg f hj] at hve
         have heL2:=hMt_L2 heMt
         have hpos:1<=((L.filter fun e=>e.card=2/\f i∈e)∩Mt).card :=
          cpr_ ⟨e,mtr ⟨mfr ⟨(mfp heL2).1,(mfp heL2).2,hve'⟩,heMt⟩⟩
         rw [if_pos hvAt] at hprev;omega
       . omega
     . rw [if_neg hvAt,zero_add] at hprev;omega
private lemma edge_of_N2 (L:Finset B13)
 (_hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 {v u:Fin 13} (hvu:u∈(L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) :
 ({v,u}:B13)∈L/\({v,u}:B13).card=2/\u≠v:=by
 obtain ⟨e,hef,hue⟩:=mbu_.mp hvu
 obtain ⟨heL,he2,hve⟩:=mfp hef
 obtain ⟨huv,heu⟩:=mep hue
 have hsub:({v,u}:B13)⊆e:=fun x hx=>by
  rcases mi_.mp hx with rfl|hx'
  . exact hve
  . rw [ms_.mp hx'];exact heu
 have hcard2:({v,u}:B13).card=2:=by rw [cpair huv.symm]
 have heq:({v,u}:B13)=e:=eoscl hsub (by omega);exact ⟨heq▸heL,hcard2,huv⟩
private lemma cn2a (L:Finset B13)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (v:Fin 13) (B:B13) (hvB:v∉B) :
 (((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ B).card =
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e B).card:=by
 let N2v:=(L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v
 let Av:=(L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e B
 refine card_bij (fun u _=>({v,u}:B13)) ?_ ?_ ?_
 . intro u hu
   obtain ⟨huN,huB⟩:=mdp hu
   obtain ⟨hL,h2,huv⟩:=edge_of_N2 L hlin huN
   refine mfr ⟨mfr ⟨hL,h2,mis_ v {u}⟩,?_⟩
   exact dlp fun x hx hxB=>by
    rcases mi_.mp hx with rfl|hx'
    . exact hvB hxB
    . exact huB (ms_.mp hx'▸hxB)
 . intro u₁ h1 u₂ h2 heq
   have h1n:=(edge_of_N2 L hlin (mdp h1).1).2.2;have h2n:=(edge_of_N2 L hlin (mdp h2).1).2.2;have hu1:u₁∈({v,u₂}:B13):=heq▸miom (mss u₁)
   rcases mi_.mp hu1 with h|h
   . exact absurd h h1n
   . exact ms_.mp h
 . intro e he
   obtain ⟨heLv,hdisj⟩:=mfp he
   obtain ⟨heL,he2,hve⟩:=mfp heLv
   have h1:(e.erase v).card=1:=by rw [ceom hve];omega
   obtain ⟨u,huEq⟩:=ce1_.mp h1
   have hu_er:u∈e.erase v:=huEq▸mss u;have huN:u∈N2v:=mbu_.mpr ⟨e,heLv,hu_er⟩;have huB:u∉B:=fun h=>disjoint_left.mp hdisj (mome hu_er) h
   refine ⟨u,mdr ⟨huN,huB⟩,?_⟩
   have hsub:({v,u}:B13)⊆e:=fun x hx=>by
    rcases mi_.mp hx with rfl|hx'
    . exact hve
    . rw [ms_.mp hx'];exact mome hu_er
   have hne:u≠v:=(mep hu_er).1;exact eoscl hsub (by rw [cpair hne.symm];omega)
private lemma card_N2_eq_d2 (L:Finset B13)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1) (v:Fin 13) :
 ((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v).card =
  (L.filter fun e=>e.card=2/\v∈e).card:=by
 have h:=cn2a L hlin v ∅ (nme v)
 simp only [sdiff_empty,disjoint_empty_right,filter_true] at h
 exact h
private lemma bmtv (L:Finset B13)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 {k:ℕ} (S:Fin k->B13)
 (R:Finset (Fin k)) (A_all:Fin k->B13) (v₁ v₂:Fin 13) (hv12:v₁≠v₂)
 (hsub:∀ c∈R,A_all c⊆{v₁,v₂})
 (hnotS:∀ c∈R,∀ v∈A_all c,v∉S c)
 (hcond :
  (2<=R.card ∧
   (∀ c∈R,∀ v∈A_all c,
    2<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card) ∧
   (∀ v∈({v₁,v₂}:B13),∀ c₁∈R,∀ c₂∈R,c₁≠c₂->v∈A_all c₁->v∈A_all c₂ →
    (R.filter fun c=>v∈A_all c).card+2 ≤
     ((((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ S c₁) ∪
      (((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ S c₂)).card))) :
 ∃ N_base:Fin k->Finset B13,
  (∀ c,N_base c⊆L.filter fun e=>e.card=2) ∧
  (∀ c,∀ e₁∈N_base c,∀ e₂∈N_base c,e₁≠e₂->Disjoint e₁ e₂) ∧
  (∀ c,∀ e∈N_base c,Disjoint e (S c)) ∧
  (∀ c₁ c₂,c₁≠c₂->Disjoint (N_base c₁) (N_base c₂)) ∧
  (∀ c,c∉R->N_base c=∅) ∧
  (∀ c∈R,∀ v∈A_all c,∃ e∈N_base c,v∈e):=by
 let N2:=fun v:Fin 13=>(L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v
 obtain ⟨hR2,hav2,hpair⟩:=hcond
 let R1:=R.filter fun c=>v₁∈A_all c
 let R2:=R.filter fun c=>v₂∈A_all c
 have hav_N2:∀ c∈R,∀ v∈A_all c,2<=(N2 v \ S c).card:=fun c hc v hv=>by
  rw [cn2a L hlin v (S c) (hnotS c hc v hv)];exact hav2 c hc v hv
 by_cases hedge:({v₁,v₂}:B13)∈L
 ·
  have hedge2:({v₁,v₂}:B13).card=2:=cpair hv12
  have hv1_N2_v2:v₁∈N2 v₂:=mbu_.mpr ⟨{v₁,v₂},
   mfr ⟨hedge,hedge2,miom (mss v₂)⟩,
   mer ⟨hv12,mis_ v₁ {v₂}⟩⟩
  by_cases hsh:(R1∩R2).Nonempty
  ·
   obtain ⟨c₀,hc₀sh,hc₀min⟩:=exists_min_image (R1∩R2) (fun c=>(N2 v₂ \ S c).card) hsh
   have hc₀R1:c₀∈R1:=(mtp hc₀sh).1;have hc₀R2:c₀∈R2:=(mtp hc₀sh).2;have hc₀R:c₀∈R:=(mfp hc₀R1).1;have hv1c₀:v₁∈A_all c₀:=(mfp hc₀R1).2;have hv2c₀:v₂∈A_all c₀:=(mfp hc₀R2).2
   let R1':=R1.erase c₀
   let R2':=R2.erase c₀
   have hsh_ge3:∀ c∈R1',c∈R2'->3<=(N2 v₂ \ S c).card:=by
    intro c hc1' hc2'
    have hne:c≠c₀:=(mep hc1').1;have hcR1:c∈R1:=(mep hc1').2;have hcR2:c∈R2:=(mep hc2').2;have hcR:c∈R:=(mfp hcR1).1;have hv1c:v₁∈A_all c:=(mfp hcR1).2;have hv2c:v₂∈A_all c:=(mfp hcR2).2
    have hv1_inter:v₁∈(N2 v₂ \ S c₀)∩(N2 v₂ \ S c) :=
     mtr ⟨mdr ⟨hv1_N2_v2,hnotS c₀ hc₀R v₁ hv1c₀⟩,
      mdr ⟨hv1_N2_v2,hnotS c hcR v₁ hv1c⟩⟩
    have hinter_pos:1<=((N2 v₂ \ S c₀)∩(N2 v₂ \ S c)).card:=cpr_ ⟨v₁,hv1_inter⟩;have hsum:=card_union_add_card_inter (N2 v₂ \ S c₀) (N2 v₂ \ S c);have hu_ge:=hpair v₂ (miom (mss v₂)) c₀ hc₀R c hcR hne.symm hv2c₀ hv2c
    have hR2_ge2:2<=R2.card:=by
     have hsub2:({c₀,c}:Finset (Fin k))⊆R2:=fun x hx=>by
      rcases mi_.mp hx with rfl|hx';exact hc₀R2;rw [ms_.mp hx'];exact hcR2
     have:=clc hsub2;rw [cpair hne.symm] at this;exact this
    have hmin:(N2 v₂ \ S c₀).card<=(N2 v₂ \ S c).card:=hc₀min c (mtr ⟨hcR1,hcR2⟩)
    change R2.card+2<=((N2 v₂ \ S c₀)∪(N2 v₂ \ S c)).card at hu_ge
    omega
   let X1:↑R1'->Finset (Fin 13):=fun c=>(N2 v₁ \ S c.1).erase v₂
   have hhall1:∀ T:Finset ↑R1',T.card<=(T.biUnion X1).card:=by
    intro T
    by_cases h0:T.card=0;· omega
    by_cases h1:T.card=1
    . obtain ⟨c,rfl⟩:=ce1_.mp h1
      rw [singleton_biUnion,csg];have hcR1:=(mep c.2).2;have h2:=hav_N2 c.1 (mfp hcR1).1 v₁ (mfp hcR1).2;have hpred:=card_le_card_erase_add_one (N2 v₁ \ S c.1) (v₂)
      change 1<=((N2 v₁ \ S c.1).erase v₂).card;omega
    . have hge2:2<=T.card:=by omega
      obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
      obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2card
      have hc1T:=hs2sub (hs2eq▸mis_ _ _);have hc2T:=hs2sub (hs2eq▸miom (mss _))
      have hTle:T.card<=R1'.card :=
       (clc (suniv T)).trans (by simp)
      have hR1'card:R1'.card+1=R1.card:=by
       have h1:=ceom hc₀R1;have h2:=cpr_ ⟨c₀,hc₀R1⟩;change (R1.erase c₀).card+1=R1.card;omega
      have hc1R1:=(mep c₁.2).2;have hc2R1:=(mep c₂.2).2
      have hu_ge:=hpair v₁ (mis_ v₁ {v₂}) c₁.1 (mfp hc1R1).1
       c₂.1 (mfp hc2R1).1 (fun h=>hne (Subtype.ext h))
       (mfp hc1R1).2 (mfp hc2R1).2
      have hsubU:((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)).erase v₂⊆T.biUnion X1:=by
       intro u hu
       obtain ⟨huv2,huU⟩:=mep hu
       rcases mn_.mp huU with h|h
       . exact mbu_.mpr ⟨c₁,hc1T,mer ⟨huv2,h⟩⟩
       . exact mbu_.mpr ⟨c₂,hc2T,mer ⟨huv2,h⟩⟩
      have hcard_er:=card_le_card_erase_add_one ((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)) (v₂);have hle:=clc hsubU
      change R1.card+2<=((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)).card at hu_ge;omega
   obtain ⟨f1,hf1inj,hf1mem⟩:=(all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
   let Y2:↑R2'->Finset (Fin 13):=fun c =>
    if h : c.1∈R1' then ((N2 v₂ \ S c.1).erase v₁).erase (f1 ⟨c.1,h⟩)
    else (N2 v₂ \ S c.1).erase v₁
   have hhall2:∀ T:Finset ↑R2',T.card<=(T.biUnion Y2).card:=by
    intro T
    by_cases h0:T.card=0;· omega
    by_cases h1:T.card=1
    . obtain ⟨c,rfl⟩:=ce1_.mp h1
      rw [singleton_biUnion,csg];dsimp only [Y2];split_ifs with hc1'
      . have h3:=hsh_ge3 c.1 hc1' c.2
        have h1e:=card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁);have h2e:=card_le_card_erase_add_one ((N2 v₂ \ S c.1).erase v₁) (f1 ⟨c.1,hc1'⟩);omega
      . have hcR2:=(mep c.2).2
        have h2:=hav_N2 c.1 (mfp hcR2).1 v₂ (mfp hcR2).2;have h1e:=card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁);omega
    . have hge2:2<=T.card:=by omega
      obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
      obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2card
      have hc1T:=hs2sub (hs2eq▸mis_ _ _);have hc2T:=hs2sub (hs2eq▸miom (mss _))
      have hTle:T.card<=R2'.card :=
       (clc (suniv T)).trans (by simp)
      have hR2'card:R2'.card+1=R2.card:=by
       have h1:=ceom hc₀R2;have h2:=cpr_ ⟨c₀,hc₀R2⟩;change (R2.erase c₀).card+1=R2.card;omega
      have hc1R2:=(mep c₁.2).2;have hc2R2:=(mep c₂.2).2
      have hu_ge:=hpair v₂ (miom (mss v₂)) c₁.1 (mfp hc1R2).1
       c₂.1 (mfp hc2R2).1 (fun h=>hne (Subtype.ext h))
       (mfp hc1R2).2 (mfp hc2R2).2
      let bad:B13:={v₁} ∪
       (if h : c₁.1∈R1' then {f1 ⟨c₁.1,h⟩} else ∅) ∪
       (if h : c₂.1∈R1' then {f1 ⟨c₂.1,h⟩} else ∅)
      have hbad_le:bad.card<=3:=by
       have h1b:({v₁}:B13).card=1:=csg v₁
       have h2b : (if h : c₁.1∈R1' then ({f1 ⟨c₁.1,h⟩} : B13) else ∅).card<=1:=by split_ifs<;>simp
       have h3b : (if h : c₂.1∈R1' then ({f1 ⟨c₂.1,h⟩} : B13) else ∅).card<=1:=by split_ifs<;>simp
       have hcu1:=cule ({v₁}∪(if h : c₁.1∈R1' then ({f1 ⟨c₁.1,h⟩} : B13) else ∅)) (if h : c₂.1∈R1' then ({f1 ⟨c₂.1,h⟩} : B13) else ∅);have hcu2:=cule ({v₁} : B13) (if h : c₁.1∈R1' then ({f1 ⟨c₁.1,h⟩} : B13) else ∅);dsimp only [bad];omega
      have hsubU:((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) \ bad⊆T.biUnion Y2:=by
       intro u hu
       obtain ⟨huU,hunot⟩:=mdp hu
       have huv1:u≠v₁:=fun h=>hunot (mem_union_left _ (mem_union_left _ (by simp [h])))
       rcases mn_.mp huU with h|h
       . refine mbu_.mpr ⟨c₁,hc1T,?_⟩
         dsimp only [Y2];split_ifs with hc1'
         . refine mer ⟨fun hf=>hunot ?_,mer ⟨huv1,h⟩⟩
           exact mem_union_left _ (mem_union_right _ (by simp [hc1',hf]))
         . exact mer ⟨huv1,h⟩
       . refine mbu_.mpr ⟨c₂,hc2T,?_⟩
         dsimp only [Y2];split_ifs with hc2'
         . refine mer ⟨fun hf=>hunot ?_,mer ⟨huv1,h⟩⟩
           exact mem_union_right _ (by simp [hc2',hf])
         . exact mer ⟨huv1,h⟩
      have hsdiff:=csaci ((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) bad;have hinter:=clc (inter_subset_right (s₁:=(N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) (s₂:=bad));have hle:=clc hsubU
      change R2.card+2<=((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)).card at hu_ge;omega
   obtain ⟨f2,hf2inj,hf2mem⟩:=(all_card_le_biUnion_card_iff_exists_injective Y2).mp hhall2
   let E1 : Fin k->Finset B13:=fun c=>if h : c∈R1' then {({v₁,f1 ⟨c,h⟩} : B13)} else ∅
   let E2 : Fin k->Finset B13:=fun c=>if h : c∈R2' then {({v₂,f2 ⟨c,h⟩} : B13)} else ∅
   let N_base : Fin k->Finset B13:=fun c=>if c=c₀ then {({v₁,v₂} : B13)} else E1 c∪E2 c
   have hf1_props:∀ (c:↑R1'),f1 c≠v₂/\f1 c≠v₁/\({v₁,f1 c}:B13)∈L ∧
    ({v₁,f1 c}:B13).card=2/\Disjoint ({v₁,f1 c}:B13) (S c.1):=by
    intro c
    have hmem:=hf1mem c;have hne2:f1 c≠v₂:=(mep hmem).1;have hsd:=mdp (mep hmem).2
    obtain ⟨hL,h2,hne1⟩:=edge_of_N2 L hlin hsd.1
    have hcR1:=(mep c.2).2;have hv1not:=hnotS c.1 (mfp hcR1).1 v₁ (mfp hcR1).2
    refine ⟨hne2,hne1,hL,h2,dlp fun x hx hxS=>?_⟩
    rcases mi_.mp hx with rfl|hx';exact hv1not hxS;exact hsd.2 (ms_.mp hx'▸hxS)
   have hf2_props:∀ (c:↑R2'),f2 c≠v₁/\f2 c≠v₂/\({v₂,f2 c}:B13)∈L ∧
    ({v₂,f2 c}:B13).card=2/\Disjoint ({v₂,f2 c}:B13) (S c.1) ∧
    ∀ (h:c.1∈R1'),f2 c≠f1 ⟨c.1,h⟩:=by
    intro c
    have hmem:=hf2mem c;dsimp only [Y2] at hmem
    have hne1:f2 c≠v₁/\f2 c∈N2 v₂ \ S c.1/\∀ (h:c.1∈R1'),f2 c≠f1 ⟨c.1,h⟩:=by
     split_ifs at hmem with hc1'
     . exact ⟨(mep (mep hmem).2).1,(mep (mep hmem).2).2,
        fun h=>(mep hmem).1⟩
     . exact ⟨(mep hmem).1,(mep hmem).2,fun h=>absurd h hc1'⟩
    have hsd:=mdp hne1.2.1
    obtain ⟨hL,h2,hne2⟩:=edge_of_N2 L hlin hsd.1
    have hcR2:=(mep c.2).2;have hv2not:=hnotS c.1 (mfp hcR2).1 v₂ (mfp hcR2).2
    refine ⟨hne1.1,hne2,hL,h2,dlp fun x hx hxS=>?_,hne1.2.2⟩
    rcases mi_.mp hx with rfl|hx';exact hv2not hxS;exact hsd.2 (ms_.mp hx'▸hxS)
   have hE1_v2:∀ c e,e∈E1 c->v₂∉e:=fun c e he=>by
    dsimp only [E1] at he;split_ifs at he with hc
    . rw [ms_.mp he];intro hm
      rcases mi_.mp hm with h|h
      . exact hv12 h.symm
      . exact (hf1_props ⟨c,hc⟩).1 (ms_.mp h).symm
    . exact absurd he (nme e)
   have hE2_v1:∀ c e,e∈E2 c->v₁∉e:=fun c e he=>by
    dsimp only [E2] at he;split_ifs at he with hc
    . rw [ms_.mp he];intro hm
      rcases mi_.mp hm with h|h
      . exact hv12 h
      . exact (hf2_props ⟨c,hc⟩).1 (ms_.mp h).symm
    . exact absurd he (nme e)
   refine ⟨N_base,?_,?_,?_,?_,?_,?_⟩
   . intro c e he;dsimp only [N_base] at he;split_ifs at he with hc
     . rw [ms_.mp he];exact mfr ⟨hedge,hedge2⟩
     . rcases mn_.mp he with h1|h2
       . dsimp only [E1] at h1;split_ifs at h1 with hc1
         . rw [ms_.mp h1];exact mfr ⟨(hf1_props ⟨c,hc1⟩).2.2.1,(hf1_props ⟨c,hc1⟩).2.2.2.1⟩
         . exact absurd h1 (nme e)
       . dsimp only [E2] at h2;split_ifs at h2 with hc2
         . rw [ms_.mp h2];exact mfr ⟨(hf2_props ⟨c,hc2⟩).2.2.1,(hf2_props ⟨c,hc2⟩).2.2.2.1⟩
         . exact absurd h2 (nme e)
   . intro c e₁ h1 e₂ h2 hne;dsimp only [N_base] at h1 h2;split_ifs at h1 h2 with hc
     . exact absurd ((ms_.mp h1).trans (ms_.mp h2).symm) hne
     . have hpair_disj:∀ (hc1:c∈R1') (hc2:c∈R2'),
        Disjoint ({v₁,f1 ⟨c,hc1⟩}:B13) ({v₂,f2 ⟨c,hc2⟩}:B13):=fun hc1 hc2 =>
        dlp fun x hx1 hx2=>by
         rcases mi_.mp hx1 with rfl|hx1'
         . rcases mi_.mp hx2 with h|hx2'
           . exact hv12 h
           . exact (hf2_props ⟨c,hc2⟩).1 (ms_.mp hx2').symm
         . rw [ms_.mp hx1'] at hx2
           rcases mi_.mp hx2 with h|hx2'
           . exact (hf1_props ⟨c,hc1⟩).1 h
           . exact (hf2_props ⟨c,hc2⟩).2.2.2.2.2 hc1 (ms_.mp hx2').symm
       rcases mn_.mp h1 with h1a|h1b<;>rcases mn_.mp h2 with h2a|h2b
       . dsimp only [E1] at h1a h2a;split_ifs at h1a h2a with hc1
         . exact absurd ((ms_.mp h1a).trans (ms_.mp h2a).symm) hne
         . exact absurd h1a (nme _)
       . dsimp only [E1] at h1a;dsimp only [E2] at h2b
         split_ifs at h1a with hc1;swap;exact absurd h1a (nme _)
         split_ifs at h2b with hc2;swap;exact absurd h2b (nme _)
         rw [ms_.mp h1a,ms_.mp h2b];exact hpair_disj hc1 hc2
       . dsimp only [E2] at h1b;dsimp only [E1] at h2a
         split_ifs at h1b with hc2;swap;exact absurd h1b (nme _)
         split_ifs at h2a with hc1;swap;exact absurd h2a (nme _)
         rw [ms_.mp h1b,ms_.mp h2a];exact (hpair_disj hc1 hc2).symm
       . dsimp only [E2] at h1b h2b;split_ifs at h1b h2b with hc2
         . exact absurd ((ms_.mp h1b).trans (ms_.mp h2b).symm) hne
         . exact absurd h1b (nme _)
   . intro c e he;dsimp only [N_base] at he;split_ifs at he with hc
     . subst hc;rw [ms_.mp he]
       exact dlp fun x hx hxS=>by
        rcases mi_.mp hx with hx1|hx'
        . exact hnotS c hc₀R v₁ hv1c₀ (hx1▸hxS)
        . exact hnotS c hc₀R v₂ hv2c₀ (ms_.mp hx'▸hxS)
     . rcases mn_.mp he with h1|h2
       . dsimp only [E1] at h1;split_ifs at h1 with hc1
         . rw [ms_.mp h1];exact (hf1_props ⟨c,hc1⟩).2.2.2.2
         . exact absurd h1 (nme e)
       . dsimp only [E2] at h2;split_ifs at h2 with hc2
         . rw [ms_.mp h2];exact (hf2_props ⟨c,hc2⟩).2.2.2.2.1
         . exact absurd h2 (nme e)
   . intro c₁ c₂ hne
     refine dlp fun e h1 h2=>?_
     dsimp only [N_base] at h1 h2
     split_ifs at h1 with hc1<;>split_ifs at h2 with hc2
     . exact hne (hc1.trans hc2.symm)
     . rw [ms_.mp h1] at h2
       rcases mn_.mp h2 with h2a|h2b
       . exact hE1_v2 c₂ _ h2a (miom (mss v₂))
       . exact hE2_v1 c₂ _ h2b (mis_ v₁ {v₂})
     . rw [ms_.mp h2] at h1
       rcases mn_.mp h1 with h1a|h1b
       . exact hE1_v2 c₁ _ h1a (miom (mss v₂))
       . exact hE2_v1 c₁ _ h1b (mis_ v₁ {v₂})
     . rcases mn_.mp h1 with h1a|h1b<;>rcases mn_.mp h2 with h2a|h2b
       . dsimp only [E1] at h1a h2a
         split_ifs at h1a with k1;swap;exact absurd h1a (nme _)
         split_ifs at h2a with k2;swap;exact absurd h2a (nme _)
         have heq:=(ms_.mp h1a).symm.trans (ms_.mp h2a);have hm:f1 ⟨c₁,k1⟩∈({v₁,f1 ⟨c₂,k2⟩}:B13):=heq▸miom (mss _)
         rcases mi_.mp hm with h|h
         . exact (hf1_props ⟨c₁,k1⟩).2.1 h
         . exact hne (congrArg Subtype.val (hf1inj (ms_.mp h)))
       . have hv1in:v₁∈e:=by
          dsimp only [E1] at h1a;split_ifs at h1a with k1
          . rw [ms_.mp h1a];exact mis_ _ _
          . exact absurd h1a (nme _)
         exact hE2_v1 c₂ e h2b hv1in
       . have hv2in:v₂∈e:=by
          dsimp only [E2] at h1b;split_ifs at h1b with k1
          . rw [ms_.mp h1b];exact mis_ _ _
          . exact absurd h1b (nme _)
         exact hE1_v2 c₂ e h2a hv2in
       . dsimp only [E2] at h1b h2b
         split_ifs at h1b with k1;swap;exact absurd h1b (nme _)
         split_ifs at h2b with k2;swap;exact absurd h2b (nme _)
         have heq:=(ms_.mp h1b).symm.trans (ms_.mp h2b);have hm:f2 ⟨c₁,k1⟩∈({v₂,f2 ⟨c₂,k2⟩}:B13):=heq▸miom (mss _)
         rcases mi_.mp hm with h|h
         . exact (hf2_props ⟨c₁,k1⟩).2.1 h
         . exact hne (congrArg Subtype.val (hf2inj (ms_.mp h)))
   . intro c hcR
     have hne:c≠c₀:=fun h=>hcR (h▸hc₀R);have h1:c∉R1':=fun h=>hcR (mfp (mep h).2).1;have h2:c∉R2':=fun h=>hcR (mfp (mep h).2).1
     simp [N_base,E1,E2,hne,h1,h2]
   . intro c hcR v hvA
     by_cases hcc:c=c₀
     . subst hcc
       refine ⟨{v₁,v₂},by simp [N_base],hsub c hcR hvA⟩
     . rcases mi_.mp (hsub c hcR hvA) with rfl|hv2'
       . have hc1:c∈R1':=mer ⟨hcc,mfr ⟨hcR,hvA⟩⟩
         refine ⟨{v,f1 ⟨c,hc1⟩},?_,mis_ _ _⟩
         simp [N_base,E1,hcc,hc1]
       . rw [ms_.mp hv2'] at hvA ⊢
         have hc2:c∈R2':=mer ⟨hcc,mfr ⟨hcR,hvA⟩⟩
         refine ⟨{v₂,f2 ⟨c,hc2⟩},?_,mis_ _ _⟩
         simp [N_base,E2,hcc,hc2]
  ·
   rw [not_nonempty_iff_eq_empty] at hsh
   let X1:↑R1->Finset (Fin 13):=fun c=>(N2 v₁ \ S c.1).erase v₂
   let Y2:↑R2->Finset (Fin 13):=fun c=>(N2 v₂ \ S c.1).erase v₁
   have hhall1:∀ T:Finset ↑R1,T.card<=(T.biUnion X1).card:=by
    intro T
    by_cases h0:T.card=0;· omega
    by_cases h1:T.card=1
    . obtain ⟨c,rfl⟩:=ce1_.mp h1;rw [singleton_biUnion,csg]
      have h2:=hav_N2 c.1 (mfp c.2).1 v₁ (mfp c.2).2;have:=card_le_card_erase_add_one (N2 v₁ \ S c.1) (v₂)
      change 1<=((N2 v₁ \ S c.1).erase v₂).card;omega
    . have hge2:2<=T.card:=by omega
      obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
      obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2card
      have hc1T:=hs2sub (hs2eq▸mis_ _ _);have hc2T:=hs2sub (hs2eq▸miom (mss _));have hTle:T.card<=R1.card:=(clc (suniv T)).trans (by simp)
      have hu_ge:=hpair v₁ (mis_ v₁ {v₂}) c₁.1 (mfp c₁.2).1
       c₂.1 (mfp c₂.2).1 (fun h=>hne (Subtype.ext h))
       (mfp c₁.2).2 (mfp c₂.2).2
      have hsubU:((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)).erase v₂⊆T.biUnion X1:=fun u hu=>by
       obtain ⟨huv2,huU⟩:=mep hu
       rcases mn_.mp huU with h|h
       . exact mbu_.mpr ⟨c₁,hc1T,mer ⟨huv2,h⟩⟩
       . exact mbu_.mpr ⟨c₂,hc2T,mer ⟨huv2,h⟩⟩
      have:=card_le_card_erase_add_one ((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)) (v₂);have:=clc hsubU
      change R1.card+2<=((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)).card at hu_ge;omega
   have hhall2:∀ T:Finset ↑R2,T.card<=(T.biUnion Y2).card:=by
    intro T
    by_cases h0:T.card=0;· omega
    by_cases h1:T.card=1
    . obtain ⟨c,rfl⟩:=ce1_.mp h1;rw [singleton_biUnion,csg]
      have h2:=hav_N2 c.1 (mfp c.2).1 v₂ (mfp c.2).2;have:=card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁)
      change 1<=((N2 v₂ \ S c.1).erase v₁).card;omega
    . have hge2:2<=T.card:=by omega
      obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
      obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2card
      have hc1T:=hs2sub (hs2eq▸mis_ _ _);have hc2T:=hs2sub (hs2eq▸miom (mss _));have hTle:T.card<=R2.card:=(clc (suniv T)).trans (by simp)
      have hu_ge:=hpair v₂ (miom (mss v₂)) c₁.1 (mfp c₁.2).1
       c₂.1 (mfp c₂.2).1 (fun h=>hne (Subtype.ext h))
       (mfp c₁.2).2 (mfp c₂.2).2
      have hsubU:((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)).erase v₁⊆T.biUnion Y2:=fun u hu=>by
       obtain ⟨huv1,huU⟩:=mep hu
       rcases mn_.mp huU with h|h
       . exact mbu_.mpr ⟨c₁,hc1T,mer ⟨huv1,h⟩⟩
       . exact mbu_.mpr ⟨c₂,hc2T,mer ⟨huv1,h⟩⟩
      have:=card_le_card_erase_add_one ((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) (v₁);have:=clc hsubU;change R2.card+2<=((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)).card at hu_ge;omega
   obtain ⟨f1,hf1inj,hf1mem⟩:=(all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
   obtain ⟨f2,hf2inj,hf2mem⟩:=(all_card_le_biUnion_card_iff_exists_injective Y2).mp hhall2
   let N_base:Fin k->Finset B13:=fun c =>
    if h1 : c∈R1 then {({v₁,f1 ⟨c,h1⟩} : B13)}
    else if h2 : c∈R2 then {({v₂,f2 ⟨c,h2⟩} : B13)} else ∅
   have hdisj12:∀ c,c∈R1->c∉R2:=fun c h1 h2=>by
    have:c∈R1∩R2:=mtr ⟨h1,h2⟩;rw [hsh] at this;exact nme c this
   refine ⟨N_base,?_,?_,?_,?_,?_,?_⟩
   . intro c e he;dsimp only [N_base] at he;split_ifs at he with h1 h2
     . rw [ms_.mp he]
       obtain ⟨hL,h2e,_⟩:=edge_of_N2 L hlin (mdp (mep (hf1mem ⟨c,h1⟩)).2).1
       exact mfr ⟨hL,h2e⟩
     . rw [ms_.mp he]
       obtain ⟨hL,h2e,_⟩:=edge_of_N2 L hlin (mdp (mep (hf2mem ⟨c,h2⟩)).2).1
       exact mfr ⟨hL,h2e⟩
     . exact absurd he (nme e)
   . intro c e₁ h1 e₂ h2 hne;dsimp only [N_base] at h1 h2;split_ifs at h1 h2 with k1 k2
     . exact absurd ((ms_.mp h1).trans (ms_.mp h2).symm) hne
     . exact absurd ((ms_.mp h1).trans (ms_.mp h2).symm) hne
     . exact absurd h1 (nme e₁)
   . intro c e he;dsimp only [N_base] at he;split_ifs at he with h1 h2
     . rw [ms_.mp he]
       have hsd:=mdp (mep (hf1mem ⟨c,h1⟩)).2;have hvnot:=hnotS c (mfp h1).1 v₁ (mfp h1).2
       exact dlp fun x hx hxS=>by
        rcases mi_.mp hx with rfl|hx';exact hvnot hxS;exact hsd.2 (ms_.mp hx'▸hxS)
     . rw [ms_.mp he]
       have hsd:=mdp (mep (hf2mem ⟨c,h2⟩)).2;have hvnot:=hnotS c (mfp h2).1 v₂ (mfp h2).2
       exact dlp fun x hx hxS=>by
        rcases mi_.mp hx with rfl|hx';exact hvnot hxS;exact hsd.2 (ms_.mp hx'▸hxS)
     . exact absurd he (nme e)
   . intro c₁ c₂ hne;refine dlp fun e h1 h2=>?_
     dsimp only [N_base] at h1 h2
     split_ifs at h1 with k1 l1<;>split_ifs at h2 with k2 l2
     . have heq:=(ms_.mp h1).symm.trans (ms_.mp h2)
       have hne1:=(edge_of_N2 L hlin (mdp (mep (hf1mem ⟨c₁,k1⟩)).2).1).2.2;have hm:f1 ⟨c₁,k1⟩∈({v₁,f1 ⟨c₂,k2⟩}:B13):=heq▸miom (mss _)
       rcases mi_.mp hm with h|h;exact hne1 h;exact hne (congrArg Subtype.val (hf1inj (ms_.mp h)))
     . have heq:=(ms_.mp h1).symm.trans (ms_.mp h2)
       have hm:v₂∈({v₁,f1 ⟨c₁,k1⟩}:B13):=heq.symm▸mis_ _ _
       rcases mi_.mp hm with h|h;exact hv12 h.symm
       exact (mep (hf1mem ⟨c₁,k1⟩)).1 (ms_.mp h).symm
     . exact absurd h2 (nme _)
     . have heq:=(ms_.mp h1).symm.trans (ms_.mp h2)
       have hm:v₁∈({v₂,f2 ⟨c₁,l1⟩}:B13):=heq.symm▸mis_ _ _
       rcases mi_.mp hm with h|h;exact hv12 h
       exact (mep (hf2mem ⟨c₁,l1⟩)).1 (ms_.mp h).symm
     . have heq:=(ms_.mp h1).symm.trans (ms_.mp h2)
       have hne2:=(edge_of_N2 L hlin (mdp (mep (hf2mem ⟨c₁,l1⟩)).2).1).2.2;have hm:f2 ⟨c₁,l1⟩∈({v₂,f2 ⟨c₂,l2⟩}:B13):=heq▸miom (mss _)
       rcases mi_.mp hm with h|h;exact hne2 h;exact hne (congrArg Subtype.val (hf2inj (ms_.mp h)))
     . exact absurd h2 (nme _)
     . exact absurd h1 (nme _)
     . exact absurd h1 (nme _)
     . exact absurd h1 (nme _)
   . intro c hcR
     have h1:c∉R1:=fun h=>hcR (mfp h).1;have h2:c∉R2:=fun h=>hcR (mfp h).1
     simp [N_base,h1,h2]
   . intro c hcR v hvA
     rcases mi_.mp (hsub c hcR hvA) with rfl|hv2'
     . have h1:c∈R1:=mfr ⟨hcR,hvA⟩
       exact ⟨{v,f1 ⟨c,h1⟩},by simp [N_base,h1],mis_ _ _⟩
     . rw [ms_.mp hv2'] at hvA ⊢
       have h2:c∈R2:=mfr ⟨hcR,hvA⟩;have h1:c∉R1:=fun h=>hdisj12 c h h2
       exact ⟨{v₂,f2 ⟨c,h2⟩},by simp [N_base,h1,h2],mis_ _ _⟩
 ·
  have hv2_not_N2:v₂∉N2 v₁:=fun h=>hedge (edge_of_N2 L hlin h).1
  have hv1_not_N2:v₁∉N2 v₂:=fun h=>by
   have hL:=(edge_of_N2 L hlin h).1;rw [pair_comm] at hL;exact hedge hL
  let X1:↑R1->Finset (Fin 13):=fun c=>N2 v₁ \ S c.1
  have hhall1:∀ T:Finset ↑R1,T.card<=(T.biUnion X1).card:=by
   intro T
   by_cases h0:T.card=0;· omega
   by_cases h1:T.card=1
   . obtain ⟨c,rfl⟩:=ce1_.mp h1;rw [singleton_biUnion,csg]
     have:=hav_N2 c.1 (mfp c.2).1 v₁ (mfp c.2).2;change 1<=(N2 v₁ \ S c.1).card;omega
   . have hge2:2<=T.card:=by omega
     obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
     obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2card
     have hc1T:=hs2sub (hs2eq▸mis_ _ _);have hc2T:=hs2sub (hs2eq▸miom (mss _));have hTle:T.card<=R1.card:=(clc (suniv T)).trans (by simp)
     have hu_ge:=hpair v₁ (mis_ v₁ {v₂}) c₁.1 (mfp c₁.2).1
      c₂.1 (mfp c₂.2).1 (fun h=>hne (Subtype.ext h))
      (mfp c₁.2).2 (mfp c₂.2).2
     have hsubU:X1 c₁∪X1 c₂⊆T.biUnion X1 :=
      usub (subset_biUnion_of_mem X1 hc1T) (subset_biUnion_of_mem X1 hc2T)
     have hle:((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)).card<=(T.biUnion X1).card:=clc hsubU
     change R1.card+2<=((N2 v₁ \ S c₁.1)∪(N2 v₁ \ S c₂.1)).card at hu_ge;omega
  obtain ⟨f1,hf1inj,hf1mem⟩:=(all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
  let Y2:↑R2->Finset (Fin 13):=fun c =>
   if h : c.1∈R1 then (N2 v₂ \ S c.1).erase (f1 ⟨c.1,h⟩) else N2 v₂ \ S c.1
  have hhall2:∀ T:Finset ↑R2,T.card<=(T.biUnion Y2).card:=by
   intro T
   by_cases h0:T.card=0;· omega
   by_cases h1:T.card=1
   . obtain ⟨c,rfl⟩:=ce1_.mp h1;rw [singleton_biUnion,csg]
     have h2:=hav_N2 c.1 (mfp c.2).1 v₂ (mfp c.2).2;dsimp only [Y2];split_ifs with hc1
     . have:=card_le_card_erase_add_one (N2 v₂ \ S c.1) (f1 ⟨c.1,hc1⟩);omega
     . omega
   . have hge2:2<=T.card:=by omega
     obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
     obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2card
     have hc1T:=hs2sub (hs2eq▸mis_ _ _);have hc2T:=hs2sub (hs2eq▸miom (mss _));have hTle:T.card<=R2.card:=(clc (suniv T)).trans (by simp)
     have hu_ge:=hpair v₂ (miom (mss v₂)) c₁.1 (mfp c₁.2).1
      c₂.1 (mfp c₂.2).1 (fun h=>hne (Subtype.ext h))
      (mfp c₁.2).2 (mfp c₂.2).2
     let bad:B13 :=
      (if h : c₁.1∈R1 then {f1 ⟨c₁.1,h⟩} else ∅) ∪
      (if h : c₂.1∈R1 then {f1 ⟨c₂.1,h⟩} else ∅)
     have hbad_le:bad.card<=2:=by
      have h1b : (if h : c₁.1∈R1 then ({f1 ⟨c₁.1,h⟩} : B13) else ∅).card<=1:=by split_ifs<;>simp
      have h2b : (if h : c₂.1∈R1 then ({f1 ⟨c₂.1,h⟩} : B13) else ∅).card<=1:=by split_ifs<;>simp
      have:=cule (if h : c₁.1∈R1 then ({f1 ⟨c₁.1,h⟩} : B13) else ∅)
       (if h : c₂.1∈R1 then ({f1 ⟨c₂.1,h⟩} : B13) else ∅)
      dsimp only [bad];omega
     have hsubU:((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) \ bad⊆T.biUnion Y2:=fun u hu=>by
      obtain ⟨huU,hunot⟩:=mdp hu
      rcases mn_.mp huU with h|h
      . refine mbu_.mpr ⟨c₁,hc1T,?_⟩;dsimp only [Y2];split_ifs with hc1
        . exact mer ⟨fun hf=>hunot (mem_union_left _ (by simp [hc1,hf])),h⟩
        . exact h
      . refine mbu_.mpr ⟨c₂,hc2T,?_⟩;dsimp only [Y2];split_ifs with hc2
        . exact mer ⟨fun hf=>hunot (mem_union_right _ (by simp [hc2,hf])),h⟩
        . exact h
     have hsdiff:=csaci ((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) bad;have hinter:=clc (inter_subset_right (s₁:=(N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)) (s₂:=bad));have hle:=clc hsubU;change R2.card+2<=((N2 v₂ \ S c₁.1)∪(N2 v₂ \ S c₂.1)).card at hu_ge;omega
  obtain ⟨f2,hf2inj,hf2mem⟩:=(all_card_le_biUnion_card_iff_exists_injective Y2).mp hhall2
  let E1 : Fin k->Finset B13:=fun c=>if h : c∈R1 then {({v₁,f1 ⟨c,h⟩} : B13)} else ∅
  let E2 : Fin k->Finset B13:=fun c=>if h : c∈R2 then {({v₂,f2 ⟨c,h⟩} : B13)} else ∅
  let N_base:Fin k->Finset B13:=fun c=>E1 c∪E2 c
  have hf1_p:∀ (c:↑R1),f1 c≠v₂/\f1 c≠v₁/\({v₁,f1 c}:B13)∈L ∧
   ({v₁,f1 c}:B13).card=2/\Disjoint ({v₁,f1 c}:B13) (S c.1):=by
   intro c
   have hsd:=mdp (hf1mem c);have hne2:f1 c≠v₂:=fun h=>hv2_not_N2 (h▸hsd.1)
   obtain ⟨hL,h2,hne1⟩:=edge_of_N2 L hlin hsd.1
   have hv1not:=hnotS c.1 (mfp c.2).1 v₁ (mfp c.2).2
   refine ⟨hne2,hne1,hL,h2,dlp fun x hx hxS=>?_⟩
   rcases mi_.mp hx with rfl|hx';exact hv1not hxS;exact hsd.2 (ms_.mp hx'▸hxS)
  have hf2_p:∀ (c:↑R2),f2 c≠v₁/\f2 c≠v₂/\({v₂,f2 c}:B13)∈L ∧
   ({v₂,f2 c}:B13).card=2/\Disjoint ({v₂,f2 c}:B13) (S c.1) ∧
   ∀ (h:c.1∈R1),f2 c≠f1 ⟨c.1,h⟩:=by
   intro c
   have hmem:=hf2mem c;dsimp only [Y2] at hmem
   have hcore:f2 c∈N2 v₂ \ S c.1/\∀ (h:c.1∈R1),f2 c≠f1 ⟨c.1,h⟩:=by
    split_ifs at hmem with hc1
    . exact ⟨(mep hmem).2,fun _=>(mep hmem).1⟩
    . exact ⟨hmem,fun h=>absurd h hc1⟩
   have hsd:=mdp hcore.1;have hne1:f2 c≠v₁:=fun h=>hv1_not_N2 (h▸hsd.1)
   obtain ⟨hL,h2,hne2⟩:=edge_of_N2 L hlin hsd.1
   have hv2not:=hnotS c.1 (mfp c.2).1 v₂ (mfp c.2).2
   refine ⟨hne1,hne2,hL,h2,dlp fun x hx hxS=>?_,hcore.2⟩
   rcases mi_.mp hx with rfl|hx';exact hv2not hxS;exact hsd.2 (ms_.mp hx'▸hxS)
  have hE1_v2:∀ c e,e∈E1 c->v₂∉e:=fun c e he=>by
   dsimp only [E1] at he;split_ifs at he with hc
   . rw [ms_.mp he];intro hm;rcases mi_.mp hm with h|h
     . exact hv12 h.symm
     . exact (hf1_p ⟨c,hc⟩).1 (ms_.mp h).symm
   . exact absurd he (nme e)
  have hE2_v1:∀ c e,e∈E2 c->v₁∉e:=fun c e he=>by
   dsimp only [E2] at he;split_ifs at he with hc
   . rw [ms_.mp he];intro hm;rcases mi_.mp hm with h|h
     . exact hv12 h
     . exact (hf2_p ⟨c,hc⟩).1 (ms_.mp h).symm
   . exact absurd he (nme e)
  refine ⟨N_base,?_,?_,?_,?_,?_,?_⟩
  . intro c e he;rcases mn_.mp he with h1|h2
    . dsimp only [E1] at h1;split_ifs at h1 with hc1
      . rw [ms_.mp h1];exact mfr ⟨(hf1_p ⟨c,hc1⟩).2.2.1,(hf1_p ⟨c,hc1⟩).2.2.2.1⟩
      . exact absurd h1 (nme e)
    . dsimp only [E2] at h2;split_ifs at h2 with hc2
      . rw [ms_.mp h2];exact mfr ⟨(hf2_p ⟨c,hc2⟩).2.2.1,(hf2_p ⟨c,hc2⟩).2.2.2.1⟩
      . exact absurd h2 (nme e)
  . intro c e₁ h1 e₂ h2 hne
    have hpd:∀ (hc1:c∈R1) (hc2:c∈R2),
     Disjoint ({v₁,f1 ⟨c,hc1⟩}:B13) ({v₂,f2 ⟨c,hc2⟩}:B13):=fun hc1 hc2 =>
     dlp fun x hx1 hx2=>by
      rcases mi_.mp hx1 with rfl|hx1'
      . rcases mi_.mp hx2 with h|hx2'
        . exact hv12 h
        . exact (hf2_p ⟨c,hc2⟩).1 (ms_.mp hx2').symm
      . rw [ms_.mp hx1'] at hx2
        rcases mi_.mp hx2 with h|hx2'
        . exact (hf1_p ⟨c,hc1⟩).1 h
        . exact (hf2_p ⟨c,hc2⟩).2.2.2.2.2 hc1 (ms_.mp hx2').symm
    rcases mn_.mp h1 with h1a|h1b<;>rcases mn_.mp h2 with h2a|h2b
    . dsimp only [E1] at h1a h2a;split_ifs at h1a h2a with hc1
      . exact absurd ((ms_.mp h1a).trans (ms_.mp h2a).symm) hne
      . exact absurd h1a (nme _)
    . dsimp only [E1] at h1a;dsimp only [E2] at h2b
      split_ifs at h1a with hc1;swap;exact absurd h1a (nme _)
      split_ifs at h2b with hc2;swap;exact absurd h2b (nme _)
      rw [ms_.mp h1a,ms_.mp h2b];exact hpd hc1 hc2
    . dsimp only [E2] at h1b;dsimp only [E1] at h2a
      split_ifs at h1b with hc2;swap;exact absurd h1b (nme _)
      split_ifs at h2a with hc1;swap;exact absurd h2a (nme _)
      rw [ms_.mp h1b,ms_.mp h2a];exact (hpd hc1 hc2).symm
    . dsimp only [E2] at h1b h2b;split_ifs at h1b h2b with hc2
      . exact absurd ((ms_.mp h1b).trans (ms_.mp h2b).symm) hne
      . exact absurd h1b (nme _)
  . intro c e he;rcases mn_.mp he with h1|h2
    . dsimp only [E1] at h1;split_ifs at h1 with hc1
      . rw [ms_.mp h1];exact (hf1_p ⟨c,hc1⟩).2.2.2.2
      . exact absurd h1 (nme e)
    . dsimp only [E2] at h2;split_ifs at h2 with hc2
      . rw [ms_.mp h2];exact (hf2_p ⟨c,hc2⟩).2.2.2.2.1
      . exact absurd h2 (nme e)
  . intro c₁ c₂ hne;refine dlp fun e h1 h2=>?_
    rcases mn_.mp h1 with h1a|h1b<;>rcases mn_.mp h2 with h2a|h2b
    . dsimp only [E1] at h1a h2a
      split_ifs at h1a with k1;swap;exact absurd h1a (nme _)
      split_ifs at h2a with k2;swap;exact absurd h2a (nme _)
      have heq:=(ms_.mp h1a).symm.trans (ms_.mp h2a);have hm:f1 ⟨c₁,k1⟩∈({v₁,f1 ⟨c₂,k2⟩}:B13):=heq▸miom (mss _)
      rcases mi_.mp hm with h|h;exact (hf1_p ⟨c₁,k1⟩).2.1 h
      exact hne (congrArg Subtype.val (hf1inj (ms_.mp h)))
    . have hv1in:v₁∈e:=by
       dsimp only [E1] at h1a;split_ifs at h1a with k1
       . rw [ms_.mp h1a];exact mis_ _ _
       . exact absurd h1a (nme _)
      exact hE2_v1 c₂ e h2b hv1in
    . have hv2in:v₂∈e:=by
       dsimp only [E2] at h1b;split_ifs at h1b with k1
       . rw [ms_.mp h1b];exact mis_ _ _
       . exact absurd h1b (nme _)
      exact hE1_v2 c₂ e h2a hv2in
    . dsimp only [E2] at h1b h2b
      split_ifs at h1b with k1;swap;exact absurd h1b (nme _)
      split_ifs at h2b with k2;swap;exact absurd h2b (nme _)
      have heq:=(ms_.mp h1b).symm.trans (ms_.mp h2b);have hm:f2 ⟨c₁,k1⟩∈({v₂,f2 ⟨c₂,k2⟩}:B13):=heq▸miom (mss _)
      rcases mi_.mp hm with h|h;exact (hf2_p ⟨c₁,k1⟩).2.1 h
      exact hne (congrArg Subtype.val (hf2inj (ms_.mp h)))
  . intro c hcR
    have h1:c∉R1:=fun h=>hcR (mfp h).1;have h2:c∉R2:=fun h=>hcR (mfp h).1
    simp [N_base,E1,E2,h1,h2]
  . intro c hcR v hvA
    rcases mi_.mp (hsub c hcR hvA) with rfl|hv2'
    . have h1:c∈R1:=mfr ⟨hcR,hvA⟩
      exact ⟨{v,f1 ⟨c,h1⟩},by simp [N_base,E1,h1],mis_ _ _⟩
    . rw [ms_.mp hv2'] at hvA ⊢
      have h2:c∈R2:=mfr ⟨hcR,hvA⟩
      exact ⟨{v₂,f2 ⟨c,h2⟩},by simp [N_base,E2,h2],mis_ _ _⟩
private lemma sum_d2_eq_twice_L2 (L:Finset B13) :
 ∑ v:Fin 13,(L.filter fun e=>e.card=2/\v∈e).card =
  2*(L.filter fun e=>e.card=2).card:=by
 let L2:=L.filter fun e=>e.card=2
 have h1:∑ v:Fin 13,(L.filter fun e=>e.card=2/\v∈e).card =
  ∑ v : Fin 13,∑ e∈L2,if v∈e then 1 else 0:=by
  refine sc_ rfl fun v _=>?_
  rw [sum_boole,Nat.cast_id]
  congr 1;ext e;simp [L2,and_assoc]
 rw [h1,sum_comm]
 calc ∑ e∈L2,∑ v : Fin 13,(if v∈e then 1 else 0)
   = ∑ e∈L2,e.card:=sc_ rfl fun e _=>by rw [sum_boole,Nat.cast_id];congr 1;ext v;simp
  _ = ∑ _e∈L2,2:=sc_ rfl fun e he=>(mfp he).2
  _ = 2*L2.card:=by simp [mul_comm]
private lemma pbs_ (L:Finset B13)
 (hsize:∀ a∈L,2<=a.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (hcov:∀ i j:Fin 13,i≠j->∃ e∈L,i∈e/\j∈e)
 (hb4:∀ b∈L,b.card<=4)
 (hn4:(L.filter fun b=>b.card=4).card=5)
 (S:B13) :
 2*(∑ v∈S,(L.filter fun e=>e.card=2/\v∈e).card) +
  6*(L.filter fun b=>b.card=3).card ≤
  S.card*(S.card - 1)+96:=by
 let L2:=L.filter fun e=>e.card=2
 let L3:=L.filter fun b=>3<=b.card
 let L4:=L.filter fun b=>b.card=4
 let L3_3:=L.filter fun b=>b.card=3
 have hL3_part:L3.card=L4.card+L3_3.card:=by
  have hu:L3=L4∪L3_3:=by
   ext b;simp only [L3,L4,L3_3,mf_,mn_]
   constructor
   . rintro ⟨hbL,hb3⟩;have:=hb4 b hbL;by_cases h4:b.card=4;exact Or.inl ⟨hbL,h4⟩;exact Or.inr ⟨hbL,by omega⟩
   . rintro (⟨hbL,h4⟩|⟨hbL,h3⟩)<;>exact ⟨hbL,by omega⟩
  have hd:Disjoint L4 L3_3:=dlp fun b h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  rw [hu,cuod hd]
 have hL_part:L.card=L3.card+L2.card:=by
  have hu:L=L3∪L2:=by
   ext b;simp only [L3,L2,mf_,mn_]
   constructor
   . intro hbL;have:=hsize b hbL;by_cases h3:3<=b.card;exact Or.inl ⟨hbL,h3⟩;exact Or.inr ⟨hbL,by omega⟩
   . rintro (⟨hbL,_⟩|⟨hbL,_⟩)<;>exact hbL
  have hd:Disjoint L3 L2:=dlp fun b h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  rw [hu,cuod hd]
 have h78:=count_4_3_eq_78 L hsize hlin hcov hb4
 have hL2_card:L2.card+3*L3_3.card=48:=by
  change 3*L4.card+2*L3.card+L.card=78 at h78
  change L4.card=5 at hn4
  omega
 let Q:=Finset.univ \ S
 have hsum_all:(∑ v∈S,(L.filter fun e=>e.card=2/\v∈e).card) +
  (∑ v∈Q,(L.filter fun e=>e.card=2/\v∈e).card)=2*L2.card:=by
  rw [← sum_d2_eq_twice_L2 L]
  have hu:S∪Q=Finset.univ:=by ext v;simp [Q]
  have hd:Disjoint S Q:=disjoint_sdiff_self_right;rw [← sum_union hd,hu]
 have hsum_S:∑ v∈S,(L.filter fun e=>e.card=2/\v∈e).card =
  ∑ e∈L2,(e∩S).card:=by
  have h1:∑ v∈S,(L.filter fun e=>e.card=2/\v∈e).card =
   ∑ v∈S,∑ e∈L2,if v∈e then 1 else 0:=sc_ rfl fun v _=>by
   rw [sum_boole,Nat.cast_id];congr 1;ext e;simp [L2,and_assoc]
  rw [h1,sum_comm]
  refine sc_ rfl fun e _=>?_
  rw [sum_boole,Nat.cast_id];congr 1;ext v;simp [and_comm]
 have hsum_Q:∑ v∈Q,(L.filter fun e=>e.card=2/\v∈e).card =
  ∑ e∈L2,(e∩Q).card:=by
  have h1:∑ v∈Q,(L.filter fun e=>e.card=2/\v∈e).card =
   ∑ v∈Q,∑ e∈L2,if v∈e then 1 else 0:=sc_ rfl fun v _=>by
   rw [sum_boole,Nat.cast_id];congr 1;ext e;simp [L2,and_assoc]
  rw [h1,sum_comm]
  refine sc_ rfl fun e _=>?_
  rw [sum_boole,Nat.cast_id];congr 1;ext v;simp [and_comm]
 have hdiff:∑ e∈L2,(e∩S).card ≤
  (∑ e∈L2,(e∩Q).card)+2*(L2.filter fun e=>e⊆S).card:=by
  have hpt : ∀ e∈L2,(e∩S).card<=(e∩Q).card+(if e⊆S then 2 else 0):=fun e he=>by
   have he2:e.card=2:=(mfp he).2
   have hpart:(e∩S).card+(e∩Q).card=e.card:=by
    have hu:(e∩S)∪(e∩Q)=e:=by ext x;simp only [mn_,mt_,Q,md_,mu_,ta_];tauto
    have hd:Disjoint (e∩S) (e∩Q):=dlp fun x h1 h2=>(mdp (mtp h2).2).2 (mtp h1).2;rw [← cuod hd,hu]
   split_ifs with hsub
   . omega
   . have hlt:(e∩S).card < 2:=by
      by_contra hge
      have heq:e∩S=e:=eoscl inter_subset_left (by omega);exact hsub (heq▸inter_subset_right)
     omega
  have hsum_le:=sls_ hpt;rw [sum_add_distrib] at hsum_le
  have h2 : ∑ e∈L2,(if e⊆S then 2 else 0)=2*(L2.filter fun e=>e⊆S).card:=by
   rw [sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul,mul_comm]
  omega
 have hL2S_le:2*(L2.filter fun e=>e⊆S).card<=S.card*(S.card - 1):=by
  have hsub:L2.filter (fun e=>e⊆S)⊆S.powersetCard 2:=fun e he =>
   mem_powersetCard.mpr ⟨(mfp he).2,(mfp (mfp he).1).2⟩
  have hle:=clc hsub;rw [card_powersetCard,Nat.choose_two_right] at hle;have hdiv:=Nat.mul_div_le (S.card*(S.card - 1)) 2;omega
 change 2*(∑ v∈S,(L.filter fun e=>e.card=2/\v∈e).card)+6*L3_3.card<=S.card*(S.card - 1)+96
 omega
private lemma avail_le_sub_w (L:Finset B13)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (v:Fin 13) (B:B13) (hvB:v∉B) :
 ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e B).card<=12 - B.card:=by
 rw [← cn2a L hlin v B hvB]
 have hsub:((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ B ⊆
  (univ \ B).erase v:=fun u hu=>by
  obtain ⟨huN,huB⟩:=mdp hu
  exact mer ⟨(edge_of_N2 L hlin huN).2.2,mdr ⟨mu_ u,huB⟩⟩
 have hle:=clc hsub;have hv_mem:v∈univ \ B:=mdr ⟨mu_ v,hvB⟩;rw [ceom hv_mem,csos (suniv B),cuniv,fcf] at hle;omega
private lemma biUnion_inter_card_le (L:Finset B13)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (F₁ F₂:Finset B13) (hF1:F₁⊆L) (hF2:F₂⊆L) (hdisj:Disjoint F₁ F₂) :
 (F₁.biUnion id∩F₂.biUnion id).card<=F₁.card*F₂.card:=by
 have hsub:F₁.biUnion id∩F₂.biUnion id⊆(F₁ ×ˢ F₂).biUnion fun p=>p.1∩p.2:=fun u hu=>by
  obtain ⟨h1,h2⟩:=mtp hu
  obtain ⟨A,hA,huA⟩:=mbu_.mp h1
  obtain ⟨B,hB,huB⟩:=mbu_.mp h2
  exact mbu_.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,mtr ⟨huA,huB⟩⟩
 calc (F₁.biUnion id∩F₂.biUnion id).card
   ≤ ((F₁ ×ˢ F₂).biUnion fun p=>p.1∩p.2).card:=clc hsub
  _ ≤ ∑ p∈F₁ ×ˢ F₂,(p.1∩p.2).card:=card_biUnion_le
  _ ≤ ∑ _p∈F₁ ×ˢ F₂,1:=sls_ fun p hp=>by
   obtain ⟨hA,hB⟩:=mem_product.mp hp
   exact hlin p.1 (hF1 hA) p.2 (hF2 hB) (fun h=>disjoint_left.mp hdisj hA (h▸hB))
  _ = F₁.card*F₂.card:=by simp [card_product]
private lemma aupb (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 {k:ℕ} (c3:↑L3->Fin k) (S:Fin k->B13)
 (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (v:Fin 13) (c₁ c₂:Fin k) (hne:c₁≠c₂) :
 (L.filter fun e=>e.card=2/\v∈e).card -
  (L3.attach.filter fun A=>c3 A=c₁).card*(L3.attach.filter fun A=>c3 A=c₂).card ≤
  ((((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ S c₁) ∪
   (((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ S c₂)).card:=by
 let N2v:=(L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v
 let F1:=(L3.attach.filter fun A=>c3 A=c₁).image Subtype.val
 let F2:=(L3.attach.filter fun A=>c3 A=c₂).image Subtype.val
 have hF1L:F1⊆L:=fun b hb=>by
  obtain ⟨A,_,rfl⟩:=mim_.mp hb;exact (ml3f hL3_def A).1
 have hF2L:F2⊆L:=fun b hb=>by
  obtain ⟨A,_,rfl⟩:=mim_.mp hb;exact (ml3f hL3_def A).1
 have hFdisj:Disjoint F1 F2:=dlp fun b h1 h2=>by
  obtain ⟨A₁,hA1,rfl⟩:=mim_.mp h1
  obtain ⟨A₂,hA2,heq⟩:=mim_.mp h2
  have hAeq:A₁=A₂:=Subtype.ext heq.symm;exact hne ((mfp hA1).2.symm.trans (hAeq▸(mfp hA2).2))
 have hS1:S c₁=F1.biUnion id:=by
  rw [hS_def c₁];ext u;simp only [F1,mbu_,mim_,id_eq];exact ⟨fun ⟨A,hA,hu⟩=>⟨A.1,⟨A,hA,rfl⟩,hu⟩,fun ⟨_,⟨A,hA,rfl⟩,hu⟩=>⟨A,hA,hu⟩⟩
 have hS2:S c₂=F2.biUnion id:=by
  rw [hS_def c₂];ext u;simp only [F2,mbu_,mim_,id_eq];exact ⟨fun ⟨A,hA,hu⟩=>⟨A.1,⟨A,hA,rfl⟩,hu⟩,fun ⟨_,⟨A,hA,rfl⟩,hu⟩=>⟨A,hA,hu⟩⟩
 have hF1c:F1.card=(L3.attach.filter fun A=>c3 A=c₁).card :=
  cioi _ Subtype.val_injective
 have hF2c:F2.card=(L3.attach.filter fun A=>c3 A=c₂).card :=
  cioi _ Subtype.val_injective
 have hinter:(S c₁∩S c₂).card<=(L3.attach.filter fun A=>c3 A=c₁).card *
  (L3.attach.filter fun A=>c3 A=c₂).card:=by
  rw [hS1,hS2,← hF1c,← hF2c];exact biUnion_inter_card_le L hlin F1 F2 hF1L hF2L hFdisj
 have hEq:(N2v \ S c₁)∪(N2v \ S c₂)=N2v \ (S c₁∩S c₂):=by
  ext u;simp only [mn_,md_,mt_];tauto
 rw [hEq];have hsd:=csaci N2v (S c₁∩S c₂);have hle:=clc (inter_subset_right (s₁:=N2v) (s₂:=S c₁∩S c₂));have hd2:N2v.card=(L.filter fun e=>e.card=2/\v∈e).card:=card_N2_eq_d2 L hlin v;omega
private lemma sum_update_two {m:ℕ} (f g:Fin m->ℕ) (c₁ c₂:Fin m) (hne:c₁≠c₂)
 (hother:∀ c:Fin m,c≠c₁->c≠c₂->g c=f c) :
 (∑ c:Fin m,g c)+(f c₁+f c₂)=(∑ c:Fin m,f c)+(g c₁+g c₂):=by
 have hc2:c₂∈(Finset.univ:Finset (Fin m)).erase c₁:=mer ⟨hne.symm,mu_ c₂⟩
 have h1:∑ c:Fin m,g c=g c₁+g c₂+∑ c∈(Finset.univ.erase c₁).erase c₂,g c:=by
  rw [← ase_ _ g (mu_ c₁),← ase_ _ g hc2,add_assoc]
 have h2:∑ c:Fin m,f c=f c₁+f c₂+∑ c∈(Finset.univ.erase c₁).erase c₂,f c:=by
  rw [← ase_ _ f (mu_ c₁),← ase_ _ f hc2,add_assoc]
 have hrem:∑ c∈(Finset.univ.erase c₁).erase c₂,g c=∑ c∈(Finset.univ.erase c₁).erase c₂,f c :=
  sc_ rfl fun c hc=>hother c (mep (mome hc)).1 (mep hc).1
 omega
set_option maxHeartbeats 600000 in
private lemma sgw2 (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hb4:∀ b∈L,b.card<=4)
 (hn4:(L.filter fun b=>b.card=4).card=5)
 (hL3_lo:10<=(L.filter fun b=>3<=b.card).card)
 (hL3_hi:(L.filter fun b=>3<=b.card).card<=11)
 (hno3:¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
  b₁.card=4/\b₂.card=4/\b₃.card=4 ∧
  Disjoint b₁ b₂/\Disjoint b₁ b₃/\Disjoint b₂ b₃)
 (c0:↑L3->Fin 6)
 (hc0:∀ A B:↑L3,A≠B->(A.1∩B.1).Nonempty->c0 A≠c0 B)
 (hc0min_in:∀ col:↑L3->Fin 6,
  (∀ A B:↑L3,A≠B->(A.1∩B.1).Nonempty->col A≠col B) →
  ∑ c:Fin 6,((L3.attach.filter fun A=>c0 A=c).biUnion fun A=>A.1).card ^ 2 ≤
  ∑ c:Fin 6,((L3.attach.filter fun A=>col A=c).biUnion fun A=>A.1).card ^ 2) :
 let n3:=(L.filter fun b=>b.card=3).card
 ∃ c3:↑L3->Fin 6,
  let S:=fun c:Fin 6=>(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1
  let a:=fun c:Fin 6=>(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card
  let b:=fun c:Fin 6=>(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card
  let w:=fun c:Fin 6=>(S c).card
  (∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B) ∧
  (∀ i j:Fin 6,i<=j->w j<=w i) ∧
  (∀ c,w c=4*a c+3*b c) ∧
  (∀ c,a c<=2) ∧
  (∑ c:Fin 6,a c=5) ∧
  (∑ c:Fin 6,b c=n3) ∧
  (5<=n3/\n3<=6) ∧
  (∀ c,3<=w c) ∧
  (∀ c,w c<=13) ∧
  (∀ (c₁ c₂:Fin 6) (A:↑L3),c3 A=c₁->w c₂+A.1.card < w c₁->(A.1∩S c₂).Nonempty) ∧
  (∀ c,w c<=4->(L3.attach.filter fun A=>c3 A=c).card=1) ∧
  (∀ cL cH:Fin 6,w cL=3->a cH+b cH<=3) ∧
  ((univ.filter fun c:Fin 6=>w c<=4).card =
   (univ.filter fun c:Fin 6=>((L3.attach.filter fun A=>c0 A=c).biUnion fun A=>A.1).card<=4).card) ∧
  (∀ c0_i:Fin 6,∃ c:Fin 6,w c=((L3.attach.filter fun A=>c0 A=c0_i).biUnion fun A=>A.1).card) ∧
  (∀ c:Fin 6,∃ c0_i:Fin 6,w c=((L3.attach.filter fun A=>c0 A=c0_i).biUnion fun A=>A.1).card):=by
 intro n3
 subst hL3_def
 let L3:=L.filter fun b=>3<=b.card
 have hn3_eq:L3.card=5+n3:=by
  let L4:=L.filter fun b=>b.card=4
  let L3_3:=L.filter fun b=>b.card=3
  have hu:L3=L4∪L3_3:=by
   ext x;simp only [L3,L4,L3_3,mf_,mn_]
   constructor
   . rintro ⟨hxL,hx3⟩;have:=hb4 x hxL;by_cases h4:x.card=4;exact Or.inl ⟨hxL,h4⟩;exact Or.inr ⟨hxL,by omega⟩
   . rintro (⟨hxL,h4⟩|⟨hxL,h3⟩)<;>exact ⟨hxL,by omega⟩
  have hd:Disjoint L4 L3_3:=dlp fun x h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  rw [hu,cuod hd];change L4.card+n3=5+n3;change L4.card=5 at hn4;omega
 have hn3_rng:5<=n3/\n3<=6:=by
  change 10<=L3.card at hL3_lo;change L3.card<=11 at hL3_hi;omega
 let Sfn:(↑L3->Fin 6)->Fin 6->B13:=fun col c =>
  (L3.attach.filter fun A=>col A=c).biUnion fun A=>A.1
 let Valid:Finset (↑L3->Fin 6) :=
  univ.filter fun col=>∀ A B:↑L3,A≠B->(A.1∩B.1).Nonempty->col A≠col B
 have hc0min:∀ col∈Valid,∑ c:Fin 6,(Sfn c0 c).card ^ 2<=∑ c:Fin 6,(Sfn col c).card ^ 2 :=
  fun col hcol=>hc0min_in col (mfp hcol).2
 obtain ⟨perm,hperm⟩:=emp_ 6 (fun c=>13 - (Sfn c0 c).card)
 let c3:↑L3->Fin 6:=fun A=>perm.symm (c0 A)
 have hc3:∀ A B:↑L3,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B:=fun A B hAB hi h =>
  hc0 A B hAB hi (perm.symm.injective h)
 have hSfn_eq:∀ c:Fin 6,Sfn c3 c=Sfn c0 (perm c):=fun c=>by
  simp only [Sfn,c3];congr 1;ext A;simp [Equiv.symm_apply_eq]
 have hc3min:∀ col∈Valid,∑ c:Fin 6,(Sfn c3 c).card ^ 2<=∑ c:Fin 6,(Sfn col c).card ^ 2:=by
  intro col hcol
  have hsum_eq:∑ c:Fin 6,(Sfn c3 c).card ^ 2=∑ c:Fin 6,(Sfn c0 c).card ^ 2:=by
   calc ∑ c:Fin 6,(Sfn c3 c).card ^ 2=∑ c:Fin 6,(Sfn c0 (perm c)).card ^ 2 :=
     sc_ rfl fun c _=>by rw [hSfn_eq c]
    _ = ∑ c:Fin 6,(Sfn c0 c).card ^ 2:=Equiv.sum_comp perm (fun c=>(Sfn c0 c).card ^ 2)
  rw [hsum_eq];exact hc0min col hcol
 let S:=Sfn c3
 let a:Fin 6->ℕ:=fun c=>(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card
 let b:Fin 6->ℕ:=fun c=>(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card
 let w:Fin 6->ℕ:=fun c=>(S c).card
 have hw_le13:∀ c:Fin 6,w c<=13:=fun c =>
  (clc (suniv _)).trans (by rw [cuniv,fcf])
 have hw_mono:∀ i j:Fin 6,i<=j->w j<=w i:=fun i j hij=>by
  have h1:=hperm i j hij;have hi:(Sfn c0 (perm i)).card<=13:=(clc (suniv _)).trans (by simp);have hj:(Sfn c0 (perm j)).card<=13:=(clc (suniv _)).trans (by simp)
  change (Sfn c3 j).card<=(Sfn c3 i).card
  rw [hSfn_eq i,hSfn_eq j];omega
 have hpw_disj:∀ (col:↑L3->Fin 6),(∀ A B:↑L3,A≠B->(A.1∩B.1).Nonempty->col A≠col B) →
  ∀ c:Fin 6,(Sfn col c).card=∑ A∈L3.attach.filter (fun A=>col A=c),A.1.card:=by
  intro col hcol c
  refine card_biUnion fun A hA B hB hne=>?_
  by_contra hnd;rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨u,huA,huB⟩:=hnd
  exact hcol A B hne ⟨u,mtr ⟨huA,huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
 have hw_eq:∀ c:Fin 6,w c=4*a c+3*b c:=by
  intro c
  change (Sfn c3 c).card=4*a c+3*b c
  rw [hpw_disj c3 hc3 c]
  let Fc:=L3.attach.filter fun A=>c3 A=c
  let F4:=L3.attach.filter fun A=>c3 A=c/\A.1.card=4
  let F3:=L3.attach.filter fun A=>c3 A=c/\A.1.card=3
  have hu:Fc=F4∪F3:=by
   ext A;simp only [Fc,F4,F3,mf_,mn_,mat_,ta_]
   have hA3:3<=A.1.card:=(mfp A.2).2;have hA4:A.1.card<=4:=hb4 A.1 (mfp A.2).1
   constructor
   . intro hc;by_cases h4:A.1.card=4;exact Or.inl ⟨hc,h4⟩;exact Or.inr ⟨hc,by omega⟩
   . rintro (⟨hc,_⟩|⟨hc,_⟩)<;>exact hc
  have hd:Disjoint F4 F3:=dlp fun A h1 h2=>by
   have:=(mfp h1).2.2;have:=(mfp h2).2.2;omega
  change ∑ A∈Fc,A.1.card=4*F4.card+3*F3.card
  rw [hu,sum_union hd]
  have h4:∑ A∈F4,A.1.card=4*F4.card:=by
   calc ∑ A∈F4,A.1.card=∑ _A∈F4,4:=sc_ rfl fun A hA=>(mfp hA).2.2
    _ = 4*F4.card:=by simp [mul_comm]
  have h3:∑ A∈F3,A.1.card=3*F3.card:=by
   calc ∑ A∈F3,A.1.card=∑ _A∈F3,3:=sc_ rfl fun A hA=>(mfp hA).2.2
    _ = 3*F3.card:=by simp [mul_comm]
  omega
 have ha_le2:∀ c:Fin 6,a c<=2:=by
  intro c;by_contra hgt
  have hge3:3<=(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card:=by
   change ¬ (L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card<=2 at hgt;omega
  obtain ⟨s3,hs3sub,hs3card⟩:=exists_subset_card_eq hge3
  obtain ⟨A₁,A₂,A₃,h12,h13,h23,hs3eq⟩:=card_eq_three.mp hs3card
  have hm1:=hs3sub (hs3eq▸mis_ _ _);have hm2:=hs3sub (hs3eq▸miom (mis_ _ _));have hm3:=hs3sub (hs3eq▸miom (miom (mss _)))
  have hdisj:∀ X Y:↑L3,X≠Y->c3 X=c->c3 Y=c->Disjoint X.1 Y.1:=fun X Y hne hX hY=>by
   by_contra hnd;rw [Finset.not_disjoint_iff] at hnd
   obtain ⟨u,huX,huY⟩:=hnd;exact hc3 X Y hne ⟨u,mtr ⟨huX,huY⟩⟩ (hX.trans hY.symm)
  exact hno3 ⟨A₁.1,(mfp A₁.2).1,A₂.1,(mfp A₂.2).1,A₃.1,(mfp A₃.2).1,
   (mfp hm1).2.2,(mfp hm2).2.2,(mfp hm3).2.2,
   hdisj A₁ A₂ h12 (mfp hm1).2.1 (mfp hm2).2.1,
   hdisj A₁ A₃ h13 (mfp hm1).2.1 (mfp hm3).2.1,
   hdisj A₂ A₃ h23 (mfp hm2).2.1 (mfp hm3).2.1⟩
 have hsum_a:∑ c:Fin 6,a c=5:=by
  have h1:∑ c:Fin 6,a c=(L3.attach.filter fun A=>A.1.card=4).card:=by
   rw [← card_biUnion (by intro c₁ _ c₂ _ hne;exact dlp fun A h1 h2=>hne ((mfp h1).2.1.symm.trans (mfp h2).2.1))]
   congr 1;ext A;simp only [mbu_,mu_,ta_,mf_,mat_]
   exact ⟨fun ⟨_,_,h4⟩=>h4,fun h4=>⟨c3 A,rfl,h4⟩⟩
  rw [h1]
  have h2:(L3.attach.filter fun A=>A.1.card=4).card=(L.filter fun x=>x.card=4).card :=
   card_bij (fun A _=>A.1)
    (fun A hA=>mfr ⟨(mfp A.2).1,(mfp hA).2⟩)
    (fun _ _ _ _ h=>Subtype.ext h)
    (fun x hx=>⟨⟨x,mfr ⟨(mfp hx).1,by have:=(mfp hx).2;omega⟩⟩,
     mfr ⟨mat_ _ _,(mfp hx).2⟩,rfl⟩)
  rw [h2,hn4]
 have hsum_b:∑ c:Fin 6,b c=n3:=by
  have h1:∑ c:Fin 6,b c=(L3.attach.filter fun A=>A.1.card=3).card:=by
   rw [← card_biUnion (by intro c₁ _ c₂ _ hne;exact dlp fun A h1 h2=>hne ((mfp h1).2.1.symm.trans (mfp h2).2.1))]
   congr 1;ext A;simp only [mbu_,mu_,ta_,mf_,mat_]
   exact ⟨fun ⟨_,_,h3⟩=>h3,fun h3=>⟨c3 A,rfl,h3⟩⟩
  rw [h1]
  exact card_bij (fun A _=>A.1)
   (fun A hA=>mfr ⟨(mfp A.2).1,(mfp hA).2⟩)
   (fun _ _ _ _ h=>Subtype.ext h)
   (fun x hx=>⟨⟨x,mfr ⟨(mfp hx).1,by have:=(mfp hx).2;omega⟩⟩,
    mfr ⟨mat_ _ _,(mfp hx).2⟩,rfl⟩)
 have hw2_inter:∀ (c₁ c₂:Fin 6) (A:↑L3),c3 A=c₁->w c₂+A.1.card < w c₁->(A.1∩S c₂).Nonempty:=by
  intro c₁ c₂ A hcA hlt
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have hdisjA:Disjoint A.1 (S c₂):=disjoint_iff_inter_eq_empty.mpr hemp
  have hne12:c₁≠c₂:=fun h=>by subst h;omega
  let c3' : ↑L3->Fin 6:=fun X=>if X=A then c₂ else c3 X
  have hc3':∀ X Y:↑L3,X≠Y->(X.1∩Y.1).Nonempty->c3' X≠c3' Y:=by
   intro X Y hXY hXYi
   dsimp only [c3'];split_ifs with hX hY hY
   . exact absurd (hX.trans hY.symm) hXY
   . subst hX;intro hcY;obtain ⟨u,hu⟩:=hXYi
     have huS2:u∈S c₂:=mbu_.mpr ⟨Y,mfr ⟨mat_ _ _,hcY.symm⟩,(mtp hu).2⟩;exact disjoint_left.mp hdisjA (mtp hu).1 huS2
   . subst hY;intro hcX;obtain ⟨u,hu⟩:=hXYi
     have huS2:u∈S c₂:=mbu_.mpr ⟨X,mfr ⟨mat_ _ _,hcX⟩,(mtp hu).1⟩;exact disjoint_left.mp hdisjA (mtp hu).2 huS2
   . exact hc3 X Y hXY hXYi
  have hc3'V:c3'∈Valid:=mfr ⟨mu_ c3',hc3'⟩;have hmin_ineq:=hc3min c3' hc3'V
  have hS1':(Sfn c3' c₁).card+A.1.card=w c₁:=by
   rw [hpw_disj c3' hc3' c₁];change (∑ X∈L3.attach.filter fun X=>c3' X=c₁,X.1.card)+A.1.card=(Sfn c3 c₁).card;rw [hpw_disj c3 hc3 c₁]
   have hfilt:L3.attach.filter (fun X=>c3' X=c₁)=(L3.attach.filter fun X=>c3 X=c₁).erase A:=by
    ext X;simp only [c3',mf_,me_,mat_,ta_]
    by_cases hXA:X=A
    . subst hXA;simp [hne12.symm]
    . simp [hXA]
   rw [hfilt,add_comm];exact ase_ _ (fun X:↑L3=>X.1.card) (mfr ⟨mat_ _ _,hcA⟩)
  have hS2':(Sfn c3' c₂).card=w c₂+A.1.card:=by
   rw [hpw_disj c3' hc3' c₂];change ∑ X∈L3.attach.filter fun X=>c3' X=c₂,X.1.card=(Sfn c3 c₂).card+A.1.card;rw [hpw_disj c3 hc3 c₂]
   have hfilt:L3.attach.filter (fun X=>c3' X=c₂)=insert A (L3.attach.filter fun X=>c3 X=c₂):=by
    ext X;simp only [c3',mf_,mi_,mat_,ta_]
    by_cases hXA:X=A;· subst hXA;simp
    . simp [hXA]
   have hAnot:A∉L3.attach.filter fun X=>c3 X=c₂:=fun h=>hne12 (hcA.symm.trans (mfp h).2);rw [hfilt,sum_insert hAnot,add_comm]
  have hSother:∀ c:Fin 6,c≠c₁->c≠c₂->(Sfn c3' c).card ^ 2=(Sfn c3 c).card ^ 2:=fun c h1 h2=>by
   congr 2;ext u;simp only [Sfn,c3',mbu_,mf_,mat_,ta_]
   constructor
   . rintro ⟨X,hcX,hu⟩;split_ifs at hcX with hXA
     . exact absurd hcX.symm h2
     . exact ⟨X,hcX,hu⟩
   . rintro ⟨X,hcX,hu⟩;refine ⟨X,?_,hu⟩
     have hXA:X≠A:=fun h=>h1 (hcX.symm.trans (h▸hcA))
     simp [hXA,hcX]
  have hupd:=sum_update_two (fun c=>(Sfn c3 c).card ^ 2) (fun c=>(Sfn c3' c).card ^ 2) c₁ c₂ hne12 hSother
  have hA_pos:0 < A.1.card:=by have:=(mfp A.2).2;omega
  have hsq:(Sfn c3' c₁).card ^ 2+(Sfn c3' c₂).card ^ 2 < w c₁ ^ 2+w c₂ ^ 2:=by nlinarith
  change ∑ c:Fin 6,(Sfn c3 c).card ^ 2<=∑ c:Fin 6,(Sfn c3' c).card ^ 2 at hmin_ineq
  change (∑ c:Fin 6,(Sfn c3' c).card ^ 2)+(w c₁ ^ 2+w c₂ ^ 2) =
   (∑ c:Fin 6,(Sfn c3 c).card ^ 2)+((Sfn c3' c₁).card ^ 2+(Sfn c3' c₂).card ^ 2) at hupd
  omega
 have hw_ge3:∀ c:Fin 6,3<=w c:=by
  intro c;by_contra hlt
  have hw0:w c=0:=by
   have h1:=hw_eq c;change ¬ 3<=w c at hlt
   have ha0:a c=0:=by omega
   have hb0:b c=0:=by omega
   omega
  have hex_ge2:∃ c₁:Fin 6,2<=a c₁+b c₁:=by
   by_contra hall;push Not at hall
   have hle:∑ x:Fin 6,(a x+b x)<=6 :=
    (sls_ fun x _=>show a x+b x<=1 by have:=hall x;omega).trans (by simp)
   rw [sum_add_distrib,hsum_a,hsum_b] at hle;omega
  obtain ⟨c₁,hge2⟩:=hex_ge2
  have hFc1:2<=(L3.attach.filter fun A=>c3 A=c₁).card:=by
   have h1:=hw_eq c₁;have h2:=hpw_disj c3 hc3 c₁
   have h3:(Sfn c3 c₁).card<=4*(L3.attach.filter fun A=>c3 A=c₁).card:=by
    rw [h2];exact (sls_ fun A _=>hb4 A.1 (mfp A.2).1).trans (by simp [mul_comm])
   change w c₁<=_ at h3;omega
  obtain ⟨A,hAf⟩:=cpp (show 0 < (L3.attach.filter fun A=>c3 A=c₁).card by omega)
  have hA_le4:A.1.card<=4:=hb4 A.1 (mfp A.2).1
  have hw1_gt:w c+A.1.card < w c₁:=by have:=hw_eq c₁;omega
  obtain ⟨u,hu⟩:=hw2_inter c₁ c A (mfp hAf).2 hw1_gt
  have hpos:0 < w c:=cpr_ ⟨u,(mtp hu).2⟩;omega
 have hlight_one:∀ c:Fin 6,w c<=4->(L3.attach.filter fun A=>c3 A=c).card=1:=by
  intro c hle
  have hpos:1<=(L3.attach.filter fun A=>c3 A=c).card:=by
   by_contra h0;push Not at h0
   have hemp:L3.attach.filter (fun A=>c3 A=c)=∅:=card_eq_zero.mp (by omega)
   have hw0:w c=0:=by change (Sfn c3 c).card=0;simp [Sfn,hemp]
   have:=hw_ge3 c;omega
  have hle1:(L3.attach.filter fun A=>c3 A=c).card<=1:=by
   have h1:=hpw_disj c3 hc3 c
   have h2:3*(L3.attach.filter fun A=>c3 A=c).card<=w c:=by
    change _<=(Sfn c3 c).card;rw [h1]
    exact (by simp [mul_comm]:3*(L3.attach.filter fun A=>c3 A=c).card=∑ _A∈L3.attach.filter fun A=>c3 A=c,3).trans_le
     (sls_ fun A _=>(mfp A.2).2)
   omega
  omega
 have hm_le3_of_w3:∀ cL cH:Fin 6,w cL=3->a cH+b cH<=3:=by
  intro cL cH hwL;by_contra hgt
  have hge4:4<=a cH+b cH:=by omega
  have hwH:12<=w cH:=by have:=hw_eq cH;have:=ha_le2 cH;omega
  let FH:=L3.attach.filter fun A=>c3 A=cH
  have hFH_card:FH.card=a cH+b cH:=by
   let F4:=L3.attach.filter fun A=>c3 A=cH/\A.1.card=4
   let F3:=L3.attach.filter fun A=>c3 A=cH/\A.1.card=3
   have hu:FH=F4∪F3:=by
    ext A;simp only [FH,F4,F3,mf_,mn_,mat_,ta_]
    have hA3:=(mfp A.2).2;have hA4:=hb4 A.1 (mfp A.2).1
    constructor
    . intro hc;by_cases h4:A.1.card=4;exact Or.inl ⟨hc,h4⟩;exact Or.inr ⟨hc,by omega⟩
    . rintro (⟨hc,_⟩|⟨hc,_⟩)<;>exact hc
   have hd:Disjoint F4 F3:=dlp fun A h1 h2=>by
    have:=(mfp h1).2.2;have:=(mfp h2).2.2;omega
   rw [hu,cuod hd]
  have hmeet:∀ A∈FH,(A.1∩S cL).Nonempty:=fun A hA =>
   hw2_inter cH cL A (mfp hA).2 (by have:=hb4 A.1 (mfp A.2).1;omega)
  have hpw:(FH:Set ↑L3).PairwiseDisjoint (fun A=>A.1∩S cL):=fun A hA B hB hne=>by
   have hdisj:Disjoint A.1 B.1:=by
    by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨u,huA,huB⟩:=hnd
    exact hc3 A B hne ⟨u,mtr ⟨huA,huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
   exact hdisj.mono inter_subset_left inter_subset_left
  have hle:FH.card<=(S cL).card:=by
   calc FH.card=∑ _A∈FH,1:=by simp
    _ ≤ ∑ A∈FH,(A.1∩S cL).card:=sls_ fun A hA=>cpr_ (hmeet A hA)
    _ = (FH.biUnion fun A=>A.1∩S cL).card:=(card_biUnion hpw).symm
    _ ≤ (S cL).card:=clc (biUnion_subset.mpr fun _ _=>inter_subset_right)
  change _<=w cL at hle;omega
 have hLcard_eq:(univ.filter fun c:Fin 6=>w c<=4).card =
  (univ.filter fun c:Fin 6=>(Sfn c0 c).card<=4).card:=by
  have himg:(univ.filter fun c:Fin 6=>w c<=4).image perm=univ.filter fun c:Fin 6=>(Sfn c0 c).card<=4:=by
   ext c;simp only [mim_,mf_,mu_,ta_]
   constructor
   . rintro ⟨x,hx,rfl⟩;change (Sfn c3 x).card<=4 at hx;rwa [← hSfn_eq x]
   . intro hc;refine ⟨perm.symm c,?_,perm.apply_symm_apply c⟩
     change (Sfn c3 (perm.symm c)).card<=4;rw [hSfn_eq,perm.apply_symm_apply];exact hc
  rw [← himg,cioi _ perm.injective]
 have hw_from_c0:∀ c0_i:Fin 6,∃ c:Fin 6,w c=(Sfn c0 c0_i).card:=fun c0_i =>
  ⟨perm.symm c0_i,by change (Sfn c3 (perm.symm c0_i)).card=_;rw [hSfn_eq,perm.apply_symm_apply]⟩
 have hw_to_c0:∀ c:Fin 6,∃ c0_i:Fin 6,w c=(Sfn c0 c0_i).card:=fun c =>
  ⟨perm c,by change (Sfn c3 c).card=_;rw [hSfn_eq]⟩
 exact ⟨c3,hc3,hw_mono,hw_eq,ha_le2,hsum_a,hsum_b,hn3_rng,hw_ge3,hw_le13,hw2_inter,hlight_one,hm_le3_of_w3,hLcard_eq,hw_from_c0,hw_to_c0⟩
private lemma w2cv (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hb4:∀ b∈L,b.card<=4)
 {k:ℕ} (c3:↑L3->Fin k)
 (hc3:∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B)
 (S:Fin k->B13)
 (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (hw2_inter:∀ (c₁ c₂:Fin k) (A:↑L3),c3 A=c₁->(S c₂).card+A.1.card < (S c₁).card->(A.1∩S c₂).Nonempty)
 {cL cH:Fin k}
 (hcard_le:(S cL).card<=(L3.attach.filter fun A=>c3 A=cH).card)
 (hgap:(S cL).card+4 < (S cH).card) :
 S cL⊆S cH:=by
 let FH:=L3.attach.filter fun A=>c3 A=cH
 have hpw:(FH:Set ↑L3).PairwiseDisjoint (fun A=>A.1∩S cL):=fun A hA B hB hne=>by
  have hdisj:Disjoint A.1 B.1:=by
   by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨u,huA,huB⟩:=hnd
   exact hc3 A B hne ⟨u,mtr ⟨huA,huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
  exact hdisj.mono inter_subset_left inter_subset_left
 have hmeet:∀ A∈FH,(A.1∩S cL).Nonempty:=fun A hA =>
  hw2_inter cH cL A (mfp hA).2 (by have:=hb4 A.1 (ml3f hL3_def A).1;omega)
 have hsub:FH.biUnion (fun A=>A.1∩S cL)⊆S cH∩S cL:=biUnion_subset.mpr fun A hA u hu =>
  mtr ⟨by rw [hS_def cH];exact mbu_.mpr ⟨A,hA,(mtp hu).1⟩,(mtp hu).2⟩
 have hge:(S cL).card<=(S cH∩S cL).card:=by
  calc (S cL).card<=FH.card:=hcard_le
   _ = ∑ _A∈FH,1:=by simp
   _ ≤ ∑ A∈FH,(A.1∩S cL).card:=sls_ fun A hA=>cpr_ (hmeet A hA)
   _ = (FH.biUnion fun A=>A.1∩S cL).card:=(card_biUnion hpw).symm
   _ ≤ (S cH∩S cL).card:=clc hsub
 have heq:S cH∩S cL=S cL:=eoscl inter_subset_right hge;exact heq▸inter_subset_left
private lemma ageb (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (hno3:¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
  b₁.card=4/\b₂.card=4/\b₃.card=4 ∧
  Disjoint b₁ b₂/\Disjoint b₁ b₃/\Disjoint b₂ b₃)
 {k:ℕ} (c3:↑L3->Fin k)
 (hc3:∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B)
 (S:Fin k->B13)
 (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (a b:Fin k->ℕ)
 (ha_def:∀ c,a c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card)
 (hb_def:∀ c,b c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card)
 (hw2_inter:∀ (c₁ c₂:Fin k) (A:↑L3),c3 A=c₁->(S c₂).card+A.1.card < (S c₁).card->(A.1∩S c₂).Nonempty)
 (hlight_one:∀ c,(S c).card<=4->(L3.attach.filter fun A=>c3 A=c).card=1)
 (v:Fin 13) (c:Fin k) (hvS:v∉S c) :
 let d2v:=(L.filter fun e=>e.card=2/\v∈e).card
 let n_in_w3:=(L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\(S (c3 A)).card=3).card
 let in_w4:=(L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\(S (c3 A)).card=4).card
 let d4_ge5:=(L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\5<=(S (c3 A)).card).card
 let bf3:=min 2 ((if 8<=(S c).card then a c else 0)+(if 7<=(S c).card then b c else 0))
 let bf4:=min 3 (max ((if 9<=(S c).card then a c else 0)+(if 8<=(S c).card then b c else 0))
  (if a c=2 then 1 else 0))
 let p4b:=if a c=2 then d4_ge5 else 0
 d2v+n_in_w3*bf3+in_w4*bf4+p4b ≤
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card+(S c).card:=by
 intro d2v n_in_w3 in_w4 d4_ge5 bf3 bf4 p4b
 let N2v:=(L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v
 let Bv:=L3.attach.filter fun A=>v∈A.1
 have hBv_disj_N2:∀ A∈Bv,Disjoint (A.1.erase v) N2v:=fun A hA =>
  dlp fun u huA huN=>by
   obtain ⟨huv,huA'⟩:=mep huA
   obtain ⟨hL,h2,_⟩:=edge_of_N2 L hlin huN
   have hAL:=(ml3f hL3_def A).1;have hA3:=(ml3f hL3_def A).2;have hvA:=(mfp hA).2
   have hne:({v,u}:B13)≠A.1:=fun h=>by rw [h] at h2;omega
   have hsub:({v,u}:B13)⊆({v,u}:B13)∩A.1:=fun x hx =>
    mtr ⟨hx,by rcases mi_.mp hx with rfl|hx';exact hvA;rw [ms_.mp hx'];exact huA'⟩
   have:=(clc hsub).trans (hlin _ hL A.1 hAL hne);omega
 have hBv_pw:(Bv:Set ↑L3).PairwiseDisjoint (fun A=>A.1.erase v):=fun A hA B hB hne =>
  dlp fun u huA huB=>by
   have huv:=(mep huA).1;have hAL:=(ml3f hL3_def A).1;have hBL:=(ml3f hL3_def B).1
   have hsub:({v,u}:B13)⊆A.1∩B.1:=fun x hx=>by
    rcases mi_.mp hx with rfl|hx'
    . exact mtr ⟨(mfp hA).2,(mfp hB).2⟩
    . rw [ms_.mp hx'];exact mtr ⟨(mep huA).2,(mep huB).2⟩
   have:=(clc hsub).trans (hlin A.1 hAL B.1 hBL (fun h=>hne (Subtype.ext h)));rw [cpair huv.symm] at this;omega
 have hsub_sdiff:Bv.biUnion (fun A=>A.1∩S c)⊆S c \ N2v:=biUnion_subset.mpr fun A hA u hu=>by
  obtain ⟨huA,huS⟩:=mtp hu
  have huv:u≠v:=fun h=>hvS (h▸huS);exact mdr ⟨huS,disjoint_left.mp (hBv_disj_N2 A hA) (mer ⟨huv,huA⟩)⟩
 have hpw_S:(Bv:Set ↑L3).PairwiseDisjoint (fun A=>A.1∩S c):=fun A hA B hB hne =>
  (hBv_pw hA hB hne).mono
   (fun u hu=>mer ⟨fun h=>hvS (by have hm:=(mtp hu).2;rwa [h] at hm),(mtp hu).1⟩)
   (fun u hu=>mer ⟨fun h=>hvS (by have hm:=(mtp hu).2;rwa [h] at hm),(mtp hu).1⟩)
 have hbonus_le:∑ A∈Bv,(A.1∩S c).card<=(S c \ N2v).card:=by
  rw [← card_biUnion hpw_S];exact clc hsub_sdiff
 have hN2_id:(N2v \ S c).card+(S c).card=d2v+(S c \ N2v).card:=by
  have h1:=csaci N2v (S c);have h2:=csaci (S c) N2v;rw [inter_comm] at h2;have hd:=card_N2_eq_d2 L hlin v
  change N2v.card=d2v at hd;omega
 have hav_eq:(N2v \ S c).card=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card :=
  cn2a L hlin v (S c) hvS
 have hmeet_cnt:∀ (A:↑L3),(S (c3 A)).card<=4 →
  ∀ (F:Finset ↑L3),(∀ X∈F,c3 X=c/\(S (c3 A)).card+X.1.card < (S c).card) →
  F.card<=(A.1∩S c).card:=by
  intro A hle4 F hF
  have hSA_eq:S (c3 A)=A.1:=by
   obtain ⟨B₀,hB₀⟩:=ce1_.mp (hlight_one (c3 A) hle4)
   have hAeq:A=B₀:=ms_.mp (hB₀▸mfr ⟨mat_ _ _,rfl⟩);rw [hS_def (c3 A),hB₀,singleton_biUnion,← hAeq]
  have hpwF:(F:Set ↑L3).PairwiseDisjoint (fun X=>X.1∩A.1):=fun X hX Y hY hne=>by
   have hd:Disjoint X.1 Y.1:=by
    by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨u,hu1,hu2⟩:=hnd
    exact hc3 X Y hne ⟨u,mtr ⟨hu1,hu2⟩⟩ ((hF X hX).1.trans (hF Y hY).1.symm)
   exact hd.mono inter_subset_left inter_subset_left
  have hsubF:F.biUnion (fun X=>X.1∩A.1)⊆A.1∩S c:=biUnion_subset.mpr fun X hX u hu =>
   mtr ⟨(mtp hu).2,by rw [hS_def c];exact mbu_.mpr ⟨X,mfr ⟨mat_ _ _,(hF X hX).1⟩,(mtp hu).1⟩⟩
  calc F.card=∑ _X∈F,1:=by simp
   _ ≤ ∑ X∈F,(X.1∩A.1).card:=sls_ fun X hX=>by rw [← hSA_eq];exact cpr_ (hw2_inter c (c3 A) X (hF X hX).1 (hF X hX).2)
   _ = (F.biUnion fun X=>X.1∩A.1).card:=(card_biUnion hpwF).symm
   _ ≤ (A.1∩S c).card:=clc hsubF
 have hmeet_a2:∀ (A:↑L3),A.1.card=4->a c=2->1<=(A.1∩S c).card:=by
  intro A hA4 ha2
  have hge2:2<=(L3.attach.filter fun X=>c3 X=c/\X.1.card=4).card:=by rw [← ha_def c];omega
  obtain ⟨s2,hs2sub,hs2card⟩:=exists_subset_card_eq hge2
  obtain ⟨X₁,X₂,h12,hs2eq⟩:=card_eq_two.mp hs2card
  have hm1:=hs2sub (hs2eq▸mis_ _ _);have hm2:=hs2sub (hs2eq▸miom (mss _))
  have hd12:Disjoint X₁.1 X₂.1:=by
   by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨u,hu1,hu2⟩:=hnd
   exact hc3 X₁ X₂ h12 ⟨u,mtr ⟨hu1,hu2⟩⟩ ((mfp hm1).2.1.trans (mfp hm2).2.1.symm)
  refine cpr_ ?_
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have hAd:Disjoint A.1 (S c):=disjoint_iff_inter_eq_empty.mpr hemp
  have hsub1:X₁.1⊆S c:=by rw [hS_def c];exact subset_biUnion_of_mem (u:=fun Z:↑L3=>Z.1) (mfr ⟨mat_ _ _,(mfp hm1).2.1⟩)
  have hsub2:X₂.1⊆S c:=by rw [hS_def c];exact subset_biUnion_of_mem (u:=fun Z:↑L3=>Z.1) (mfr ⟨mat_ _ _,(mfp hm2).2.1⟩)
  exact hno3 ⟨A.1,(ml3f hL3_def A).1,X₁.1,(ml3f hL3_def X₁).1,
   X₂.1,(ml3f hL3_def X₂).1,hA4,(mfp hm1).2.2,(mfp hm2).2.2,
   hAd.mono_right hsub1,hAd.mono_right hsub2,hd12⟩
 let B3:=L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\(S (c3 A)).card=3
 let B4:=L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\(S (c3 A)).card=4
 let B4hi:=L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\5<=(S (c3 A)).card
 have hsubU:B3∪B4∪B4hi⊆Bv:=usub (usub
  (fun A hA=>mfr ⟨mat_ _ _,(mfp hA).2.1⟩)
  (fun A hA=>mfr ⟨mat_ _ _,(mfp hA).2.1⟩))
  (fun A hA=>mfr ⟨mat_ _ _,(mfp hA).2.1⟩)
 have hd34:Disjoint B3 B4:=dlp fun A h1 h2=>by
  have:=(mfp h1).2.2.1;have:=(mfp h2).2.2.1;omega
 have hd34hi:Disjoint (B3∪B4) B4hi:=dlp fun A h1 h2=>by
  have h5:=(mfp h2).2.2.2
  rcases mn_.mp h1 with ha|hb
  . have:=(mfp ha).2.2.2;omega
  . have:=(mfp hb).2.2.2;omega
 have hB3_lb:∀ A∈B3,bf3<=(A.1∩S c).card:=fun A hA=>by
  have hwA:(S (c3 A)).card=3:=(mfp hA).2.2.2
  let F4:=if 8<=(S c).card then L3.attach.filter fun X=>c3 X=c/\X.1.card=4 else ∅
  let F3:=if 7<=(S c).card then L3.attach.filter fun X=>c3 X=c/\X.1.card=3 else ∅
  have hdF:Disjoint F4 F3:=dlp fun X h1 h2=>by
   dsimp only [F4,F3] at h1 h2;split_ifs at h1<;>split_ifs at h2
   . have:=(mfp h1).2.2;have:=(mfp h2).2.2;omega
   all_goals exact absurd ‹_› (nme _)
  have hle:=hmeet_cnt A (by omega) (F4∪F3) (fun X hX=>by
   rcases mn_.mp hX with h1|h2
   . dsimp only [F4] at h1;split_ifs at h1 with h8
     . exact ⟨(mfp h1).2.1,by have:=(mfp h1).2.2;omega⟩
     . exact absurd h1 (nme _)
   . dsimp only [F3] at h2;split_ifs at h2 with h7
     . exact ⟨(mfp h2).2.1,by have:=(mfp h2).2.2;omega⟩
     . exact absurd h2 (nme _))
  rw [cuod hdF] at hle
  have hF4c : F4.card=if 8<=(S c).card then a c else 0:=by dsimp only [F4];split_ifs<;>simp [ha_def]
  have hF3c : F3.card=if 7<=(S c).card then b c else 0:=by dsimp only [F3];split_ifs<;>simp [hb_def]
  rw [hF4c,hF3c] at hle;exact (min_le_right _ _).trans hle
 have hB4_lb:∀ A∈B4,bf4<=(A.1∩S c).card:=fun A hA=>by
  have hwA:(S (c3 A)).card=4:=(mfp hA).2.2.2;have hA4:A.1.card=4:=(mfp hA).2.2.1
  let F4:=if 9<=(S c).card then L3.attach.filter fun X=>c3 X=c/\X.1.card=4 else ∅
  let F3:=if 8<=(S c).card then L3.attach.filter fun X=>c3 X=c/\X.1.card=3 else ∅
  have hdF:Disjoint F4 F3:=dlp fun X h1 h2=>by
   dsimp only [F4,F3] at h1 h2;split_ifs at h1<;>split_ifs at h2
   . have:=(mfp h1).2.2;have:=(mfp h2).2.2;omega
   all_goals exact absurd ‹_› (nme _)
  have hle1:=hmeet_cnt A (by omega) (F4∪F3) (fun X hX=>by
   rcases mn_.mp hX with h1|h2
   . dsimp only [F4] at h1;split_ifs at h1 with h9
     . exact ⟨(mfp h1).2.1,by have:=(mfp h1).2.2;omega⟩
     . exact absurd h1 (nme _)
   . dsimp only [F3] at h2;split_ifs at h2 with h8
     . exact ⟨(mfp h2).2.1,by have:=(mfp h2).2.2;omega⟩
     . exact absurd h2 (nme _))
  rw [cuod hdF] at hle1
  have hF4c : F4.card=if 9<=(S c).card then a c else 0:=by dsimp only [F4];split_ifs<;>simp [ha_def]
  have hF3c : F3.card=if 8<=(S c).card then b c else 0:=by dsimp only [F3];split_ifs<;>simp [hb_def]
  rw [hF4c,hF3c] at hle1
  have hle2 : (if a c=2 then 1 else 0)<=(A.1∩S c).card:=by
   split_ifs with ha2;exact hmeet_a2 A hA4 ha2;exact Nat.zero_le _
  exact (min_le_right _ _).trans (max_le hle1 hle2)
 have hB4hi_lb : ∀ A∈B4hi,(if a c=2 then 1 else 0)<=(A.1∩S c).card:=fun A hA=>by
  split_ifs with ha2;exact hmeet_a2 A (mfp hA).2.2.1 ha2;exact Nat.zero_le _
 have hsum_ge:n_in_w3*bf3+in_w4*bf4+p4b<=∑ A∈Bv,(A.1∩S c).card:=by
  have h1:n_in_w3*bf3<=∑ A∈B3,(A.1∩S c).card:=by
   calc n_in_w3*bf3=∑ _A∈B3,bf3:=by simp [B3,n_in_w3]
    _ ≤ ∑ A∈B3,(A.1∩S c).card:=sls_ hB3_lb
  have h2:in_w4*bf4<=∑ A∈B4,(A.1∩S c).card:=by
   calc in_w4*bf4=∑ _A∈B4,bf4:=by simp [B4,in_w4]
    _ ≤ ∑ A∈B4,(A.1∩S c).card:=sls_ hB4_lb
  have h3:p4b<=∑ A∈B4hi,(A.1∩S c).card:=by
   calc p4b=∑ _A∈B4hi,(if a c=2 then 1 else 0):=by dsimp only [p4b,d4_ge5,B4hi];split_ifs<;>simp
    _ ≤ ∑ A∈B4hi,(A.1∩S c).card:=sls_ hB4hi_lb
  have hU:=sum_le_sum_of_subset hsubU (f:=fun A:↑L3=>(A.1∩S c).card);rw [sum_union hd34hi,sum_union hd34] at hU;omega
 omega
private lemma ag00 (L:Finset B13)
 (hsize:∀ a∈L,2<=a.card)
 (hcov:∀ i j:Fin 13,i≠j->∃ e∈L,i∈e/\j∈e)
 (hb4:∀ b∈L,b.card<=4)
 {v₀ v:Fin 13} (hne:v₀≠v)
 (h04:(L.filter fun b=>b.card=4/\v₀∈b).card=0)
 (h03:(L.filter fun b=>b.card=3/\v₀∈b).card=0)
 {B:B13} (hv₀B:v₀∉B) (hvB:v∉B) :
 1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e B).card:=by
 obtain ⟨e,heL,hv₀e,hve⟩:=hcov v₀ v hne
 have he2:e.card=2:=by
  have hge:=hsize e heL;have hle:=hb4 e heL
  by_contra hne2
  by_cases h4:e.card=4
  . have:0 < (L.filter fun b=>b.card=4/\v₀∈b).card:=cpr_ ⟨e,mfr ⟨heL,h4,hv₀e⟩⟩;omega
  . have:0 < (L.filter fun b=>b.card=3/\v₀∈b).card:=cpr_ ⟨e,mfr ⟨heL,by omega,hv₀e⟩⟩;omega
 have he_eq:e={v₀,v}:=(eoscl (fun x hx=>by
  rcases mi_.mp hx with rfl|hx';exact hv₀e;rw [ms_.mp hx'];exact hve) (by rw [cpair hne];omega)).symm
 refine cpr_ ⟨e,mfr ⟨mfr ⟨heL,he2,hve⟩,?_⟩⟩
 rw [he_eq];exact dlp fun x hx hxB=>by
  rcases mi_.mp hx with rfl|hx';exact hv₀B hxB;exact hvB (ms_.mp hx'▸hxB)
private lemma pcb56 (L:Finset B13)
 (hsize:∀ a∈L,2<=a.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (hcov:∀ i j:Fin 13,i≠j->∃ e∈L,i∈e/\j∈e)
 (hb4:∀ b∈L,b.card<=4)
 (hn4:(L.filter fun b=>b.card=4).card=5)
 (hW12:12<=((L.filter fun b=>3<=b.card).biUnion id).card)
 (hL3_lo:10<=(L.filter fun b=>3<=b.card).card)
 (hL3_hi:(L.filter fun b=>3<=b.card).card<=11) :
 let d2:=fun v:Fin 13=>(L.filter fun e=>e.card=2/\v∈e).card
 let d3:=fun v:Fin 13=>(L.filter fun b=>b.card=3/\v∈b).card
 let d4:=fun v:Fin 13=>(L.filter fun b=>b.card=4/\v∈b).card
 let P:=univ.filter fun v:Fin 13=>8<=d2 v
 let n3:=(L.filter fun b=>b.card=3).card
 (5<=n3/\n3<=6) ∧
 (univ.filter fun v:Fin 13=>d4 v=0/\d3 v=0).card<=1 ∧
 3*(univ.filter fun v:Fin 13=>d4 v=0).card +
  (univ.filter fun v:Fin 13=>d4 v=1).card<=9 ∧
 (∀ v∈P,(d4 v=0/\d3 v=0/\d2 v=12) ∨
  (d4 v=0/\d3 v=1/\d2 v=10) ∨
  (d4 v=1/\d3 v=0/\d2 v=9) ∨
  (d4 v=0/\d3 v=2/\d2 v=8)) ∧
 2*(∑ v∈P,d2 v)+6*n3<=P.card*(P.card - 1)+96 ∧
 (n3=5->P.card<=5) ∧
 (n3=6->P.card<=4):=by
 intro d2 d3 d4 P n3
 have hn3_rng:5<=n3/\n3<=6:=by
  let L3:=L.filter fun b=>3<=b.card
  let L4:=L.filter fun b=>b.card=4
  let L3_3:=L.filter fun b=>b.card=3
  have hu:L3=L4∪L3_3:=by
   ext x;simp only [L3,L4,L3_3,mf_,mn_]
   constructor
   . rintro ⟨hxL,hx3⟩;have:=hb4 x hxL;by_cases h4:x.card=4;exact Or.inl ⟨hxL,h4⟩;exact Or.inr ⟨hxL,by omega⟩
   . rintro (⟨hxL,h4⟩|⟨hxL,h3⟩)<;>exact ⟨hxL,by omega⟩
  have hd:Disjoint L4 L3_3:=dlp fun x h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  have hcard:L3.card=L4.card+L3_3.card:=by rw [hu,cuod hd]
  change 10<=L3.card at hL3_lo;change L3.card<=11 at hL3_hi;change L4.card=5 at hn4
  have hL33:L3_3.card=n3:=rfl;omega
 have hc00_le1:(univ.filter fun v:Fin 13=>d4 v=0/\d3 v=0).card<=1:=by
  let W:=(L.filter fun b=>3<=b.card).biUnion id
  let Z:=univ.filter fun v:Fin 13=>d4 v=0/\d3 v=0
  have hdisj:Disjoint W Z:=dlp fun v hvW hvZ=>by
   obtain ⟨b,hb,hvb⟩:=mbu_.mp hvW
   obtain ⟨hbL,hb3⟩:=mfp hb;have hb4v:=hb4 b hbL
   have ⟨hd4,hd3⟩:=(mfp hvZ).2
   by_cases h4:b.card=4
   . have:0 < d4 v:=cpr_ ⟨b,mfr ⟨hbL,h4,hvb⟩⟩;omega
   . have:0 < d3 v:=cpr_ ⟨b,mfr ⟨hbL,by omega,hvb⟩⟩;omega
  have hle:(W∪Z).card<=13:=(clc (suniv _)).trans (by rw [cuniv,fcf]);rw [cuod hdisj] at hle;change 12<=W.card at hW12;change Z.card<=1;omega
 have h3w0_w1:3*(univ.filter fun v:Fin 13=>d4 v=0).card +
  (univ.filter fun v:Fin 13=>d4 v=1).card<=9:=by
  have hmag:=magic_L4_identities L hsize hlin hcov hb4;dsimp only at hmag;obtain ⟨h1,h2,h3,h4⟩:=hmag;rw [hn4] at h2 h4
  have heq0:(univ.filter fun v:Fin 13=>((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=0) =
   (univ.filter fun v:Fin 13=>d4 v=0):=by
   ext v;simp only [mf_,mu_,ta_,d4]
   have:((L.filter fun b=>b.card=4).filter fun b=>v∈b)=L.filter fun b=>b.card=4/\v∈b:=by
    ext b;simp [and_assoc]
   rw [this]
  have heq1:(univ.filter fun v:Fin 13=>((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=1) =
   (univ.filter fun v:Fin 13=>d4 v=1):=by
   ext v;simp only [mf_,mu_,ta_,d4]
   have:((L.filter fun b=>b.card=4).filter fun b=>v∈b)=L.filter fun b=>b.card=4/\v∈b:=by
    ext b;simp [and_assoc]
   rw [this]
  rw [heq0] at h1;rw [heq1] at h1 h2;omega
 have htypes:∀ v∈P,(d4 v=0/\d3 v=0/\d2 v=12) ∨
  (d4 v=0/\d3 v=1/\d2 v=10)\/(d4 v=1/\d3 v=0/\d2 v=9)\/(d4 v=0/\d3 v=2/\d2 v=8):=by
  intro v hvP
  have hd2_ge8:8<=d2 v:=(mfp hvP).2;have hdeg:=deg_eq_12_gen L hsize hlin hcov hb4 v
  change d2 v+3*d4 v+2*d3 v=12 at hdeg
  omega
 have hpair:=pbs_ L hsize hlin hcov hb4 hn4 P;have hP_le13:P.card<=13:=(clc (suniv P)).trans (by simp)
 have hsum_d2_lb:9*P.card - (univ.filter fun v:Fin 13=>d4 v=0).card<=∑ v∈P,d2 v:=by
  let P0:=P.filter fun v=>d4 v=0
  let P1:=P.filter fun v=>d4 v≠0
  have hu:P=P0∪P1:=by ext v;simp [P0,P1];tauto
  have hd:Disjoint P0 P1:=dlp fun v h1 h2=>(mfp h2).2 (mfp h1).2
  have hPc:P.card=P0.card+P1.card:=by rw [hu,cuod hd]
  have hP0_le:P0.card<=(univ.filter fun v:Fin 13=>d4 v=0).card :=
   clc fun v hv=>mfr ⟨mu_ v,(mfp hv).2⟩
  have hsum:∑ v∈P,d2 v=(∑ v∈P0,d2 v)+∑ v∈P1,d2 v:=by rw [hu,sum_union hd]
  have h0:8*P0.card<=∑ v∈P0,d2 v:=by
   calc 8*P0.card=∑ _v∈P0,8:=by simp [mul_comm]
    _ ≤ ∑ v∈P0,d2 v:=sls_ fun v hv=>(mfp (mfp hv).1).2
  have h1:9*P1.card<=∑ v∈P1,d2 v:=by
   calc 9*P1.card=∑ _v∈P1,9:=by simp [mul_comm]
    _ ≤ ∑ v∈P1,d2 v:=sls_ fun v hv=>by
     have ht:=htypes v (mfp hv).1;have hne:=(mfp hv).2
     rcases ht with ⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,hd2⟩|⟨h,_,_⟩<;>omega
  omega
 have hP_le9:P.card<=9:=by
  have hsub:P⊆(univ.filter fun v:Fin 13=>d4 v=0)∪(univ.filter fun v:Fin 13=>d4 v=1) :=
   fun v hv=>by
    rcases htypes v hv with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩
    . exact mem_union_left _ (mfr ⟨mu_ v,h⟩)
    . exact mem_union_left _ (mfr ⟨mu_ v,h⟩)
    . exact mem_union_right _ (mfr ⟨mu_ v,h⟩)
    . exact mem_union_left _ (mfr ⟨mu_ v,h⟩)
  have hle:=(clc hsub).trans (cule _ _);omega
 have hP_le5:n3=5->P.card<=5:=by
  intro hn5
  have hw0_le3:(univ.filter fun v:Fin 13=>d4 v=0).card<=3:=by omega
  have hpair':2*(∑ v∈P,d2 v)+6*n3<=P.card*(P.card - 1)+96:=hpair
  by_contra hgt
  have hP6:6<=P.card:=by omega
  have hquad:2*(9*P.card - 3)+30<=P.card*(P.card - 1)+96:=by omega
  interval_cases hPc:P.card<;>omega
 have hP_le4:n3=6->P.card<=4:=by
  intro hn6
  have hw0_le3:(univ.filter fun v:Fin 13=>d4 v=0).card<=3:=by omega
  have hpair':2*(∑ v∈P,d2 v)+6*n3<=P.card*(P.card - 1)+96:=hpair
  by_contra hgt
  have hP5:5<=P.card:=by omega
  have hquad:2*(9*P.card - 3)+36<=P.card*(P.card - 1)+96:=by omega
  interval_cases hPc:P.card<;>omega
 exact ⟨hn3_rng,hc00_le1,h3w0_w1,htypes,hpair,hP_le5,hP_le4⟩
private lemma epms
 (P:B13) (avail:Fin 13->Fin 6->ℕ) (need:Fin 13->ℕ) (cap:Fin 6->ℕ)
 (hav_le13:∀ v c,avail v c<=13)
 (cA cAv:ℕ) (fix_mask:Finset (Fin 6)) (A_fix:Fin 6->B13)
 (hex:∃ A:Fin 6->B13,
  (∀ c,A c⊆P) ∧
  (∀ c,∀ v∈A c,1<=avail v c) ∧
  (∀ v∈P,(univ.filter fun c:Fin 6=>v∈A c).card=need v) ∧
  (∀ c,(A c).card<=cap c) ∧
  (∀ c∈fix_mask,A c=A_fix c)) :
 ∃ A:Fin 6->B13,
  (∀ c,A c⊆P) ∧
  (∀ c,∀ v∈A c,1<=avail v c) ∧
  (∀ v∈P,(univ.filter fun c:Fin 6=>v∈A c).card=need v) ∧
  (∀ c,(A c).card<=cap c) ∧
  (∀ c∈fix_mask,A c=A_fix c) ∧
  (∀ v∈P,∀ c₁ c₂:Fin 6,c₁≠c₂->c₁∉fix_mask->c₂∉fix_mask →
   v∈A c₁->1<=avail v c₂->v∉A c₂->(A c₂).card+1<=cap c₂ →
   cA*((A c₁).card:ℤ) - cA*((A c₂).card+1:ℤ) ≤
    cAv*((avail v c₁:ℤ) - (avail v c₂:ℤ)) ∧
   (cA*((A c₁).card:ℤ) - cA*((A c₂).card+1:ℤ) =
    cAv*((avail v c₁:ℤ) - (avail v c₂:ℤ)) →
    ∑ u∈A c₁,need u<=(∑ u∈A c₂,need u)+need v)):=by
 let Valid:(Fin 6->B13)->Prop:=fun A =>
  (∀ c,A c⊆P) ∧
  (∀ c,∀ v∈A c,1<=avail v c) ∧
  (∀ v∈P,(univ.filter fun c:Fin 6=>v∈A c).card=need v) ∧
  (∀ c,(A c).card<=cap c) ∧
  (∀ c∈fix_mask,A c=A_fix c)
 let Mbig:ℕ:=100000
 let phi:(Fin 6->B13)->ℕ:=fun A =>
  Mbig*(cA*(∑ c:Fin 6,(A c).card ^ 2)+2*cAv*(∑ c:Fin 6,∑ v∈A c,(13 - avail v c))) +
  ∑ c:Fin 6,(∑ u∈A c,need u) ^ 2
 have hexn:∃ n:ℕ,∃ A:Fin 6->B13,Valid A/\phi A=n:=by
  obtain ⟨A₀,h1,h2,h3,h4,h5⟩:=hex
  exact ⟨phi A₀,A₀,⟨h1,h2,h3,h4,h5⟩,rfl⟩
 obtain ⟨A,hAV,hAphi⟩:=Nat.find_spec hexn
 have hAmin:∀ A':Fin 6->B13,Valid A'->phi A<=phi A':=fun A' hA' =>
  hAphi▸Nat.find_min' hexn ⟨A',hA',rfl⟩
 obtain ⟨hAsub,hAval,hAdeg,hAcap,hAfix⟩:=hAV
 refine ⟨A,hAsub,hAval,hAdeg,hAcap,hAfix,?_⟩
 intro v hvP c₁ c₂ hne hc1nf hc2nf hv1 hav2 hv2 hroom
 let A':Fin 6->B13:=fun c =>
  if c=c₁ then (A c₁).erase v else if c=c₂ then insert v (A c₂) else A c
 have hA'V:Valid A':=by
  refine ⟨?_,?_,?_,?_,?_⟩
  . intro c;dsimp only [A'];split_ifs
    . exact (erase_subset v _).trans (hAsub c₁)
    . exact isub hvP (hAsub c₂)
    . exact hAsub c
  . intro c u hu;dsimp only [A'] at hu;split_ifs at hu with k1 k2
    . subst k1;exact hAval c u (mome hu)
    . subst k2;rcases mi_.mp hu with rfl|hu';exact hav2;exact hAval c u hu'
    . exact hAval c u hu
  . intro u huP
    by_cases huv:u=v
    . subst huv
      have h1:(univ.filter fun c:Fin 6=>u∈A' c)=insert c₂ ((univ.filter fun c:Fin 6=>u∈A c).erase c₁):=by
       ext c;simp only [A',mf_,mu_,ta_,mi_,me_]
       by_cases hc1:c=c₁
       . subst hc1;simp [hne]
       . by_cases hc2:c=c₂
         . subst hc2;simp [hne.symm]
         . simp [hc1,hc2]
      rw [h1];have hc2not:c₂∉(univ.filter fun c:Fin 6=>u∈A c).erase c₁:=fun h=>hv2 (mfp (mep h).2).2;have hc1in:c₁∈univ.filter fun c:Fin 6=>u∈A c:=mfr ⟨mu_ c₁,hv1⟩;rw [cinm hc2not,ceom hc1in,hAdeg u huP]
      have hpos:1<=need u:=by rw [← hAdeg u huP];exact cpr_ ⟨c₁,hc1in⟩
      omega
    . have h1:(univ.filter fun c:Fin 6=>u∈A' c)=univ.filter fun c:Fin 6=>u∈A c:=by
       ext c;simp only [A',mf_,mu_,ta_]
       split_ifs with k1 k2
       . subst k1;exact me_.trans (by simp [huv])
       . subst k2;exact mi_.trans (by simp [huv])
       . rfl
      rw [h1,hAdeg u huP]
  . intro c;dsimp only [A'];split_ifs with k1 k2
    . subst k1;exact (card_erase_le).trans (hAcap c)
    . subst k2;rw [cinm hv2];exact hroom
    . exact hAcap c
  . intro c hc;dsimp only [A']
    have h1:c≠c₁:=fun h=>hc1nf (h▸hc);have h2:c≠c₂:=fun h=>hc2nf (h▸hc)
    simp [h1,h2,hAfix c hc]
 have hle:=hAmin A' hA'V
 have hA1c:(A' c₁).card+1=(A c₁).card:=by
  have h1:A' c₁=(A c₁).erase v:=by simp [A']
  rw [h1,ceom hv1];have:=cpr_ ⟨v,hv1⟩;omega
 have hA2c:(A' c₂).card=(A c₂).card+1:=by
  have h1:A' c₂=insert v (A c₂):=by simp [A',hne.symm]
  rw [h1,cinm hv2]
 have hS_sq:=sum_update_two (fun c=>(A c).card ^ 2) (fun c=>(A' c).card ^ 2) c₁ c₂ hne
  (fun c h1 h2=>by simp [A',h1,h2])
 have hS_av:=sum_update_two (fun c=>∑ u∈A c,(13 - avail u c))
  (fun c=>∑ u∈A' c,(13 - avail u c)) c₁ c₂ hne (fun c h1 h2=>by simp [A',h1,h2])
 have hS_sn:=sum_update_two (fun c=>(∑ u∈A c,need u) ^ 2)
  (fun c=>(∑ u∈A' c,need u) ^ 2) c₁ c₂ hne (fun c h1 h2=>by simp [A',h1,h2])
 have hA1av:(∑ u∈A' c₁,(13 - avail u c₁))+(13 - avail v c₁)=∑ u∈A c₁,(13 - avail u c₁):=by
  have h1:A' c₁=(A c₁).erase v:=by simp [A']
  rw [h1,add_comm];exact ase_ _ (fun u=>13 - avail u c₁) hv1
 have hA2av:(∑ u∈A' c₂,(13 - avail u c₂))=(∑ u∈A c₂,(13 - avail u c₂))+(13 - avail v c₂):=by
  have h1:A' c₂=insert v (A c₂):=by simp [A',hne.symm]
  rw [h1,sum_insert hv2,add_comm]
 have hA1sn:(∑ u∈A' c₁,need u)+need v=∑ u∈A c₁,need u:=by
  have h1:A' c₁=(A c₁).erase v:=by simp [A']
  rw [h1,add_comm];exact ase_ _ need hv1
 have hA2sn:(∑ u∈A' c₂,need u)=(∑ u∈A c₂,need u)+need v:=by
  have h1:A' c₂=insert v (A c₂):=by simp [A',hne.symm]
  rw [h1,sum_insert hv2,add_comm]
 have hsn_bnd:∀ (X:Fin 6->B13),(∀ c,X c⊆P)->(∀ v∈P,(univ.filter fun c=>v∈X c).card=need v) →
  ∑ c:Fin 6,(∑ u∈X c,need u) ^ 2 < Mbig:=by
  intro X hXsub hXdeg
  have hneed_le:∀ u∈P,need u<=6:=fun u hu=>by
   rw [← hXdeg u hu];exact (clc (suniv _)).trans (by simp)
  have hP_le:P.card<=13:=(clc (suniv P)).trans (by simp)
  have hpt:∀ c:Fin 6,(∑ u∈X c,need u) ^ 2<=78 ^ 2:=fun c=>by
   have h1:∑ u∈X c,need u<=78:=by
    calc ∑ u∈X c,need u<=∑ _u∈X c,6:=sls_ fun u hu=>hneed_le u (hXsub c hu)
     _ = 6*(X c).card:=by simp [mul_comm]
     _ ≤ 6*13:=Nat.mul_le_mul_left 6 ((clc (hXsub c)).trans hP_le)
     _ = 78:=by norm_num
   rw [sq,sq];exact Nat.mul_le_mul h1 h1
  calc ∑ c:Fin 6,(∑ u∈X c,need u) ^ 2<=∑ _c:Fin 6,78 ^ 2:=sls_ fun c _=>hpt c
   _ = 6*78 ^ 2:=by simp
   _ < Mbig:=by norm_num [Mbig]
 have hsnA:=hsn_bnd A hAsub hAdeg;have hsnA':=hsn_bnd A' hA'V.1 hA'V.2.2.1
 let P1:=cA*(∑ c:Fin 6,(A c).card ^ 2)+2*cAv*(∑ c:Fin 6,∑ u∈A c,(13 - avail u c))
 let P2:=cA*(∑ c:Fin 6,(A' c).card ^ 2)+2*cAv*(∑ c:Fin 6,∑ u∈A' c,(13 - avail u c))
 have hP12:P1<=P2:=by
  change Mbig*P1+_<=Mbig*P2+_ at hle;omega
 have h13_1:=hav_le13 v c₁;have h13_2:=hav_le13 v c₂
 have hPdiff:((P2:ℤ) - (P1:ℤ)) =
  2*(cA*((A c₂).card+1:ℤ) - cA*((A c₁).card:ℤ) +
   cAv*((avail v c₁:ℤ) - (avail v c₂:ℤ))):=by
  have hsq_z:((∑ c:Fin 6,(A' c).card ^ 2:ℕ):ℤ) - ((∑ c:Fin 6,(A c).card ^ 2:ℕ):ℤ) =
   2*(((A c₂).card:ℤ)+1 - ((A c₁).card:ℤ)):=by
   have h1:((A' c₁).card:ℤ)=((A c₁).card:ℤ) - 1:=by omega
   have h2:((A' c₂).card:ℤ)=((A c₂).card:ℤ)+1:=by omega
   have hs:((∑ c:Fin 6,(A' c).card ^ 2:ℕ):ℤ)+(((A c₁).card:ℤ) ^ 2+((A c₂).card:ℤ) ^ 2) =
    ((∑ c:Fin 6,(A c).card ^ 2:ℕ):ℤ)+(((A' c₁).card:ℤ) ^ 2+((A' c₂).card:ℤ) ^ 2):=by
    exact_mod_cast hS_sq
   rw [h1,h2] at hs;linarith
  have hav_z:((∑ c:Fin 6,∑ u∈A' c,(13 - avail u c):ℕ):ℤ) -
   ((∑ c:Fin 6,∑ u∈A c,(13 - avail u c):ℕ):ℤ) =
   ((avail v c₁:ℤ) - (avail v c₂:ℤ)):=by
   have h1:((∑ u∈A' c₁,(13 - avail u c₁):ℕ):ℤ)+(13 - (avail v c₁:ℤ)) =
    ((∑ u∈A c₁,(13 - avail u c₁):ℕ):ℤ):=by
    have:((∑ u∈A' c₁,(13 - avail u c₁):ℕ):ℤ)+((13 - avail v c₁:ℕ):ℤ) =
     ((∑ u∈A c₁,(13 - avail u c₁):ℕ):ℤ):=by exact_mod_cast hA1av
    omega
   have h2:((∑ u∈A' c₂,(13 - avail u c₂):ℕ):ℤ) =
    ((∑ u∈A c₂,(13 - avail u c₂):ℕ):ℤ)+(13 - (avail v c₂:ℤ)):=by
    have:((∑ u∈A' c₂,(13 - avail u c₂):ℕ):ℤ) =
     ((∑ u∈A c₂,(13 - avail u c₂):ℕ):ℤ)+((13 - avail v c₂:ℕ):ℤ):=by exact_mod_cast hA2av
    omega
   have hs:((∑ c:Fin 6,∑ u∈A' c,(13 - avail u c):ℕ):ℤ) +
    (((∑ u∈A c₁,(13 - avail u c₁):ℕ):ℤ)+((∑ u∈A c₂,(13 - avail u c₂):ℕ):ℤ)) =
    ((∑ c:Fin 6,∑ u∈A c,(13 - avail u c):ℕ):ℤ) +
    (((∑ u∈A' c₁,(13 - avail u c₁):ℕ):ℤ)+((∑ u∈A' c₂,(13 - avail u c₂):ℕ):ℤ)):=by
    exact_mod_cast hS_av
   linarith
  have hP1z:(P1:ℤ)=(cA:ℤ)*((∑ c:Fin 6,(A c).card ^ 2:ℕ):ℤ)+2*(cAv:ℤ)*((∑ c:Fin 6,∑ u∈A c,(13 - avail u c):ℕ):ℤ):=by push_cast [P1];ring
  have hP2z:(P2:ℤ)=(cA:ℤ)*((∑ c:Fin 6,(A' c).card ^ 2:ℕ):ℤ)+2*(cAv:ℤ)*((∑ c:Fin 6,∑ u∈A' c,(13 - avail u c):ℕ):ℤ):=by push_cast [P2];ring
  rw [hP1z,hP2z]
  calc (cA:ℤ)*((∑ c:Fin 6,(A' c).card ^ 2:ℕ):ℤ)+2*(cAv:ℤ)*((∑ c:Fin 6,∑ u∈A' c,(13 - avail u c):ℕ):ℤ) -
    ((cA:ℤ)*((∑ c:Fin 6,(A c).card ^ 2:ℕ):ℤ)+2*(cAv:ℤ)*((∑ c:Fin 6,∑ u∈A c,(13 - avail u c):ℕ):ℤ))
    = (cA:ℤ)*(((∑ c:Fin 6,(A' c).card ^ 2:ℕ):ℤ) - ((∑ c:Fin 6,(A c).card ^ 2:ℕ):ℤ)) +
     2*(cAv:ℤ)*(((∑ c:Fin 6,∑ u∈A' c,(13 - avail u c):ℕ):ℤ) - ((∑ c:Fin 6,∑ u∈A c,(13 - avail u c):ℕ):ℤ)):=by ring
   _ = 2*(cA*((A c₂).card+1:ℤ) - cA*((A c₁).card:ℤ)+cAv*((avail v c₁:ℤ) - (avail v c₂:ℤ))):=by rw [hsq_z,hav_z];ring
 refine ⟨by linarith,fun htie=>?_⟩
 have hPeq:P1=P2:=by omega
 have hsn_le:∑ c:Fin 6,(∑ u∈A c,need u) ^ 2<=∑ c:Fin 6,(∑ u∈A' c,need u) ^ 2:=by
  change Mbig*P1+_<=Mbig*P2+_ at hle;rw [hPeq] at hle;omega
 have h1:(∑ u∈A' c₁,need u) ^ 2+(∑ u∈A' c₂,need u) ^ 2 ≥
  (∑ u∈A c₁,need u) ^ 2+(∑ u∈A c₂,need u) ^ 2:=by omega
 have hneed_pos:0 < need v:=by
  rw [← hAdeg v hvP];exact cpr_ ⟨c₁,mfr ⟨mu_ c₁,hv1⟩⟩
 have h1z:((∑ u∈A c₁,need u:ℕ):ℤ) ^ 2+((∑ u∈A c₂,need u:ℕ):ℤ) ^ 2<=((∑ u∈A' c₁,need u:ℕ):ℤ) ^ 2+((∑ u∈A' c₂,need u:ℕ):ℤ) ^ 2:=by exact_mod_cast h1
 have ha1z:((∑ u∈A' c₁,need u:ℕ):ℤ)=((∑ u∈A c₁,need u:ℕ):ℤ) - (need v:ℤ):=by omega
 have ha2z:((∑ u∈A' c₂,need u:ℕ):ℤ)=((∑ u∈A c₂,need u:ℕ):ℤ)+(need v:ℤ):=by omega
 rw [ha1z,ha2z] at h1z
 have hdiff:2*(need v:ℤ)*(((∑ u∈A c₂,need u:ℕ):ℤ)+(need v:ℤ) - ((∑ u∈A c₁,need u:ℕ):ℤ))>=0:=by linarith
 have hnv:(0:ℤ) < (need v:ℤ):=by exact_mod_cast hneed_pos
 have hge0:((∑ u∈A c₂,need u:ℕ):ℤ)+(need v:ℤ) - ((∑ u∈A c₁,need u:ℕ):ℤ)>=0:=by nlinarith only [hdiff,hnv]
 omega
private lemma avail_zero_of_mem_S (L:Finset B13) (S:B13) (v:Fin 13) (hvS:v∈S) :
 ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e S).card=0:=by
 rw [card_eq_zero,filter_eq_empty_iff]
 intro e he hdisj
 exact disjoint_left.mp hdisj (mfp he).2.2 hvS
private lemma not_mem_S_of_avail_pos (L:Finset B13) (S:B13) (v:Fin 13)
 (hpos:1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e S).card) :
 v∉S:=fun hvS=>by
 have:=avail_zero_of_mem_S L S v hvS;omega
private lemma avail_ge_d2_sub_w (L:Finset B13)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (S:B13) (v:Fin 13) (hvS:v∉S) :
 (L.filter fun e=>e.card=2/\v∈e).card ≤
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e S).card+S.card:=by
 rw [← cn2a L hlin v S hvS,← card_N2_eq_d2 L hlin v]
 let N2v:=(L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v
 change N2v.card<=(N2v \ S).card+S.card
 have h1:=csaci N2v S;have h2:(N2v∩S).card<=S.card:=clc inter_subset_right;omega
private lemma cbcab (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hb4:∀ b∈L,b.card<=4) {k:ℕ} (c3:↑L3->Fin k) (c:Fin k) :
 (L3.attach.filter fun A=>c3 A=c).card =
  (L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card +
  (L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card:=by
 let F:=L3.attach.filter fun A=>c3 A=c
 let F4:=L3.attach.filter fun A=>c3 A=c/\A.1.card=4
 let F3:=L3.attach.filter fun A=>c3 A=c/\A.1.card=3
 have hu:F=F4∪F3:=by
  ext A;simp only [F,F4,F3,mf_,mat_,ta_,mn_]
  constructor
  . intro hc
    obtain ⟨hL,h3⟩:=ml3f hL3_def A
    have h4:=hb4 A.1 hL
    by_cases he:A.1.card=4
    . exact Or.inl ⟨hc,he⟩
    . exact Or.inr ⟨hc,by omega⟩
  . rintro (⟨hc,_⟩|⟨hc,_⟩)<;>exact hc
 have hd:Disjoint F4 F3:=dlp fun A h1 h2=>by
  have:=(mfp h1).2.2;have:=(mfp h2).2.2;omega
 change F.card=F4.card+F3.card
 rw [hu,cuod hd]
private lemma aaag (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (hb4:∀ b∈L,b.card<=4)
 {k:ℕ} (c3:↑L3->Fin k) (S:Fin k->B13)
 (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (a b:Fin k->ℕ)
 (ha_def:∀ c,a c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card)
 (hb_def:∀ c,b c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card)
 (v:Fin 13) (c₁ c₂:Fin k) (hne:c₁≠c₂) (hv1:v∉S c₁) (hv2:v∉S c₂) :
 (L.filter fun e=>e.card=2/\v∈e).card ≤
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₁)).card +
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₂)).card +
  (a c₁+b c₁)*(a c₂+b c₂):=by
 have hu:=aupb L L3 hL3_def hlin c3 S hS_def v c₁ c₂ hne
 have hm1:(L3.attach.filter fun A=>c3 A=c₁).card=a c₁+b c₁:=by
  rw [ha_def c₁,hb_def c₁];exact cbcab L L3 hL3_def hb4 c3 c₁
 have hm2:(L3.attach.filter fun A=>c3 A=c₂).card=a c₂+b c₂:=by
  rw [ha_def c₂,hb_def c₂];exact cbcab L L3 hL3_def hb4 c3 c₂
 rw [hm1,hm2] at hu
 have hle:=cule
  (((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ S c₁)
  (((L.filter fun e=>e.card=2/\v∈e).biUnion fun e=>e.erase v) \ S c₂)
 rw [cn2a L hlin v (S c₁) hv1,cn2a L hlin v (S c₂) hv2] at hle;omega
private lemma iscd (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hb4:∀ b∈L,b.card<=4)
 (c3:↑L3->Fin 6) (hc3:∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B)
 (S:Fin 6->B13) (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (v:Fin 13) :
 (univ.filter fun c:Fin 6=>v∈S c).card =
  (L.filter fun b=>b.card=4/\v∈b).card+(L.filter fun b=>b.card=3/\v∈b).card:=by
 let Bv:=L3.attach.filter fun A=>v∈A.1
 have himg:univ.filter (fun c:Fin 6=>v∈S c)=Bv.image c3:=by
  ext c;simp only [mf_,mu_,ta_,mim_,Bv]
  rw [hS_def c,mbu_]
  constructor
  . rintro ⟨A,hA,hvA⟩;exact ⟨A,⟨mat_ _ _,hvA⟩,(mfp hA).2⟩
  . rintro ⟨A,⟨_,hvA⟩,rfl⟩;exact ⟨A,mfr ⟨mat_ _ _,rfl⟩,hvA⟩
 have hinj:Set.InjOn c3 Bv:=fun A hA B hB hEq=>by
  by_contra hne
  exact hc3 A B hne ⟨v,mtr ⟨(mfp hA).2,(mfp hB).2⟩⟩ hEq
 rw [himg,card_image_of_injOn hinj]
 let B4:=L.filter fun b=>b.card=4/\v∈b
 let B3:=L.filter fun b=>b.card=3/\v∈b
 have hbij:Bv.card=(B4∪B3).card:=by
  have hval:Bv.image Subtype.val=B4∪B3:=by
   ext x;simp only [mim_,Bv,B4,B3,mf_,mat_,ta_,mn_]
   constructor
   . rintro ⟨A,hvA,rfl⟩
     obtain ⟨hL,h3⟩:=ml3f hL3_def A
     have h4:=hb4 A.1 hL
     by_cases hc:A.1.card=4
     . exact Or.inl ⟨hL,hc,hvA⟩
     . exact Or.inr ⟨hL,by omega,hvA⟩
   . rintro (⟨hL,h4,hv⟩|⟨hL,h3,hv⟩)
     . exact ⟨⟨x,hL3_def▸mfr ⟨hL,by omega⟩⟩,hv,rfl⟩
     . exact ⟨⟨x,hL3_def▸mfr ⟨hL,by omega⟩⟩,hv,rfl⟩
  rw [← hval,cioi _ Subtype.val_injective]
 have hdisj:Disjoint B4 B3:=dlp fun x h1 h2=>by
  have:=(mfp h1).2.1;have:=(mfp h2).2.1;omega
 rw [hbij,cuod hdisj]
private lemma cugn (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hsize:∀ a∈L,2<=a.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (hcov:∀ i j:Fin 13,i≠j->∃ e∈L,i∈e/\j∈e)
 (hb4:∀ b∈L,b.card<=4)
 (hn4:(L.filter fun b=>b.card=4).card=5)
 (hW12:12<=(L3.biUnion id).card)
 (hL3_lo:10<=L3.card) (hL3_hi:L3.card<=11)
 (hno3:¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
  b₁.card=4/\b₂.card=4/\b₃.card=4 ∧
  Disjoint b₁ b₂/\Disjoint b₁ b₃/\Disjoint b₂ b₃)
 (c3:↑L3->Fin 6) (hc3:∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B)
 (S:Fin 6->B13) (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (a b w:Fin 6->ℕ)
 (ha_def:∀ c,a c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card)
 (hb_def:∀ c,b c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card)
 (hw_def:∀ c,w c=(S c).card)
 (hw_eq:∀ c,w c=4*a c+3*b c)
 (ha_le2:∀ c,a c<=2)
 (hsum_a:∑ c:Fin 6,a c=5)
 (hsum_b:∑ c:Fin 6,b c=(L.filter fun x=>x.card=3).card)
 (hw_ge3:∀ c,3<=w c)
 (hw2_inter:∀ (c₁ c₂:Fin 6) (A:↑L3),c3 A=c₁->w c₂+A.1.card < w c₁->(A.1∩S c₂).Nonempty)
 (hlight_one:∀ c,w c<=4->(L3.attach.filter fun A=>c3 A=c).card=1)
 (hm_le3_of_w3:∀ cL cH:Fin 6,w cL=3->a cH+b cH<=3) :
 (∀ v∈univ.filter (fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card),
  (L.filter fun e=>e.card=2/\v∈e).card<=10 →
  (L.filter fun e=>e.card=2/\v∈e).card - 6 ≤
   (univ.filter fun c:Fin 6 =>
    1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card).card) ∧
 (∀ v∈univ.filter (fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card),
  (L.filter fun e=>e.card=2/\v∈e).card=12 →
  5<=(univ.filter fun c:Fin 6 =>
   1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card).card):=by
 have hPb:=pcb56 L hsize hlin hcov hb4 hn4 (hL3_def▸hW12) (hL3_def▸hL3_lo) (hL3_def▸hL3_hi);dsimp only at hPb
 obtain ⟨hn3_rng,_,_,htypes,_,_,_⟩:=hPb
 have hsum_w:∑ c:Fin 6,w c=20+3*(L.filter fun x=>x.card=3).card:=by
  calc ∑ c:Fin 6,w c=∑ c:Fin 6,(4*a c+3*b c):=sc_ rfl fun c _=>hw_eq c
   _ = 4*∑ c:Fin 6,a c+3*∑ c:Fin 6,b c:=by rw [sum_add_distrib,← mul_sum,← mul_sum]
   _ = 20+3*(L.filter fun x=>x.card = 3).card:=by rw [hsum_a,hsum_b]
 have hsum_w_le:∑ c:Fin 6,w c<=38:=by omega
 have hsum_m:∑ c:Fin 6,(a c+b c)<=11:=by
  rw [sum_add_distrib,hsum_a,hsum_b];omega
 have hm_ge1:∀ c:Fin 6,1<=a c+b c:=fun c=>by have:=hw_ge3 c;have:=hw_eq c;omega
 have hw_ge_lb:∀ (U:Finset (Fin 6)) (t:ℕ),(∀ c∈U,t<=w c) →
  U.card*t+(6 - U.card)*3<=∑ c:Fin 6,w c:=by
  intro U t hUt
  have hsplit:∑ c:Fin 6,w c=(∑ c∈U,w c)+∑ c∈univ \ U,w c:=by
   rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (suniv U)]
  have h1:U.card*t<=∑ c∈U,w c:=by
   calc U.card*t=∑ _c∈U,t:=by simp
    _ ≤ ∑ c∈U,w c:=sls_ hUt
  have h2:(univ \ U).card*3<=∑ c∈univ \ U,w c:=by
   calc (univ \ U).card*3=∑ _c∈univ \ U,3:=by simp
    _ ≤ ∑ c∈univ \ U,w c:=sls_ fun c _=>hw_ge3 c
  have hcu:(univ \ U).card=6 - U.card:=by
   rw [csos (suniv U),cuniv,fcf]
  omega
 have hbon:∀ v c,v∉S c →
  (L.filter fun e=>e.card=2/\v∈e).card +
   (L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\w (c3 A)=3).card *
    min 2 ((if 8<=w c then a c else 0)+(if 7<=w c then b c else 0)) +
   (L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\w (c3 A)=4).card *
    min 3 (max ((if 9<=w c then a c else 0)+(if 8<=w c then b c else 0)) (if a c=2 then 1 else 0)) ≤
   ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card+w c:=by
  intro v c hvS
  have h:=ageb L L3 hL3_def hlin hno3 c3 hc3 S hS_def a b ha_def hb_def
   (fun c₁ c₂ A h1 h2=>hw2_inter c₁ c₂ A h1 (by rw [hw_def c₁,hw_def c₂];exact h2))
   (fun c' hc'=>hlight_one c' (by rw [hw_def c'];exact hc')) v c hvS
  dsimp only at h;have hrew:∀ c',(S c').card=w c':=fun c'=>(hw_def c').symm
  simp_rw [hrew] at h
  omega
 constructor
 . intro v hvP hle10
   have hinS:=iscd L L3 hL3_def hb4 c3 hc3 S hS_def v
   let InS:=univ.filter fun c:Fin 6=>v∈S c
   let Out:=univ.filter fun c:Fin 6=>v∉S c
   let Zero:=Out.filter fun c:Fin 6=>((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card=0
   let Pos:=univ.filter fun c:Fin 6=>1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card
   have hOut_c:Out.card+InS.card=6:=by
    have h1:Out∪InS=univ:=by ext c;simp [Out,InS];tauto
    have h2:Disjoint Out InS:=dlp fun c h1 h2=>(mfp h1).2 (mfp h2).2;have h3:=cuod h2;rw [h1,cuniv,fcf] at h3;omega
   have hPos_c:Pos.card+Zero.card=Out.card:=by
    have h1:Pos∪Zero=Out:=by
     ext c;simp only [Pos,Zero,Out,mn_,mf_,mu_,ta_]
     constructor
     . rintro (h|⟨h1,_⟩);exact not_mem_S_of_avail_pos L (S c) v h;exact h1
     . intro h;by_cases hp:1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card
       exact Or.inl hp;exact Or.inr ⟨h,by omega⟩
    have h2:Disjoint Pos Zero:=dlp fun c h1 h2=>by
     have:=(mfp h1).2;have:=(mfp h2).2;omega
    rw [← cuod h2,h1]
   have hZ_w:∀ c∈Zero,(L.filter fun e=>e.card=2/\v∈e).card<=w c:=fun c hc=>by
    have h1:=avail_ge_d2_sub_w L hlin (S c) v (mfp (mfp hc).1).2;have h2:=(mfp hc).2;rw [← hw_def c] at h1;omega
   change (L.filter fun e=>e.card=2/\v∈e).card - 6<=Pos.card
   rcases htypes v hvP with ⟨_,_,h12⟩|⟨hd4,hd3,h10⟩|⟨hd4,hd3,h9⟩|⟨hd4,hd3,h8⟩
   . omega
   ·
    by_contra hlt
    have hInS1:InS.card=1:=by change InS.card=_ at hinS;omega
    have hZ2:2<=Zero.card:=by omega
    obtain ⟨s2,hs2sub,hs2c⟩:=exists_subset_card_eq hZ2
    obtain ⟨c₁,c₂,hne,hs2eq⟩:=card_eq_two.mp hs2c
    have hc1Z:c₁∈Zero:=hs2sub (hs2eq▸mis_ _ _);have hc2Z:c₂∈Zero:=hs2sub (hs2eq▸miom (mss _))
    have hw1:10<=w c₁:=by have:=hZ_w c₁ hc1Z;omega
    have hw2:10<=w c₂:=by have:=hZ_w c₂ hc2Z;omega
    have hv1:v∉S c₁:=(mfp (mfp hc1Z).1).2;have hv2:v∉S c₂:=(mfp (mfp hc2Z).1).2;have hav1:((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₁)).card=0:=(mfp hc1Z).2;have hav2:((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₂)).card=0:=(mfp hc2Z).2;have hu:=aaag L L3 hL3_def hlin hb4 c3 S hS_def a b ha_def hb_def v c₁ c₂ hne hv1 hv2
    have hmm:10<=(a c₁+b c₁)*(a c₂+b c₂):=by omega
    have hm1_ge3:3<=a c₁+b c₁:=by have:=hw_eq c₁;have:=ha_le2 c₁;omega
    have hm2_ge3:3<=a c₂+b c₂:=by have:=hw_eq c₂;have:=ha_le2 c₂;omega
    have hm_other:∑ c∈(univ.erase c₁).erase c₂,(a c+b c)+(a c₁+b c₁)+(a c₂+b c₂) =
     ∑ c:Fin 6,(a c+b c):=by
     have hc2_in:c₂∈univ.erase c₁:=mer ⟨hne.symm,mu_ c₂⟩
     rw [add_assoc,add_comm (a c₁+b c₁) (a c₂+b c₂),← add_assoc,
      sum_erase_add _ _ hc2_in,sum_erase_add _ _ (mu_ c₁)]
    have hm_other_ge4:4<=∑ c∈(univ.erase c₁).erase c₂,(a c+b c):=by
     have hc4:((univ.erase c₁).erase c₂).card=4:=by
      rw [ceom (mer ⟨hne.symm,mu_ c₂⟩),ceom (mu_ c₁),
       cuniv,fcf]
     calc 4=∑ _c∈(univ.erase c₁).erase c₂,1:=by simp [hc4]
      _ ≤ ∑ c∈(univ.erase c₁).erase c₂,(a c+b c):=sls_ fun c _=>hm_ge1 c
    have hm_ge4:4<=a c₁+b c₁\/4<=a c₂+b c₂:=by
     by_contra h;push Not at h
     have:(a c₁+b c₁)*(a c₂+b c₂)<=9 :=
      Nat.mul_le_mul (show a c₁+b c₁<=3 by omega) (show a c₂+b c₂<=3 by omega)
     omega
    have hrest_eq4:∑ c∈(univ.erase c₁).erase c₂,(a c+b c)=4:=by omega
    have hrest_m1:∀ c∈(univ.erase c₁).erase c₂,a c+b c=1:=by
     intro c hc
     by_contra hne1
     have hge2:2<=a c+b c:=by have:=hm_ge1 c;omega
     have hsum_er:3<=∑ c'∈((univ.erase c₁).erase c₂).erase c,(a c'+b c'):=by
      have hcard3:(((univ.erase c₁).erase c₂).erase c).card=3:=by
       rw [ceom hc,ceom (mer ⟨hne.symm,mu_ c₂⟩),
        ceom (mu_ c₁),cuniv,fcf]
      calc 3=∑ _c'∈((univ.erase c₁).erase c₂).erase c,1:=by simp [hcard3]
       _ ≤ ∑ c'∈((univ.erase c₁).erase c₂).erase c,(a c'+b c'):=sls_ fun c' _=>hm_ge1 c'
     have hadd:=sum_erase_add ((univ.erase c₁).erase c₂) (fun c'=>a c'+b c') hc;omega
    obtain ⟨c_a,hc_a⟩:=cpp (by omega:0 < InS.card)
    have hvca:v∈S c_a:=(mfp hc_a).2;have hca_ne1:c_a≠c₁:=fun h=>hv1 (h▸hvca);have hca_ne2:c_a≠c₂:=fun h=>hv2 (h▸hvca);have hca_in:c_a∈(univ.erase c₁).erase c₂:=mer ⟨hca_ne2,mer ⟨hca_ne1,mu_ c_a⟩⟩
    have hca_m1:=hrest_m1 c_a hca_in
    rw [hS_def c_a,mbu_] at hvca
    obtain ⟨A0,hA0f,hvA0⟩:=hvca
    have hA0c:c3 A0=c_a:=(mfp hA0f).2
    obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
    have hA0_card3:A0.1.card=3:=by
     have h4:=hb4 A0.1 hA0L
     by_contra hne3
     have h4e:A0.1.card=4:=by omega
     have:1<=(L.filter fun x=>x.card=4/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,h4e,hvA0⟩⟩;omega
    have hb_ca:1<=b c_a:=by
     rw [hb_def c_a];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,hA0c,hA0_card3⟩⟩
    have hw_ca3:w c_a=3:=by have:=hw_eq c_a;omega
    rcases hm_ge4 with h|h
    . have:=hm_le3_of_w3 c_a c₁ hw_ca3;omega
    . have:=hm_le3_of_w3 c_a c₂ hw_ca3;omega
   ·
    by_contra hlt
    have hInS1:InS.card=1:=by change InS.card=_ at hinS;omega
    have hZ3:3<=Zero.card:=by omega
    obtain ⟨c_a,hc_a⟩:=cpp (by omega:0 < InS.card)
    have hvca:v∈S c_a:=(mfp hc_a).2;have hca_notZ:c_a∉Zero:=fun h=>(mfp (mfp h).1).2 hvca
    have ha_ca:1<=a c_a:=by
     rw [hS_def c_a,mbu_] at hvca
     obtain ⟨A0,hA0f,hvA0⟩:=hvca
     obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
     have h4:=hb4 A0.1 hA0L
     have hA0_card4:A0.1.card=4:=by
      by_contra hne4
      have:1<=(L.filter fun x=>x.card=3/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
      omega
     rw [ha_def c_a];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,(mfp hA0f).2,hA0_card4⟩⟩
    have hw_ca4:4<=w c_a:=by have:=hw_eq c_a;omega
    have hZ_sum:Zero.card*9+w c_a+(5 - Zero.card)*3<=∑ c:Fin 6,w c:=by
     have hU:Zero⊆univ.erase c_a:=fun c hc=>mer ⟨fun h=>hca_notZ (h▸hc),mu_ c⟩;have hsp1:=sum_erase_add univ w (mu_ c_a)
     have hsp2:∑ c∈univ.erase c_a,w c=(∑ c∈Zero,w c)+∑ c∈(univ.erase c_a) \ Zero,w c:=by
      rw [← sum_union disjoint_sdiff,union_sdiff_of_subset hU]
     have h1:Zero.card*9<=∑ c∈Zero,w c:=by
      calc Zero.card*9=∑ _c∈Zero,9:=by simp
       _ ≤ ∑ c∈Zero,w c:=sls_ fun c hc=>by have:=hZ_w c hc;omega
     have h2:((univ.erase c_a) \ Zero).card*3<=∑ c∈(univ.erase c_a) \ Zero,w c:=by
      calc ((univ.erase c_a) \ Zero).card*3=∑ _c∈(univ.erase c_a) \ Zero,3:=by simp
       _ ≤ ∑ c∈(univ.erase c_a) \ Zero,w c:=sls_ fun c _=>hw_ge3 c
     have hc2:((univ.erase c_a) \ Zero).card=5 - Zero.card:=by
      rw [csos hU,ceom (mu_ c_a),cuniv,fcf]
     omega
    have hw_ca_eq4:w c_a=4:=by have:=hw_eq c_a;omega
    have hinw4:1<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\w (c3 A)=4).card:=by
     rw [hS_def c_a,mbu_] at hvca
     obtain ⟨A0,hA0f,hvA0⟩:=hvca
     obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
     have h4:=hb4 A0.1 hA0L
     have hA0_card4:A0.1.card=4:=by
      by_contra hne4
      have:1<=(L.filter fun x=>x.card=3/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
      omega
     exact cpr_ ⟨A0,mfr ⟨mat_ _ _,hvA0,hA0_card4,(mfp hA0f).2.symm▸hw_ca_eq4⟩⟩
    have hZ_w11:∀ c∈Zero,11<=w c:=fun c hc=>by
     have hwc9:9<=w c:=by have:=hZ_w c hc;omega
     have hm3:3<=a c+b c:=by have:=hw_eq c;have:=ha_le2 c;omega
     have hb0:=hbon v c (mfp (mfp hc).1).2;have hav0:((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card=0:=(mfp hc).2
     have hbf : 2<=min 3 (max ((if 9<=w c then a c else 0)+(if 8<=w c then b c else 0)) (if a c=2 then 1 else 0)):=by
      rw [if_pos hwc9,if_pos (by omega:8<=w c)];omega
     have hmul:2<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\w (c3 A)=4).card *
      min 3 (max ((if 9<=w c then a c else 0)+(if 8<=w c then b c else 0)) (if a c=2 then 1 else 0)) :=
      calc 2=1*2:=by norm_num
       _ ≤ _:=Nat.mul_le_mul hinw4 hbf
     omega
    have hZ_sum11:=hw_ge_lb Zero 11 hZ_w11;omega
   ·
    by_contra hlt
    have hInS2:InS.card=2:=by change InS.card=_ at hinS;omega
    have hZ3:3<=Zero.card:=by omega
    by_cases hex3:∃ c∈InS,w c=3
    . obtain ⟨c_a,hc_a,hwa3⟩:=hex3
      have hvca:v∈S c_a:=(mfp hc_a).2
      have hinw3:1<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\w (c3 A)=3).card:=by
       rw [hS_def c_a,mbu_] at hvca
       obtain ⟨A0,hA0f,hvA0⟩:=hvca
       obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
       have h4:=hb4 A0.1 hA0L
       have hA0_card3:A0.1.card=3:=by
        by_contra hne3
        have:1<=(L.filter fun x=>x.card=4/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
        omega
       exact cpr_ ⟨A0,mfr ⟨mat_ _ _,hvA0,hA0_card3,(mfp hA0f).2.symm▸hwa3⟩⟩
      have hZ_w10:∀ c∈Zero,10<=w c:=fun c hc=>by
       have hwc8:8<=w c:=by have:=hZ_w c hc;omega
       have hm2:2<=a c+b c:=by have:=hw_eq c;have:=ha_le2 c;omega
       have hb0:=hbon v c (mfp (mfp hc).1).2;have hav0:((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card=0:=(mfp hc).2
       have hbf : 2<=min 2 ((if 8<=w c then a c else 0)+(if 7<=w c then b c else 0)):=by
        rw [if_pos hwc8,if_pos (by omega:7<=w c)];omega
       have hmul:2<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\w (c3 A)=3).card *
        min 2 ((if 8<=w c then a c else 0)+(if 7<=w c then b c else 0)) :=
        calc 2=1*2:=by norm_num
         _ ≤ _:=Nat.mul_le_mul hinw3 hbf
       omega
      have hsum10:=hw_ge_lb Zero 10 hZ_w10;omega
    . push Not at hex3
      have hInS_w6:∀ c∈InS,6<=w c:=fun c hc=>by
       have hvca:v∈S c:=(mfp hc).2;rw [hS_def c,mbu_] at hvca
       obtain ⟨A0,hA0f,hvA0⟩:=hvca
       obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
       have h4:=hb4 A0.1 hA0L
       have hA0_card3:A0.1.card=3:=by
        by_contra hne3
        have:1<=(L.filter fun x=>x.card=4/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
        omega
       have hbc:1<=b c:=by
        rw [hb_def c];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,(mfp hA0f).2,hA0_card3⟩⟩
       have hwe:=hw_eq c;have hne3:=hex3 c hc
       rcases Nat.eq_zero_or_pos (a c) with ha0|ha1<;>omega
      have hdisj:Disjoint Zero InS:=dlp fun c h1 h2 =>
       (mfp (mfp h1).1).2 (mfp h2).2
      have hsum_part:(∑ c∈Zero,w c)+(∑ c∈InS,w c)+(∑ c∈univ \ (Zero∪InS),w c)=∑ c:Fin 6,w c:=by
       rw [← sum_union hdisj,← sum_union disjoint_sdiff,union_sdiff_of_subset (suniv _)]
      have h1:Zero.card*8<=∑ c∈Zero,w c:=by
       calc Zero.card*8=∑ _c∈Zero,8:=by simp
        _ ≤ ∑ c∈Zero,w c:=sls_ fun c hc=>by have:=hZ_w c hc;omega
      have h2:InS.card*6<=∑ c∈InS,w c:=by
       calc InS.card*6=∑ _c∈InS,6:=by simp
        _ ≤ ∑ c∈InS,w c:=sls_ hInS_w6
      have h3:(univ \ (Zero∪InS)).card*3<=∑ c∈univ \ (Zero∪InS),w c:=by
       calc (univ \ (Zero∪InS)).card*3=∑ _c∈univ \ (Zero∪InS),3:=by simp
        _ ≤ ∑ c∈univ \ (Zero∪InS),w c:=sls_ fun c _=>hw_ge3 c
      have hc3':(univ \ (Zero∪InS)).card=6 - (Zero.card+InS.card):=by
       rw [csos (suniv _),cuniv,fcf,cuod hdisj]
      have htot:Zero.card+InS.card<=6:=by
       rw [← cuod hdisj];exact (clc (suniv _)).trans (by simp)
      omega
 ·
  intro v hvP h12
  have hInS0:(univ.filter fun c:Fin 6=>v∈S c).card=0:=by
   have hin:=iscd L L3 hL3_def hb4 c3 hc3 S hS_def v
   rcases htypes v hvP with ⟨hd4,hd3,_⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩<;>omega
  let Z12:=univ.filter fun c:Fin 6=>((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card=0
  have hZ_m4:∀ c∈Z12,4<=a c+b c:=fun c hc=>by
   have hvS:v∉S c:=fun h=>by
    have:1<=(univ.filter fun c':Fin 6=>v∈S c').card:=cpr_ ⟨c,mfr ⟨mu_ c,h⟩⟩;omega
   have h1:=avail_ge_d2_sub_w L hlin (S c) v hvS;have h2:=(mfp hc).2;rw [← hw_def c] at h1;have hwe:=hw_eq c;have ha2:=ha_le2 c
   rcases Nat.eq_zero_or_pos (a c) with ha0|ha1
   . omega
   . by_cases ha1e:a c=1<;>omega
  have hZ_le1:Z12.card<=1:=by
   by_contra hgt
   have h2:2<=Z12.card:=by omega
   have hsp:∑ c:Fin 6,(a c+b c)=(∑ c∈Z12,(a c+b c))+∑ c∈univ \ Z12,(a c+b c):=by
    rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (suniv Z12)]
   have h1:Z12.card*4<=∑ c∈Z12,(a c+b c):=by
    calc Z12.card*4=∑ _c∈Z12,4:=by simp
     _ ≤ ∑ c∈Z12,(a c+b c):=sls_ hZ_m4
   have h3:(6 - Z12.card)*1<=∑ c∈univ \ Z12,(a c+b c):=by
    have hc:(univ \ Z12).card=6 - Z12.card:=by
     rw [csos (suniv Z12),cuniv,fcf]
    calc (6 - Z12.card)*1=∑ _c∈univ \ Z12,1:=by simp [hc]
     _ ≤ ∑ c∈univ \ Z12,(a c+b c):=sls_ fun c _=>hm_ge1 c
   have hZle6:Z12.card<=6:=(clc (suniv Z12)).trans (by simp);omega
  have hPosZ:(univ.filter fun c:Fin 6=>1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card).card+Z12.card=6:=by
   have hu:(univ.filter fun c:Fin 6=>1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card)∪Z12=univ:=by
    ext c;simp only [Z12,mn_,mf_,mu_,ta_,iff_true];omega
   have hd:Disjoint (univ.filter fun c:Fin 6=>1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card) Z12 :=
    dlp fun c h1 h2=>by
     have:=(mfp h1).2;have:=(mfp h2).2;omega
   rw [← cuod hd,hu,cuniv,fcf]
  omega
private lemma esh_ (P:B13) (avail:Fin 13->Fin 6->ℕ)
 (need:Fin 13->ℕ) (cap:Fin 6->ℕ)
 (hneed_le:∀ v∈P,need v<=(univ.filter fun c:Fin 6=>1<=avail v c).card)
 (hhall:∀ T:Finset (Fin 6),(∀ c∈T,cap c < P.card)->(∀ c∈T,∃ v∈P,1<=avail v c)->T.Nonempty →
  ∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)<=∑ c∈T,cap c) :
 ∃ A:Fin 6->B13,
  (∀ c,A c⊆P) ∧
  (∀ c,∀ v∈A c,1<=avail v c) ∧
  (∀ v∈P,(univ.filter fun c:Fin 6=>v∈A c).card=need v) ∧
  (∀ c,(A c).card<=cap c):=by
 let Valid0:(Fin 6->B13)->Prop:=fun A =>
  (∀ c,A c⊆P) ∧
  (∀ c,∀ v∈A c,1<=avail v c) ∧
  (∀ v∈P,(univ.filter fun c:Fin 6=>v∈A c).card=need v)
 let ov:(Fin 6->B13)->ℕ:=fun A=>∑ c:Fin 6,((A c).card - cap c)
 have hex0:∃ n:ℕ,∃ A:Fin 6->B13,Valid0 A/\ov A=n:=by
  have hpick:∀ v∈P,∃ Cv:Finset (Fin 6),
   (∀ c∈Cv,1<=avail v c)/\Cv.card=need v:=fun v hv=>by
   obtain ⟨T,hTs,hTc⟩:=exists_subset_card_eq (hneed_le v hv)
   exact ⟨T,fun c hc=>(mfp (hTs hc)).2,hTc⟩
  let A0 : Fin 6->B13:=fun c=>P.filter fun v=>if hv : v∈P then c∈(hpick v hv).choose else False
  refine ⟨ov A0,A0,⟨fun c=>fs _ _,fun c v hv=>?_,fun v hv=>?_⟩,rfl⟩
  . have hvP:=(mfp hv).1
    have hc:=(mfp hv).2;rw [dif_pos hvP] at hc;exact (hpick v hvP).choose_spec.1 c hc
  . have heq:(univ.filter fun c:Fin 6=>v∈A0 c)=(hpick v hv).choose:=by ext c;simp [A0,hv]
    rw [heq];exact (hpick v hv).choose_spec.2
 let m_min:=Nat.find hex0
 obtain ⟨A,hAV,hAov⟩:=Nat.find_spec hex0
 have hmin:∀ A':Fin 6->B13,Valid0 A'->m_min<=ov A':=fun A' hA' =>
  Nat.find_min' hex0 ⟨A',hA',rfl⟩
 by_cases hm0:m_min=0
 . refine ⟨A,hAV.1,hAV.2.1,hAV.2.2,fun c=>?_⟩
   have h0:∑ c':Fin 6,((A c').card - cap c')=0:=hm0▸hAov;have hle:=single_le_sum (f:=fun c':Fin 6=>(A c').card - cap c') (fun _ _=>Nat.zero_le _) (mu_ c);omega
 ·
  have hno_path:∀ (r:ℕ) (B:Fin 6->B13),Valid0 B->ov B=m_min →
   ∀ (f:Fin (r+1)->Fin 6),Function.Injective f →
   cap (f ⟨0,by omega⟩) < (B (f ⟨0,by omega⟩)).card →
   (∀ i:Fin r,∃ v∈B (f ⟨i.1,by omega⟩),1<=avail v (f ⟨i.1+1,by omega⟩)/\v∉B (f ⟨i.1+1,by omega⟩)) →
   cap (f ⟨r,by omega⟩)<=(B (f ⟨r,by omega⟩)).card:=by
   intro r
   induction r with
   | zero =>
     intro B _ _ f _ h0 _;exact le_of_lt h0
   | succ k ih =>
     intro B hBV hBov f hfinj h0 hstep
     by_contra hlt
     push Not at hlt
     let f_pre:Fin (k+1)->Fin 6:=fun j=>f ⟨j.1,by omega⟩
     have hfpre_inj:Function.Injective f_pre:=fun i j hij =>
      Fin.ext (by have:=Fin.mk.inj (hfinj hij);omega)
     have hfk_ge:cap (f ⟨k,by omega⟩)<=(B (f ⟨k,by omega⟩)).card :=
      ih B hBV hBov f_pre hfpre_inj h0 (fun i=>hstep ⟨i.1,by omega⟩)
     let c₁:=f ⟨k,by omega⟩
     let c₂:=f ⟨k+1,by omega⟩
     have hc12:c₁≠c₂:=fun h=>by have:=Fin.mk.inj (hfinj h);omega
     obtain ⟨v,hv1,hav2,hv2⟩:=hstep ⟨k,by omega⟩
     have hvP:v∈P:=hBV.1 c₁ hv1
     let B':Fin 6->B13:=fun c =>
      if c=c₁ then (B c₁).erase v else if c=c₂ then insert v (B c₂) else B c
     have hB'V:Valid0 B':=by
      refine ⟨?_,?_,?_⟩
      . intro c;dsimp only [B'];split_ifs
        . exact (erase_subset v _).trans (hBV.1 c₁)
        . exact isub hvP (hBV.1 c₂)
        . exact hBV.1 c
      . intro c u hu;dsimp only [B'] at hu;split_ifs at hu with k1 k2
        . subst k1;exact hBV.2.1 c₁ u (mome hu)
        . subst k2;rcases mi_.mp hu with rfl|hu';exact hav2;exact hBV.2.1 c₂ u hu'
        . exact hBV.2.1 c u hu
      . intro u huP
        by_cases huv:u=v
        . subst huv
          have h1:(univ.filter fun c:Fin 6=>u∈B' c)=insert c₂ ((univ.filter fun c:Fin 6=>u∈B c).erase c₁):=by
           ext c;simp only [B',mf_,mu_,ta_,mi_,me_]
           by_cases h1c:c=c₁
           . subst h1c;simp [hc12]
           . by_cases h2c:c=c₂
             . subst h2c;simp [hc12.symm]
             . simp [h1c,h2c]
          rw [h1];have hc2not:c₂∉(univ.filter fun c:Fin 6=>u∈B c).erase c₁:=fun h=>hv2 (mfp (mep h).2).2;have hc1in:c₁∈univ.filter fun c:Fin 6=>u∈B c:=mfr ⟨mu_ c₁,hv1⟩;rw [cinm hc2not,ceom hc1in,hBV.2.2 u huP]
          have hpos:1<=need u:=by rw [← hBV.2.2 u huP];exact cpr_ ⟨c₁,hc1in⟩
          omega
        . have h1:(univ.filter fun c:Fin 6=>u∈B' c)=univ.filter fun c:Fin 6=>u∈B c:=by
           ext c;simp only [B',mf_,mu_,ta_];split_ifs with k1 k2
           . subst k1;exact me_.trans (by simp [huv])
           . subst k2;exact mi_.trans (by simp [huv])
           . rfl
          rw [h1,hBV.2.2 u huP]
     have hS:=sum_update_two (fun c=>(B c).card - cap c) (fun c=>(B' c).card - cap c) c₁ c₂ hc12
      (fun c h1 h2=>by simp [B',h1,h2])
     have hB1:(B' c₁).card+1=(B c₁).card:=by
      have hv1':v∈B c₁:=hv1
      have:B' c₁=(B c₁).erase v:=by simp [B']
      rw [this,ceom hv1'];have hpos1:0 < (B c₁).card:=cpr_ ⟨v,hv1'⟩;omega
     have hB2:(B' c₂).card=(B c₂).card+1:=by
      have:B' c₂=insert v (B c₂):=by simp [B',hc12.symm]
      rw [this,cinm hv2]
     have hlt2:(B c₂).card < cap c₂:=hlt;have hge1:cap c₁<=(B c₁).card:=hfk_ge
     have hov2:(B' c₂).card - cap c₂=0/\(B c₂).card - cap c₂=0:=by omega
     by_cases hgt1:cap c₁ < (B c₁).card
     . have hov_lt:ov B' < m_min:=by dsimp only [ov] at hBov ⊢;omega
       have:=hmin B' hB'V;omega
     . have heq1:(B c₁).card=cap c₁:=by omega
       have hov_eq:ov B'=m_min:=by dsimp only [ov] at hBov ⊢;omega
       have hstep':∀ i:Fin k,∃ u∈B' (f_pre ⟨i.1,by omega⟩),
        1<=avail u (f_pre ⟨i.1+1,by omega⟩)/\u∉B' (f_pre ⟨i.1+1,by omega⟩):=by
        intro i
        obtain ⟨u,hu1,hau,hu2⟩:=hstep ⟨i.1,by omega⟩
        have hne1:f_pre ⟨i.1,by omega⟩≠c₁:=fun h=>by
         dsimp only [f_pre,c₁] at h;have hi:=i.2;have:=Fin.mk.inj (hfinj h);omega
        have hne2:f_pre ⟨i.1,by omega⟩≠c₂:=fun h=>by
         dsimp only [f_pre,c₂] at h;have hi:=i.2;have:=Fin.mk.inj (hfinj h);omega
        have hne3:f_pre ⟨i.1+1,by omega⟩≠c₂:=fun h=>by
         dsimp only [f_pre,c₂] at h;have hi:=i.2;have:=Fin.mk.inj (hfinj h);omega
        have hmem1:u∈B' (f_pre ⟨i.1,by omega⟩):=by
         change u∈(if f_pre ⟨i.1,by omega⟩=c₁ then (B c₁).erase v else if f_pre ⟨i.1,by omega⟩=c₂ then insert v (B c₂) else B (f_pre ⟨i.1,by omega⟩))
         rw [if_neg hne1,if_neg hne2];exact hu1
        refine ⟨u,hmem1,hau,?_⟩
        change u∉(if f_pre ⟨i.1+1,by omega⟩=c₁ then (B c₁).erase v else if f_pre ⟨i.1+1,by omega⟩=c₂ then insert v (B c₂) else B (f_pre ⟨i.1+1,by omega⟩))
        by_cases hk1:f_pre ⟨i.1+1,by omega⟩=c₁
        . rw [if_pos hk1]
          have hu2':u∉B c₁:=by convert hu2 using 2;exact congrArg B hk1.symm
          exact fun h=>hu2' (mome h)
        . rw [if_neg hk1,if_neg hne3];exact hu2
       have h0':cap (f_pre ⟨0,by omega⟩) < (B' (f_pre ⟨0,by omega⟩)).card:=by
        have hne1:f_pre ⟨0,by omega⟩≠c₁:=fun h=>by
         have h0_c1:cap c₁ < (B c₁).card:=h▸h0;omega
        have hne2:f_pre ⟨0,by omega⟩≠c₂:=fun h=>by have:=Fin.mk.inj (hfinj h);omega
        change cap (f_pre ⟨0,by omega⟩) < (if f_pre ⟨0,by omega⟩=c₁ then (B c₁).erase v else if f_pre ⟨0,by omega⟩=c₂ then insert v (B c₂) else B (f_pre ⟨0,by omega⟩)).card
        rw [if_neg hne1,if_neg hne2];exact h0
       have hcontra:=ih B' hB'V hov_eq f_pre hfpre_inj h0' hstep'
       have hfk_eq:f_pre ⟨k,by omega⟩=c₁:=rfl
       rw [hfk_eq] at hcontra;omega
  let T:=univ.filter fun c:Fin 6 =>
   ∃ (r:ℕ) (f:Fin (r+1)->Fin 6),Function.Injective f ∧
    cap (f ⟨0,by omega⟩) < (A (f ⟨0,by omega⟩)).card ∧
    f ⟨r,by omega⟩=c ∧
    ∀ i:Fin r,∃ v∈A (f ⟨i.1,by omega⟩),1<=avail v (f ⟨i.1+1,by omega⟩)/\v∉A (f ⟨i.1+1,by omega⟩)
  have hT_ge:∀ c∈T,cap c<=(A c).card:=fun c hc=>by
   obtain ⟨r,f,hinj,h0,hlast,hst⟩:=(mfp hc).2
   rw [← hlast];exact hno_path r A hAV hAov f hinj h0 hst
  have hCover_sub:∀ c:Fin 6,cap c < (A c).card->c∈T:=fun c hc=>by
   refine mfr ⟨mu_ c,0,fun _=>c,fun i j _=>Fin.ext (by have:=i.2;have:=j.2;omega),hc,rfl,fun i=>Fin.elim0 i⟩
  have hex_over:∃ c₀:Fin 6,cap c₀ < (A c₀).card:=by
   by_contra h;push Not at h
   have h0:ov A=0:=sum_eq_zero fun c _=>by have:=h c;omega
   omega
  have hT_closed:∀ c₁∈T,∀ v∈A c₁,∀ c₂:Fin 6,c₂∉T->1<=avail v c₂->v∈A c₂:=by
   intro c₁ hc1 v hv1 c₂ hc2n hav2
   by_contra hv2
   obtain ⟨r,f,hinj,h0,hlast,hst⟩:=(mfp hc1).2
   have hc2_not_f:∀ j:Fin (r+1),f j≠c₂:=fun j hfj=>by
    apply hc2n
    let g:Fin (j.1+1)->Fin 6:=fun i=>f ⟨i.1,by omega⟩
    refine mfr ⟨mu_ c₂,j.1,g,fun a b hab=>Fin.ext (by have:=Fin.mk.inj (hinj hab);omega),
     h0,hfj,fun i=>hst ⟨i.1,by omega⟩⟩
   let f' : Fin (r+2)->Fin 6:=fun j=>if h : j.1 < r+1 then f ⟨j.1,h⟩ else c₂
   have hf'inj:Function.Injective f':=fun i j hij=>by
    dsimp only [f'] at hij;split_ifs at hij with hi hj hj
    . exact Fin.ext (Fin.mk.inj (hinj hij))
    . exact absurd hij (hc2_not_f _)
    . exact absurd hij.symm (hc2_not_f _)
    . exact Fin.ext (by have:=i.2;have:=j.2;omega)
   apply hc2n
   refine mfr ⟨mu_ c₂,r+1,f',hf'inj,?_,?_,?_⟩
   . simpa [f'] using h0
   . simp [f']
   . intro i
     have hi_lt:i.1 < r+1:=i.2
     by_cases hi:i.1 < r
     . have h1:f' ⟨i.1,by omega⟩=f ⟨i.1,by omega⟩:=dif_pos (show i.1 < r+1 by omega)
       have h2:f' ⟨i.1+1,by omega⟩=f ⟨i.1+1,by omega⟩:=dif_pos (show i.1+1 < r+1 by omega)
       rw [h1,h2];exact hst ⟨i.1,hi⟩
     . have hi_eq:i.1=r:=by omega
       have h1:f' ⟨i.1,by omega⟩=c₁:=by
        have hd:f' ⟨i.1,by omega⟩=f ⟨i.1,by omega⟩:=dif_pos (show i.1 < r+1 by omega)
        rw [hd];convert hlast using 2;exact Fin.ext hi_eq
       have h2:f' ⟨i.1+1,by omega⟩=c₂:=dif_neg (show ¬ (i.1+1 < r+1) by omega)
       rw [h1,h2];exact ⟨v,hv1,hav2,hv2⟩
  let T':=T.filter fun c=>cap c < P.card
  have hT'_ne:T'.Nonempty:=by
   obtain ⟨c₀,hc₀⟩:=hex_over
   have hc0P:(A c₀).card<=P.card:=clc (hAV.1 c₀)
   exact ⟨c₀,mfr ⟨hCover_sub c₀ hc₀,by omega⟩⟩
  have hT_diff_full:∀ c∈T,c∉T'->A c=P/\cap c=P.card:=fun c hcT hcn=>by
   have hge:P.card<=cap c:=by by_contra h;exact hcn (mfr ⟨hcT,by omega⟩)
   have hle1:cap c<=(A c).card:=hT_ge c hcT;have hle2:(A c).card<=P.card:=clc (hAV.1 c)
   exact ⟨eoscl (hAV.1 c) (by omega),by omega⟩
  have hT'_closed:∀ c₁∈T',∀ v∈A c₁,∀ c₂:Fin 6,c₂∉T'->1<=avail v c₂->v∈A c₂:=by
   intro c₁ hc1 v hv1 c₂ hc2n hav2
   by_cases hc2T:c₂∈T
   . rw [(hT_diff_full c₂ hc2T hc2n).1];exact hAV.1 c₁ hv1
   . exact hT_closed c₁ (mfp hc1).1 v hv1 c₂ hc2T hav2
  have hsum_strict:∑ c∈T',cap c < ∑ c∈T',(A c).card:=by
   obtain ⟨c₀,hc₀⟩:=hex_over
   have hc0T':c₀∈T':=mfr ⟨hCover_sub c₀ hc₀,lt_of_lt_of_le hc₀ (clc (hAV.1 c₀))⟩;exact sum_lt_sum (fun c hc=>hT_ge c (mfp hc).1) ⟨c₀,hc0T',hc₀⟩
  have hdbl:∑ c∈T',(A c).card=∑ v∈P,(T'.filter fun c=>v∈A c).card:=by
   trans ∑ c∈T',∑ v∈P,if v∈A c then 1 else 0
   . refine sc_ rfl fun c _=>?_
     rw [sum_boole,Nat.cast_id]
     congr 1;ext v;simp only [mf_];exact ⟨fun h=>⟨hAV.1 c h,h⟩,fun h=>h.2⟩
   . rw [sum_comm];refine sc_ rfl fun v _=>?_;rw [sum_boole,Nat.cast_id]
  have hpt:∀ v∈P,(T'.filter fun c=>v∈A c).card<=need v - (univ.filter fun c:Fin 6=>c∉T'/\1<=avail v c).card:=by
   intro v hvP
   by_cases h0:(T'.filter fun c=>v∈A c).card=0
   . omega
   . obtain ⟨c₁,hc1⟩:=cpp (by omega:0 < (T'.filter fun c=>v∈A c).card)
     have hpart:(T'.filter fun c=>v∈A c).card+((univ \ T').filter fun c=>v∈A c).card=need v:=by
      rw [← hAV.2.2 v hvP,← cuod]
      . congr 1;ext c;simp only [mn_,mf_,md_,mu_,ta_];tauto
      . exact dlp fun c h1 h2=>(mdp (mfp h2).1).2 (mfp h1).1
     have hsub:(univ.filter fun c:Fin 6=>c∉T'/\1<=avail v c)⊆(univ \ T').filter fun c=>v∈A c:=by
      intro c₂ hc2
      obtain ⟨_,hc2n,hav2⟩:=mfp hc2
      exact mfr ⟨mdr ⟨mu_ c₂,hc2n⟩,
       hT'_closed c₁ (mfp hc1).1 v (mfp hc1).2 c₂ hc2n hav2⟩
     have hle:=clc hsub;omega
  have hT'_pos:∀ c∈T',∃ v∈P,1<=avail v c:=fun c hc=>by
   obtain ⟨r,f,hinj,h0,hlast,hst⟩:=(mfp (mfp hc).1).2
   cases r with
   | zero =>
     have hpos:0 < (A c).card:=by rw [← hlast];omega
     obtain ⟨v,hv⟩:=cpp hpos
     exact ⟨v,hAV.1 c hv,hAV.2.1 c v hv⟩
   | succ k =>
     obtain ⟨v,hv1,hav2,_⟩:=hst ⟨k,by omega⟩
     have hlast':f ⟨k+1,by omega⟩=c:=hlast
     rw [hlast'] at hav2;exact ⟨v,hAV.1 _ hv1,hav2⟩
  have hhall_fail:=hhall T' (fun c hc=>(mfp hc).2) hT'_pos hT'_ne
  have hle_sum:∑ c∈T',(A c).card<=∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T'/\1<=avail v c).card):=by
   rw [hdbl];exact sls_ hpt
  omega
private lemma seg_ (L L3:Finset B13) (hL3_def:L3=L.filter fun b=>3<=b.card)
 (hsize:∀ a∈L,2<=a.card)
 (hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1)
 (hcov:∀ i j:Fin 13,i≠j->∃ e∈L,i∈e/\j∈e)
 (hb4:∀ b∈L,b.card<=4)
 (hn4:(L.filter fun b=>b.card=4).card=5)
 (hW12:12<=(L3.biUnion id).card)
 (hL3_lo:10<=L3.card) (hL3_hi:L3.card<=11)
 (hno3:¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
  b₁.card=4/\b₂.card=4/\b₃.card=4 ∧
  Disjoint b₁ b₂/\Disjoint b₁ b₃/\Disjoint b₂ b₃)
 (c3:↑L3->Fin 6) (hc3:∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B)
 (S:Fin 6->B13) (hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1)
 (a b w:Fin 6->ℕ)
 (ha_def:∀ c,a c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card)
 (hb_def:∀ c,b c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card)
 (hw_def:∀ c,w c=(S c).card)
 (hw_eq:∀ c,w c=4*a c+3*b c)
 (ha_le2:∀ c,a c<=2)
 (hsum_a:∑ c:Fin 6,a c=5)
 (hsum_b:∑ c:Fin 6,b c=(L.filter fun x=>x.card=3).card)
 (hw_ge3:∀ c,3<=w c)
 (hw2_inter:∀ (c₁ c₂:Fin 6) (A:↑L3),c3 A=c₁->w c₂+A.1.card < w c₁->(A.1∩S c₂).Nonempty)
 (hlight_one:∀ c,w c<=4->(L3.attach.filter fun A=>c3 A=c).card=1)
 (hm_le3_of_w3:∀ cL cH:Fin 6,w cL=3->a cH+b cH<=3)
 (s:Fin 13)
 (hsP:s∈univ.filter fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card)
 (hs00:∀ v∈univ.filter (fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card),
  (L.filter fun e=>e.card=2/\v∈e).card=12->v=s) :
 let P:=univ.filter fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card
 let avail:=fun (v:Fin 13) (c:Fin 6) =>
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card
 let need:=fun v:Fin 13 =>
  if v=s then (L.filter fun e=>e.card=2/\v∈e).card - 7
  else (L.filter fun e=>e.card=2/\v∈e).card - 6
 let cap:=fun c:Fin 6=>2*((13 - w c) / 2)
 ∃ A:Fin 6->B13,
  (∀ c,A c⊆P) ∧
  (∀ c,∀ v∈A c,1<=avail v c) ∧
  (∀ v∈P,(univ.filter fun c:Fin 6=>v∈A c).card=need v) ∧
  (∀ c,(A c).card<=cap c):=by
 intro P avail need cap
 have ⟨hcu10,hcu12⟩:=cugn L L3 hL3_def hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi hno3
  c3 hc3 S hS_def a b w ha_def hb_def hw_def hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw2_inter hlight_one hm_le3_of_w3
 have hPb:=pcb56 L hsize hlin hcov hb4 hn4 (hL3_def▸hW12) (hL3_def▸hL3_lo) (hL3_def▸hL3_hi);dsimp only at hPb
 obtain ⟨hn3_rng,hc00_le1,h3w0_w1,htypes,hpair,hP_le5,hP_le4⟩:=hPb
 have hP_le5_all:P.card<=5:=by
  by_cases h5:(L.filter fun b=>b.card=3).card=5
  . exact hP_le5 h5
  . exact (hP_le4 (by omega)).trans (by omega)
 have hsum_w:∑ c:Fin 6,w c=20+3*(L.filter fun x=>x.card=3).card:=by
  calc ∑ c:Fin 6,w c=∑ c:Fin 6,(4*a c+3*b c):=sc_ rfl fun c _=>hw_eq c
   _ = 4*∑ c:Fin 6,a c+3*∑ c:Fin 6,b c:=by rw [sum_add_distrib,← mul_sum,← mul_sum]
   _ = 20+3*(L.filter fun x=>x.card = 3).card:=by rw [hsum_a,hsum_b]
 have hneed_le:∀ v∈P,need v<=(univ.filter fun c:Fin 6=>1<=avail v c).card:=fun v hvP=>by
  rcases htypes v hvP with ⟨_,_,h12⟩|⟨_,_,h10⟩|⟨_,_,h9⟩|⟨_,_,h8⟩
  . have hvs:v=s:=hs00 v hvP h12
    have h:=hcu12 v hvP h12;dsimp only [need,avail];rw [if_pos hvs];omega
  . have h:=hcu10 v hvP (by omega);dsimp only [need,avail];split_ifs<;>omega
  . have h:=hcu10 v hvP (by omega);dsimp only [need,avail];split_ifs<;>omega
  . have h:=hcu10 v hvP (by omega);dsimp only [need,avail];split_ifs<;>omega
 have hbon:∀ v c,v∉S c →
  (L.filter fun e=>e.card=2/\v∈e).card +
   (L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\w (c3 A)=3).card *
    min 2 ((if 8<=w c then a c else 0)+(if 7<=w c then b c else 0)) +
   (L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\w (c3 A)=4).card *
    min 3 (max ((if 9<=w c then a c else 0)+(if 8<=w c then b c else 0)) (if a c=2 then 1 else 0)) ≤
   avail v c+w c:=by
  intro v c hvS
  have h:=ageb L L3 hL3_def hlin hno3 c3 hc3 S hS_def a b ha_def hb_def
   (fun c₁ c₂ A h1 h2=>hw2_inter c₁ c₂ A h1 (by rw [hw_def c₁,hw_def c₂];exact h2))
   (fun c' hc'=>hlight_one c' (by rw [hw_def c'];exact hc')) v c hvS
  dsimp only at h;have hrew:∀ c',(S c').card=w c':=fun c'=>(hw_def c').symm
  simp_rw [hrew] at h
  dsimp only [avail];omega
 have hw_sum2:∀ (U1 U2:Finset (Fin 6)) (t1 t2:ℕ),Disjoint U1 U2 →
  (∀ c∈U1,t1<=w c)->(∀ c∈U2,t2<=w c) →
  U1.card*t1+U2.card*t2+(6 - (U1.card+U2.card))*3<=∑ c:Fin 6,w c:=by
  intro U1 U2 t1 t2 hd h1 h2
  have htot:U1.card+U2.card<=6:=by
   rw [← cuod hd];exact (clc (suniv _)).trans (by simp)
  have hsp:(∑ c∈U1,w c)+(∑ c∈U2,w c)+(∑ c∈univ \ (U1∪U2),w c)=∑ c:Fin 6,w c:=by
   rw [← sum_union hd,← sum_union disjoint_sdiff,union_sdiff_of_subset (suniv _)]
  have s1:U1.card*t1<=∑ c∈U1,w c:=calc U1.card*t1=∑ _c∈U1,t1:=by simp
   _ ≤ _:=sls_ h1
  have s2:U2.card*t2<=∑ c∈U2,w c:=calc U2.card*t2=∑ _c∈U2,t2:=by simp
   _ ≤ _:=sls_ h2
  have s3:(6 - (U1.card+U2.card))*3<=∑ c∈univ \ (U1∪U2),w c:=by
   have hc:(univ \ (U1∪U2)).card=6 - (U1.card+U2.card):=by
    rw [csos (suniv _),cuniv,fcf,cuod hd]
   calc (6 - (U1.card+U2.card))*3=∑ _c∈univ \ (U1∪U2),3:=by simp [hc]
    _ ≤ _:=sls_ fun c _=>hw_ge3 c
  omega
 apply esh_ P avail need cap hneed_le
 intro T hTcap hTpos hTne
 have hTw11:∀ c∈T,w c<=11:=fun c hc=>by
  obtain ⟨v,_,hav⟩:=hTpos c hc
  have hle:=avail_le_sub_w L hlin v (S c) (not_mem_S_of_avail_pos L (S c) v hav);rw [← hw_def c] at hle;dsimp only [avail] at hav;omega
 have hTw8:∀ c∈T,8<=w c:=fun c hc=>by
  have h:=hTcap c hc;dsimp only [cap] at h;omega
 have hT_rle:∀ v∈P,need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card<=T.card:=fun v hvP=>by
  have h1:=hneed_le v hvP
  have hsub:(univ.filter fun c:Fin 6=>1<=avail v c) ⊆
   (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c)∪T:=fun c hc=>by
   by_cases hcT:c∈T
   . exact mem_union_right _ hcT
   . exact mem_union_left _ (mfr ⟨mu_ c,hcT,(mfp hc).2⟩)
  have h2:=(clc hsub).trans (cule _ _);omega
 have hout_decomp:∀ v∈P,
  let Out:=univ.filter fun c:Fin 6=>c∉T/\1<=avail v c
  let InS:=univ.filter fun c:Fin 6=>c∉T/\v∈S c
  let Z:=univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0
  Out.card+InS.card+Z.card+T.card=6 ∧
  Disjoint T Z/\Disjoint T InS/\Disjoint Z InS ∧
  (∀ c∈Z,(L.filter fun e=>e.card=2/\v∈e).card<=w c) ∧
  InS.card<=(L.filter fun b=>b.card=4/\v∈b).card+(L.filter fun b=>b.card=3/\v∈b).card:=by
  intro v _ Out InS Z
  have hd1:Disjoint T Z:=dlp fun c h1 h2=>(mfp h2).2.1 h1;have hd2:Disjoint T InS:=dlp fun c h1 h2=>(mfp h2).2.1 h1;have hd3:Disjoint Z InS:=dlp fun c h1 h2=>(mfp h1).2.2.1 (mfp h2).2.2
  have hd4:Disjoint Out InS:=dlp fun c h1 h2 =>
   not_mem_S_of_avail_pos L (S c) v (mfp h1).2.2 (mfp h2).2.2
  have hd5:Disjoint Out Z:=dlp fun c h1 h2=>by
   have:=(mfp h1).2.2;have:=(mfp h2).2.2.2;omega
  have hd6:Disjoint Out T:=dlp fun c h1 h2=>(mfp h1).2.1 h2
  have hu:Out∪InS∪Z∪T=univ:=by
   ext c;simp only [Out,InS,Z,mn_,mf_,mu_,ta_,iff_true]
   by_cases hcT:c∈T
   . exact Or.inr hcT
   . by_cases hvS:v∈S c
     . exact Or.inl (Or.inl (Or.inr ⟨hcT,hvS⟩))
     . by_cases hp:1<=avail v c
       . exact Or.inl (Or.inl (Or.inl ⟨hcT,hp⟩))
       . exact Or.inl (Or.inr ⟨hcT,hvS,by omega⟩)
  have hcard:Out.card+InS.card+Z.card+T.card=6:=by
   have h1:(Out∪InS∪Z∪T).card=6:=by rw [hu,cuniv,fcf]
   rw [cuod (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd6,hd2.symm⟩,hd1.symm⟩),
    cuod (disjoint_union_left.mpr ⟨hd5,hd3.symm⟩),
    cuod hd4] at h1
   exact h1
  have hZw:∀ c∈Z,(L.filter fun e=>e.card=2/\v∈e).card<=w c:=fun c hc=>by
   have h1:=avail_ge_d2_sub_w L hlin (S c) v (mfp hc).2.2.1;have h2:=(mfp hc).2.2.2;rw [← hw_def c] at h1;dsimp only [avail] at h2;omega
  have hInSle:InS.card<=(L.filter fun b=>b.card=4/\v∈b).card+(L.filter fun b=>b.card=3/\v∈b).card:=by
   rw [← iscd L L3 hL3_def hb4 c3 hc3 S hS_def v];exact clc fun c hc=>mfr ⟨mu_ c,(mfp hc).2.2⟩
  exact ⟨hcard,hd1,hd2,hd3,hZw,hInSle⟩
 have hd2_89_zero:∀ v∈P,(L.filter fun e=>e.card=2/\v∈e).card<=9 →
  ((∀ c∈T,10<=w c)\/(T.card=1/\∑ c:Fin 6,w c=35)) →
  need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card=0:=by
  intro v hvP hle9 hcond
  by_contra hpos
  obtain ⟨hcard,hdTZ,hdTI,hdZI,hZw,hInSle⟩:=hout_decomp v hvP
  let Out:=univ.filter fun c:Fin 6=>c∉T/\1<=avail v c
  let InS:=univ.filter fun c:Fin 6=>c∉T/\v∈S c
  let Z:=univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0
  change Out.card+InS.card+Z.card+T.card=6 at hcard
  change Disjoint T Z at hdTZ
  change Disjoint T InS at hdTI
  change Disjoint Z InS at hdZI
  change ∀ c∈Z,(L.filter fun e=>e.card=2/\v∈e).card<=w c at hZw
  change InS.card<=(L.filter fun b=>b.card=4/\v∈b).card+(L.filter fun b=>b.card=3/\v∈b).card at hInSle
  change need v - Out.card≠0 at hpos
  have hTle2:T.card<=2:=by
   rcases hcond with h10|⟨h1,_⟩
   . have:=hw_sum2 T ∅ 10 0 (disjoint_empty_right T) h10 (fun _ h=>absurd h (nme _))
     simp at this;omega
   . omega
  rcases htypes v hvP with ⟨_,_,h12⟩|⟨_,_,h10⟩|⟨hd4,hd3,h9⟩|⟨hd4,hd3,h8⟩
  . omega
  . omega
  ·
   have hOut2:Out.card<=2:=by dsimp only [need] at hpos;split_ifs at hpos<;>omega
   have hInS1:InS.card<=1:=by omega
   have hZT:3<=Z.card+T.card:=by omega
   by_cases hInS0:InS.card=0
   . have hZT4:4<=Z.card+T.card:=by omega
     rcases hcond with h10|⟨h1,h35⟩
     . have:=hw_sum2 T Z 10 9 hdTZ h10 (fun c hc=>by have:=hZw c hc;omega)
       omega
     . have:=hw_sum2 T Z 8 9 hdTZ hTw8 (fun c hc=>by have:=hZw c hc;omega)
       omega
   . have hInSeq1:InS.card=1:=by omega
     obtain ⟨c_a,hc_a⟩:=cpp (by omega:0 < InS.card)
     have hvca:v∈S c_a:=(mfp hc_a).2.2
     have ha_ca:1<=a c_a:=by
      rw [hS_def c_a,mbu_] at hvca
      obtain ⟨A0,hA0f,hvA0⟩:=hvca
      obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
      have h4:=hb4 A0.1 hA0L
      have hA0_card4:A0.1.card=4:=by
       by_contra hne4
       have:1<=(L.filter fun x=>x.card=3/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
       omega
      rw [ha_def c_a];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,(mfp hA0f).2,hA0_card4⟩⟩
     have hw_ca4:4<=w c_a:=by have:=hw_eq c_a;omega
     have hca_notTZ:c_a∉T∪Z:=fun h=>by
      rcases mn_.mp h with h1|h2
      . exact disjoint_left.mp hdTI h1 hc_a
      . exact disjoint_left.mp hdZI h2 hc_a
     have hsp:(∑ c∈T,w c)+(∑ c∈Z,w c)+w c_a+(∑ c∈(univ \ (T∪Z)).erase c_a,w c)=∑ c:Fin 6,w c:=by
      have hmem:c_a∈univ \ (T∪Z):=mdr ⟨mu_ c_a,hca_notTZ⟩;have h1:=sum_erase_add (univ \ (T∪Z)) w hmem
      have h2:(∑ c∈T,w c)+(∑ c∈Z,w c)+(∑ c∈univ \ (T∪Z),w c)=∑ c:Fin 6,w c:=by
       rw [← sum_union hdTZ,← sum_union disjoint_sdiff,union_sdiff_of_subset (suniv _)]
      omega
     have hrest_c:((univ \ (T∪Z)).erase c_a).card=5 - (T.card+Z.card):=by
      have hmem:c_a∈univ \ (T∪Z):=mdr ⟨mu_ c_a,hca_notTZ⟩;rw [ceom hmem,csos (suniv _),cuniv,fcf,cuod hdTZ];omega
     have hrest_s:(5 - (T.card+Z.card))*3<=∑ c∈(univ \ (T∪Z)).erase c_a,w c:=by
      calc (5 - (T.card+Z.card))*3=∑ _c∈(univ \ (T∪Z)).erase c_a,3:=by rw [← hrest_c];simp
       _ ≤ _:=sls_ fun c _=>hw_ge3 c
     have hZs:Z.card*9<=∑ c∈Z,w c:=by
      calc Z.card*9=∑ _c∈Z,9:=by simp
       _ ≤ _:=sls_ fun c hc=>by have:=hZw c hc;omega
     rcases hcond with h10|⟨h1,h35⟩
     . have hTge1:1<=T.card:=cpr_ hTne
       have hTs:T.card*10<=∑ c∈T,w c:=by
        calc T.card*10=∑ _c∈T,10:=by simp
         _ ≤ _:=sls_ h10
       have hw_ca_eq4:w c_a=4:=by
        have hwe:=hw_eq c_a
        rcases Nat.eq_zero_or_pos (b c_a) with hb0|hb1<;>omega
       have hinw4:1<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\w (c3 A)=4).card:=by
        rw [hS_def c_a,mbu_] at hvca
        obtain ⟨A0,hA0f,hvA0⟩:=hvca
        obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
        have h4:=hb4 A0.1 hA0L
        have hA0_card4:A0.1.card=4:=by
         by_contra hne4
         have:1<=(L.filter fun x=>x.card=3/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
         omega
        exact cpr_ ⟨A0,mfr ⟨mat_ _ _,hvA0,hA0_card4,(mfp hA0f).2.symm▸hw_ca_eq4⟩⟩
       have hZ11:Z.card*11<=∑ c∈Z,w c:=by
        calc Z.card*11=∑ _c∈Z,11:=by simp
         _ ≤ ∑ c∈Z,w c:=sls_ fun c hc=>by
          have hwc9:9<=w c:=by have:=hZw c hc;omega
          have hm3:3<=a c+b c:=by have:=hw_eq c;have:=ha_le2 c;omega
          have hb0:=hbon v c (mfp hc).2.2.1;have hav0:avail v c=0:=(mfp hc).2.2.2
          have hbf : 2<=min 3 (max ((if 9<=w c then a c else 0)+(if 8<=w c then b c else 0)) (if a c=2 then 1 else 0)):=by
           rw [if_pos hwc9,if_pos (by omega:8<=w c)];omega
          have hmul:2<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\w (c3 A)=4).card *
           min 3 (max ((if 9<=w c then a c else 0)+(if 8<=w c then b c else 0)) (if a c=2 then 1 else 0)) :=
           calc 2=1*2:=by norm_num
            _ ≤ _:=Nat.mul_le_mul hinw4 hbf
          omega
       omega
     . have hTs:T.card*8<=∑ c∈T,w c:=by
        calc T.card*8=∑ _c∈T,8:=by simp
         _ ≤ _:=sls_ hTw8
       omega
  ·
   have hOut1:Out.card<=1:=by dsimp only [need] at hpos;split_ifs at hpos<;>omega
   have hInS2:InS.card<=2:=by omega
   have hZT3:3<=Z.card+T.card:=by omega
   by_cases hex3:∃ c∈InS,w c=3
   . obtain ⟨c_a,hc_a,hwa3⟩:=hex3
     have hvca:v∈S c_a:=(mfp hc_a).2.2
     have hinw3:1<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\w (c3 A)=3).card:=by
      rw [hS_def c_a,mbu_] at hvca
      obtain ⟨A0,hA0f,hvA0⟩:=hvca
      obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
      have h4:=hb4 A0.1 hA0L
      have hA0_card3:A0.1.card=3:=by
       by_contra hne3
       have:1<=(L.filter fun x=>x.card=4/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
       omega
      exact cpr_ ⟨A0,mfr ⟨mat_ _ _,hvA0,hA0_card3,(mfp hA0f).2.symm▸hwa3⟩⟩
     have hZw10:∀ c∈Z,10<=w c:=fun c hc=>by
      have hwc8:8<=w c:=by have:=hZw c hc;omega
      have hm2:2<=a c+b c:=by have:=hw_eq c;have:=ha_le2 c;omega
      have hb0:=hbon v c (mfp hc).2.2.1;have hav0:avail v c=0:=(mfp hc).2.2.2
      have hbf : 2<=min 2 ((if 8<=w c then a c else 0)+(if 7<=w c then b c else 0)):=by
       rw [if_pos hwc8,if_pos (by omega:7<=w c)];omega
      have hmul:2<=(L3.attach.filter fun A=>v∈A.1/\A.1.card=3/\w (c3 A)=3).card *
       min 2 ((if 8<=w c then a c else 0)+(if 7<=w c then b c else 0)) :=
       calc 2=1*2:=by norm_num
        _ ≤ _:=Nat.mul_le_mul hinw3 hbf
      omega
     rcases hcond with h10|⟨h1,h35⟩
     . have:=hw_sum2 T Z 10 10 hdTZ h10 hZw10;omega
     . have:=hw_sum2 T Z 8 10 hdTZ hTw8 hZw10;omega
   . push Not at hex3
     have hInS6:∀ c∈InS,6<=w c:=fun c hc=>by
      have hvca:v∈S c:=(mfp hc).2.2;rw [hS_def c,mbu_] at hvca
      obtain ⟨A0,hA0f,hvA0⟩:=hvca
      obtain ⟨hA0L,hA03⟩:=ml3f hL3_def A0
      have h4:=hb4 A0.1 hA0L
      have hA0_card3:A0.1.card=3:=by
       by_contra hne3
       have:1<=(L.filter fun x=>x.card=4/\v∈x).card:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
       omega
      have hbc:1<=b c:=by
       rw [hb_def c];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,(mfp hA0f).2,hA0_card3⟩⟩
      have hwe:=hw_eq c;have hne3:=hex3 c hc
      rcases Nat.eq_zero_or_pos (a c) with ha0|ha1<;>omega
     have hdTZ_I:Disjoint (T∪Z) InS:=disjoint_union_left.mpr ⟨hdTI,hdZI⟩
     have hTZ_lb:(T.card+Z.card)*8<=∑ c∈T∪Z,w c:=by
      rw [sum_union hdTZ]
      have s1:T.card*8<=∑ c∈T,w c:=calc T.card*8=∑ _c∈T,8:=by simp
       _ ≤ _:=sls_ hTw8
      have s2:Z.card*8<=∑ c∈Z,w c:=calc Z.card*8=∑ _c∈Z,8:=by simp
       _ ≤ _:=sls_ fun c hc=>by have:=hZw c hc;omega
      omega
     have htot:(T∪Z).card+InS.card<=6:=by
      rw [← cuod hdTZ_I];exact (clc (suniv _)).trans (by simp)
     have hsp:(∑ c∈T∪Z,w c)+(∑ c∈InS,w c)+(∑ c∈univ \ (T∪Z∪InS),w c)=∑ c:Fin 6,w c:=by
      rw [← sum_union hdTZ_I,← sum_union disjoint_sdiff,union_sdiff_of_subset (suniv _)]
     have hIs:InS.card*6<=∑ c∈InS,w c:=calc InS.card*6=∑ _c∈InS,6:=by simp
      _ ≤ _:=sls_ hInS6
     have hRs:(6 - ((T∪Z).card+InS.card))*3<=∑ c∈univ \ (T∪Z∪InS),w c:=by
      have hc:(univ \ (T∪Z∪InS)).card=6 - ((T∪Z).card+InS.card):=by
       rw [csos (suniv _),cuniv,fcf,cuod hdTZ_I]
      calc (6 - ((T∪Z).card+InS.card))*3=∑ _c∈univ \ (T∪Z∪InS),3:=by rw [← hc];simp
       _ ≤ _:=sls_ fun c _=>hw_ge3 c
     have hcardTZ:(T∪Z).card=T.card+Z.card:=cuod hdTZ
     rcases hcond with h10|⟨h1,h35⟩
     . have hTs10:T.card*10<=∑ c∈T,w c:=calc T.card*10=∑ _c∈T,10:=by simp
        _ ≤ _:=sls_ h10
       have hZs8:Z.card*8<=∑ c∈Z,w c:=calc Z.card*8=∑ _c∈Z,8:=by simp
        _ ≤ _:=sls_ fun c hc=>by have:=hZw c hc;omega
       rw [sum_union hdTZ] at hsp;omega
     . omega
 by_cases hP4:P.card<=4
 . have hT10:∀ c∈T,10<=w c:=fun c hc=>by
    have h:=hTcap c hc;dsimp only [cap] at h;omega
   have hTcap2:∀ c∈T,cap c=2:=fun c hc=>by
    have h1:=hT10 c hc;have h2:=hTw11 c hc;dsimp only [cap];omega
   have hsum_cap:∑ c∈T,cap c=2*T.card:=by
    calc ∑ c∈T,cap c=∑ _c∈T,2:=sc_ rfl hTcap2
     _ = 2*T.card:=by simp [mul_comm]
   have hTle2:T.card<=2:=by
    have:=hw_sum2 T ∅ 10 0 (disjoint_empty_right T) hT10 (fun _ h=>absurd h (nme _))
    simp at this;omega
   let P10:=P.filter fun v=>10<=(L.filter fun e=>e.card=2/\v∈e).card
   have hsum_P10:∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card) =
    ∑ v∈P10,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card):=by
    symm;refine sum_subset (fs _ P) fun v hvP hvn=>?_
    have hle9:(L.filter fun e=>e.card=2/\v∈e).card<=9:=by
     by_contra h;exact hvn (mfr ⟨hvP,by omega⟩)
    exact hd2_89_zero v hvP hle9 (Or.inl hT10)
   rw [hsum_P10,hsum_cap]
   by_cases hP10_le2:P10.card<=2
   . calc ∑ v∈P10,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)
      ≤ ∑ _v∈P10,T.card:=sls_ fun v hv=>hT_rle v (mfp hv).1
      _ = P10.card*T.card:=by simp
      _ ≤ 2*T.card:=Nat.mul_le_mul_right T.card hP10_le2
   ·
    have hP10_w0:P10⊆univ.filter fun v:Fin 13=>(L.filter fun b=>b.card=4/\v∈b).card=0:=fun v hv=>by
     have hvP:=(mfp hv).1;have h10:=(mfp hv).2
     rcases htypes v hvP with ⟨hd4,_,_⟩|⟨hd4,_,_⟩|⟨_,_,h9⟩|⟨_,_,h8⟩
     . exact mfr ⟨mu_ v,hd4⟩
     . exact mfr ⟨mu_ v,hd4⟩
     . omega
     . omega
    have hP10_le3:P10.card<=3:=by
     have:=clc hP10_w0;omega
    have hP10_eq3:P10.card=3:=by omega
    have hTge1:1<=T.card:=cpr_ hTne
    by_cases hT1:T.card=1
    ·
     by_cases hs12:(L.filter fun e=>e.card=2/\s∈e).card=12
     ·
      have hsP:s∈P:=mfr ⟨mu_ s,by omega⟩
      have hs_00:(L.filter fun b=>b.card=4/\s∈b).card=0/\(L.filter fun b=>b.card=3/\s∈b).card=0:=by
       rcases htypes s hsP with ⟨h4,h3,_⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩<;>omega
      have hother0:∀ v∈P10,v≠s->need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card=0:=by
       intro v hv hvne
       have hvP:=(mfp hv).1;have h10:=(mfp hv).2
       have hv10:(L.filter fun e=>e.card=2/\v∈e).card=10 ∧
        (L.filter fun b=>b.card=4/\v∈b).card=0 ∧
        (L.filter fun b=>b.card=3/\v∈b).card=1:=by
        rcases htypes v hvP with ⟨_,_,h12⟩|⟨h4,h3,h10'⟩|⟨_,_,h9⟩|⟨_,_,h8⟩
        . exact absurd (hs00 v hvP h12) hvne
        . exact ⟨h10',h4,h3⟩
        . omega
        . omega
       obtain ⟨hcard,_,_,_,_,hInSle⟩:=hout_decomp v hvP
       have hZ0:(univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0).card=0:=by
        rw [card_eq_zero,filter_eq_empty_iff]
        intro c _ ⟨_,hvS,hav0⟩
        have hsNotS:s∉S c:=fun hsS=>by
         have:=iscd L L3 hL3_def hb4 c3 hc3 S hS_def s;have hpos:1<=(univ.filter fun c':Fin 6=>s∈S c').card:=cpr_ ⟨c,mfr ⟨mu_ c,hsS⟩⟩;omega
        have hge1:=ag00 L hsize hcov hb4 hvne.symm hs_00.1 hs_00.2 hsNotS hvS;dsimp only [avail] at hav0;omega
       dsimp only [need];rw [if_neg hvne];omega
      have hsum_le1:∑ v∈P10,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)<=1:=by
       by_cases hsP10:s∈P10
       . rw [← ase_ _ _ hsP10]
         have h0:∑ v∈P10.erase s,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)=0 :=
          sum_eq_zero fun v hv=>hother0 v (mome hv) (mep hv).1
         have h1:=hT_rle s hsP;omega
       . have h0:∑ v∈P10,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)=0 :=
          sum_eq_zero fun v hv=>hother0 v hv (fun h=>hsP10 (h▸hv))
         omega
      omega
     ·
      have hs_in_P10:s∈P10:=by
       by_contra hsn
       have hsub:insert s P10⊆P:=isub hsP (fs _ P)
       have hP4e:P.card=4:=by
        have h1:=clc hsub;rw [cinm hsn] at h1;omega
       have hsd4_0:(L.filter fun b=>b.card=4/\s∈b).card=0->False:=fun h0=>by
        have hsub4:insert s P10⊆univ.filter fun v:Fin 13=>(L.filter fun b=>b.card=4/\v∈b).card=0 :=
         isub (mfr ⟨mu_ s,h0⟩) hP10_w0
        have h1:=clc hsub4;rw [cinm hsn] at h1;omega
       rcases htypes s hsP with ⟨h0,_,_⟩|⟨h0,_,_⟩|⟨h1,_,_⟩|⟨h0,_,_⟩
       . exact hsd4_0 h0
       . exact hsd4_0 h0
       . have hge1:1<=(univ.filter fun v:Fin 13=>(L.filter fun b=>b.card=4/\v∈b).card=1).card :=
          cpr_ ⟨s,mfr ⟨mu_ s,h1⟩⟩
         have hge3:3<=(univ.filter fun v:Fin 13=>(L.filter fun b=>b.card=4/\v∈b).card=0).card :=
          hP10_eq3▸clc hP10_w0
         omega
       . exact hsd4_0 h0
      have hrs0:need s - (univ.filter fun c:Fin 6=>c∉T/\1<=avail s c).card=0:=by
       by_contra hpos
       have hs10:(L.filter fun e=>e.card=2/\s∈e).card=10 ∧
        (L.filter fun b=>b.card=4/\s∈b).card=0 ∧
        (L.filter fun b=>b.card=3/\s∈b).card=1:=by
        have h10:=(mfp hs_in_P10).2
        rcases htypes s hsP with ⟨_,_,h12⟩|⟨h4,h3,h10'⟩|⟨_,_,h9⟩|⟨_,_,h8⟩
        . exact absurd h12 hs12
        . exact ⟨h10',h4,h3⟩
        . omega
        . omega
       obtain ⟨hcard,hdTZ,_,_,hZw,hInSle⟩:=hout_decomp s hsP
       have hneeds:need s=3:=by dsimp only [need];rw [if_pos rfl];omega
       have hZ2:2<=(univ.filter fun c:Fin 6=>c∉T/\s∉S c/\avail s c=0).card:=by omega
       have:=hw_sum2 T (univ.filter fun c:Fin 6=>c∉T/\s∉S c/\avail s c=0) 10 10 hdTZ hT10
        (fun c hc=>by have:=hZw c hc;omega)
       omega
      rw [← ase_ _ _ hs_in_P10,hrs0,zero_add]
      calc ∑ v∈P10.erase s,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)
        ≤ ∑ _v∈P10.erase s,1:=sls_ fun v hv=>by have:=hT_rle v (mfp (mome hv)).1;omega
       _ = (P10.erase s).card:=by simp
       _ = 2:=by rw [ceom hs_in_P10];omega
       _ = 2*T.card:=by omega
    ·
     have hr1:∀ v∈P10,need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card<=1:=by
      intro v hv
      by_contra hgt
      have hvP:=(mfp hv).1;have h10:=(mfp hv).2
      obtain ⟨hcard,hdTZ,_,_,hZw,hInSle⟩:=hout_decomp v hvP
      rcases htypes v hvP with ⟨hd4,hd3,h12⟩|⟨hd4,hd3,h10'⟩|⟨_,_,h9⟩|⟨_,_,h8⟩
      . have hvs:v=s:=hs00 v hvP h12
        have hneed5:need v=5:=by dsimp only [need];rw [if_pos hvs];omega
        have hZ1:1<=(univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0).card:=by omega
        have:=hw_sum2 T (univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0) 10 12 hdTZ hT10
         (fun c hc=>by have:=hZw c hc;omega)
        omega
      . have hneed4:need v<=4:=by dsimp only [need];split_ifs<;>omega
        have hZ1:1<=(univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0).card:=by omega
        have:=hw_sum2 T (univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0) 10 10 hdTZ hT10
         (fun c hc=>by have:=hZw c hc;omega)
        omega
      . omega
      . omega
     calc ∑ v∈P10,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)
       ≤ ∑ _v∈P10,1:=sls_ hr1
      _ = P10.card:=by simp
      _ ≤ 2*T.card:=by omega
 ·
  have hP5:P.card=5:=by omega
  have hn3_5:(L.filter fun b=>b.card=3).card=5:=by
   by_contra hne
   have h6:(L.filter fun b=>b.card=3).card=6:=by omega
   have hle4:=hP_le4 h6
   change P.card<=4 at hle4;omega
  have hsum35:∑ c:Fin 6,w c=35:=by omega
  have hd2_le9:∀ v∈P,(L.filter fun e=>e.card=2/\v∈e).card<=9:=by
   intro v hvP
   by_contra hgt
   have hv10:10<=(L.filter fun e=>e.card=2/\v∈e).card:=by omega
   let P0:=P.filter fun u=>(L.filter fun b=>b.card=4/\u∈b).card=0
   let P1:=P.filter fun u=>(L.filter fun b=>b.card=4/\u∈b).card=1
   have hu:P=P0∪P1:=by
    ext u;simp only [P0,P1,mn_,mf_]
    constructor
    . intro huP;rcases htypes u huP with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩
      . exact Or.inl ⟨huP,h⟩
      . exact Or.inl ⟨huP,h⟩
      . exact Or.inr ⟨huP,h⟩
      . exact Or.inl ⟨huP,h⟩
    . rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
   have hd:Disjoint P0 P1:=dlp fun u h1 h2=>by
    have:=(mfp h1).2;have:=(mfp h2).2;omega
   have hP01:P0.card+P1.card=5:=by rw [← cuod hd,← hu,hP5]
   have hP0_le:P0.card<=(univ.filter fun u:Fin 13=>(L.filter fun b=>b.card=4/\u∈b).card=0).card :=
    clc fun u hu=>mfr ⟨mu_ u,(mfp hu).2⟩
   have hP1_le:P1.card<=(univ.filter fun u:Fin 13=>(L.filter fun b=>b.card=4/\u∈b).card=1).card :=
    clc fun u hu=>mfr ⟨mu_ u,(mfp hu).2⟩
   have hP0_le2:P0.card<=2:=by omega
   have hvP0:v∈P0:=by
    rcases htypes v hvP with ⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,h9⟩|⟨_,_,h8⟩
    . exact mfr ⟨hvP,h⟩
    . exact mfr ⟨hvP,h⟩
    . omega
    . omega
   have hsum_P0:8*(P0.card - 1)+10<=∑ u∈P0,(L.filter fun e=>e.card=2/\u∈e).card:=by
    rw [← ase_ _ _ hvP0]
    have h1:8*(P0.erase v).card<=∑ u∈P0.erase v,(L.filter fun e=>e.card=2/\u∈e).card:=by
     calc 8*(P0.erase v).card=∑ _u∈P0.erase v,8:=by simp [mul_comm]
      _ ≤ _:=sls_ fun u hu=>(mfp (mfp (mome hu)).1).2
    rw [ceom hvP0] at h1;omega
   have hsum_P1:9*P1.card<=∑ u∈P1,(L.filter fun e=>e.card=2/\u∈e).card:=by
    calc 9*P1.card=∑ _u∈P1,9:=by simp [mul_comm]
     _ ≤ _:=sls_ fun u hu=>by
      have huP:=(mfp hu).1;have hd4:=(mfp hu).2
      rcases htypes u huP with ⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,h9⟩|⟨h,_,_⟩<;>omega
   have hsum_tot:∑ u∈P,(L.filter fun e=>e.card=2/\u∈e).card =
    (∑ u∈P0,(L.filter fun e=>e.card=2/\u∈e).card) +
    (∑ u∈P1,(L.filter fun e=>e.card=2/\u∈e).card):=by rw [hu,sum_union hd]
   have hpair':2*(∑ u∈P,(L.filter fun e=>e.card=2/\u∈e).card)+6*5<=5*4+96:=by
    have hp:=hpair;change 2*(∑ u∈P,(L.filter fun e=>e.card=2/\u∈e).card)+6*(L.filter fun b=>b.card=3).card<=P.card*(P.card - 1)+96 at hp;rw [hP5,hn3_5] at hp;exact hp
   have hP0_pos:1<=P0.card:=cpr_ ⟨v,hvP0⟩;omega
  have hTle3:T.card<=3:=by
   have:=hw_sum2 T ∅ 8 0 (disjoint_empty_right T) hTw8 (fun _ h=>absurd h (nme _))
   simp at this;omega
  have hTge1:1<=T.card:=cpr_ hTne
  by_cases hT1:T.card=1
  . have h0:∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)=0 :=
     sum_eq_zero fun v hv=>hd2_89_zero v hv (hd2_le9 v hv) (Or.inr ⟨hT1,hsum35⟩)
    omega
  . by_cases hT2:T.card=2
    ·
     have hr1:∀ v∈P,need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card<=1:=by
      intro v hvP
      by_contra hgt
      obtain ⟨hcard,hdTZ,hdTI,hdZI,hZw,hInSle⟩:=hout_decomp v hvP
      let Z:=univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0
      change (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card+(univ.filter fun c:Fin 6=>c∉T/\v∈S c).card+Z.card+T.card=6 at hcard
      change Disjoint T Z at hdTZ
      change ∀ c∈Z,(L.filter fun e=>e.card=2/\v∈e).card<=w c at hZw
      rcases htypes v hvP with ⟨_,_,h12⟩|⟨_,_,h10⟩|⟨hd4,hd3,h9⟩|⟨hd4,hd3,h8⟩
      . have:=hd2_le9 v hvP;omega
      . have:=hd2_le9 v hvP;omega
      . have hneed3:need v<=3:=by dsimp only [need];split_ifs<;>omega
        have hZ2:2<=Z.card:=by omega
        have:=hw_sum2 T Z 8 9 hdTZ hTw8 (fun c hc=>by have:=hZw c hc;omega)
        omega
      . have hneed2:need v<=2:=by dsimp only [need];split_ifs<;>omega
        have hZ2:2<=Z.card:=by omega
        have:=hw_sum2 T Z 8 8 hdTZ hTw8 (fun c hc=>by have:=hZw c hc;omega)
        omega
     by_cases hex89:∃ c∈T,w c<=9
     . obtain ⟨c₀,hc₀T,hc₀9⟩:=hex89
       have hcap_ge:6<=∑ c∈T,cap c:=by
        rw [← ase_ _ _ hc₀T]
        have hc₀4:4<=cap c₀:=by dsimp only [cap];omega
        have hrest:2<=∑ c∈T.erase c₀,cap c:=by
         have hne:(T.erase c₀).Nonempty:=cpp (by rw [ceom hc₀T];omega)
         obtain ⟨c₁,hc₁⟩:=hne
         have hc1_2:2<=cap c₁:=by have:=hTw11 c₁ (mome hc₁);dsimp only [cap];omega
         exact hc1_2.trans (single_le_sum (fun _ _=>Nat.zero_le _) hc₁)
        omega
       calc ∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)
         ≤ ∑ _v∈P,1:=sls_ hr1
        _ = 5:=by simp [hP5]
        _ ≤ ∑ c∈T,cap c:=by omega
     . push Not at hex89
       have hT10:∀ c∈T,10<=w c:=fun c hc=>by have:=hex89 c hc;omega
       have h0:∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)=0 :=
        sum_eq_zero fun v hv=>hd2_89_zero v hv (hd2_le9 v hv) (Or.inl hT10)
       omega
    ·
     have hT3:T.card=3:=by omega
     have hout_w4:∀ c:Fin 6,c∉T->w c<=4:=fun c hc=>by
      by_contra hgt
      have hwc6:6<=w c:=by
       have:=hw_eq c;have:=hw_ge3 c
       rcases Nat.eq_zero_or_pos (a c) with ha0|ha1<;>omega
      have hd:Disjoint T {c}:=dsr.mpr hc
      have:=hw_sum2 T {c} 8 6 hd hTw8 (fun x hx=>by rw [ms_.mp hx];exact hwc6)
      simp at this;omega
     have hr1:∀ v∈P,need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card<=1:=by
      intro v hvP
      obtain ⟨hcard,_,_,_,_,hInSle⟩:=hout_decomp v hvP
      have hZ0:(univ.filter fun c:Fin 6=>c∉T/\v∉S c/\avail v c=0).card=0:=by
       rw [card_eq_zero,filter_eq_empty_iff]
       intro c _ ⟨hcT,hvS,hav0⟩
       have h1:=avail_ge_d2_sub_w L hlin (S c) v hvS;have h2:=hout_w4 c hcT;have h8:8<=(L.filter fun e=>e.card=2/\v∈e).card:=(mfp hvP).2;rw [← hw_def c] at h1;dsimp only [avail] at hav0;omega
      rcases htypes v hvP with ⟨_,_,h12⟩|⟨_,_,h10⟩|⟨hd4,hd3,h9⟩|⟨hd4,hd3,h8⟩
      . have:=hd2_le9 v hvP;omega
      . have:=hd2_le9 v hvP;omega
      . dsimp only [need];split_ifs<;>omega
      . dsimp only [need];split_ifs<;>omega
     have hT10_le1:(T.filter fun c=>10<=w c).card<=1:=by
      by_contra hgt
      let T10:=T.filter fun c=>10<=w c
      let T8:=T \ T10
      have hd:Disjoint T10 T8:=disjoint_sdiff;have hu:T10∪T8=T:=union_sdiff_of_subset (fs _ T)
      have hcard:T10.card+T8.card=3:=by rw [← cuod hd,hu,hT3]
      have hgt':2<=T10.card:=by change ¬ T10.card<=1 at hgt;omega
      have:=hw_sum2 T10 T8 10 8 hd (fun c hc=>(mfp hc).2) (fun c hc=>hTw8 c (mdp hc).1);omega
     have hcap_ge10:10<=∑ c∈T,cap c:=by
      let T10:=T.filter fun c=>10<=w c
      let T8:=T \ T10
      have hd:Disjoint T10 T8:=disjoint_sdiff;have hu:T10∪T8=T:=union_sdiff_of_subset (fs _ T)
      have hcard:T10.card+T8.card=3:=by rw [← cuod hd,hu,hT3]
      have hT10_le1':T10.card<=1:=hT10_le1;rw [← hu,sum_union hd]
      have s1:T10.card*2<=∑ c∈T10,cap c:=calc T10.card*2=∑ _c∈T10,2:=by simp
       _ ≤ _:=sls_ fun c hc=>by have:=hTw11 c (mfp hc).1;dsimp only [cap];omega
      have s2:T8.card*4<=∑ c∈T8,cap c:=calc T8.card*4=∑ _c∈T8,4:=by simp
       _ ≤ _:=sls_ fun c hc=>by have hnot10:¬ 10 ≤ w c:=fun h=>(mdp hc).2 (mfr ⟨(mdp hc).1,h⟩);dsimp only [cap];omega
      omega
     calc ∑ v∈P,(need v - (univ.filter fun c:Fin 6=>c∉T/\1<=avail v c).card)
       ≤ ∑ _v∈P,1:=sls_ hr1
      _ = 5:=by simp [hP5]
      _ ≤ ∑ c∈T,cap c:=by omega
private structure C5 where
 L:Finset B13
 L3:Finset B13
 hL3_def:L3=L.filter fun b=>3<=b.card
 hsize:∀ a∈L,2<=a.card
 hlin:∀ a∈L,∀ b∈L,a≠b->(a∩b).card<=1
 hcov:∀ i j:Fin 13,i≠j->∃ e∈L,i∈e/\j∈e
 hb4:∀ b∈L,b.card<=4
 hn4:(L.filter fun b=>b.card=4).card=5
 hW12:12<=(L3.biUnion id).card
 hL3_eq10:L3.card=10
 hno3:¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
  b₁.card=4/\b₂.card=4/\b₃.card=4 ∧
  Disjoint b₁ b₂/\Disjoint b₁ b₃/\Disjoint b₂ b₃
 c3:↑L3->Fin 6
 hc3:∀ A B,A≠B->(A.1∩B.1).Nonempty->c3 A≠c3 B
 S:Fin 6->B13
 hS_def:∀ c,S c=(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1
 a:Fin 6->ℕ
 b:Fin 6->ℕ
 w:Fin 6->ℕ
 ha_def:∀ c,a c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card
 hb_def:∀ c,b c=(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card
 hw_def:∀ c,w c=(S c).card
 hw_sort:∀ i j:Fin 6,i<=j->w j<=w i
 hw_eq:∀ c,w c=4*a c+3*b c
 ha_le2:∀ c,a c<=2
 hsum_a:∑ c:Fin 6,a c=5
 hsum_b:∑ c:Fin 6,b c=5
 hw_ge3:∀ c,3<=w c
 hw_le13:∀ c,w c<=13
 hw2_inter:∀ (c₁ c₂:Fin 6) (A:↑L3),c3 A=c₁->w c₂+A.1.card < w c₁->(A.1∩S c₂).Nonempty
 hlight_one:∀ c,w c<=4->(L3.attach.filter fun A=>c3 A=c).card=1
 hm_le3_of_w3:∀ cL cH:Fin 6,w cL=3->a cH+b cH<=3
 s:Fin 13
 hsP:s∈univ.filter fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card
 hsmax:∀ v∈univ.filter (fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card),
  (L.filter fun e=>e.card=2/\v∈e).card<=(L.filter fun e=>e.card=2/\s∈e).card
 hP5:(univ.filter fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card).card=5
 A:Fin 6->B13
 cA:ℕ
 cAv:ℕ
 hcA : cA=if w 5=3 then 20 else 22
 hcAv:cAv=21
 hw5_fix:w 5=4
 hL2_fix:(univ.filter fun c:Fin 6=>w c<=4).card=2
 hAsub:∀ c,A c⊆univ.filter fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card
 hAval:∀ c,∀ v∈A c,1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card
 hAdeg:∀ v∈univ.filter (fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card),
  (univ.filter fun c:Fin 6=>v∈A c).card =
   if v=s then (L.filter fun e=>e.card=2/\v∈e).card - 7
   else (L.filter fun e=>e.card=2/\v∈e).card - 6
 hAcap:∀ c,(A c).card<=2*((13 - w c) / 2)
 hswap:∀ v∈univ.filter (fun v:Fin 13=>8<=(L.filter fun e=>e.card=2/\v∈e).card),
  ∀ c₁ c₂:Fin 6,c₁≠c₂ →
  v∈A c₁ →
  1<=((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₂)).card →
  v∉A c₂ →
  (A c₂).card+1<=2*((13 - w c₂) / 2) →
  cA*((A c₁).card:ℤ) - cA*((A c₂).card+1:ℤ) ≤
   cAv*((((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₁)).card:ℤ) -
    (((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c₂)).card:ℤ))
namespace C5
variable (g:C5)
private abbrev d2 (v:Fin 13):ℕ:=(g.L.filter fun e=>e.card=2/\v∈e).card
private abbrev d3 (v:Fin 13):ℕ:=(g.L.filter fun b=>b.card=3/\v∈b).card
private abbrev d4 (v:Fin 13):ℕ:=(g.L.filter fun b=>b.card=4/\v∈b).card
private abbrev P:B13:=univ.filter fun v:Fin 13=>8<=g.d2 v
private abbrev P9:B13:=g.P.filter fun v=>g.d2 v=9
private abbrev P8:B13:=g.P.filter fun v=>g.d2 v=8
private abbrev m (c:Fin 6):ℕ:=g.a c+g.b c
private abbrev cap (c:Fin 6):ℕ:=2*((13 - g.w c) / 2)
private abbrev av (v:Fin 13) (c:Fin 6):ℕ :=
 ((g.L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (g.S c)).card
private abbrev need (v : Fin 13) : ℕ:=if v=g.s then g.d2 v - 7 else g.d2 v - 6
private abbrev dR (R:Finset (Fin 6)) (v:Fin 13):ℕ:=(R.filter fun c=>v∈g.A c).card
private abbrev PR (R:Finset (Fin 6)):B13:=R.biUnion g.A
private abbrev Lg:Finset (Fin 6):=univ.filter fun c:Fin 6=>g.w c<=4
private abbrev Hv:Finset (Fin 6):=univ.filter fun c:Fin 6=>6<=g.w c
private abbrev CanLast (R:Finset (Fin 6)) (c:Fin 6):Prop :=
 ∀ b:ℕ,((g.A c).filter fun v=>g.av v c < (R.filter fun c'=>c'≠c/\v∈g.A c').card+(b+1)).card<=b
private lemma w_ne5 (c:Fin 6):g.w c≠5:=by
 have:=g.hw_eq c;rcases Nat.eq_zero_or_pos (g.a c) with h0|h1<;>omega
private lemma m_ge1 (c:Fin 6):1<=g.m c:=by
 dsimp only [m];have:=g.hw_eq c;have:=g.hw_ge3 c;omega
private lemma me1i (c:Fin 6):g.m c=1<->g.w c<=4:=by
 dsimp only [m];have:=g.hw_eq c;have:=g.hw_ge3 c
 constructor
 . intro h;omega
 . intro h;rcases Nat.eq_zero_or_pos (g.a c) with h0|h1<;>omega
private lemma mg2i (c:Fin 6):2<=g.m c<->6<=g.w c:=by
 have h1:=g.m_ge1 c;have h2:=g.me1i c;have h5:=g.w_ne5 c;omega
private lemma sum_w:∑ c:Fin 6,g.w c=35:=by
 calc ∑ c:Fin 6,g.w c=∑ c:Fin 6,(4*g.a c+3*g.b c):=sc_ rfl fun c _=>g.hw_eq c
  _ = 4*∑ c:Fin 6,g.a c+3*∑ c:Fin 6,g.b c:=by rw [sum_add_distrib,← mul_sum,← mul_sum]
  _ = 35:=by rw [g.hsum_a,g.hsum_b]
private lemma sum_m:∑ c:Fin 6,g.m c=10:=by
 rw [show (∑ c:Fin 6,g.m c)=(∑ c:Fin 6,g.a c)+∑ c:Fin 6,g.b c from sum_add_distrib,
  g.hsum_a,g.hsum_b]
private lemma n3_eq5:(g.L.filter fun b=>b.card=3).card=5:=by
 let L4:=g.L.filter fun b=>b.card=4
 let L3_3:=g.L.filter fun b=>b.card=3
 have hu:g.L3=L4∪L3_3:=by
  rw [g.hL3_def];ext x;simp only [L4,L3_3,mf_,mn_]
  constructor
  . rintro ⟨hxL,hx3⟩;have:=g.hb4 x hxL
    by_cases h4:x.card=4;exact Or.inl ⟨hxL,h4⟩;exact Or.inr ⟨hxL,by omega⟩
  . rintro (⟨hxL,h4⟩|⟨hxL,h3⟩)<;>exact ⟨hxL,by omega⟩
 have hd:Disjoint L4 L3_3:=dlp fun x h1 h2=>by
  have:=(mfp h1).2;have:=(mfp h2).2;omega
 have hc:g.L3.card=L4.card+L3_3.card:=by rw [hu,cuod hd]
 have h4:L4.card=5:=g.hn4
 change L3_3.card=5
 have:=g.hL3_eq10;omega
private lemma lhc:g.Lg.card+g.Hv.card=6:=by
 have hu:g.Lg∪g.Hv=univ:=by
  ext c;simp only [Lg,Hv,mn_,mf_,mu_,ta_,iff_true];have:=g.w_ne5 c;omega
 have hd:Disjoint g.Lg g.Hv:=dlp fun c h1 h2=>by
  have:=(mfp h1).2;have:=(mfp h2).2;omega
 rw [← cuod hd,hu,cuniv,fcf]
private lemma smh:(∑ c∈g.Hv,g.m c)+g.Lg.card=10:=by
 have hd:Disjoint g.Hv g.Lg:=dlp fun c h1 h2=>by
  have:=(mfp h1).2;have:=(mfp h2).2;omega
 have hu:g.Hv∪g.Lg=univ:=by
  ext c;simp only [mn_,mf_,mu_,ta_,iff_true]
  have:=g.w_ne5 c;omega
 have hL:∑ c∈g.Lg,g.m c=g.Lg.card:=by
  calc _=∑ _c∈g.Lg,1:=sc_ rfl fun c hc=>(g.me1i c).mpr (mfp hc).2
   _ = _:=by simp
 have hsm:=g.sum_m;rw [← hu,sum_union hd,hL] at hsm;exact hsm
private lemma lgb:2<=g.Lg.card/\g.Lg.card<=4:=by
 have hlh:=g.lhc;have hsmH:=g.smh
 have h2:2<=g.Lg.card:=by
  by_contra hlt
  have hH5:5<=g.Hv.card:=by omega
  have s1:2*g.Hv.card<=∑ c∈g.Hv,g.m c :=
   calc 2*g.Hv.card=∑ _c∈g.Hv,2:=by simp [mul_comm]
    _ ≤ _:=sls_ fun c hc=>(g.mg2i c).mpr (mfp hc).2
  omega
 have h4:g.Lg.card<=4:=by
  by_contra hgt
  have hH1:g.Hv.card<=1:=by omega
  have hswL:∑ c∈g.Lg,g.w c<=4*g.Lg.card :=
   calc _<=∑ _c∈g.Lg,4:=sls_ fun c hc=>(mfp hc).2
    _ = 4*g.Lg.card:=by simp [mul_comm]
  have hswH:∑ c∈g.Hv,g.w c<=13*g.Hv.card :=
   calc _<=∑ _c∈g.Hv,13:=sls_ fun c _=>g.hw_le13 c
    _ = 13*g.Hv.card:=by simp [mul_comm]
  have hd:Disjoint g.Hv g.Lg:=dlp fun c h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  have hu:g.Hv∪g.Lg=univ:=by
   ext c;simp only [mn_,mf_,mu_,ta_,iff_true];have:=g.w_ne5 c;omega
  have hsw:=g.sum_w;rw [← hu,sum_union hd] at hsw;omega
 exact ⟨h2,h4⟩
private lemma w534:g.w 5=3\/g.w 5=4:=by
 have hL2:=g.lgb.1
 have hw4:g.w 5<=4:=by
  obtain ⟨c,hcL⟩:=cpp (by omega:0 < g.Lg.card)
  exact (g.hw_sort c 5 (by omega)).trans (mfp hcL).2
 have hw3:=g.hw_ge3 5;omega
private lemma cac:(g.w 5=3/\g.cA=20)\/(g.w 5=4/\g.cA=22):=by
 rcases g.w534 with h3|h4
 . left;exact ⟨h3,by rw [g.hcA,if_pos h3]⟩
 . right;exact ⟨h4,by rw [g.hcA,if_neg (by omega)]⟩
private lemma P_bounds :
 (univ.filter fun v:Fin 13=>g.d4 v=0/\g.d3 v=0).card<=1 ∧
 3*(univ.filter fun v:Fin 13=>g.d4 v=0).card +
  (univ.filter fun v:Fin 13=>g.d4 v=1).card<=9 ∧
 (∀ v∈g.P,(g.d4 v=0/\g.d3 v=0/\g.d2 v=12) ∨
  (g.d4 v=0/\g.d3 v=1/\g.d2 v=10) ∨
  (g.d4 v=1/\g.d3 v=0/\g.d2 v=9) ∨
  (g.d4 v=0/\g.d3 v=2/\g.d2 v=8)) ∧
 2*(∑ v∈g.P,g.d2 v)+30<=g.P.card*(g.P.card - 1)+96:=by
 have h:=pcb56 g.L g.hsize g.hlin g.hcov g.hb4 g.hn4
  (g.hL3_def▸g.hW12) (by rw [← g.hL3_def,g.hL3_eq10]) (by rw [← g.hL3_def,g.hL3_eq10];omega)
 dsimp only at h;have hn5:=g.n3_eq5
 refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
 have hp:=h.2.2.2.2.1;rw [hn5] at hp;exact hp
private lemma p5f :
 (∀ v∈g.P,g.d2 v=8\/g.d2 v=9) ∧
 g.P9.card=3 ∧
 g.P8.card=2 ∧
 g.d2 g.s=9 ∧
 ∑ v∈g.P,g.need v=12:=by
 have hb:=g.P_bounds
 let P0:=g.P.filter fun v=>g.d4 v=0
 let P1:=g.P.filter fun v=>g.d4 v=1
 have hu:g.P=P0∪P1:=by
  ext v;simp only [P0,P1,mn_,mf_]
  constructor
  . intro hv;rcases hb.2.2.1 v (mfr hv) with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩
    . exact Or.inl ⟨hv,h⟩
    . exact Or.inl ⟨hv,h⟩
    . exact Or.inr ⟨hv,h⟩
    . exact Or.inl ⟨hv,h⟩
  . rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
 have hd:Disjoint P0 P1:=dlp fun v h1 h2=>by
  have:=(mfp h1).2;have:=(mfp h2).2;omega
 have hP01:P0.card+P1.card=5:=by rw [← cuod hd,← hu,g.hP5]
 have hP0le:P0.card<=(univ.filter fun v:Fin 13=>g.d4 v=0).card :=
  clc fun v hv=>mfr ⟨mu_ v,(mfp hv).2⟩
 have hP1le:P1.card<=(univ.filter fun v:Fin 13=>g.d4 v=1).card :=
  clc fun v hv=>mfr ⟨mu_ v,(mfp hv).2⟩
 have hpair43:∑ v∈g.P,g.d2 v<=43:=by
  have hp:=hb.2.2.2;rw [g.hP5] at hp;omega
 have hP1_d2:∀ v∈P1,g.d2 v=9:=fun v hv=>by
  have hvP:=(mfp hv).1;have h1:=(mfp hv).2
  rcases hb.2.2.1 v hvP with ⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,h9⟩|⟨h,_,_⟩<;>omega
 have hsum_lb:8*P0.card+9*P1.card<=∑ v∈g.P,g.d2 v:=by
  rw [hu,sum_union hd]
  have s0:8*P0.card<=∑ u∈P0,g.d2 u :=
   calc 8*P0.card=∑ _u∈P0,8:=by simp [mul_comm]
    _ ≤ _:=sls_ fun u hu=>(mfp (mfp hu).1).2
  have s1:∑ u∈P1,g.d2 u=9*P1.card :=
   calc ∑ u∈P1,g.d2 u=∑ _u∈P1,9:=sc_ rfl hP1_d2
    _ = 9*P1.card:=by simp [mul_comm]
  omega
 have hP0_2:P0.card=2:=by have:=hb.2.1;omega
 have hP1_3:P1.card=3:=by omega
 have hP0_d2:∀ v∈P0,g.d2 v=8:=fun v hv=>by
  by_contra hne
  have h10:10<=g.d2 v:=by
   rcases hb.2.2.1 v (mfp hv).1 with ⟨_,_,h⟩|⟨_,_,h⟩|⟨h1,_,_⟩|⟨_,_,h⟩
   . omega
   . omega
   . have:=(mfp hv).2;omega
   . omega
  have s0:18<=∑ u∈P0,g.d2 u:=by
   rw [← ase_ _ _ hv]
   have h1:8<=∑ u∈P0.erase v,g.d2 u:=by
    have hc:(P0.erase v).card=1:=by rw [ceom hv,hP0_2]
    calc 8=∑ _u∈P0.erase v,8:=by simp [hc]
     _ ≤ _:=sls_ fun u hu=>(mfp (mfp (mome hu)).1).2
   omega
  have s1:∑ u∈P1,g.d2 u=27:=by
   calc ∑ u∈P1,g.d2 u=∑ _u∈P1,9:=sc_ rfl hP1_d2
    _ = 27:=by simp [hP1_3]
  have stot:∑ u∈g.P,g.d2 u=(∑ u∈P0,g.d2 u)+∑ u∈P1,g.d2 u:=by rw [hu,sum_union hd]
  omega
 have hd2_89:∀ v∈g.P,g.d2 v=8\/g.d2 v=9:=fun v hv=>by
  rw [hu] at hv;rcases mn_.mp hv with h0|h1
  . exact Or.inl (hP0_d2 v h0)
  . exact Or.inr (hP1_d2 v h1)
 have hP9:g.P9=P1:=by
  ext v;simp only [P9,P1,mf_]
  constructor
  . rintro ⟨hv,h9⟩;refine ⟨hv,?_⟩
    rcases hb.2.2.1 v (mfr hv) with ⟨_,_,h⟩|⟨_,_,h⟩|⟨h1,_,_⟩|⟨_,_,h⟩<;>omega
  . rintro ⟨hv,h1⟩;exact ⟨hv,hP1_d2 v (mfr ⟨mfr hv,h1⟩)⟩
 have hP8:g.P8=P0:=by
  ext v;simp only [P8,P0,mf_]
  constructor
  . rintro ⟨hv,h8⟩;refine ⟨hv,?_⟩
    rcases hb.2.2.1 v (mfr hv) with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨h0,_,_⟩<;>omega
  . rintro ⟨hv,h0⟩;exact ⟨hv,hP0_d2 v (mfr ⟨mfr hv,h0⟩)⟩
 have hs9:g.d2 g.s=9:=by
  obtain ⟨v9,hv9⟩:=cpp (by rw [hP9,hP1_3];omega:0 < g.P9.card)
  have hle:=g.hsmax v9 (mfp hv9).1;have h9:=(mfp hv9).2;dsimp only [d2] at hle h9 ⊢
  rcases hd2_89 g.s g.hsP with h8|h9'
  . dsimp only [d2] at h8;omega
  . dsimp only [d2] at h9';omega
 have hsum_need:∑ v∈g.P,g.need v=12:=by
  have hsum_d2:∑ v∈g.P,g.d2 v=43:=by
   rw [hu,sum_union hd]
   have s0:∑ u∈P0,g.d2 u=16:=by calc _=∑ _u∈P0,8:=sc_ rfl hP0_d2
    _ = 16:=by simp [hP0_2]
   have s1:∑ u∈P1,g.d2 u=27:=by calc _=∑ _u∈P1,9:=sc_ rfl hP1_d2
    _ = 27:=by simp [hP1_3]
   omega
  have hsp:∑ v∈g.P,(g.need v+6)=(∑ v∈g.P,g.d2 v) - 1:=by
   have h1:g.need g.s+6=g.d2 g.s - 1:=by
    dsimp only [need];rw [if_pos rfl];omega
   have h2:∑ v∈g.P.erase g.s,(g.need v+6)=∑ v∈g.P.erase g.s,g.d2 v:=by
    refine sc_ rfl fun v hv=>?_
    have hne:=(mep hv).1;have h8:=(mfp (mome hv)).2;dsimp only [need];rw [if_neg hne];omega
   have ha1:=ase_ g.P (fun v=>g.need v+6) g.hsP;have ha2:=ase_ g.P (fun v=>g.d2 v) g.hsP;omega
  rw [sum_add_distrib] at hsp;simp [g.hP5] at hsp;omega
 exact ⟨hd2_89,hP9▸hP1_3,hP8▸hP0_2,hs9,hsum_need⟩
private lemma d439 {v:Fin 13} (hvP:v∈g.P) (hd9:g.d2 v=9) :
 g.d4 v=1/\g.d3 v=0:=by
 rcases g.P_bounds.2.2.1 v hvP with ⟨_,_,h⟩|⟨_,_,h⟩|⟨h4,h3,_⟩|⟨_,_,h⟩<;>omega
private lemma d438 {v:Fin 13} (hvP:v∈g.P) (hd8:g.d2 v=8) :
 g.d4 v=0/\g.d3 v=2:=by
 rcases g.P_bounds.2.2.1 v hvP with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨h4,h3,_⟩<;>omega
private lemma nms {c:Fin 6} {v:Fin 13} (hv:v∈g.A c):v∉g.S c :=
 not_mem_S_of_avail_pos g.L (g.S c) v (g.hAval c v hv)
private lemma ags (v:Fin 13) (c:Fin 6) (hvS:v∉g.S c) :
 g.d2 v<=g.av v c+g.w c:=by
 have h:=avail_ge_d2_sub_w g.L g.hlin (g.S c) v hvS;rw [← g.hw_def c] at h;exact h
private lemma al12 (v:Fin 13) (c:Fin 6) (hvS:v∉g.S c) :
 g.av v c+g.w c<=12:=by
 have h:=avail_le_sub_w g.L g.hlin v (g.S c) hvS
 have h12:g.w c<=12:=by
  have:g.S c⊆univ.erase v:=fun u hu=>mer ⟨fun h=>hvS (h▸hu),mu_ u⟩;have:=(clc this).trans (by rw [ceom (mu_ v),cuniv,fcf]);rw [g.hw_def c];exact this
 rw [← g.hw_def c] at h;dsimp only [av];omega
private lemma w_le11_of_A_ne {c:Fin 6} (hne:(g.A c).Nonempty):g.w c<=11:=by
 obtain ⟨v,hv⟩:=hne
 have h1:1<=g.av v c:=g.hAval c v hv;have h2:=g.al12 v c (g.nms hv);omega
private lemma aaa (v:Fin 13) {c₁ c₂:Fin 6} (hne:c₁≠c₂)
 (hv1:v∉g.S c₁) (hv2:v∉g.S c₂) :
 g.d2 v<=g.av v c₁+g.av v c₂+g.m c₁*g.m c₂ :=
 aaag g.L g.L3 g.hL3_def g.hlin g.hb4 g.c3 g.S g.hS_def
  g.a g.b g.ha_def g.hb_def v c₁ c₂ hne hv1 hv2
private lemma isc (v:Fin 13) :
 (univ.filter fun c:Fin 6=>v∈g.S c).card=g.d4 v+g.d3 v :=
 iscd g.L g.L3 g.hL3_def g.hb4 g.c3 g.hc3 g.S g.hS_def v
private lemma n9a0 {v:Fin 13} (hvP:v∈g.P) (hd9:g.d2 v=9)
 {c:Fin 6} (ha0:g.a c=0):v∉g.S c:=fun hvS=>by
 have hd3:=(g.d439 hvP hd9).2;rw [g.hS_def c,mbu_] at hvS
 obtain ⟨A0,hA0f,hvA0⟩:=hvS
 obtain ⟨hA0L,hA03⟩:=ml3f g.hL3_def A0
 have h4:=g.hb4 A0.1 hA0L
 have hA0_4:A0.1.card=4:=by
  by_contra hne4
  have:1<=g.d3 v:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
  omega
 have ha1:1<=g.a c:=by
  rw [g.ha_def c];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,(mfp hA0f).2,hA0_4⟩⟩
 omega
private lemma n8b0 {v:Fin 13} (hvP:v∈g.P) (hd8:g.d2 v=8)
 {c:Fin 6} (hb0:g.b c=0):v∉g.S c:=fun hvS=>by
 have hd4:=(g.d438 hvP hd8).1;rw [g.hS_def c,mbu_] at hvS
 obtain ⟨A0,hA0f,hvA0⟩:=hvS
 obtain ⟨hA0L,hA03⟩:=ml3f g.hL3_def A0
 have h4:=g.hb4 A0.1 hA0L
 have hA0_3:A0.1.card=3:=by
  by_contra hne3
  have:1<=g.d4 v:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
  omega
 have hb1:1<=g.b c:=by
  rw [g.hb_def c];exact cpr_ ⟨A0,mfr ⟨mat_ _ _,(mfp hA0f).2,hA0_3⟩⟩
 omega
private lemma sa12:∑ c:Fin 6,(g.A c).card=12:=by
 have h1:∑ c:Fin 6,(g.A c).card=∑ v∈g.P,g.need v:=by
  trans ∑ c : Fin 6,∑ v∈g.P,if v∈g.A c then 1 else 0
  . refine sc_ rfl fun c _=>?_
    rw [sum_boole,Nat.cast_id]
    congr 1;ext v;simp only [mf_];exact ⟨fun h=>⟨mfp (g.hAsub c h),h⟩,fun h=>h.2⟩
  . rw [sum_comm];refine sc_ rfl fun v hv=>?_
    rw [sum_boole,Nat.cast_id];exact g.hAdeg v hv
 rw [h1,g.p5f.2.2.2.2]
private lemma dln (R:Finset (Fin 6)) {v:Fin 13} (hvP:v∈g.P) :
 g.dR R v<=g.need v:=by
 dsimp only [dR,need];rw [← g.hAdeg v hvP];exact clc fun c hc=>mfr ⟨mu_ c,(mfp hc).2⟩
private lemma dpma {R:Finset (Fin 6)} {c:Fin 6} {v:Fin 13}
 (hcR:c∈R) (hvA:v∈g.A c):1<=g.dR R v :=
 cpr_ ⟨c,mfr ⟨hcR,hvA⟩⟩
private lemma dee {R:Finset (Fin 6)} {c:Fin 6} {v:Fin 13}
 (hcR:c∈R) (hvA:v∈g.A c) :
 (R.filter fun c'=>c'≠c/\v∈g.A c').card+1=g.dR R v:=by
 have heq:(R.filter fun c'=>c'≠c/\v∈g.A c')=(R.filter fun c'=>v∈g.A c').erase c:=by
  ext c';simp only [mf_,me_];tauto
 have hmem:c∈R.filter fun c'=>v∈g.A c':=mfr ⟨hcR,hvA⟩;rw [heq,ceom hmem];have hpos:1<=g.dR R v:=g.dpma hcR hvA;dsimp only [dR] at hpos ⊢;omega
private lemma stw {R:Finset (Fin 6)} {c:Fin 6}
 (hcR:c∈R) (hstuck:¬ g.CanLast R c) :
 ∃ b:ℕ,b < (g.A c).card ∧
  b+1<=((g.A c).filter fun v=>g.av v c+1<=g.dR R v+b).card:=by
 dsimp only [CanLast] at hstuck;push Not at hstuck
 obtain ⟨b,hb⟩:=hstuck
 have heq:((g.A c).filter fun v=>g.av v c < (R.filter fun c'=>c'≠c/\v∈g.A c').card+(b+1)) =
  ((g.A c).filter fun v=>g.av v c+1<=g.dR R v+b):=by
  ext v;simp only [mf_]
  constructor
  . rintro ⟨hv,hlt⟩;have:=g.dee hcR hv;exact ⟨hv,by omega⟩
  . rintro ⟨hv,hle⟩;have:=g.dee hcR hv;exact ⟨hv,by omega⟩
 rw [heq] at hb
 have hle:((g.A c).filter fun v=>g.av v c+1<=g.dR R v+b).card<=(g.A c).card :=
  clc (fs _ _)
 exact ⟨b,by omega,by omega⟩
private lemma anes {R:Finset (Fin 6)} {c:Fin 6}
 (hcR:c∈R) (hstuck:¬ g.CanLast R c):(g.A c).Nonempty:=by
 obtain ⟨b,hb,_⟩:=g.stw hcR hstuck;exact cpp (by omega)
private lemma swn {v:Fin 13} (hvP:v∈g.P) {c₁ c₂:Fin 6}
 (hv1:v∈g.A c₁) (hav2:1<=g.av v c₂) (hv2:v∉g.A c₂)
 (hroom:(g.A c₂).card+1<=g.cap c₂) :
 g.cA*(g.A c₁).card+g.cAv*g.av v c₂ ≤
  g.cA*((g.A c₂).card+1)+g.cAv*g.av v c₁:=by
 have hne:c₁≠c₂:=fun h=>hv2 (h▸hv1);have hsw:=g.hswap v hvP c₁ c₂ hne hv1 hav2 hv2 hroom
 have hsw':(g.cA:ℤ)*((g.A c₁).card:ℤ)+(g.cAv:ℤ)*(g.av v c₂:ℤ) ≤
  (g.cA:ℤ)*(((g.A c₂).card+1:ℕ):ℤ)+(g.cAv:ℤ)*(g.av v c₁:ℤ):=by
  dsimp only [av] at hsw ⊢;push_cast;linarith
 exact_mod_cast hsw'
private lemma ald34 {v:Fin 13} {c:Fin 6} (hvS:v∉g.S c) :
 g.av v c+g.w c<=g.d2 v+g.m c*(g.d4 v+g.d3 v):=by
 let E2:=g.L.filter fun e=>e.card=2/\v∈e
 let N2:=E2.biUnion fun e=>e.erase v
 let Bv:=g.L3.filter fun B=>v∈B
 have hN2_card:N2.card=g.d2 v:=by
  have hinj:∀ e₁∈E2,∀ e₂∈E2,e₁≠e₂->Disjoint (e₁.erase v) (e₂.erase v):=fun e₁ h1 e₂ h2 hne =>
   dlp fun u hu1 hu2=>by
    have hv1:=(mfp h1).2.2;have hv2:=(mfp h2).2.2;have huv:u≠v:=(mep hu1).1
    have hsub:({u,v}:B13)⊆e₁∩e₂:=fun x hx=>by
     simp only [mi_,ms_] at hx
     rcases hx with rfl|rfl
     . exact mtr ⟨mome hu1,mome hu2⟩
     . exact mtr ⟨hv1,hv2⟩
    have hle1:=g.hlin e₁ (mfp h1).1 e₂ (mfp h2).1 hne;have:=(cpair huv).symm.trans_le (clc hsub);omega
  rw [card_biUnion (fun e₁ h1 e₂ h2 hne=>hinj e₁ h1 e₂ h2 hne)]
  calc ∑ e∈E2,(e.erase v).card=∑ _e∈E2,1:=sc_ rfl fun e he=>by rw [ceom (mfp he).2.2,(mfp he).2.1]
   _ = g.d2 v:=by simp [E2,d2]
 have hav_eq:g.av v c=(N2 \ g.S c).card:=by
  refine card_bij (fun e he=>((ce1_.mp (by
   rw [ceom (mfp (mfp he).1).2.2,
    (mfp (mfp he).1).2.1]:(e.erase v).card=1)).choose)) ?_ ?_ ?_
  . intro e he
    have heE:=(mfp he).1;have hdisj:=(mfp he).2;have hu:=(ce1_.mp (by rw [ceom (mfp heE).2.2,(mfp heE).2.1])).choose_spec;have hmem:_∈e.erase v:=hu.symm▸mss _;exact mdr ⟨mbu_.mpr ⟨e,heE,hmem⟩,fun hS=>disjoint_left.mp hdisj (mome hmem) hS⟩
  . intro e₁ h1 e₂ h2 heq
    have he1:=(mfp h1).1;have he2:=(mfp h2).1;have hu1:=(ce1_.mp (by rw [ceom (mfp he1).2.2,(mfp he1).2.1])).choose_spec;have hu2:=(ce1_.mp (by rw [ceom (mfp he2).2.2,(mfp he2).2.1])).choose_spec;have hm1:_∈e₁.erase v:=hu1.symm▸mss _;have hm2:_∈e₂.erase v:=heq▸(hu2.symm▸mss _)
    by_contra hne
    have huv:_≠v:=(mep hm1).1
    have hsub:({_,v}:B13)⊆e₁∩e₂:=fun x hx=>by
     simp only [mi_,ms_] at hx
     rcases hx with rfl|rfl
     . exact mtr ⟨mome hm1,mome hm2⟩
     . exact mtr ⟨(mfp he1).2.2,(mfp he2).2.2⟩
    have hle1:=g.hlin e₁ (mfp he1).1 e₂ (mfp he2).1 hne;have:=(cpair huv).symm.trans_le (clc hsub);omega
  . intro u hu
    obtain ⟨huN,huS⟩:=mdp hu
    obtain ⟨e,heE,hue⟩:=mbu_.mp huN
    have hdisj:Disjoint e (g.S c):=dlp fun x hxe hxS=>by
     by_cases hxv:x=v
     . exact hvS (hxv▸hxS)
     . have hxe':x∈e.erase v:=mer ⟨hxv,hxe⟩
       have h1:(e.erase v).card=1:=by rw [ceom (mfp heE).2.2,(mfp heE).2.1]
       have hxu:x=u:=by
        obtain ⟨y,hy⟩:=ce1_.mp h1
        exact (ms_.mp (hy▸hxe')).trans (ms_.mp (hy▸hue)).symm
       exact huS (hxu▸hxS)
    refine ⟨e,mfr ⟨heE,hdisj⟩,?_⟩
    have hu1:=(ce1_.mp (by rw [ceom (mfp heE).2.2,(mfp heE).2.1])).choose_spec;exact (ms_.mp (hu1▸hue)).symm
 have hS_sub:g.S c \ N2⊆(g.L3.attach.filter fun A=>g.c3 A=c).biUnion fun A =>
  Bv.biUnion fun B=>A.1∩B:=fun u hu=>by
  obtain ⟨huS,huN⟩:=mdp hu
  obtain ⟨A,hAf,huA⟩:=mbu_.mp (g.hS_def c▸huS)
  have huv:u≠v:=fun h=>hvS (h▸huS)
  obtain ⟨B,hBL,hvB,huB⟩:=g.hcov v u huv.symm
  have hB3:3<=B.card:=by
   by_contra hlt
   have hB2:B.card=2:=by have:=g.hsize B hBL;omega
   exact huN (mbu_.mpr ⟨B,mfr ⟨hBL,hB2,hvB⟩,mer ⟨huv,huB⟩⟩)
  exact mbu_.mpr ⟨A,hAf,mbu_.mpr ⟨B,mfr ⟨g.hL3_def▸mfr ⟨hBL,hB3⟩,hvB⟩,
   mtr ⟨huA,huB⟩⟩⟩
 have hBv_card:Bv.card=g.d4 v+g.d3 v:=by
  have hu:Bv=(g.L.filter fun b=>b.card=4/\v∈b)∪(g.L.filter fun b=>b.card=3/\v∈b):=by
   ext b;simp only [Bv,g.hL3_def,mf_,mn_]
   constructor
   . rintro ⟨⟨hbL,hb3⟩,hvb⟩;have:=g.hb4 b hbL
     by_cases h4:b.card=4;exact Or.inl ⟨hbL,h4,hvb⟩;exact Or.inr ⟨hbL,by omega,hvb⟩
   . rintro (⟨hbL,h4,hvb⟩|⟨hbL,h3,hvb⟩)<;>exact ⟨⟨hbL,by omega⟩,hvb⟩
  have hd:Disjoint (g.L.filter fun b=>b.card=4/\v∈b) (g.L.filter fun b=>b.card=3/\v∈b) :=
   dlp fun b h1 h2=>by have:=(mfp h1).2.1;have:=(mfp h2).2.1;omega
  rw [hu,cuod hd]
 have hm_card:(g.L3.attach.filter fun A=>g.c3 A=c).card=g.m c:=by
  dsimp only [m];rw [g.ha_def c,g.hb_def c];exact cbcab g.L g.L3 g.hL3_def g.hb4 g.c3 c
 have hS_diff_le:(g.S c \ N2).card<=g.m c*(g.d4 v+g.d3 v):=by
  calc (g.S c \ N2).card
    ≤ ((g.L3.attach.filter fun A=>g.c3 A = c).biUnion fun A=>Bv.biUnion fun B=>A.1∩B).card :=
     clc hS_sub
   _ ≤ ∑ A∈g.L3.attach.filter (fun A=>g.c3 A = c),(Bv.biUnion fun B=>A.1∩B).card :=
    card_biUnion_le
   _ ≤ ∑ _A∈g.L3.attach.filter (fun A=>g.c3 A = c),Bv.card:=sls_ fun A hAf=>by
    calc (Bv.biUnion fun B=>A.1∩B).card<=∑ B∈Bv,(A.1∩B).card:=card_biUnion_le
     _ ≤ ∑ _B∈Bv,1:=sls_ fun B hB=>by
      have hne:A.1≠B:=fun heq=>hvS (g.hS_def c▸mbu_.mpr ⟨A,hAf,heq▸(mfp hB).2⟩)
      let X:B13:=A.1
      have hX3:X∈g.L3:=A.2;have hB3:B∈g.L3:=(mfp hB).1;rw [g.hL3_def] at hX3 hB3;exact g.hlin X (mfp hX3).1 B (mfp hB3).1 hne
     _ = Bv.card:=by simp
   _ = g.m c*(g.d4 v+g.d3 v):=by rw [sum_const,smul_eq_mul,hm_card,hBv_card]
 have hsp1:=csaci N2 (g.S c);have hsp2:=csaci (g.S c) N2;rw [inter_comm] at hsp2;have hwc:=g.hw_def c;omega
private lemma a29a2 {v:Fin 13} (hvP:v∈g.P) (hd9:g.d2 v=9)
 {c:Fin 6} (ha2:g.a c=2) (hw8:g.w c=8) (hvS:v∉g.S c) :
 2<=g.av v c:=by
 have hd4_1:=(g.d439 hvP hd9).1
 obtain ⟨B,hBf⟩:=cpp (by omega:0 < g.d4 v)
 obtain ⟨hBL,hB4,hvB⟩:=mfp hBf
 let B':↑g.L3:=⟨B,g.hL3_def▸mfr ⟨hBL,by omega⟩⟩
 have hbon:=ageb g.L g.L3 g.hL3_def g.hlin g.hno3 g.c3 g.hc3 g.S g.hS_def
  g.a g.b g.ha_def g.hb_def
  (fun c₁ c₂ A h1 h2=>g.hw2_inter c₁ c₂ A h1 (by rw [g.hw_def c₁,g.hw_def c₂];exact h2))
  (fun c' hc'=>g.hlight_one c' (by rw [g.hw_def c'];exact hc')) v c hvS
 dsimp only at hbon;have hrew:∀ c',(g.S c').card=g.w c':=fun c'=>(g.hw_def c').symm
 simp_rw [hrew] at hbon
 by_cases hwB4:g.w (g.c3 B')=4
 . have hin4:1<=(g.L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\g.w (g.c3 A)=4).card :=
    cpr_ ⟨B',mfr ⟨mat_ _ _,hvB,hB4,hwB4⟩⟩
   have hbf : 1<=min 3 (max ((if 9<=g.w c then g.a c else 0)+(if 8<=g.w c then g.b c else 0)) (if g.a c=2 then 1 else 0)):=by
    rw [if_pos ha2];omega
   have hmul:1<=(g.L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\g.w (g.c3 A)=4).card *
    min 3 (max ((if 9<=g.w c then g.a c else 0)+(if 8<=g.w c then g.b c else 0)) (if g.a c=2 then 1 else 0)) :=
    calc 1=1*1:=by norm_num
     _ ≤ _:=Nat.mul_le_mul hin4 hbf
   dsimp only [av,d2] at hd9 ⊢;omega
 . have hwB5:5<=g.w (g.c3 B'):=by
    have haB:1<=g.a (g.c3 B'):=by
     rw [g.ha_def];exact cpr_ ⟨B',mfr ⟨mat_ _ _,rfl,hB4⟩⟩
    have:=g.hw_eq (g.c3 B');omega
   have hge5:1<=(g.L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\5<=g.w (g.c3 A)).card :=
    cpr_ ⟨B',mfr ⟨mat_ _ _,hvB,hB4,hwB5⟩⟩
   simp only [ha2,↓reduceIte] at hbon;dsimp only [av,d2] at hd9 ⊢;omega
private lemma a2p9 {v:Fin 13} (hvP:v∈g.P) (hd9:g.d2 v=9)
 {c:Fin 6} (hw8:g.w c<=8) (hvS:v∉g.S c):2<=g.av v c:=by
 by_cases hw7:g.w c<=7
 . have:=g.ags v c hvS;omega
 . have ha2:g.a c=2:=by have:=g.hw_eq c;have:=g.ha_le2 c;omega
   exact g.a29a2 hvP hd9 ha2 (by omega) hvS
private lemma w2cw3 {cL cH:Fin 6} (hw3:g.w cL=3) (hm3:3<=g.m cH) :
 g.S cL⊆g.S cH:=by
 have hwcH:9<=g.w cH:=by have:=g.hw_eq cH;dsimp only [m] at hm3;omega
 exact w2cv g.L g.L3 g.hL3_def g.hb4 g.c3 g.hc3 g.S g.hS_def
  (fun a b A h1 h2=>g.hw2_inter a b A h1 (by rw [g.hw_def a,g.hw_def b];exact h2))
  (by rw [← g.hw_def cL,cbcab g.L g.L3 g.hL3_def g.hb4 g.c3 cH,
   ← g.ha_def cH,← g.hb_def cH];dsimp only [m] at hm3;omega)
  (by rw [← g.hw_def cL,← g.hw_def cH];omega)
private lemma w3l8 {v:Fin 13} (hvP:v∈g.P) (hd8:g.d2 v=8)
 {cL:Fin 6} (hw4:g.w cL<=4) (hvS:v∈g.S cL):g.w cL=3:=by
 have hb1:g.b cL≠0:=fun h0=>g.n8b0 hvP hd8 h0 hvS;have:=g.hw_eq cL;omega
private lemma w4l9 {v:Fin 13} (hvP:v∈g.P) (hd9:g.d2 v=9)
 {cL:Fin 6} (hw4:g.w cL<=4) (hvS:v∈g.S cL):g.w cL=4:=by
 have ha1:g.a cL≠0:=fun h0=>g.n9a0 hvP hd9 h0 hvS;have:=g.hw_eq cL;omega
private lemma ag12 {v:Fin 13} (hvP:v∈g.P) (hd9:g.d2 v=9)
 {cL:Fin 6} (hw4:g.w cL=4) (hvSL:v∈g.S cL)
 {c:Fin 6} (hw9:9<=g.w c) (hvS:v∉g.S c) :
 12<=g.av v c+g.w c:=by
 have hd3_0:=(g.d439 hvP hd9).2
 have hin4:1<=(g.L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\g.w (g.c3 A)=4).card:=by
  rw [g.hS_def cL,mbu_] at hvSL
  obtain ⟨A0,hA0f,hvA0⟩:=hvSL
  obtain ⟨hA0L,hA03⟩:=ml3f g.hL3_def A0
  have h4:=g.hb4 A0.1 hA0L
  have hA0_4:A0.1.card=4:=by
   by_contra hne4
   have:1<=g.d3 v:=cpr_ ⟨A0.1,mfr ⟨hA0L,by omega,hvA0⟩⟩
   omega
  exact cpr_ ⟨A0,mfr ⟨mat_ _ _,hvA0,hA0_4,(mfp hA0f).2.symm▸hw4⟩⟩
 have hm3:3<=g.a c+g.b c:=by have:=g.hw_eq c;have:=g.ha_le2 c;omega
 have hbon:=ageb g.L g.L3 g.hL3_def g.hlin g.hno3 g.c3 g.hc3 g.S g.hS_def
  g.a g.b g.ha_def g.hb_def
  (fun c₁ c₂ A h1 h2=>g.hw2_inter c₁ c₂ A h1 (by rw [g.hw_def c₁,g.hw_def c₂];exact h2))
  (fun c' hc'=>g.hlight_one c' (by rw [g.hw_def c'];exact hc')) v c hvS
 dsimp only at hbon;have hrew:∀ c',(g.S c').card=g.w c':=fun c'=>(g.hw_def c').symm
 simp_rw [hrew] at hbon
 have hbf : 3<=min 3 (max ((if 9<=g.w c then g.a c else 0)+(if 8<=g.w c then g.b c else 0))
  (if g.a c=2 then 1 else 0)):=by
  rw [if_pos hw9,if_pos (by omega)];omega
 have hmul:3<=(g.L3.attach.filter fun A=>v∈A.1/\A.1.card=4/\g.w (g.c3 A)=4).card *
  min 3 (max ((if 9<=g.w c then g.a c else 0)+(if 8<=g.w c then g.b c else 0))
   (if g.a c=2 then 1 else 0)) :=
  calc 3=1*3:=by norm_num
   _ ≤ _:=Nat.mul_le_mul hin4 hbf
 dsimp only [av,d2] at hd9 ⊢;omega
private lemma Lout_card_ge {v:Fin 13} (hvP:v∈g.P) :
 (g.d2 v=9->g.Lg.card<=(g.Lg.filter fun cL=>v∉g.S cL).card+1) ∧
 (g.d2 v=8->g.Lg.card<=(g.Lg.filter fun cL=>v∉g.S cL).card+2):=by
 have hsp:=cfacfn (s:=g.Lg) (p:=fun cL=>v∈g.S cL)
 have hin:(g.Lg.filter fun cL=>v∈g.S cL).card<=g.d4 v+g.d3 v:=by
  rw [← g.isc v];exact clc fun c hc=>mfr ⟨mu_ c,(mfp hc).2⟩
 constructor
 . intro hd9;have:=g.d439 hvP hd9;omega
 . intro hd8;have:=g.d438 hvP hd8;omega
private lemma nlr {R:Finset (Fin 6)}
 (hstuck:∀ c∈R,¬ g.CanLast R c):∀ c∈R,6<=g.w c:=by
 have hno3:∀ c∈R,g.w c≠3:=fun c hcR hw3=>by
  obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
  let Bc:=(g.A c).filter fun v=>g.av v c+1<=g.dR R v+b
  have hBc_le5:Bc.card<=5:=(clc ((fs _ _).trans (g.hAsub c))).trans (by rw [g.hP5])
  have hb_le4:b<=4:=by change b+1<=Bc.card at hb_ge;omega
  have hP5:=g.p5f
  have hs_notBc:g.s∉Bc:=fun hs=>by
   have hsA:=(mfp hs).1;have hle:=(mfp hs).2;have hav:=g.ags g.s c (g.nms hsA);have hdeg:=g.dln R g.hsP;dsimp only [need] at hdeg;rw [if_pos rfl] at hdeg;omega
  have hBc_le4:Bc.card<=4:=by
   have hsub:Bc⊆g.P.erase g.s:=fun v hv=>mer ⟨fun h=>hs_notBc (h▸hv),g.hAsub c (mfp hv).1⟩;exact (clc hsub).trans (by rw [ceom g.hsP,g.hP5])
  have hb_le3:b<=3:=by change b+1<=Bc.card at hb_ge;omega
  have hmem_bad:∀ v∈Bc,(v∈g.P9/\v≠g.s/\3<=b):=fun v hv=>by
   have hvA:=(mfp hv).1;have hle:=(mfp hv).2;have hvP:=g.hAsub c hvA;have hav:=g.ags v c (g.nms hvA);have hdeg:=g.dln R hvP
   rcases hP5.1 v hvP with hd8|hd9
   . dsimp only [need] at hdeg;split_ifs at hdeg with hvs
     . subst hvs;omega
     . omega
   . by_cases hvs:v=g.s
     . exact absurd (hvs▸hv) hs_notBc
     . dsimp only [need] at hdeg;rw [if_neg hvs] at hdeg
       exact ⟨mfr ⟨hvP,hd9⟩,hvs,by omega⟩
  have hsub:Bc⊆g.P9.erase g.s:=fun v hv =>
   mer ⟨(hmem_bad v hv).2.1,(hmem_bad v hv).1⟩
  have hcard2:(g.P9.erase g.s).card=2:=by
   rw [ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),hP5.2.1]
  have hBc_le2:Bc.card<=2:=(clc hsub).trans (by omega)
  obtain ⟨v0,hv0⟩:=cpp (by change b+1<=Bc.card at hb_ge;omega:0 < Bc.card)
  have:=(hmem_bad v0 hv0).2.2;change b+1<=Bc.card at hb_ge;omega
 have hw4_props:∀ c∈R,g.w c=4 →
  ∃ b,(b=3\/b=4)/\4<=(g.A c).card ∧
  let Bc:=(g.A c).filter fun v=>g.av v c+1<=g.dR R v+b
  b+1<=Bc.card/\g.P8⊆Bc ∧
  (b=3->Bc=g.P.erase g.s/\(∀ v∈g.P.erase g.s,g.dR R v=g.need v) ∧
   (∀ v∈g.P8,g.av v c=4)/\(∀ u∈g.P9.erase g.s,g.av u c=5)) ∧
  (b=4->Bc=g.P/\(g.A c).card=5/\g.av g.s c=5 ∧
   g.dR R g.s=2/\∀ v∈g.P8,g.av v c<=5):=fun c hcR hw4=>by
  obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
  let Bc:=(g.A c).filter fun v=>g.av v c+1<=g.dR R v+b
  have hP5:=g.p5f;have hBc_le5:Bc.card<=5:=(clc ((fs _ _).trans (g.hAsub c))).trans (by rw [g.hP5])
  have hb_ge3:3<=b:=by
   by_contra hlt
   have hsub:Bc⊆g.P9.erase g.s:=fun v hv=>by
    have hvA:=(mfp hv).1;have hle:=(mfp hv).2;have hvP:=g.hAsub c hvA;have hav:=g.ags v c (g.nms hvA);have hdeg:=g.dln R hvP
    rcases hP5.1 v hvP with hd8|hd9
    . dsimp only [need] at hdeg;split_ifs at hdeg with hvs
      . subst hvs;omega
      . omega
    . by_cases hvs:v=g.s
      . dsimp only [need] at hdeg;rw [if_pos hvs] at hdeg;omega
      . exact mer ⟨hvs,mfr ⟨hvP,hd9⟩⟩
   have hcard2:(g.P9.erase g.s).card=2:=by
    rw [ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),hP5.2.1]
   have hBc2:Bc.card<=2:=(clc hsub).trans (by omega)
   change b+1<=Bc.card at hb_ge
   obtain ⟨v0,hv0⟩:=cpp (by omega:0 < Bc.card)
   have hvA:=(mfp hv0).1;have hle:=(mfp hv0).2;have hvP:=g.hAsub c hvA;have hav:=g.ags v0 c (g.nms hvA);have hdeg:=g.dln R hvP
   rcases hP5.1 v0 hvP with hd8|hd9
   . dsimp only [need] at hdeg;split_ifs at hdeg with hvs;subst hvs;omega;omega
   . dsimp only [need] at hdeg;split_ifs at hdeg<;>omega
  have hb34:b=3\/b=4:=by change b+1<=Bc.card at hb_ge;omega
  have hAc4:4<=(g.A c).card:=by omega
  have hBc_subP:Bc⊆g.P:=(fs _ _).trans (g.hAsub c)
  have h3_eq:b=3->Bc=g.P.erase g.s:=fun hb3=>by
   subst hb3
   have hs_not:g.s∉Bc:=fun hs=>by
    have hsA:=(mfp hs).1;have hle:=(mfp hs).2;have hav:=g.ags g.s c (g.nms hsA);have hdeg:=g.dln R g.hsP;dsimp only [need] at hdeg;rw [if_pos rfl] at hdeg;omega
   have hsub:Bc⊆g.P.erase g.s:=fun v hv=>mer ⟨fun h=>hs_not (h▸hv),hBc_subP hv⟩
   have hc4:(g.P.erase g.s).card=4:=by rw [ceom g.hsP,g.hP5]
   exact eoscl hsub (by change 3+1<=Bc.card at hb_ge;omega)
  have h4_eq:b=4->Bc=g.P:=fun hb4=>by
   subst hb4;exact eoscl hBc_subP (by change 4+1<=Bc.card at hb_ge;rw [g.hP5];omega)
  have hP8_sub:g.P8⊆Bc:=fun v hv=>by
   have hvP:=(mfp hv).1;have hd8:=(mfp hv).2
   have hvs:v≠g.s:=fun h=>by rw [h] at hd8;omega
   rcases hb34 with hb3|hb4
   . rw [h3_eq hb3];exact mer ⟨hvs,hvP⟩
   . rw [h4_eq hb4];exact hvP
  refine ⟨b,hb34,hAc4,hb_ge,hP8_sub,?_,?_⟩
  . intro hb3
    have heq:=h3_eq hb3
    refine ⟨heq,fun v hv=>?_,fun v hv=>?_,fun u hu=>?_⟩
    . have hvB:v∈Bc:=heq.symm▸hv
      have hvA:=(mfp hvB).1;have hle:=(mfp hvB).2;have hvP:=mome hv;have hvs:=(mep hv).1;have hav:=g.ags v c (g.nms hvA);have hdeg:=g.dln R hvP;dsimp only [need] at hdeg ⊢;rw [if_neg hvs] at hdeg ⊢
      rcases hP5.1 v hvP with hd8|hd9<;>omega
    . have hvB:v∈Bc:=hP8_sub hv
      have hvA:=(mfp hvB).1;have hle:=(mfp hvB).2;have hvP:=(mfp hv).1;have hd8:=(mfp hv).2
      have hvs:v≠g.s:=fun h=>by rw [h] at hd8;omega
      have hav:=g.ags v c (g.nms hvA);have hdeg:=g.dln R hvP;dsimp only [need] at hdeg;rw [if_neg hvs] at hdeg;omega
    . have huB:u∈Bc:=heq.symm▸mer ⟨(mep hu).1,(mfp (mome hu)).1⟩
      have huA:=(mfp huB).1;have hle:=(mfp huB).2;have huP:=(mfp (mome hu)).1;have hd9:=(mfp (mome hu)).2;have hus:=(mep hu).1;have hav:=g.ags u c (g.nms huA);have hdeg:=g.dln R huP;dsimp only [need] at hdeg;rw [if_neg hus] at hdeg;omega
  . intro hb4
    have heq:=h4_eq hb4;have hsB:g.s∈Bc:=heq.symm▸g.hsP;have hsA:=(mfp hsB).1;have hle:=(mfp hsB).2;have hav:=g.ags g.s c (g.nms hsA);have hdeg:=g.dln R g.hsP;dsimp only [need] at hdeg;rw [if_pos rfl] at hdeg
    have hAc5:(g.A c).card=5:=by
     have:=(clc (g.hAsub c)).trans (by rw [g.hP5]);omega
    refine ⟨heq,hAc5,by omega,by omega,fun v hv=>?_⟩
    have hvB:v∈Bc:=hP8_sub hv;have hvA:=(mfp hvB).1;have hlev:=(mfp hvB).2;have hvP:=(mfp hv).1;have hd8:=(mfp hv).2
    have hvs:v≠g.s:=fun h=>by rw [h] at hd8;omega
    have hdegv:=g.dln R hvP;dsimp only [need] at hdegv;rw [if_neg hvs] at hdegv;omega
 intro cL hcLR
 by_contra hlt
 have hw4:g.w cL=4:=by
  have h3:=g.hw_ge3 cL;have hne5:=g.w_ne5 cL;have hne3:=hno3 cL hcLR;omega
 have hP5:=g.p5f
 rcases g.cac with ⟨hw5_3,hcA20⟩|⟨hw5_4,hcA22⟩
 . have:=g.hw5_fix;omega
 ·
  have hallL4:∀ c'∈g.Lg,g.w c'=4/\g.b c'=0:=fun c' hc'=>by
   have hle4:=(mfp hc').2;have hge4:4<=g.w c':=hw5_4▸g.hw_sort c' 5 (by omega)
   have heq:=g.hw_eq c';exact ⟨by omega,by omega⟩
  have hHeavy_m2_of_L2:g.Lg.card=2->∀ c∈g.Hv,g.m c=2/\6<=g.w c/\g.w c<=8/\4<=g.cap c:=by
   intro hL2 c hcH
   have hH4:g.Hv.card=4:=by have:=g.lhc;omega
   have hsm:∑ x∈g.Hv,g.m x=8:=by have:=g.smh;omega
   have hm2:g.m c=2:=by
    have hge2:∀ x∈g.Hv,2<=g.m x:=fun x hx=>(g.mg2i x).mpr (mfp hx).2
    have hrest:2*(g.Hv.erase c).card<=∑ x∈g.Hv.erase c,g.m x :=
     calc _=∑ _x∈g.Hv.erase c,2:=by simp [mul_comm]
      _ ≤ _:=sls_ fun x hx=>hge2 x (mome hx)
    rw [ceom hcH,hH4] at hrest;rw [← ase_ _ _ hcH] at hsm;have:=hge2 c hcH;omega
   have hwe:=g.hw_eq c;have ha2:=g.ha_le2 c;have hw6:=(mfp hcH).2
   dsimp only [m] at hm2;dsimp only [cap];exact ⟨hm2,hw6,by omega,by omega⟩
  have hsumHL:(∑ c∈g.Hv,(g.A c).card)+∑ c∈g.Lg,(g.A c).card=12:=by
   have hd:Disjoint g.Hv g.Lg:=dlp fun c h1 h2=>by
    have:=(mfp h1).2;have:=(mfp h2).2;omega
   have hu:g.Hv∪g.Lg=univ:=by
    ext c;simp only [mn_,mf_,mu_,ta_,iff_true];have:=g.w_ne5 c;omega
   have h12:=g.sa12;rw [← hu,sum_union hd] at h12;exact h12
  have hno_b4:∀ c'∈R,g.w c'=4 →
   ¬ (g.A c'=g.P/\g.av g.s c'=5/\∀ v∈g.P8,g.av v c'<=5):=fun c' hc'R hw4' ⟨hAcP,havs5,havP8⟩=>by
   have hc'L:c'∈g.Lg:=mfr ⟨mu_ c',by omega⟩
   have hAc5:(g.A c').card=5:=by rw [hAcP,g.hP5]
   have hL24:=g.lgb
   by_cases hexP8:∃ c''∈g.Lg.erase c',g.P8⊆g.A c''
   . obtain ⟨c'',hc''e,hP8sub⟩:=hexP8
     have hc''ne:c''≠c':=(mep hc''e).1;have hc''L:c''∈g.Lg:=mome hc''e
     have hP8_sat:∀ v∈g.P8,∀ x:Fin 6,x≠c'->x≠c''->v∉g.A x:=fun v hvP8 x hx1 hx2 hvx=>by
      have hvP:=(mfp hvP8).1;have hd8:=(mfp hvP8).2
      have hvs:v≠g.s:=fun h=>by rw [h] at hd8;omega
      have hsub:({c',c'',x}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.A y:=fun y hy=>by
       simp only [mi_,ms_] at hy
       rcases hy with rfl|rfl|rfl
       . exact mfr ⟨mu_ _,hAcP.symm▸hvP⟩
       . exact mfr ⟨mu_ _,hP8sub hvP8⟩
       . exact mfr ⟨mu_ _,hvx⟩
      have hc3:({c',c'',x}:Finset (Fin 6)).card=3:=by
       rw [cinm (by simp [hc''ne.symm,hx1.symm]),cpair hx2.symm]
      have hle:=hc3.symm.trans_le (clc hsub);rw [g.hAdeg v hvP,if_neg hvs] at hle;dsimp only [d2] at hd8;omega
     by_cases hL3:3<=g.Lg.card
     . have:=g.hL2_fix;dsimp only [Lg] at hL3;omega
     ·
      have hL2:g.Lg.card=2:=by omega
      have hLeq:g.Lg={c',c''}:=(eoscl
       (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>assumption)
       (by rw [cpair hc''ne.symm,hL2])).symm
      have hAc''_ge2:2<=(g.A c'').card:=hP5.2.2.1▸clc hP8sub
      have hsumH_eq:∑ c∈g.Hv,(g.A c).card=7 - (g.A c'').card:=by
       rw [hLeq,sum_pair hc''ne.symm,hAc5] at hsumHL;omega
      have hH_swap:∀ cH∈g.Hv,g.s∉g.A cH->g.s∉g.S cH->2<=(g.A cH).card:=fun cH hcH hsA hsS=>by
       have ⟨_,_,hw8,hcap4⟩:=hHeavy_m2_of_L2 hL2 cH hcH;have havH:=g.a2p9 g.hsP hP5.2.2.2.1 hw8 hsS
       by_contra hlt
       have hroom:(g.A cH).card+1<=g.cap cH:=by omega
       have hsw:=g.swn g.hsP (by rw [hAcP];exact g.hsP) (by omega) hsA hroom;rw [hcA22,g.hcAv] at hsw;omega
      have hH_inS_le1:(g.Hv.filter fun cH=>g.s∈g.S cH).card<=1:=by
       have h1:(univ.filter fun y:Fin 6=>g.s∈g.S y).card=1:=by
        rw [g.isc g.s];have:=g.d439 g.hsP hP5.2.2.2.1;omega
       exact (clc fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩).trans (by omega)
      have hH_inA_le1:(g.Hv.filter fun cH=>g.s∈g.A cH).card<=1:=by
       have hdisj:Disjoint (g.Hv.filter fun cH=>g.s∈g.A cH) {c'} :=
        dsr.mpr fun h=>by have:=(mfp (mfp h).1).2;omega
       have hsub:(g.Hv.filter fun cH=>g.s∈g.A cH)∪{c'}⊆univ.filter fun y=>g.s∈g.A y :=
        usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
         (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸(by rw [hAcP];exact g.hsP)⟩)
       have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg g.s g.hsP,if_pos rfl] at hle;have:=hP5.2.2.2.1;dsimp only [d2] at this;omega
      by_cases hsA'':g.s∈g.A c''
      ·
       have hAc''_ge3:3<=(g.A c'').card:=by
        have hsub:insert g.s g.P8⊆g.A c'':=isub hsA'' hP8sub
        have hs_notP8:g.s∉g.P8:=fun h=>by have:=(mfp h).2;omega
        have hle:=clc hsub;rw [cinm hs_notP8,hP5.2.2.1] at hle;exact hle
       have hH_missA:∀ cH∈g.Hv,g.s∉g.A cH:=fun cH hcH hsH=>by
        have h1:cH≠c':=fun h=>by subst h;have:=(mfp hcH).2;omega
        have h2:cH≠c'':=fun h=>by have:=(mfp hcH).2;have h4:=(hallL4 c'' hc''L).1;rw [← h] at h4;omega
        have hsub:({c',c'',cH}:Finset (Fin 6))⊆univ.filter fun y=>g.s∈g.A y:=fun y hy=>by
         simp only [mi_,ms_] at hy
         rcases hy with rfl|rfl|rfl
         . exact mfr ⟨mu_ _,by rw [hAcP];exact g.hsP⟩
         . exact mfr ⟨mu_ _,hsA''⟩
         . exact mfr ⟨mu_ _,hsH⟩
        have hc3:({c',c'',cH}:Finset (Fin 6)).card=3:=by
         rw [cinm (by simp [hc''ne.symm,h1.symm]),cpair h2.symm]
        have hle:=hc3.symm.trans_le (clc hsub);rw [g.hAdeg g.s g.hsP,if_pos rfl] at hle;have:=hP5.2.2.2.1;dsimp only [d2] at this;omega
       let Hfree:=g.Hv.filter fun cH=>g.s∉g.S cH
       have hHf3:3<=Hfree.card:=by
        have hsp:=cfacfn (s:=g.Hv) (p:=fun cH=>g.s∈g.S cH)
        have hH4:g.Hv.card=4:=by have:=g.lhc;omega
        dsimp only [Hfree];omega
       have hsum6:6<=∑ cH∈g.Hv,(g.A cH).card :=
        calc 6<=2*Hfree.card:=by omega
         _ = ∑ _cH∈Hfree,2:=by simp [mul_comm]
         _ ≤ ∑ cH∈Hfree,(g.A cH).card:=sls_ fun cH hcH =>
          hH_swap cH (mfp hcH).1 (hH_missA cH (mfp hcH).1) (mfp hcH).2
         _ ≤ ∑ cH∈g.Hv,(g.A cH).card:=sum_le_sum_of_subset (fs _ _)
       omega
      ·
       by_cases hsS'':g.s∉g.S c''
       . have hav'':=g.ags g.s c'' hsS''
         have hroom:(g.A c'').card+1<=g.cap c'':=by
          dsimp only [cap];have:=(hallL4 c'' hc''L).1;have:=(clc (g.hAsub c'')).trans (by rw [g.hP5]);omega
         have hsw:=g.swn g.hsP (by rw [hAcP];exact g.hsP) (by have:=(hallL4 c'' hc''L).1;omega) hsA'' hroom
         have hAc''_ge4:4<=(g.A c'').card:=by have:=(hallL4 c'' hc''L).1;rw [hcA22,g.hcAv] at hsw;omega
         let Hfree:=g.Hv.filter fun cH=>g.s∉g.A cH/\g.s∉g.S cH
         have hHf2:2<=Hfree.card:=by
          have hH4:g.Hv.card=4:=by have:=g.lhc;omega
          have hbad:(g.Hv.filter fun cH=>g.s∈g.A cH\/g.s∈g.S cH).card<=2:=by
           have hsub:(g.Hv.filter fun cH=>g.s∈g.A cH\/g.s∈g.S cH) ⊆
            (g.Hv.filter fun cH=>g.s∈g.A cH)∪(g.Hv.filter fun cH=>g.s∈g.S cH):=by
            intro x hx;simp only [mf_,mn_] at hx ⊢;tauto
           exact (clc hsub).trans ((cule _ _).trans (by omega))
          have hsp:=cfacfn (s:=g.Hv) (p:=fun cH=>g.s∈g.A cH\/g.s∈g.S cH)
          have heq:(g.Hv.filter fun cH=>¬ (g.s∈g.A cH\/g.s∈g.S cH))=Hfree:=by
           ext x;simp only [Hfree,mf_,not_or]
          rw [heq] at hsp;omega
         have hsum4:4<=∑ cH∈g.Hv,(g.A cH).card :=
          calc 4<=2*Hfree.card:=by omega
           _ = ∑ _cH∈Hfree,2:=by simp [mul_comm]
           _ ≤ ∑ cH∈Hfree,(g.A cH).card:=sls_ fun cH hcH =>
            hH_swap cH (mfp hcH).1 (mfp hcH).2.1 (mfp hcH).2.2
           _ ≤ ∑ cH∈g.Hv,(g.A cH).card:=sum_le_sum_of_subset (fs _ _)
         omega
       ·
        push Not at hsS''
        have hH_notS:∀ cH∈g.Hv,g.s∉g.S cH:=fun cH hcH hsH=>by
         have hne:cH≠c'':=fun h=>by have:=(mfp hcH).2;have h4:=(hallL4 c'' hc''L).1;rw [← h] at h4;omega
         have h2:2<=(univ.filter fun y:Fin 6=>g.s∈g.S y).card :=
          (cpair hne).symm.trans_le (clc fun y hy=>by
           simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
         rw [g.isc g.s] at h2;have:=g.d439 g.hsP hP5.2.2.2.1;omega
        let Hfree:=g.Hv.filter fun cH=>g.s∉g.A cH
        have hHf3:3<=Hfree.card:=by
         have hsp:=cfacfn (s:=g.Hv) (p:=fun cH=>g.s∈g.A cH)
         have hH4:g.Hv.card=4:=by have:=g.lhc;omega
         dsimp only [Hfree];omega
        have hsum6:6<=∑ cH∈g.Hv,(g.A cH).card :=
         calc 6<=2*Hfree.card:=by omega
          _ = ∑ _cH∈Hfree,2:=by simp [mul_comm]
          _ ≤ ∑ cH∈Hfree,(g.A cH).card:=sls_ fun cH hcH =>
           hH_swap cH (mfp hcH).1 (mfp hcH).2 (hH_notS cH (mfp hcH).1)
          _ ≤ ∑ cH∈g.Hv,(g.A cH).card:=sum_le_sum_of_subset (fs _ _)
        omega
   ·
    push Not at hexP8
    have hall_ge4:∀ c''∈g.Lg.erase c',4<=(g.A c'').card:=fun c'' hc''e=>by
     have hc''L:=mome hc''e
     obtain ⟨v8,hv8,hv8not⟩:=not_subset.mp (hexP8 c'' hc''e)
     have hv8P:=(mfp hv8).1;have hd8:=(mfp hv8).2;have hv8_notS:v8∉g.S c'':=g.n8b0 hv8P hd8 (hallL4 c'' hc''L).2;have hav'':=g.ags v8 c'' hv8_notS
     have hAc''_le4:(g.A c'').card<=4:=by
      have hsub:g.A c''⊆g.P.erase v8:=fun u hu=>mer ⟨fun h=>hv8not (h▸hu),g.hAsub c'' hu⟩;exact (clc hsub).trans (by rw [ceom hv8P,g.hP5])
     have hroom:(g.A c'').card+1<=g.cap c'':=by dsimp only [cap];have:=(hallL4 c'' hc''L).1;omega
     have hsw:=g.swn hv8P (hAcP.symm▸hv8P) (by have:=(hallL4 c'' hc''L).1;omega) hv8not hroom;have:=havP8 v8 hv8;have:=(hallL4 c'' hc''L).1;rw [hcA22,g.hcAv] at hsw;omega
    by_cases hL3:3<=g.Lg.card
    . have:=g.hL2_fix;dsimp only [Lg] at hL3;omega
    . have hL2:g.Lg.card=2:=by omega
      have hc1:(g.Lg.erase c').card=1:=by rw [ceom hc'L,hL2]
      obtain ⟨c'',hc''eq⟩:=ce1_.mp hc1
      have hc''e:c''∈g.Lg.erase c':=hc''eq.symm▸mss c'';have hc''ne:=(mep hc''e).1;have hc''L:=mome hc''e
      have hAc''4:(g.A c'').card=4:=by
       obtain ⟨v8,hv8,hv8not⟩:=not_subset.mp (hexP8 c'' hc''e)
       have hsub:g.A c''⊆g.P.erase v8:=fun u hu=>mer ⟨fun h=>hv8not (h▸hu),g.hAsub c'' hu⟩;have hle4:=(clc hsub).trans (by rw [ceom (mfp hv8).1,g.hP5]);have hge4:=hall_ge4 c'' hc''e;omega
      obtain ⟨v8,hv8,hv8not⟩:=not_subset.mp (hexP8 c'' hc''e)
      have hAc''_eq:g.A c''=g.P.erase v8 :=
       eoscl (fun u hu=>mer ⟨fun h=>hv8not (h▸hu),g.hAsub c'' hu⟩)
        (by rw [ceom (mfp hv8).1,g.hP5,hAc''4])
      have hsA'':g.s∈g.A c'':=by
       rw [hAc''_eq];exact mer ⟨fun h=>by have:=(mfp hv8).2;rw [← h] at this;omega,g.hsP⟩
      have hLeq:g.Lg={c',c''}:=(eoscl
       (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>assumption)
       (by rw [cpair hc''ne.symm,hL2])).symm
      have hsumH3:∑ cH∈g.Hv,(g.A cH).card=3:=by
       rw [hLeq,sum_pair hc''ne.symm,hAc5,hAc''4] at hsumHL;omega
      have hH_missA:∀ cH∈g.Hv,g.s∉g.A cH:=fun cH hcH hsH=>by
       have h1:cH≠c':=fun h=>by subst h;have:=(mfp hcH).2;omega
       have h2:cH≠c'':=fun h=>by have:=(mfp hcH).2;have h4:=(hallL4 c'' hc''L).1;rw [← h] at h4;omega
       have hsub:({c',c'',cH}:Finset (Fin 6))⊆univ.filter fun y=>g.s∈g.A y:=fun y hy=>by
        simp only [mi_,ms_] at hy
        rcases hy with rfl|rfl|rfl
        . exact mfr ⟨mu_ _,by rw [hAcP];exact g.hsP⟩
        . exact mfr ⟨mu_ _,hsA''⟩
        . exact mfr ⟨mu_ _,hsH⟩
       have hc3:({c',c'',cH}:Finset (Fin 6)).card=3:=by
        rw [cinm (by simp [hc''ne.symm,h1.symm]),cpair h2.symm]
       have hle:=hc3.symm.trans_le (clc hsub);rw [g.hAdeg g.s g.hsP,if_pos rfl] at hle;have:=hP5.2.2.2.1;dsimp only [d2] at this;omega
      let Hfree:=g.Hv.filter fun cH=>g.s∉g.S cH
      have hH_inS_le1:(g.Hv.filter fun cH=>g.s∈g.S cH).card<=1:=by
       have h1:(univ.filter fun y:Fin 6=>g.s∈g.S y).card=1:=by
        rw [g.isc g.s];have:=g.d439 g.hsP hP5.2.2.2.1;omega
       exact (clc fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩).trans (by omega)
      have hHf3:3<=Hfree.card:=by
       have hsp:=cfacfn (s:=g.Hv) (p:=fun cH=>g.s∈g.S cH)
       have hH4:g.Hv.card=4:=by have:=g.lhc;omega
       dsimp only [Hfree];omega
      have hsum6:6<=∑ cH∈g.Hv,(g.A cH).card :=
       calc 6<=2*Hfree.card:=by omega
        _ = ∑ _cH∈Hfree,2:=by simp [mul_comm]
        _ ≤ ∑ cH∈Hfree,(g.A cH).card:=sls_ fun cH hcH=>by
         have hcHH:=(mfp hcH).1;have hsS:=(mfp hcH).2;have ⟨_,_,hw8,hcap4⟩:=hHeavy_m2_of_L2 hL2 cH hcHH;have havH:=g.a2p9 g.hsP hP5.2.2.2.1 hw8 hsS
         by_contra hlt
         have hsw:=g.swn g.hsP (by rw [hAcP];exact g.hsP) (by omega) (hH_missA cH hcHH) (by omega);rw [hcA22,g.hcAv] at hsw;omega
        _ ≤ ∑ cH∈g.Hv,(g.A cH).card:=sum_le_sum_of_subset (fs _ _)
      omega
  have hb3_of_mem:∀ c'∈R,g.w c'=4 →
   4<=(g.A c').card/\g.P.erase g.s⊆g.A c' ∧
   (∀ v∈g.P.erase g.s,g.dR R v=g.need v) ∧
   (∀ v∈g.P8,g.av v c'=4)/\(∀ u∈g.P9.erase g.s,g.av u c'=5):=fun c' hc'R hw4'=>by
   obtain ⟨b',hb'34,hAc4',_,_,h3',h4'⟩:=hw4_props c' hc'R hw4'
   rcases hb'34 with rfl|rfl
   . obtain ⟨hBc_eq,hdeg_eq,hav8,hav9⟩:=h3' rfl
     exact ⟨hAc4',hBc_eq▸fs _ _,hdeg_eq,hav8,hav9⟩
   . obtain ⟨hBc_eq,hAc5',havs5,_,hav8le5⟩:=h4' rfl
     have hAcP:g.A c'=g.P:=eoscl (g.hAsub c') (by rw [g.hP5,hAc5']);exact absurd ⟨hAcP,havs5,hav8le5⟩ (hno_b4 c' hc'R hw4')
  obtain ⟨hAcL4,hsubL,hdeg_eq,hav8L,hav9L⟩:=hb3_of_mem cL hcLR hw4
  have hallL_inR:∀ c'∈g.Lg,c'∈R:=fun c' hc'L=>by
   by_contra hnotR
   have hAc'_sub:g.A c'⊆{g.s}:=fun v hv=>by
    by_contra hvs
    have hvE:v∈g.P.erase g.s:=mer ⟨by simpa using hvs,g.hAsub c' hv⟩;have hdeq:=hdeg_eq v hvE
    have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {c'} :=
     dsr.mpr fun h=>hnotR (mfp h).1
    have hsub:(R.filter fun x=>v∈g.A x)∪{c'}⊆univ.filter fun x=>v∈g.A x :=
     usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
      (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hv⟩)
    have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v (g.hAsub c' hv)] at hle;dsimp only [dR,need,d2] at hdeq hle;omega
   have hAc'_le1:(g.A c').card<=1:=(clc hAc'_sub).trans (by simp)
   obtain ⟨v8,hv8⟩:=cpp (by rw [hP5.2.2.1];omega:0 < g.P8.card)
   have hv8P:=(mfp hv8).1;have hd8:=(mfp hv8).2
   have hv8s:v8≠g.s:=fun h=>by rw [h] at hd8;omega
   have hv8A:v8∈g.A cL:=hsubL (mer ⟨hv8s,hv8P⟩);have hv8notA':v8∉g.A c':=fun h=>hv8s (ms_.mp (hAc'_sub h));have hav':=g.ags v8 c' (g.n8b0 hv8P hd8 (hallL4 c' hc'L).2)
   have hroom:(g.A c').card+1<=g.cap c':=by dsimp only [cap];have:=(hallL4 c' hc'L).1;omega
   have hsw:=g.swn hv8P hv8A (by have:=(hallL4 c' hc'L).1;omega) hv8notA' hroom;have:=hav8L v8 hv8;have:=(hallL4 c' hc'L).1;rw [hcA22,g.hcAv] at hsw;omega
  have hallL_ge4:∀ c'∈g.Lg,4<=(g.A c').card:=fun c' hc'L =>
   (hb3_of_mem c' (hallL_inR c' hc'L) (hallL4 c' hc'L).1).1
  have hsumL_ge:4*g.Lg.card<=∑ c'∈g.Lg,(g.A c').card :=
   calc _=∑ _c'∈g.Lg,4:=by simp [mul_comm]
    _ ≤ _:=sls_ hallL_ge4
  have hL24:=g.lgb
  by_cases hL4:g.Lg.card=4
  . have:=g.hL2_fix;dsimp only [Lg] at hL4;omega
  . by_cases hL3:g.Lg.card=3
    . have:=g.hL2_fix;dsimp only [Lg] at hL3;omega
    ·
     have hL2:g.Lg.card=2:=by omega
     have hH4:g.Hv.card=4:=by have:=g.lhc;omega
     have hsumH_le4:∑ cH∈g.Hv,(g.A cH).card<=4:=by omega
     obtain ⟨v8,hv8⟩:=cpp (by rw [hP5.2.2.1];omega:0 < g.P8.card)
     have hv8P:=(mfp hv8).1;have hd8:=(mfp hv8).2
     have hv8s:v8≠g.s:=fun h=>by rw [h] at hd8;omega
     have hH_notAv8:∀ cH∈g.Hv,v8∉g.A cH:=fun cH hcHH hv8H=>by
      have hdisj:Disjoint g.Lg {cH} :=
       dsr.mpr fun h=>by have:=(mfp h).2;have:=(mfp hcHH).2;omega
      have hsub:g.Lg∪{cH}⊆univ.filter fun y=>v8∈g.A y:=usub
       (fun y hy=>mfr ⟨mu_ _,(hb3_of_mem y (hallL_inR y hy) (hallL4 y hy).1).2.1 (mer ⟨hv8s,hv8P⟩)⟩)
       (fun y hy=>mfr ⟨mu_ _,(ms_.mp hy)▸hv8H⟩)
      have hle:=clc hsub;rw [cuod hdisj,csg,hL2,g.hAdeg v8 hv8P,if_neg hv8s] at hle;dsimp only [d2] at hd8;omega
     have hH_ge2_of_notSv8:∀ cH∈g.Hv,v8∉g.S cH->2<=(g.A cH).card:=fun cH hcHH hv8S=>by
      have ⟨hm2,_,_,hcap4⟩:=hHeavy_m2_of_L2 hL2 cH hcHH
      have hne:cH≠cL:=fun h=>by subst h;have:=(mfp hcHH).2;omega
      have hadd:=g.aaa v8 hne hv8S (g.n8b0 hv8P hd8 (hallL4 cL (mfr ⟨mu_ _,by omega⟩)).2)
      have hmL:g.m cL=1:=(g.me1i cL).mpr (by omega);have havL4:=hav8L v8 hv8;rw [hm2,hmL] at hadd
      by_contra hlt
      have hsw:=g.swn hv8P (hsubL (mer ⟨hv8s,hv8P⟩)) (by omega) (hH_notAv8 cH hcHH) (by omega);rw [hcA22,g.hcAv] at hsw;omega
     let Hout:=g.Hv.filter fun cH=>v8∉g.S cH
     let Hin:=g.Hv.filter fun cH=>v8∈g.S cH
     have hHin_le2:Hin.card<=2:=by
      have h2:(univ.filter fun y:Fin 6=>v8∈g.S y).card=2:=by
       rw [g.isc v8];have:=g.d438 hv8P hd8;omega
      exact (clc fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩).trans (by omega)
     have hHsp:=cfacfn (s:=g.Hv) (p:=fun cH=>v8∈g.S cH)
     have hHout_ge2:2<=Hout.card:=by dsimp only [Hout,Hin] at *;omega
     have hsum_out:2*Hout.card<=∑ cH∈Hout,(g.A cH).card :=
      calc _=∑ _cH∈Hout,2:=by simp [mul_comm]
       _ ≤ _:=sls_ fun cH hcH=>hH_ge2_of_notSv8 cH (mfp hcH).1 (mfp hcH).2
     have hsum_split:(∑ cH∈Hin,(g.A cH).card)+(∑ cH∈Hout,(g.A cH).card)=∑ cH∈g.Hv,(g.A cH).card:=by
      have hd:Disjoint Hin Hout:=dlp fun x h1 h2=>(mfp h2).2 (mfp h1).2
      have hu:Hin∪Hout=g.Hv:=by
       ext x;simp only [Hin,Hout,mn_,mf_];by_cases h:v8∈g.S x<;>tauto
      rw [← sum_union hd,hu]
     have hHin_eq2:Hin.card=2:=by
      have hHsp':Hin.card+Hout.card=g.Hv.card:=hHsp;omega
     have hHin_zero:∀ cH∈Hin,(g.A cH).card=0:=fun cH hcH=>by
      have hle:=single_le_sum (f:=fun x=>(g.A x).card) (fun _ _=>Nat.zero_le _) hcH;omega
     have hHin_w7:∀ cH∈Hin,g.w cH<=7:=fun cH hcH=>by
      have hcHH:=(mfp hcH).1;have hv8S:=(mfp hcH).2;have ⟨hm2,_,hw8,_⟩:=hHeavy_m2_of_L2 hL2 cH hcHH;have hbne:g.b cH≠0:=fun h0=>g.n8b0 hv8P hd8 h0 hv8S;have:=g.hw_eq cH;dsimp only [m] at hm2;omega
     obtain ⟨u,hu⟩:=cpp (by rw [ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),hP5.2.1];omega:0 < (g.P9.erase g.s).card)
     have huP:=(mfp (mome hu)).1;have hd9:=(mfp (mome hu)).2;have hus:=(mep hu).1
     obtain ⟨c1,c2,hc12,hHin_eq⟩:=card_eq_two.mp hHin_eq2
     have hc1in:c1∈Hin:=hHin_eq.symm▸mis_ c1 {c2};have hc2in:c2∈Hin:=hHin_eq.symm▸miom (mss c2)
     have hex_notS:∃ cH∈Hin,u∉g.S cH:=by
      by_cases h1:u∉g.S c1
      . exact ⟨c1,hc1in,h1⟩
      . push Not at h1
        refine ⟨c2,hc2in,fun h2=>?_⟩
        have hge2:2<=(univ.filter fun y:Fin 6=>u∈g.S y).card :=
         (cpair hc12).symm.trans_le (clc fun y hy=>by
          simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
        rw [g.isc u] at hge2;have:=g.d439 huP hd9;omega
     obtain ⟨cH,hcHin,hu_notS⟩:=hex_notS
     have hAcH0:=hHin_zero cH hcHin
     have hu_notA:u∉g.A cH:=fun h=>by have:=cpr_ ⟨u,h⟩;omega
     have hwcH7:=hHin_w7 cH hcHin
     have havH:=g.ags u cH hu_notS
     have hroom:(g.A cH).card+1<=g.cap cH:=by dsimp only [cap];omega
     have hsw:=g.swn huP (hsubL (mer ⟨hus,huP⟩)) (by omega) hu_notA hroom;have:=hav9L u hu;rw [hcA22,g.hcAv] at hsw;omega
private lemma l2p (hL2:g.Lg.card=2) :
 g.Hv={0,1,2,3}/\g.Lg={4,5} ∧
 ∀ c∈g.Hv,g.m c=2/\6<=g.w c/\g.w c<=8/\4<=g.cap c:=by
 have hHL:=g.lhc;have hsm:=g.smh
 have hw3_6:6<=g.w 3:=by
  by_contra hlt
  have hw3_4:g.w 3<=4:=by have:=g.w_ne5 3;omega
  have hsub:({3,4,5}:Finset (Fin 6))⊆g.Lg:=fun x hx=>by
   simp only [mi_,ms_] at hx
   rcases hx with rfl|rfl|rfl
   . exact mfr ⟨mu_ _,hw3_4⟩
   . exact mfr ⟨mu_ _,(g.hw_sort 3 4 (by decide)).trans hw3_4⟩
   . exact mfr ⟨mu_ _,(g.hw_sort 3 5 (by decide)).trans hw3_4⟩
  have:=clc hsub;rw [cinm (by decide),cpair (by decide)] at this;omega
 have hH_eq:g.Hv={0,1,2,3}:=by
  refine (eoscl (fun x hx=>?_) (by rw [cinm (by decide),cinm (by decide),cpair (by decide)];omega)).symm
  simp only [mi_,ms_] at hx
  rcases hx with rfl|rfl|rfl|rfl
  . exact mfr ⟨mu_ _,hw3_6.trans (g.hw_sort 0 3 (by decide))⟩
  . exact mfr ⟨mu_ _,hw3_6.trans (g.hw_sort 1 3 (by decide))⟩
  . exact mfr ⟨mu_ _,hw3_6.trans (g.hw_sort 2 3 (by decide))⟩
  . exact mfr ⟨mu_ _,hw3_6⟩
 have hL_eq:g.Lg={4,5}:=by
  ext x;simp only [Lg,mf_,mu_,ta_,mi_,ms_]
  have hne5:=g.w_ne5 x
  have hmemH:x∈g.Hv<->x=0\/x=1\/x=2\/x=3:=by
   rw [hH_eq];simp only [mi_,ms_]
  constructor
  . intro hle4;by_contra hnot;push Not at hnot
    have hH:x∈g.Hv:=hmemH.mpr (by fin_cases x<;>simp_all);have:=(mfp hH).2;omega
  . rintro (rfl|rfl)
    . by_contra hgt;have:=hmemH.mp (mfr ⟨mu_ 4,by omega⟩);simp at this
    . by_contra hgt;have:=hmemH.mp (mfr ⟨mu_ 5,by omega⟩);simp at this
 refine ⟨hH_eq,hL_eq,fun c hcH=>?_⟩
 have hge2:∀ x∈g.Hv,2<=g.m x:=fun x hx=>(g.mg2i x).mpr (mfp hx).2
 have hm2:g.m c=2:=by
  have hadd:=ase_ g.Hv g.m hcH
  have her3:(g.Hv.erase c).card=3:=by rw [ceom hcH];omega
  have hge6:6<=∑ x∈g.Hv.erase c,g.m x :=
   calc 6=∑ _x∈g.Hv.erase c,2:=by simp [her3]
    _ ≤ _:=sls_ fun x hx=>hge2 x (mome hx)
  have:=hge2 c hcH;omega
 have hwe:=g.hw_eq c;have ha2:=g.ha_le2 c;dsimp only [m,cap] at hm2 ⊢
 exact ⟨hm2,(mfp hcH).2,by omega,by omega⟩
private lemma l2h (hL2:g.Lg.card=2) {v:Fin 13}
 {c₁ c₂:Fin 6} (hc1:c₁∈g.Hv) (hc2:c₂∈g.Hv) (hne:c₁≠c₂)
 (hv1:v∉g.S c₁) (hv2:v∉g.S c₂) :
 g.d2 v<=g.av v c₁+g.av v c₂+4:=by
 have hp:=(g.l2p hL2).2.2;have h1:=(hp c₁ hc1).1;have h2:=(hp c₂ hc2).1;have h:=g.aaa v hne hv1 hv2;rw [h1,h2] at h;exact h
private lemma l2a1 (hL2:g.Lg.card=2)
 {c:Fin 6} (hcH:c∈g.Hv) (hAc3:3<=(g.A c).card) :
 ∀ v∈g.A c,2<=g.av v c:=by
 obtain ⟨_,hL_eq,hHp⟩:=g.l2p hL2
 have hP5:=g.p5f
 intro v hvA
 have hvP:=g.hAsub c hvA;have hwc8:=(hHp c hcH).2.2.1;have hwc6:=(hHp c hcH).2.1
 rcases hP5.1 v hvP with hd8|hd9
 . by_contra hlt
   have hav1:g.av v c=1:=by have hpos:=g.hAval c v hvA;change 1<=g.av v c at hpos;omega
   have hvs:v≠g.s:=fun h=>by rw [h] at hd8;omega
   have hvnotSL:∀ cL∈g.Lg,v∉g.S cL:=fun cL hcLL hvSL=>by
    have:=g.w3l8 hvP hd8 (mfp hcLL).2 hvSL;have:=g.hw_sort cL 5 (Fin.le_last cL);have:=g.hw5_fix;omega
   have hex_miss:∃ cL∈g.Lg,v∉g.A cL:=by
    by_contra hall;push Not at hall
    have hdisj:Disjoint g.Lg {c}:=dsr.mpr fun h=>by
     have:=(mfp h).2;omega
    have hsub:g.Lg∪{c}⊆univ.filter fun x=>v∈g.A x :=
     usub (fun x hx=>mfr ⟨mu_ _,hall x hx⟩)
      (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvA⟩)
    have hle:=clc hsub;rw [cuod hdisj,hL2,csg,g.hAdeg v hvP,if_neg hvs] at hle;dsimp only [d2] at hd8;omega
   obtain ⟨cL,hcLL,hvnotA⟩:=hex_miss
   have havL:=g.ags v cL (hvnotSL cL hcLL)
   have hAcL4:(g.A cL).card<=4:=by
    have hsub:g.A cL⊆g.P.erase v:=fun x hx=>mer ⟨fun h=>hvnotA (h▸hx),g.hAsub cL hx⟩;exact (clc hsub).trans (by rw [ceom hvP,g.hP5])
   have hwL4:=(mfp hcLL).2;have hsw:=g.swn hvP hvA (by omega) hvnotA (by dsimp only [cap];omega);rw [g.hcAv] at hsw
   rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 . exact g.a2p9 hvP hd9 hwc8 (g.nms hvA)
private lemma lsi1 {c₁ c₂:Fin 6} (hne:c₁≠c₂)
 (hw1:g.w c₁<=4) (hw2:g.w c₂<=4):(g.S c₁∩g.S c₂).card<=1:=by
 obtain ⟨B1,hB1eq⟩:=ce1_.mp (g.hlight_one c₁ hw1)
 obtain ⟨B2,hB2eq⟩:=ce1_.mp (g.hlight_one c₂ hw2)
 have hS1:g.S c₁=B1.1:=by rw [g.hS_def c₁,hB1eq,singleton_biUnion]
 have hS2:g.S c₂=B2.1:=by rw [g.hS_def c₂,hB2eq,singleton_biUnion]
 have hB1m:B1∈g.L3.attach.filter (fun A=>g.c3 A=c₁):=by rw [hB1eq];exact mss B1
 have hB2m:B2∈g.L3.attach.filter (fun A=>g.c3 A=c₂):=by rw [hB2eq];exact mss B2
 have hc1:g.c3 B1=c₁:=(mfp hB1m).2;have hc2:g.c3 B2=c₂:=(mfp hB2m).2;have hBne:B1.1≠B2.1:=fun h=>hne (hc1.symm.trans ((congrArg g.c3 (Subtype.ext h)).trans hc2));rw [hS1,hS2];have hB1L:B1.1∈g.L:=(mfp (by rw [← g.hL3_def];exact B1.2)).1;have hB2L:B2.1∈g.L:=(mfp (by rw [← g.hL3_def];exact B2.2)).1;exact g.hlin B1.1 hB1L B2.1 hB2L hBne
private lemma l2b0 {R:Finset (Fin 6)} (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) {c:Fin 6} (hcR:c∈R) (hAc3:3<=(g.A c).card)
 {b:ℕ} (hb1:b<=1)
 (hb_ge:b+1<=((g.A c).filter fun v=>g.av v c+1<=g.dR R v+b).card):False:=by
 have hR_heavy:=g.nlr hstuck;have hR_subH:R⊆g.Hv:=fun x hx=>mfr ⟨mu_ x,hR_heavy x hx⟩
 obtain ⟨hH_eq,hL_eq,hHp⟩:=g.l2p hL2
 have hcH:c∈g.Hv:=hR_subH hcR;have hwc8:=(hHp c hcH).2.2.1;have hwc6:=(hHp c hcH).2.1;have hP5:=g.p5f;have hav_ge2:=g.l2a1 hL2 hcH hAc3
 let Bc:=(g.A c).filter fun v=>g.av v c+1<=g.dR R v+b
 by_cases hb0:b=0
 . obtain ⟨v,hvB⟩:=cpp (by change b+1<=Bc.card at hb_ge;omega:0 < Bc.card)
   have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA;have hav2:=hav_ge2 v hvA
   have hdeg3:g.dR R v=3:=by
    have hle:=g.dln R hvP;dsimp only [need] at hle
    rcases hP5.1 v hvP with hd8|hd9<;>(split_ifs at hle<;>omega)
   have hd9:g.d2 v=9:=by
    have hle:=g.dln R hvP;dsimp only [need] at hle
    rcases hP5.1 v hvP with h8|h9
    . split_ifs at hle<;>omega
    . exact h9
   have hvs:v≠g.s:=fun h=>by
    have hle:=g.dln R hvP;dsimp only [need] at hle;rw [if_pos h] at hle;omega
   have hav_eq2:g.av v c=2:=by omega
   have hLout1:1<=(g.Lg.filter fun cL=>v∉g.S cL).card:=by
    have:=(g.Lout_card_ge hvP).1 hd9;omega
   obtain ⟨cL,hcLf⟩:=cpp hLout1
   have hcLL:=(mfp hcLf).1;have hvSL:=(mfp hcLf).2
   have hvnotAL:v∉g.A cL:=fun hvL=>by
    have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL} :=
     dsr.mpr fun h=>by have:=hR_heavy cL (mfp h).1;have:=(mfp hcLL).2;omega
    have hsub:(R.filter fun x=>v∈g.A x)∪{cL}⊆univ.filter fun x=>v∈g.A x :=
     usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
      (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvL⟩)
    have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP,if_neg hvs] at hle;dsimp only [dR,d2] at hdeg3 hd9;omega
   have havL:=g.ags v cL hvSL
   have hAcL4:(g.A cL).card<=4 :=
    (clc fun x hx=>mer ⟨by intro h;subst h;exact hvnotAL hx,g.hAsub cL hx⟩).trans (by rw [ceom hvP,g.hP5])
   have hwL4:=(mfp hcLL).2;have hsw:=g.swn hvP hvA (by omega) hvnotAL (by dsimp only [cap];omega);rw [g.hcAv] at hsw
   rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 . have hb_eq1:b=1:=by omega
   have hBc2:2<=Bc.card:=by change b+1<=Bc.card at hb_ge;omega
   by_cases hex92:∃ v∈Bc,g.d2 v=9/\g.av v c=2
   . obtain ⟨v,hvB,hd9,hav2⟩:=hex92
     have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA
     have hwc7:7<=g.w c:=by have:=g.ags v c (g.nms hvA);omega
     have hLout_inA:∀ cL∈g.Lg,v∉g.S cL->v∈g.A cL:=fun cL hcLL hvSL=>by
      by_contra hvnotA
      have havL:=g.ags v cL hvSL
      have hAcL4:(g.A cL).card<=4 :=
       (clc fun x hx=>mer ⟨by intro h;subst h;exact hvnotA hx,g.hAsub cL hx⟩).trans (by rw [ceom hvP,g.hP5])
      have hwL4:=(mfp hcLL).2;have hsw:=g.swn hvP hvA (by omega) hvnotA (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
     have hdeg2:2<=g.dR R v:=by omega
     have hLin_pos:1<=(g.Lg.filter fun cL=>v∈g.S cL).card:=by
      by_contra h0
      have hall_out:∀ cL∈g.Lg,v∈g.A cL:=fun cL hcLL =>
       hLout_inA cL hcLL fun hvS=>h0 (cpr_ ⟨cL,mfr ⟨hcLL,hvS⟩⟩)
      have hdisj:Disjoint (R.filter fun x=>v∈g.A x) g.Lg :=
       dlp fun x h1 h2=>by have:=hR_heavy x (mfp h1).1;have:=(mfp h2).2;omega
      have hsub:(R.filter fun x=>v∈g.A x)∪g.Lg⊆univ.filter fun x=>v∈g.A x :=
       usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
        (fun x hx=>mfr ⟨mu_ _,hall_out x hx⟩)
      have hle:=clc hsub;rw [cuod hdisj,hL2,g.hAdeg v hvP] at hle;dsimp only [dR,d2] at hdeg2 hd9;split_ifs at hle<;>omega
     obtain ⟨cL₁,hcL1f⟩:=cpp hLin_pos
     have h1L:=(mfp hcL1f).1;have hvS1:=(mfp hcL1f).2;have hw4_1:g.w cL₁=4:=g.w4l9 hvP hd9 (mfp h1L).2 hvS1
     have hb0_1:g.b cL₁=0:=by have:=g.hw_eq cL₁;omega
     have hLin_eq1:(g.Lg.filter fun cL=>v∈g.S cL).card=1:=by
      have hsub:g.Lg.filter (fun cL=>v∈g.S cL)⊆univ.filter fun x=>v∈g.S x :=
       fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩
      have:=clc hsub;rw [g.isc v] at this;have:=g.d439 hvP hd9;omega
     have hLout_eq1:(g.Lg.filter fun cL=>v∉g.S cL).card=1:=by
      have:=cfacfn (s:=g.Lg) (p:=fun cL=>v∈g.S cL);omega
     obtain ⟨cL₂,hcL2eq⟩:=ce1_.mp hLout_eq1
     have hcL2f:cL₂∈g.Lg.filter fun cL=>v∉g.S cL:=hcL2eq.symm▸mss cL₂;have h2L:=(mfp hcL2f).1;have hvnotS2:=(mfp hcL2f).2;have hvA2:v∈g.A cL₂:=hLout_inA cL₂ h2L hvnotS2;have hne12:cL₁≠cL₂:=fun h=>hvnotS2 (h▸hvS1)
     have hLeq:g.Lg={cL₁,cL₂}:=(eoscl
      (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>assumption)
      (by rw [cpair hne12,hL2])).symm
     have hvnotSH:∀ h∈g.Hv,v∉g.S h:=fun h hh hvSh=>by
      have hne:h≠cL₁:=fun heq=>by have:=(mfp hh).2;rw [heq] at this;omega
      have hsub:({h,cL₁}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
     have hdeg_eq2:g.dR R v=2:=by
      have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL₂} :=
       dsr.mpr fun h=>by have:=hR_heavy cL₂ (mfp h).1;have:=(mfp h2L).2;omega
      have hsub:(R.filter fun x=>v∈g.A x)∪{cL₂}⊆univ.filter fun x=>v∈g.A x :=
       usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
        (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvA2⟩)
      have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP] at hle;dsimp only [dR,d2] at hdeg2 hd9 ⊢;split_ifs at hle<;>omega
     have hHmiss2:2<=(g.Hv.filter fun h=>v∉g.A h).card:=by
      have hHin2:(g.Hv.filter fun h=>v∈g.A h).card<=2:=by
       have hdisj:Disjoint (g.Hv.filter fun h=>v∈g.A h) {cL₂} :=
        dsr.mpr fun h=>by have:=(mfp (mfp h).1).2;have:=(mfp h2L).2;omega
       have hsub:(g.Hv.filter fun h=>v∈g.A h)∪{cL₂}⊆univ.filter fun x=>v∈g.A x :=
        usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
         (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvA2⟩)
       have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP] at hle;dsimp only [d2] at hd9;split_ifs at hle<;>omega
      have hsp:=cfacfn (s:=g.Hv) (p:=fun h=>v∈g.A h);have:=g.lhc;omega
     obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < (g.Hv.filter fun h=>v∉g.A h).card)
     have hh1H:=(mfp hh1f).1;have hvnotA_h1:=(mfp hh1f).2;have hh2H:=(mfp hh2f).1;have hvnotA_h2:=(mfp hh2f).2
     have hge3_of:∀ h∈({h₁,h₂}:Finset (Fin 6)),3<=(g.A h).card:=fun h hm=>by
      have hf:h∈g.Hv.filter fun x=>v∉g.A x:=by
       simp only [mi_,ms_] at hm;rcases hm with rfl|rfl<;>assumption
      have hH:=(mfp hf).1;have hvnot:=(mfp hf).2;have hne:h≠c:=fun heq=>hvnot (heq▸hvA)
      have hav3:3<=g.av v h:=by have:=g.l2h hL2 hcH hH hne.symm (g.nms hvA) (hvnotSH h hH);omega
      by_cases hcap:(g.A h).card+1<=g.cap h
      . have hsw:=g.swn hvP hvA (by omega) hvnot hcap
        rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
      . have:=(hHp h hH).2.2.2;omega
     have h1_3:=hge3_of h₁ (by simp);have h2_3:=hge3_of h₂ (by simp)
     obtain ⟨c_oth,hc_oth_e⟩:=cpp (by rw [ceom (mfr ⟨hcR,hvA⟩)];dsimp only [dR] at hdeg_eq2;omega :
      0 < ((R.filter fun x=>v∈g.A x).erase c).card)
     have hco_ne:=(mep hc_oth_e).1;have hco_R:=(mfp (mome hc_oth_e)).1;have hvA_co:=(mfp (mome hc_oth_e)).2;have hco_pos:1<=(g.A c_oth).card:=cpr_ ⟨v,hvA_co⟩;have h2_pos:1<=(g.A cL₂).card:=cpr_ ⟨v,hvA2⟩
     have hHeq4:g.Hv={c,c_oth,h₁,h₂}:=by
      have hne_c1:c≠h₁:=fun h=>hvnotA_h1 (h▸hvA);have hne_c2:c≠h₂:=fun h=>hvnotA_h2 (h▸hvA);have hne_o1:c_oth≠h₁:=fun h=>hvnotA_h1 (h▸hvA_co);have hne_o2:c_oth≠h₂:=fun h=>hvnotA_h2 (h▸hvA_co)
      have hsub:({c,c_oth,h₁,h₂}:Finset (Fin 6))⊆g.Hv:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl|rfl
       . exact hcH
       . exact hR_subH hco_R
       . exact hh1H
       . exact hh2H
      have hc4:({c,c_oth,h₁,h₂}:Finset (Fin 6)).card=4:=by
       rw [cinm (by simp [hco_ne.symm,hne_c1,hne_c2]),
        cinm (by simp [hne_o1,hne_o2]),cpair hh12]
      have:=g.lhc;exact (eoscl hsub (by omega)).symm
     have hsum_all:(g.A c).card+(g.A c_oth).card+(g.A h₁).card+(g.A h₂).card +
      (g.A cL₁).card+(g.A cL₂).card=12:=by
      have hdisj:Disjoint g.Hv g.Lg:=dlp fun x h1 h2=>by
       have:=(mfp h1).2;have:=(mfp h2).2;omega
      have hu:g.Hv∪g.Lg=univ:=by
       ext x;simp only [mn_,mf_,mu_,ta_,iff_true];have:=g.w_ne5 x;omega
      have hs:=g.sa12;rw [← hu,sum_union hdisj,hHeq4,hLeq] at hs;have hne_c1:c≠h₁:=fun h=>hvnotA_h1 (h▸hvA);have hne_c2:c≠h₂:=fun h=>hvnotA_h2 (h▸hvA);have hne_o1:c_oth≠h₁:=fun h=>hvnotA_h1 (h▸hvA_co);have hne_o2:c_oth≠h₂:=fun h=>hvnotA_h2 (h▸hvA_co)
      rw [sum_insert (by simp [hco_ne.symm,hne_c1,hne_c2]),sum_insert (by simp [hne_o1,hne_o2]),
       sum_pair hh12,sum_pair hne12] at hs;omega
     obtain ⟨u,huE⟩:=cpp (by rw [ceom hvB];omega:0 < (Bc.erase v).card)
     have huv:=(mep huE).1;have huB:=mome huE;have huA:=(mfp huB).1;have hub:=(mfp huB).2;have huP:=g.hAsub c huA
     have havu_le3:g.av u c<=3:=by
      have hle:=g.dln R huP;dsimp only [need] at hle
      rcases hP5.1 u huP with h8|h9<;>(split_ifs at hle<;>omega)
     by_cases huS1:u∈g.S cL₁
     ·
      have hud9:g.d2 u=9:=by
       rcases hP5.1 u huP with h8|h9
       . exact absurd huS1 (g.n8b0 huP h8 hb0_1)
       . exact h9
      have hunotS2:u∉g.S cL₂:=fun huS2=>by
       have hsub:({cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>u∈g.S x:=fun x hx=>by
        simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
       have hle:=clc hsub;rw [cpair hne12,g.isc u] at hle;have:=g.d439 huP hud9;omega
      have huA2:u∈g.A cL₂:=by
       by_contra hunotA2
       have havL2:=g.ags u cL₂ hunotS2;have hw2:=(mfp h2L).2;have hsw:=g.swn huP huA (by omega) hunotA2 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
      have hAcL2_2:(g.A cL₂).card=2:=by
       have hsub:({v,u}:B13)⊆g.A cL₂:=fun x hx=>by
        simp only [mi_,ms_] at hx;rcases hx with rfl|rfl;exact hvA2;exact huA2
       have:=clc hsub;rw [cpair huv.symm] at this;omega
      have hAcL1_0:(g.A cL₁).card=0:=by omega
      have hA2eq:g.A cL₂={v,u}:=(eoscl (fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl;exact hvA2;exact huA2) (by rw [cpair huv.symm,hAcL2_2])).symm
      obtain ⟨z,hzE⟩:=cpp (by rw [ceom (mer ⟨huv,huA⟩),ceom hvA];omega :
       0 < (((g.A c).erase v).erase u).card)
      have hzu:=(mep hzE).1;have hzv:=(mep (mome hzE)).1;have hzA:=mome (mome hzE);have hzP:=g.hAsub c hzA
      have hznot1:z∉g.A cL₁:=fun h=>by have:=cpr_ ⟨z,h⟩;omega
      have hznot2:z∉g.A cL₂:=fun h=>by rw [hA2eq] at h;simp only [mi_,ms_] at h;rcases h with h|h;exact hzv h;exact hzu h
      rcases hP5.1 z hzP with hzd8|hzd9
      . have hznotS1:=g.n8b0 hzP hzd8 hb0_1
        have havz1:=g.ags z cL₁ hznotS1;have havz_le5:=g.al12 z c (g.nms hzA);have hsw:=g.swn hzP hzA (by omega) hznot1 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
      . have havz_le4:g.av z c<=4:=by
         have h:=g.ald34 (g.nms hzA);rw [(hHp c hcH).1] at h;have:=g.d439 hzP hzd9;omega
        by_cases hzS1:z∈g.S cL₁
        . have hznotS2:z∉g.S cL₂:=fun hzS2=>by
           have hsub:({cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>z∈g.S x:=fun x hx=>by
            simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
           have hle:=clc hsub;rw [cpair hne12,g.isc z] at hle;have:=g.d439 hzP hzd9;omega
          have havz2:=g.ags z cL₂ hznotS2;have hw2:=(mfp h2L).2;have hsw:=g.swn hzP hzA (by omega) hznot2 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
        . have havz1:=g.ags z cL₁ hzS1
          have hsw:=g.swn hzP hzA (by omega) hznot1 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
     ·
      have huA1:u∈g.A cL₁:=by
       by_contra hunot1
       have havu1:=g.ags u cL₁ huS1;have hle_u:=g.dln R huP;dsimp only [need] at hle_u
       rcases hP5.1 u huP with hu8|hu9
       . have havu2:g.av u c<=2:=by split_ifs at hle_u<;>omega
         have hsw:=g.swn huP huA (by omega) hunot1 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
       . have hsw:=g.swn huP huA (by omega) hunot1 (by dsimp only [cap];omega)
         rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
      have hAcL1_1:(g.A cL₁).card=1:=by have:=cpr_ ⟨u,huA1⟩;omega
      have hAcL2_1:(g.A cL₂).card=1:=by omega
      have hA1eq:g.A cL₁={u}:=(eoscl (ssi.mpr huA1) (by rw [csg,hAcL1_1])).symm;have hA2eq:g.A cL₂={v}:=(eoscl (ssi.mpr hvA2) (by rw [csg,hAcL2_1])).symm;have hu_notA2:u∉g.A cL₂:=fun h=>huv (ms_.mp (hA2eq▸h))
      have hud9:g.d2 u=9:=by
       rcases hP5.1 u huP with h8|h9
       . have hdeg1:g.dR R u=1:=by
          have hdisj:Disjoint (R.filter fun x=>u∈g.A x) {cL₁} :=
           dsr.mpr fun h=>by have:=hR_heavy cL₁ (mfp h).1;omega
          have hsub:(R.filter fun x=>u∈g.A x)∪{cL₁}⊆univ.filter fun x=>u∈g.A x :=
           usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
            (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸huA1⟩)
          have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg u huP] at hle;have hpos:=g.dpma hcR huA;dsimp only [dR,d2] at hpos h8 ⊢;split_ifs at hle<;>omega
         have:=hav_ge2 u huA;omega
       . exact h9
      have huS2:u∈g.S cL₂:=by
       by_contra hunotS2
       have havu2:=g.ags u cL₂ hunotS2;have hw2:=(mfp h2L).2;have hsw:=g.swn huP huA (by omega) hu_notA2 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
      have hw4_2:g.w cL₂=4:=g.w4l9 huP hud9 (mfp h2L).2 huS2
      have hw5_eq4:g.w 5=4:=by
       have h5L:(5:Fin 6)∈g.Lg:=by rw [hL_eq];decide
       rw [hLeq] at h5L;simp only [mi_,ms_] at h5L
       rcases h5L with h|h<;>rw [h]<;>assumption
      obtain ⟨z,hzE⟩:=cpp (by rw [ceom (mer ⟨huv,huA⟩),ceom hvA];omega :
       0 < (((g.A c).erase v).erase u).card)
      have hzu:=(mep hzE).1;have hzv:=(mep (mome hzE)).1;have hzA:=mome (mome hzE);have hzP:=g.hAsub c hzA;have hznot1:z∉g.A cL₁:=fun h=>hzu (ms_.mp (hA1eq▸h));have hznot2:z∉g.A cL₂:=fun h=>hzv (ms_.mp (hA2eq▸h))
      rcases hP5.1 z hzP with hzd8|hzd9
      . have hznotS1:=g.n8b0 hzP hzd8 hb0_1
        have havz1:=g.ags z cL₁ hznotS1;have havz_le5:=g.al12 z c (g.nms hzA);have hsw:=g.swn hzP hzA (by omega) hznot1 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
      . have havz_le4:g.av z c<=4:=by
         have h:=g.ald34 (g.nms hzA);rw [(hHp c hcH).1] at h;have:=g.d439 hzP hzd9;omega
        by_cases hzS1:z∈g.S cL₁
        . have hznotS2:z∉g.S cL₂:=fun hzS2=>by
           have hsub:({cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>z∈g.S x:=fun x hx=>by
            simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
           have hle:=clc hsub;rw [cpair hne12,g.isc z] at hle;have:=g.d439 hzP hzd9;omega
          have havz2:=g.ags z cL₂ hznotS2;have hw2:=(mfp h2L).2;have hsw:=g.swn hzP hzA (by omega) hznot2 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
        . have havz1:=g.ags z cL₁ hzS1
          have hsw:=g.swn hzP hzA (by omega) hznot1 (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨hw5_3,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
   ·
    push Not at hex92
    have hBc_sat:∀ v∈Bc,g.dR R v=g.need v/\v≠g.s ∧
     (g.d2 v=8/\g.av v c=2\/g.d2 v=9/\g.av v c=3):=fun v hvB=>by
     have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA;have hav2:=hav_ge2 v hvA;have hle:=g.dln R hvP
     rcases hP5.1 v hvP with h8|h9
     . have hvs:v≠g.s:=fun h=>by rw [h] at h8;omega
       dsimp only [need] at hle ⊢;rw [if_neg hvs] at hle ⊢
       exact ⟨by omega,hvs,Or.inl ⟨h8,by omega⟩⟩
     . have hav3:3<=g.av v c:=by have:=hex92 v hvB h9;omega
       have hvs:v≠g.s:=fun h=>by dsimp only [need] at hle;rw [if_pos h] at hle;omega
       dsimp only [need] at hle ⊢;rw [if_neg hvs] at hle ⊢
       exact ⟨by omega,hvs,Or.inr ⟨h9,by omega⟩⟩
    have hL_erase_of:∀ v∈Bc,∀ cL∈g.Lg,v∉g.S cL->g.A cL=g.P.erase v:=fun v hvB cL hcLL hvSL=>by
     have hvA:=(mfp hvB).1;have hvP:=g.hAsub c hvA;have ⟨hdeg_eq,hvs,hcase⟩:=hBc_sat v hvB
     have hvnotAL:v∉g.A cL:=fun hvL=>by
      have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL} :=
       dsr.mpr fun h=>by have:=hR_heavy cL (mfp h).1;have:=(mfp hcLL).2;omega
      have hsub:(R.filter fun x=>v∈g.A x)∪{cL}⊆univ.filter fun x=>v∈g.A x :=
       usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
        (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvL⟩)
      have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP] at hle;dsimp only [dR,need,d2] at hdeg_eq;omega
     have havL:=g.ags v cL hvSL;have hwL4:=(mfp hcLL).2;have hsub:g.A cL⊆g.P.erase v:=fun x hx=>mer ⟨fun h=>hvnotAL (h▸hx),g.hAsub cL hx⟩;have hAcL4:(g.A cL).card<=4:=(clc hsub).trans (by rw [ceom hvP,g.hP5]);have hsw:=g.swn hvP hvA (by rcases hcase with ⟨h8,_⟩|⟨h9,_⟩<;>omega) hvnotAL (by dsimp only [cap];omega);rw [g.hcAv] at hsw
     have h4:(g.A cL).card=4:=by
      rcases hcase with ⟨h8,ha2⟩|⟨h9,ha3⟩<;>rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
     exact eoscl hsub (by rw [ceom hvP,g.hP5,h4])
    obtain ⟨v₁,hv1B,v₂,hv2B,hv12⟩:=oltc.mp (by omega:1 < Bc.card)
    have hex_out:∀ v∈({v₁,v₂}:B13),v∈Bc →
     (∃ cL∈g.Lg,v∉g.S cL)\/(v∈g.S 4/\v∈g.S 5/\g.w 4=3/\g.w 5=3):=fun v _ hvB=>by
     by_cases h:∃ cL∈g.Lg,v∉g.S cL
     . exact Or.inl h
     . push Not at h;right
       have h4L:(4:Fin 6)∈g.Lg:=by rw [hL_eq];decide
       have h5L:(5:Fin 6)∈g.Lg:=by rw [hL_eq];decide
       have hvS4:=h 4 h4L;have hvS5:=h 5 h5L;have hvP:=g.hAsub c (mfp hvB).1
       rcases (hBc_sat v hvB).2.2 with ⟨h8,_⟩|⟨h9,_⟩
       . exact ⟨hvS4,hvS5,g.w3l8 hvP h8 (mfp h4L).2 hvS4,
          g.w3l8 hvP h8 (mfp h5L).2 hvS5⟩
       . have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cpair (by decide),g.isc v] at hle;have:=g.d439 hvP h9;omega
    have hkill_of_out:∀ (u w:Fin 13),u≠w->u∈Bc->w∈Bc->∀ cL∈g.Lg,u∉g.S cL->False :=
     fun u w huw huB hwB cL hcLL huSL=>by
      have hAeq:=hL_erase_of u huB cL hcLL huSL;have hwP:=g.hAsub c (mfp hwB).1;have hwAL:w∈g.A cL:=hAeq.symm▸mer ⟨huw.symm,hwP⟩;have hdeg:=(hBc_sat w hwB).1
      have hdisj:Disjoint (R.filter fun x=>w∈g.A x) {cL} :=
       dsr.mpr fun h=>by have:=hR_heavy cL (mfp h).1;have:=(mfp hcLL).2;omega
      have hsub:(R.filter fun x=>w∈g.A x)∪{cL}⊆univ.filter fun x=>w∈g.A x :=
       usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
        (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hwAL⟩)
      have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg w hwP] at hle;dsimp only [dR,need,d2] at hdeg;omega
    rcases hex_out v₁ (by simp) hv1B with ⟨cL,hcLL,hv1SL⟩|⟨h1S4,h1S5,hw4,hw5⟩
    . exact hkill_of_out v₁ v₂ hv12 hv1B hv2B cL hcLL hv1SL
    . rcases hex_out v₂ (by simp) hv2B with ⟨cL,hcLL,hv2SL⟩|⟨h2S4,h2S5,_,_⟩
      . exact hkill_of_out v₂ v₁ hv12.symm hv2B hv1B cL hcLL hv2SL
      . have hsub:({v₁,v₂}:B13)⊆g.S 4∩g.S 5:=fun x hx=>by
         simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
         . exact mtr ⟨h1S4,h1S5⟩
         . exact mtr ⟨h2S4,h2S5⟩
        have hle:=clc hsub;rw [cpair hv12] at hle;have:=g.lsi1 (by decide:(4:Fin 6)≠5) (by omega) (by omega);omega
private lemma l2c5 (hL2:g.Lg.card=2) {c:Fin 6} (hcH:c∈g.Hv)
 (hAc5:(g.A c).card=5):False:=by
 obtain ⟨hH_eq,hL_eq,hHp⟩:=g.l2p hL2
 have hP5:=g.p5f;have hAc_eq:g.A c=g.P:=eoscl (g.hAsub c) (by rw [g.hP5,hAc5]);have hwc6:6<=g.w c:=(hHp c hcH).2.1
 have h4L:(4:Fin 6)∈g.Lg:=by rw [hL_eq];decide
 have h5L:(5:Fin 6)∈g.Lg:=by rw [hL_eq];decide
 have hw4_le4:g.w 4<=4:=(mfp h4L).2;have hw5_le4:g.w 5<=4:=(mfp h5L).2
 have hav_c_P9:∀ v∈g.P9,g.av v c<=5:=fun v hv9=>by
  have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2;have h:=g.ald34 (g.nms (hAc_eq.symm▸hvP));rw [(hHp c hcH).1] at h;have:=g.d439 hvP hd9;omega
 have hsw_L:∀ {v:Fin 13} {cL:Fin 6},v∈g.P9->cL∈g.Lg->v∉g.S cL->v∉g.A cL →
  4<=(g.A cL).card:=fun {v cL} hv9 hcLL hvSL hvAL=>by
  have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2;have havL:=g.ags v cL hvSL;have hwL:=(mfp hcLL).2;have havc:=hav_c_P9 v hv9
  by_cases h4:4<=(g.A cL).card
  . exact h4
  . have hsw:=g.swn hvP (hAc_eq.symm▸hvP) (by omega) hvAL (by dsimp only [cap];omega)
    rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 have hsw_H:∀ {v:Fin 13} {h:Fin 6},v∈g.P9->h∈g.Hv.erase c->v∉g.S h->v∉g.A h →
  1<=(g.A h).card/\((g.A h).card=1->g.av v h=2):=fun {v h} hv9 hhE hvSh hvAh=>by
  have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2;have hhH:=mome hhE;have hwh8:=(hHp h hhH).2.2.1;have hcap:=(hHp h hhH).2.2.2;have havh:=g.a2p9 hvP hd9 hwh8 hvSh;have havc:=hav_c_P9 v hv9
  constructor
  . by_contra h0
    have hsw:=g.swn hvP (hAc_eq.symm▸hvP) (by omega) hvAh (by omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
  . intro h1
    have hsw:=g.swn hvP (hAc_eq.symm▸hvP) (by omega) hvAh (by omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 have hsum_split:(g.A c).card+(∑ h∈g.Hv.erase c,(g.A h).card)+(g.A 4).card+(g.A 5).card=12:=by
  have hdisj:Disjoint g.Hv g.Lg:=dlp fun x h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  have hu:g.Hv∪g.Lg=univ:=by
   ext x;simp only [mn_,Hv,Lg,mf_,mu_,ta_,iff_true];have:=g.w_ne5 x;omega
  have hs:=g.sa12;rw [← hu,sum_union hdisj,← ase_ g.Hv _ hcH,hL_eq,sum_pair (by decide)] at hs;omega
 have hL_ge3:3<=(g.A 4).card+(g.A 5).card:=by
  by_cases hbig:4<=(g.A 4).card\/4<=(g.A 5).card
  . omega
  . push Not at hbig
    have hcov:∀ v∈g.P9,(v∈g.A 4\/v∈g.S 4)/\(v∈g.A 5\/v∈g.S 5):=fun v hv9 =>
     ⟨by by_contra h;push Not at h;have:=hsw_L hv9 h4L h.2 h.1;omega,
      by by_contra h;push Not at h;have:=hsw_L hv9 h5L h.2 h.1;omega⟩
    have hdisjS:Disjoint (g.P9.filter fun v=>v∈g.S 4) (g.P9.filter fun v=>v∈g.S 5) :=
     dlp fun v h1 h2=>by
      have hvP:=(mfp (mfp h1).1).1;have hd9:=(mfp (mfp h1).1).2
      have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
       . exact mfr ⟨mu_ _,(mfp h1).2⟩
       . exact mfr ⟨mu_ _,(mfp h2).2⟩
      have hle:=clc hsub;rw [cpair (by decide),g.isc v] at hle;have:=g.d439 hvP hd9;omega
    have hS_le3:(g.P9.filter fun v=>v∈g.S 4).card+(g.P9.filter fun v=>v∈g.S 5).card<=3:=by
     rw [← cuod hdisjS];exact (clc (usub (fs _ _) (fs _ _))).trans (by omega)
    have hc4:g.P9.card<=(g.P9.filter fun v=>v∈g.A 4).card+(g.P9.filter fun v=>v∈g.S 4).card:=by
     calc g.P9.card<=((g.P9.filter fun v=>v∈g.A 4)∪(g.P9.filter fun v=>v∈g.S 4)).card :=
       clc fun v hv=>mn_.mpr (by rcases (hcov v hv).1 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))
      _ ≤ _:=cule _ _
    have hc5:g.P9.card<=(g.P9.filter fun v=>v∈g.A 5).card+(g.P9.filter fun v=>v∈g.S 5).card:=by
     calc g.P9.card<=((g.P9.filter fun v=>v∈g.A 5)∪(g.P9.filter fun v=>v∈g.S 5)).card :=
       clc fun v hv=>mn_.mpr (by rcases (hcov v hv).2 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))
      _ ≤ _:=cule _ _
    have hA4:(g.P9.filter fun v=>v∈g.A 4).card<=(g.A 4).card:=clc fun v hv=>(mfp hv).2;have hA5:(g.P9.filter fun v=>v∈g.A 5).card<=(g.A 5).card:=clc fun v hv=>(mfp hv).2;omega
 have hH_pos:∀ h∈g.Hv.erase c,1<=(g.A h).card:=fun h hhE=>by
  by_contra h0
  have hAh0:(g.A h).card=0:=by omega
  have hP9S:∀ v∈g.P9,v∈g.S h:=fun v hv9=>by
   by_contra hvSh;have hvnotA:v∉g.A h:=fun hA=>by have:=cpr_ ⟨v,hA⟩;omega
   have:=(hsw_H hv9 hhE hvSh hvnotA).1;omega
  have hP9notSL:∀ cL∈g.Lg,∀ v∈g.P9,v∉g.S cL:=fun cL hcLL v hv9 hvSL=>by
   have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
   have hne:h≠cL:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp hcLL).2;rw [heq] at *;omega
   have hsub:({h,cL}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
    simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
    . exact mfr ⟨mu_ _,hP9S v hv9⟩
    . exact mfr ⟨mu_ _,hvSL⟩
   have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
  have hLge3_each:∀ cL∈g.Lg,3<=(g.A cL).card:=fun cL hcLL=>by
   by_cases hsub:g.P9⊆g.A cL
   . have:=clc hsub;omega
   . obtain ⟨v,hv9,hvnotA⟩:=not_subset.mp hsub
     have:=hsw_L hv9 hcLL (hP9notSL cL hcLL v hv9) hvnotA;omega
  have h4ge3:=hLge3_each 4 h4L;have h5ge3:=hLge3_each 5 h5L
  have hher2:((g.Hv.erase c).erase h).card=2:=by
   have:=g.lhc;rw [ceom hhE,ceom hcH];omega
  have hex0:∃ h'∈(g.Hv.erase c).erase h,(g.A h').card=0:=by
   by_contra hall;push Not at hall
   have hge2:2<=∑ x∈(g.Hv.erase c).erase h,(g.A x).card :=
    calc 2=∑ _x∈(g.Hv.erase c).erase h,1:=by simp [hher2]
     _ ≤ _:=sls_ fun x hx=>Nat.pos_of_ne_zero (hall x hx)
   have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hhE;omega
  obtain ⟨h',hh'E,hAh'0⟩:=hex0
  have hne:h'≠h:=(mep hh'E).1;have hs9:g.s∈g.P9:=mfr ⟨g.hsP,hP5.2.2.2.1⟩
  have hsnotSh':g.s∉g.S h':=fun hsSh'=>by
   have hsub:({h,h'}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
    simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
    . exact mfr ⟨mu_ _,hP9S g.s hs9⟩
    . exact mfr ⟨mu_ _,hsSh'⟩
   have hle:=clc hsub;rw [cpair hne.symm,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
  have hsnotAh':g.s∉g.A h':=fun hA=>by have:=cpr_ ⟨g.s,hA⟩;omega
  have:=(hsw_H hs9 (mome hh'E) hsnotSh' hsnotAh').1;omega
 have hHe3:(g.Hv.erase c).card=3:=by have:=g.lhc;rw [ceom hcH];omega
 have hH_two1:2<=((g.Hv.erase c).filter fun h=>(g.A h).card=1).card:=by
  by_contra hlt
  have hgt1:2<=((g.Hv.erase c).filter fun h=>¬ (g.A h).card=1).card:=by
   have:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>(g.A h).card=1);omega
  have hsp:=sum_filter_add_sum_filter_not (g.Hv.erase c) (fun h=>(g.A h).card=1) (fun h=>(g.A h).card)
  have h1:((g.Hv.erase c).filter fun h=>(g.A h).card=1).card ≤
   ∑ h∈(g.Hv.erase c).filter fun h=>(g.A h).card=1,(g.A h).card:=by
   calc _=∑ _h∈(g.Hv.erase c).filter fun h=>(g.A h).card=1,1:=by simp
    _ ≤ _:=sls_ fun h hh=>by have:=(mfp hh).2;omega
  have h2:2*((g.Hv.erase c).filter fun h=>¬ (g.A h).card=1).card ≤
   ∑ h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card=1,(g.A h).card:=by
   calc _=∑ _h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card=1,2:=by simp [mul_comm]
    _ ≤ _:=sls_ fun h hh=>by have:=hH_pos h (mfp hh).1;have:=(mfp hh).2;omega
  have hcf:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>(g.A h).card=1);omega
 have hs9:g.s∈g.P9:=mfr ⟨g.hsP,hP5.2.2.2.1⟩;have hsAc:g.s∈g.A c:=hAc_eq.symm▸g.hsP
 have hkill_two_s:∀ {h₁ h₂:Fin 6},h₁∈g.Hv.erase c->h₂∈g.Hv.erase c->h₁≠h₂ →
  (g.A h₁).card=1->(g.A h₂).card=1 →
  g.s∉g.S h₁->g.s∉g.S h₂->g.s∉g.A h₁->g.s∉g.A h₂->False :=
  fun {h₁ h₂} h1E h2E hne h1c h2c h1S h2S h1A h2A=>by
   have hav1:=(hsw_H hs9 h1E h1S h1A).2 h1c;have hav2:=(hsw_H hs9 h2E h2S h2A).2 h2c;have hadd:=g.l2h hL2 (mome h1E) (mome h2E) hne h1S h2S;omega
 by_cases hsSL:g.s∈g.S 4\/g.s∈g.S 5
 . have hsnotSH:∀ h∈g.Hv.erase c,g.s∉g.S h:=fun h hhE hsSh=>by
    rcases hsSL with hsS4|hsS5
    . have hne:h≠4:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
      have hsub:({h,4}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cpair hne,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
    . have hne:h≠5:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
      have hsub:({h,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cpair hne,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
   by_cases hsAL:g.s∈g.A 4\/g.s∈g.A 5
   . obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>(g.A h).card=1).card)
     have hsnotAH:∀ h∈g.Hv.erase c,g.s∉g.A h:=fun h hhE hsAh=>by
      have hne_ch:c≠h:=(mep hhE).1.symm
      rcases hsAL with hsA4|hsA5
      . have hne_c4:c≠4:=fun heq=>by have:=(hHp c hcH).2.1;rw [heq] at this;omega
        have hne_h4:h≠4:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
        have hsub:({c,h,4}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
         simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_c4]),cpair hne_h4,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
      . have hne_c5:c≠5:=fun heq=>by have:=(hHp c hcH).2.1;rw [heq] at this;omega
        have hne_h5:h≠5:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
        have hsub:({c,h,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
         simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_c5]),cpair hne_h5,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
     exact hkill_two_s (mfp hh1f).1 (mfp hh2f).1 hh12 (mfp hh1f).2 (mfp hh2f).2
      (hsnotSH h₁ (mfp hh1f).1) (hsnotSH h₂ (mfp hh2f).1)
      (hsnotAH h₁ (mfp hh1f).1) (hsnotAH h₂ (mfp hh2f).1)
   . push Not at hsAL
     have hLge4:4<=(g.A 4).card+(g.A 5).card:=by
      rcases hsSL with hsS4|hsS5
      . have hsnotS5:g.s∉g.S 5:=fun hsS5=>by
         have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cpair (by decide),g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
        have:=hsw_L hs9 h5L hsnotS5 hsAL.2;omega
      . have hsnotS4:g.s∉g.S 4:=fun hsS4=>by
         have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cpair (by decide),g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
        have:=hsw_L hs9 h4L hsnotS4 hsAL.1;omega
     have hall1:∀ h∈g.Hv.erase c,(g.A h).card=1:=fun h hhE=>by
      have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hhE
      have hher2:((g.Hv.erase c).erase h).card=2:=by rw [ceom hhE,hHe3]
      have hge2:2<=∑ x∈(g.Hv.erase c).erase h,(g.A x).card :=
       calc 2=∑ _x∈(g.Hv.erase c).erase h,1:=by simp [hher2]
        _ ≤ _:=sls_ fun x hx=>hH_pos x (mome hx)
      have:=hH_pos h hhE;omega
     have hmiss2:2<=((g.Hv.erase c).filter fun h=>g.s∉g.A h).card:=by
      have hin1:((g.Hv.erase c).filter fun h=>g.s∈g.A h).card<=1:=by
       have hdisj:Disjoint ((g.Hv.erase c).filter fun h=>g.s∈g.A h) {c} :=
        dsr.mpr fun h=>(mep (mfp h).1).1 rfl
       have hsub:((g.Hv.erase c).filter fun h=>g.s∈g.A h)∪{c}⊆univ.filter fun x=>g.s∈g.A x :=
        usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
         (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hsAc⟩)
       have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
      have:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>g.s∈g.A h);omega
     obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>g.s∉g.A h).card)
     exact hkill_two_s (mfp hh1f).1 (mfp hh2f).1 hh12
      (hall1 h₁ (mfp hh1f).1) (hall1 h₂ (mfp hh2f).1)
      (hsnotSH h₁ (mfp hh1f).1) (hsnotSH h₂ (mfp hh2f).1)
      (mfp hh1f).2 (mfp hh2f).2
 . push Not at hsSL
   have hex_notAL:g.s∉g.A 4\/g.s∉g.A 5:=by
    by_contra hall;push Not at hall
    have hne_c4:c≠4:=fun heq=>by have:=(hHp c hcH).2.1;rw [heq] at this;omega
    have hne_c5:c≠5:=fun heq=>by have:=(hHp c hcH).2.1;rw [heq] at this;omega
    have hsub:({c,4,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
     simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl
     . exact mfr ⟨mu_ _,hsAc⟩
     . exact mfr ⟨mu_ _,hall.1⟩
     . exact mfr ⟨mu_ _,hall.2⟩
    have hle:=clc hsub;rw [cinm (by simp [hne_c4,hne_c5]),cpair (by decide),g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
   have hHge3:3<=∑ h∈g.Hv.erase c,(g.A h).card :=
    calc 3=∑ _h∈g.Hv.erase c,1:=by simp [hHe3]
     _ ≤ _:=sls_ fun h hh=>hH_pos h hh
   rcases hex_notAL with hsnot4|hsnot5
   . have h4_4:=hsw_L hs9 h4L hsSL.1 hsnot4
     have h5_0:(g.A 5).card=0:=by omega
     have hsnot5:g.s∉g.A 5:=fun hA=>by have:=cpr_ ⟨g.s,hA⟩;omega
     have:=hsw_L hs9 h5L hsSL.2 hsnot5;omega
   . have h5_4:=hsw_L hs9 h5L hsSL.2 hsnot5
     have h4_0:(g.A 4).card=0:=by omega
     have hsnot4:g.s∉g.A 4:=fun hA=>by have:=cpr_ ⟨g.s,hA⟩;omega
     have:=hsw_L hs9 h4L hsSL.1 hsnot4;omega
set_option maxHeartbeats 1200000 in
private lemma l2c4 {R:Finset (Fin 6)} (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) {c:Fin 6} (hcR:c∈R) (hAc4:4<=(g.A c).card):False:=by
 have hR_heavy:=g.nlr hstuck;have hR_subH:R⊆g.Hv:=fun x hx=>mfr ⟨mu_ x,hR_heavy x hx⟩
 obtain ⟨hH_eq,hL_eq,hHp⟩:=g.l2p hL2
 have hcH:c∈g.Hv:=hR_subH hcR;have hAc_le5:(g.A c).card<=5:=(clc (g.hAsub c)).trans (by rw [g.hP5])
 have hAc_eq4:(g.A c).card=4:=by
  by_contra hne;exact g.l2c5 hL2 hcH (by omega)
 have hP5:=g.p5f
 have h4L:(4:Fin 6)∈g.Lg:=by rw [hL_eq];decide
 have h5L:(5:Fin 6)∈g.Lg:=by rw [hL_eq];decide
 have hw4_le4:g.w 4<=4:=(mfp h4L).2;have hw5_le4:g.w 5<=4:=(mfp h5L).2;have hwc6:=(hHp c hcH).2.1;have hwc8:=(hHp c hcH).2.2.1
 obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
 have hb_ge2:2<=b:=by
  by_contra hlt;exact g.l2b0 hstuck hL2 hcR (by omega) (by omega) hb_ge
 let Bc:=(g.A c).filter fun v=>g.av v c+1<=g.dR R v+b
 have hBc_ge:b+1<=Bc.card:=hb_ge;have hBc_sub:Bc⊆g.A c:=fs _ _;have hBc_le4:Bc.card<=4:=(clc hBc_sub).trans (by omega)
 have hb_le3:b<=3:=by omega
 have hsw_L_Bc:∀ {v:Fin 13} {cL:Fin 6},v∈Bc->cL∈g.Lg->v∉g.S cL->v∉g.A cL →
  3<=(g.A cL).card:=fun {v cL} hvB hcLL hvSL hvAL=>by
  have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA;have havL:=g.ags v cL hvSL;have hwL:=(mfp hcLL).2
  have hle_av:g.av v c<=g.av v cL:=by
   rcases hP5.1 v hvP with h8|h9
   . have hle:=g.dln R hvP;dsimp only [need] at hle
     have hvs:v≠g.s:=fun h=>by rw [h] at h8;omega
     rw [if_neg hvs] at hle;omega
   . have h:=g.ald34 (g.nms hvA)
     rw [(hHp c hcH).1] at h;have:=g.d439 hvP h9;omega
  by_cases h3:3<=(g.A cL).card
  . exact h3
  . have:=hP5.1 v hvP
    have hsw:=g.swn hvP hvA (by omega) hvAL (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 have hsw_L_P9:∀ {v:Fin 13} {cL:Fin 6},v∈g.A c->v∈g.P9->cL∈g.Lg->v∉g.S cL->v∉g.A cL →
  3<=(g.A cL).card:=fun {v cL} hvA hv9 hcLL hvSL hvAL=>by
  have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2;have havL:=g.ags v cL hvSL;have hwL:=(mfp hcLL).2
  have havc:g.av v c<=5:=by
   have h:=g.ald34 (g.nms hvA);rw [(hHp c hcH).1] at h;have:=g.d439 hvP hd9;omega
  by_cases h3:3<=(g.A cL).card
  . exact h3
  . have:=hP5.1 v hvP
    have hsw:=g.swn hvP hvA (by omega) hvAL (by dsimp only [cap];omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 have hsum_split:(g.A c).card+(∑ h∈g.Hv.erase c,(g.A h).card)+(g.A 4).card+(g.A 5).card=12:=by
  have hdisj:Disjoint g.Hv g.Lg:=dlp fun x h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  have hu:g.Hv∪g.Lg=univ:=by
   ext x;simp only [mn_,Hv,Lg,mf_,mu_,ta_,iff_true];have:=g.w_ne5 x;omega
  have hs:=g.sa12;rw [← hu,sum_union hdisj,← ase_ g.Hv _ hcH,hL_eq,sum_pair (by decide)] at hs;omega
 have hHe3:(g.Hv.erase c).card=3:=by have:=g.lhc;rw [ceom hcH];omega
 have hBcS_sum:(Bc.filter fun v=>v∈g.S 4).card+(Bc.filter fun v=>v∈g.S 5).card<=Bc.card:=by
  have hw4_34:g.w 4=3\/g.w 4=4:=by have:=g.hw_ge3 4;omega
  have hw5_34:g.w 5=3\/g.w 5=4:=by have:=g.hw_ge3 5;omega
  have h4_le_3:∀ v∈Bc,v∈g.S 4->g.w 4=4->v∈g.P9:=fun v hvB hvS4 hw4=>by
   have hvP:=g.hAsub c (hBc_sub hvB);have hb0:g.b 4=0:=by have:=g.hw_eq 4;omega
   rcases hP5.1 v hvP with h8|h9
   . exact absurd hvS4 (g.n8b0 hvP h8 hb0)
   . exact mfr ⟨hvP,h9⟩
  have h5_le_3:∀ v∈Bc,v∈g.S 5->g.w 5=4->v∈g.P9:=fun v hvB hvS5 hw5=>by
   have hvP:=g.hAsub c (hBc_sub hvB);have hb0:g.b 5=0:=by have:=g.hw_eq 5;omega
   rcases hP5.1 v hvP with h8|h9
   . exact absurd hvS5 (g.n8b0 hvP h8 hb0)
   . exact mfr ⟨hvP,h9⟩
  have h4_P8:∀ v∈Bc,v∈g.S 4->g.w 4=3->v∈g.P8:=fun v hvB hvS4 hw4=>by
   have hvP:=g.hAsub c (hBc_sub hvB);have ha0:g.a 4=0:=by have:=g.hw_eq 4;omega
   rcases hP5.1 v hvP with h8|h9
   . exact mfr ⟨hvP,h8⟩
   . exact absurd hvS4 (g.n9a0 hvP h9 ha0)
  have h5_P8:∀ v∈Bc,v∈g.S 5->g.w 5=3->v∈g.P8:=fun v hvB hvS5 hw5=>by
   have hvP:=g.hAsub c (hBc_sub hvB);have ha0:g.a 5=0:=by have:=g.hw_eq 5;omega
   rcases hP5.1 v hvP with h8|h9
   . exact mfr ⟨hvP,h8⟩
   . exact absurd hvS5 (g.n9a0 hvP h9 ha0)
  rcases hw4_34 with hw4|hw4<;>rcases hw5_34 with hw5|hw5
  ·
   have huni:((Bc.filter fun v=>v∈g.S 4)∪(Bc.filter fun v=>v∈g.S 5)).card<=2 :=
    (clc (usub (fun v hv=>h4_P8 v (mfp hv).1 (mfp hv).2 hw4)
     (fun v hv=>h5_P8 v (mfp hv).1 (mfp hv).2 hw5))).trans (by omega)
   have hint:((Bc.filter fun v=>v∈g.S 4)∩(Bc.filter fun v=>v∈g.S 5)).card<=1 :=
    (clc fun v hv=>mtr ⟨(mfp (mtp hv).1).2,(mfp (mtp hv).2).2⟩).trans
     (g.lsi1 (by decide:(4:Fin 6)≠5) (by omega) (by omega))
   have hiu:=card_union_add_card_inter (Bc.filter fun v=>v∈g.S 4) (Bc.filter fun v=>v∈g.S 5);omega
  . have:=g.hw_sort 4 5 (by decide);omega
  ·
   have hdisj:Disjoint (Bc.filter fun v=>v∈g.S 4) (Bc.filter fun v=>v∈g.S 5) :=
    dlp fun v h1 h2=>by
     have h9:=(mfp (h4_le_3 v (mfp h1).1 (mfp h1).2 hw4)).2;have h8:=(mfp (h5_P8 v (mfp h2).1 (mfp h2).2 hw5)).2;omega
   rw [← cuod hdisj];exact clc (usub (fs _ _) (fs _ _))
  ·
   have hdisj:Disjoint (Bc.filter fun v=>v∈g.S 4) (Bc.filter fun v=>v∈g.S 5) :=
    dlp fun v h1 h2=>by
     have hv9:=h4_le_3 v (mfp h1).1 (mfp h1).2 hw4;have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
     have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
      simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
      . exact mfr ⟨mu_ _,(mfp h1).2⟩
      . exact mfr ⟨mu_ _,(mfp h2).2⟩
     have hle:=clc hsub;rw [cpair (by decide),g.isc v] at hle;have:=g.d439 hvP hd9;omega
   rw [← cuod hdisj]
   exact (clc (usub (fun v hv=>h4_le_3 v (mfp hv).1 (mfp hv).2 hw4)
    (fun v hv=>h5_le_3 v (mfp hv).1 (mfp hv).2 hw5))).trans (by omega)
 have hL_ge4:4<=(g.A 4).card+(g.A 5).card:=by
  by_contra hlt
  have hL_le3:(g.A 4).card+(g.A 5).card<=3:=by omega
  by_cases hbig:3<=(g.A 4).card\/3<=(g.A 5).card
  . have hex0:∃ cL₁∈g.Lg,∃ cL₂∈g.Lg,cL₁≠cL₂/\(g.A cL₁).card=3/\(g.A cL₂).card=0:=by
     rcases hbig with h4|h5
     . exact ⟨4,h4L,5,h5L,by decide,by omega,by omega⟩
     . exact ⟨5,h5L,4,h4L,by decide,by omega,by omega⟩
    obtain ⟨cL₁,h1L,cL₂,h2L,hne12,hA1_3,hA2_0⟩:=hex0
    have hBc_S2:∀ v∈Bc,v∈g.S cL₂:=fun v hvB=>by
     by_contra hvS2;have hvnot2:v∉g.A cL₂:=fun h=>by have:=cpr_ ⟨v,h⟩;omega
     have:=hsw_L_Bc hvB h2L hvS2 hvnot2;omega
    have hw2_4:g.w cL₂=4:=by
     have hw34:g.w cL₂=3\/g.w cL₂=4:=by have:=g.hw_ge3 cL₂;have:=(mfp h2L).2;omega
     rcases hw34 with h3|h4
     . have ha0:g.a cL₂=0:=by have:=g.hw_eq cL₂;omega
       have hsub:Bc⊆g.P8:=fun v hvB=>by
        have hvP:=g.hAsub c (hBc_sub hvB)
        rcases hP5.1 v hvP with h8|h9
        . exact mfr ⟨hvP,h8⟩
        . exact absurd (hBc_S2 v hvB) (g.n9a0 hvP h9 ha0)
       have:=clc hsub;omega
     . exact h4
    have hb0_2:g.b cL₂=0:=by have:=g.hw_eq cL₂;omega
    have hBc_P9:Bc⊆g.P9:=fun v hvB=>by
     have hvP:=g.hAsub c (hBc_sub hvB)
     rcases hP5.1 v hvP with h8|h9
     . exact absurd (hBc_S2 v hvB) (g.n8b0 hvP h8 hb0_2)
     . exact mfr ⟨hvP,h9⟩
    have hBc_eq_P9:Bc=g.P9:=eoscl hBc_P9 (by omega)
    have hb_eq2:b=2:=by have:=clc hBc_P9;omega
    have hsB:g.s∈Bc:=hBc_eq_P9.symm▸mfr ⟨g.hsP,hP5.2.2.2.1⟩
    have hH_ex1:∃ h₀∈g.Hv.erase c,(g.A h₀).card<=1:=by
     by_contra hall;push Not at hall
     have hge6:6<=∑ h∈g.Hv.erase c,(g.A h).card :=
      calc 6=∑ _h∈g.Hv.erase c,2:=by simp [hHe3]
       _ ≤ _:=sls_ fun h hh=>hall h hh
     omega
    obtain ⟨h₀,hh0E,hAh0_le1⟩:=hH_ex1
    have hP9_av4:∀ v∈g.P9,v∉g.A h₀->g.av v c=4:=fun v hv9 hvnot0=>by
     have hvB:v∈Bc:=hBc_eq_P9.symm▸hv9;have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
     have hvnotSh0:v∉g.S h₀:=fun hvSh0=>by
      have hne:h₀≠cL₂:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;rw [heq] at this;omega
      have hsub:({h₀,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
       . exact mfr ⟨mu_ _,hvSh0⟩
       . exact mfr ⟨mu_ _,hBc_S2 v hvB⟩
      have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
     have havh0:=g.a2p9 hvP hd9 (hHp h₀ (mome hh0E)).2.2.1 hvnotSh0;have hle_need:=g.dln R hvP;dsimp only [need] at hle_need;have hsw:=g.swn hvP hvA (by omega) hvnot0 (by have:=(hHp h₀ (mome hh0E)).2.2.2;omega);rw [g.hcAv] at hsw;split_ifs at hle_need<;>rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
    have hsAh0:g.s∈g.A h₀:=by
     by_contra hsnot0
     have hav4:=hP9_av4 g.s (mfr ⟨g.hsP,hP5.2.2.2.1⟩) hsnot0;have hvb:=(mfp hsB).2;have hle:=g.dln R g.hsP;dsimp only [need] at hle;rw [if_pos rfl] at hle;omega
    have hAh0_eq:g.A h₀={g.s}:=(eoscl (ssi.mpr hsAh0) (by rw [csg];omega)).symm
    have hP9er_notA1:∀ v∈g.P9.erase g.s,v∉g.A cL₁:=fun v hvE hvA1=>by
     have hvs:=(mep hvE).1;have hv9:=mome hvE;have hvnot0:v∉g.A h₀:=fun h=>hvs (ms_.mp (hAh0_eq▸h));have hav4:=hP9_av4 v hv9 hvnot0;have hvb:=(mfp (hBc_eq_P9.symm▸hv9:v∈Bc)).2;have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
     have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL₁} :=
      dsr.mpr fun h=>by have:=hR_heavy cL₁ (mfp h).1;have:=(mfp h1L).2;omega
     have hsub:(R.filter fun x=>v∈g.A x)∪{cL₁}⊆univ.filter fun x=>v∈g.A x :=
      usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
       (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvA1⟩)
     have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP,if_neg hvs] at hle;dsimp only [dR,d2] at hvb hd9;omega
    have hA1_sub:g.A cL₁⊆g.P \ g.P9.erase g.s:=fun x hx =>
     mdr ⟨g.hAsub cL₁ hx,fun hx9=>hP9er_notA1 x hx9 hx⟩
    have hsd3:(g.P \ g.P9.erase g.s).card=3:=by
     have hsub:g.P9.erase g.s⊆g.P:=fun x hx=>(mfp (mome hx)).1;have h93:g.P9.card=3:=hP5.2.1;rw [csos hsub,ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),g.hP5,h93]
    have hA1_eq:g.A cL₁=g.P \ g.P9.erase g.s:=eoscl hA1_sub (by omega);have hsA1:g.s∈g.A cL₁:=hA1_eq.symm▸mdr ⟨g.hsP,notMem_erase g.s g.P9⟩;have hne_ch0:c≠h₀:=(mep hh0E).1.symm
    have hne_c1:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
    have hne_h01:h₀≠cL₁:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
    have hsub:({c,h₀,cL₁}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
     simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl
     . exact mfr ⟨mu_ _,hBc_sub hsB⟩
     . exact mfr ⟨mu_ _,hsAh0⟩
     . exact mfr ⟨mu_ _,hsA1⟩
    have hle:=clc hsub;rw [cinm (by simp [hne_ch0,hne_c1]),cpair hne_h01,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
  ·
   push Not at hbig
   have hcov:∀ v∈Bc,(v∈g.A 4\/v∈g.S 4)/\(v∈g.A 5\/v∈g.S 5):=fun v hvB =>
    ⟨by by_contra h;push Not at h;have:=hsw_L_Bc hvB h4L h.2 h.1;omega,
     by by_contra h;push Not at h;have:=hsw_L_Bc hvB h5L h.2 h.1;omega⟩
   have hc4:Bc.card<=(Bc.filter fun v=>v∈g.A 4).card+(Bc.filter fun v=>v∈g.S 4).card :=
    (clc fun v hv=>mn_.mpr (by rcases (hcov v hv).1 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
   have hc5:Bc.card<=(Bc.filter fun v=>v∈g.A 5).card+(Bc.filter fun v=>v∈g.S 5).card :=
    (clc fun v hv=>mn_.mpr (by rcases (hcov v hv).2 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
   have hA4le:(Bc.filter fun v=>v∈g.A 4).card<=(g.A 4).card:=clc fun v hv=>(mfp hv).2;have hA5le:(Bc.filter fun v=>v∈g.A 5).card<=(g.A 5).card:=clc fun v hv=>(mfp hv).2
   have hBc_eq3:Bc.card=3:=by omega
   have hb_eq2:b=2:=by omega
   have hL_eq3:(g.A 4).card+(g.A 5).card=3:=by omega
   have hex12:∃ cL₁∈g.Lg,∃ cL₂∈g.Lg,cL₁≠cL₂/\(g.A cL₁).card=2/\(g.A cL₂).card=1:=by
    by_cases h42:(g.A 4).card=2
    . exact ⟨4,h4L,5,h5L,by decide,h42,by omega⟩
    . exact ⟨5,h5L,4,h4L,by decide,by omega,by omega⟩
   obtain ⟨cL₁,h1L,cL₂,h2L,hne12,hA1_2,hA2_1⟩:=hex12
   have hA2_sub_Bc:g.A cL₂⊆Bc:=by
    have heq:(Bc.filter fun v=>v∈g.A cL₂).card=(g.A cL₂).card:=by
     rw [hL_eq] at h2L;simp only [mi_,ms_] at h2L;rcases h2L with rfl|rfl<;>omega
    have hsub:Bc.filter (fun v=>v∈g.A cL₂)⊆g.A cL₂:=fun v hv=>(mfp hv).2;have:=eoscl hsub (by omega);rw [← this];exact fs _ _
   have hBc_S2_ge2:2<=(Bc.filter fun v=>v∈g.S cL₂).card:=by
    rw [hL_eq] at h2L;simp only [mi_,ms_] at h2L;rcases h2L with rfl|rfl<;>omega
   have hw2_4:g.w cL₂=4:=by
    have hw34:g.w cL₂=3\/g.w cL₂=4:=by have:=g.hw_ge3 cL₂;have:=(mfp h2L).2;omega
    rcases hw34 with h3|h4
    . have ha0:g.a cL₂=0:=by have:=g.hw_eq cL₂;omega
      have hsubP8:Bc.filter (fun v=>v∈g.S cL₂)⊆g.P8:=fun v hv=>by
       have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
       rcases hP5.1 v hvP with h8|h9
       . exact mfr ⟨hvP,h8⟩
       . exact absurd (mfp hv).2 (g.n9a0 hvP h9 ha0)
      have hP8_eq:Bc.filter (fun v=>v∈g.S cL₂)=g.P8:=eoscl hsubP8 (by omega);have hP8_sub_Bc:g.P8⊆Bc:=hP8_eq▸fs _ _
      obtain ⟨z,hzS⟩:=cpp (by rw [csos hBc_sub,hAc_eq4,hBc_eq3];omega:0 < (g.A c \ Bc).card)
      have hzA:=(mdp hzS).1;have hznotB:=(mdp hzS).2;have hzP:=g.hAsub c hzA
      have hz9:z∈g.P9:=by
       rcases hP5.1 z hzP with h8|h9
       . exact absurd (hP8_sub_Bc (mfr ⟨hzP,h8⟩)) hznotB
       . exact mfr ⟨hzP,h9⟩
      have hznotA2:z∉g.A cL₂:=fun h=>hznotB (hA2_sub_Bc h);have hznotS2:z∉g.S cL₂:=g.n9a0 hzP (mfp hz9).2 ha0;have:=hsw_L_P9 hzA hz9 h2L hznotS2 hznotA2;omega
    . exact h4
   have hb0_2:g.b cL₂=0:=by have:=g.hw_eq cL₂;omega
   have hH_ex1:∃ h₀∈g.Hv.erase c,(g.A h₀).card<=1:=by
    by_contra hall;push Not at hall
    have hge6:6<=∑ h∈g.Hv.erase c,(g.A h).card :=
     calc 6=∑ _h∈g.Hv.erase c,2:=by simp [hHe3]
      _ ≤ _:=sls_ fun h hh=>hall h hh
    omega
   obtain ⟨h₀,hh0E,hAh0_le1⟩:=hH_ex1
   obtain ⟨u,huE⟩:=cpp (by
    have hle:((Bc.filter fun v=>v∈g.S cL₂) \ g.A h₀).card>=(Bc.filter fun v=>v∈g.S cL₂).card - (g.A h₀).card :=
     le_card_sdiff _ _
    omega:0 < ((Bc.filter fun v=>v∈g.S cL₂) \ g.A h₀).card)
   have huB:=(mfp (mdp huE).1).1;have huS2:=(mfp (mdp huE).1).2;have hunotAh0:=(mdp huE).2;have huA:=(mfp huB).1;have hub:=(mfp huB).2;have huP:=g.hAsub c huA
   have hud9:g.d2 u=9:=by
    rcases hP5.1 u huP with h8|h9
    . exact absurd huS2 (g.n8b0 huP h8 hb0_2)
    . exact h9
   have hunotSh0:u∉g.S h₀:=fun huSh0=>by
    have hne:h₀≠cL₂:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;rw [heq] at this;omega
    have hsub:({h₀,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>u∈g.S x:=fun x hx=>by
     simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
    have hle:=clc hsub;rw [cpair hne,g.isc u] at hle;have:=g.d439 huP hud9;omega
   have havh0:=g.a2p9 huP hud9 (hHp h₀ (mome hh0E)).2.2.1 hunotSh0;have hsw:=g.swn huP huA (by omega) hunotAh0 (by have:=(hHp h₀ (mome hh0E)).2.2.2;omega);have hle_u:=g.dln R huP;dsimp only [need] at hle_u
   have havu4:g.av u c=4:=by
    rw [g.hcAv] at hsw;split_ifs at hle_u<;>rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
   have hus:u≠g.s:=fun h=>by rw [if_pos h] at hle_u;omega
   have hdeg3:g.dR R u=3:=by rw [if_neg hus] at hle_u;omega
   have hunotA1:u∉g.A cL₁:=fun huA1=>by
    have hdisj:Disjoint (R.filter fun x=>u∈g.A x) {cL₁} :=
     dsr.mpr fun h=>by have:=hR_heavy cL₁ (mfp h).1;have:=(mfp h1L).2;omega
    have hsub:(R.filter fun x=>u∈g.A x)∪{cL₁}⊆univ.filter fun x=>u∈g.A x :=
     usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
      (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸huA1⟩)
    have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg u huP,if_neg hus] at hle;dsimp only [dR,d2] at hdeg3 hud9;omega
   have huS1:u∈g.S cL₁:=by
    by_contra hunotS1;have:=hsw_L_Bc huB h1L hunotS1 hunotA1;omega
   have hsub:({cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>u∈g.S x:=fun x hx=>by
    simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
   have hle:=clc hsub;rw [cpair hne12,g.isc u] at hle;have:=g.d439 huP hud9;omega
 have hP9_kill_pair:∀ {v:Fin 13} {h₁ h₂:Fin 6},v∈Bc->g.d2 v=9 →
  h₁∈g.Hv.erase c->h₂∈g.Hv.erase c->h₁≠h₂ →
  (g.A h₁).card<=1->(g.A h₂).card<=1 →
  v∉g.A h₁->v∉g.A h₂->(b=2\/(v∉g.S h₁/\v∉g.S h₂))->False :=
  fun {v h₁ h₂} hvB hd9 h1E h2E hne12 h1c h2c hvnotA1 hvnotA2 hcond=>by
   have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA
   have hdeg2:g.dR R v<=2:=by
    have hsub:R.filter (fun x=>v∈g.A x)⊆(g.Hv.erase h₁).erase h₂:=fun x hx =>
     mer ⟨fun heq=>hvnotA2 (heq▸(mfp hx).2),
      mer ⟨fun heq=>hvnotA1 (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
    have hle:=clc hsub
    rw [ceom (mer ⟨hne12.symm,mome h2E⟩),
     ceom (mome h1E)] at hle
    have:=g.lhc;exact hle.trans (by omega)
   rcases hcond with hb2|⟨hvnotS1,hvnotS2⟩
   . have hexS:v∉g.S h₁\/v∉g.S h₂:=by
      by_contra hboth;push Not at hboth
      have hsub:({h₁,h₂}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
       . exact mfr ⟨mu_ _,hboth.1⟩
       . exact mfr ⟨mu_ _,hboth.2⟩
      have hle:=clc hsub;rw [cpair hne12,g.isc v] at hle;have:=g.d439 hvP hd9;omega
     rcases hexS with hvnotS1|hvnotS2
     . have hav1:=g.a2p9 hvP hd9 (hHp h₁ (mome h1E)).2.2.1 hvnotS1
       have hsw:=g.swn hvP hvA (by omega) hvnotA1 (by have:=(hHp h₁ (mome h1E)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
     . have hav2:=g.a2p9 hvP hd9 (hHp h₂ (mome h2E)).2.2.1 hvnotS2
       have hsw:=g.swn hvP hvA (by omega) hvnotA2 (by have:=(hHp h₂ (mome h2E)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
   . have hav1:=g.a2p9 hvP hd9 (hHp h₁ (mome h1E)).2.2.1 hvnotS1
     have hav2:=g.a2p9 hvP hd9 (hHp h₂ (mome h2E)).2.2.1 hvnotS2;have hsw1:=g.swn hvP hvA (by omega) hvnotA1 (by have:=(hHp h₁ (mome h1E)).2.2.2;omega);have hsw2:=g.swn hvP hvA (by omega) hvnotA2 (by have:=(hHp h₂ (mome h2E)).2.2.2;omega);have hadd:=g.l2h hL2 (mome h1E) (mome h2E) hne12 hvnotS1 hvnotS2;rw [g.hcAv] at hsw1 hsw2
     rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw1 hsw2<;>omega
 have hP9_kill_deg1:∀ {v:Fin 13} {h:Fin 6},v∈Bc->g.d2 v=9->g.dR R v=1 →
  h∈g.Hv.erase c->(g.A h).card<=1->v∉g.S h->v∉g.A h->False :=
  fun {v h} hvB hd9 hdeg1 hhE hhc hvnotSh hvnotAh=>by
   have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA;have havh:=g.a2p9 hvP hd9 (hHp h (mome hhE)).2.2.1 hvnotSh;have hsw:=g.swn hvP hvA (by omega) hvnotAh (by have:=(hHp h (mome hhE)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 have hP8_kill_pair:∀ {q:Fin 13} {h₁ h₂:Fin 6},q∈Bc->g.d2 q=8 →
  g.av q c<=3->h₁∈g.Hv.erase c->h₂∈g.Hv.erase c->h₁≠h₂ →
  (g.A h₁).card<=1->(g.A h₂).card<=1 →
  q∉g.A h₁->q∉g.A h₂->q∉g.S h₁->q∉g.S h₂->False :=
  fun {q h₁ h₂} hqB hd8 hav3 h1E h2E hne12 h1c h2c hqnotA1 hqnotA2 hqnotS1 hqnotS2=>by
   have hqA:=(mfp hqB).1;have hqP:=g.hAsub c hqA;have hadd1:=g.l2h hL2 hcH (mome h1E) (mep h1E).1.symm (g.nms hqA) hqnotS1;have hadd2:=g.l2h hL2 hcH (mome h2E) (mep h2E).1.symm (g.nms hqA) hqnotS2;have hsw1:=g.swn hqP hqA (by omega) hqnotA1 (by have:=(hHp h₁ (mome h1E)).2.2.2;omega);have hsw2:=g.swn hqP hqA (by omega) hqnotA2 (by have:=(hHp h₂ (mome h2E)).2.2.2;omega);have hadd:=g.l2h hL2 (mome h1E) (mome h2E) hne12 hqnotS1 hqnotS2;rw [g.hcAv] at hsw1 hsw2
   rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw1 hsw2<;>omega
 have hP9_kill_h0:∀ {v:Fin 13} {h₀:Fin 6},v∈Bc->g.d2 v=9->g.av v c<=4 →
  h₀∈g.Hv.erase c->(g.A h₀).card=0->v∉g.S h₀->False :=
  fun {v h₀} hvB hd9 hav4 hh0E h0c hvnotS0=>by
   have hvA:=(mfp hvB).1;have hvP:=g.hAsub c hvA
   have hvnotA0:v∉g.A h₀:=fun h=>by have:=cpr_ ⟨v,h⟩;omega
   have hav0:=g.a2p9 hvP hd9 (hHp h₀ (mome hh0E)).2.2.1 hvnotS0;have hsw:=g.swn hvP hvA (by omega) hvnotA0 (by have:=(hHp h₀ (mome hh0E)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
 have hH_split:(∃ h₀∈g.Hv.erase c,(g.A h₀).card=0) ∨
  ((∀ h∈g.Hv.erase c,1<=(g.A h).card) ∧
   ∃ h₁∈g.Hv.erase c,∃ h₂∈g.Hv.erase c,h₁≠h₂/\(g.A h₁).card=1/\(g.A h₂).card=1):=by
  by_cases hex0:∃ h₀∈g.Hv.erase c,(g.A h₀).card=0
  . exact Or.inl hex0
  . push Not at hex0;right
    have hposH:∀ h∈g.Hv.erase c,1<=(g.A h).card:=fun h hh=>Nat.pos_of_ne_zero (hex0 h hh)
    refine ⟨hposH,?_⟩
    have h2le:2<=((g.Hv.erase c).filter fun h=>(g.A h).card=1).card:=by
     by_contra hlt
     have hcf:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>(g.A h).card=1);have hsp:=sum_filter_add_sum_filter_not (g.Hv.erase c) (fun h=>(g.A h).card=1) (fun h=>(g.A h).card)
     have h1:((g.Hv.erase c).filter fun h=>(g.A h).card=1).card ≤
      ∑ h∈(g.Hv.erase c).filter fun h=>(g.A h).card=1,(g.A h).card :=
      calc _=∑ _h∈(g.Hv.erase c).filter fun h=>(g.A h).card=1,1:=by simp
       _ ≤ _:=sls_ fun h hh=>by have:=(mfp hh).2;omega
     have h2:2*((g.Hv.erase c).filter fun h=>¬ (g.A h).card=1).card ≤
      ∑ h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card=1,(g.A h).card :=
      calc _=∑ _h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card=1,2:=by simp [mul_comm]
       _ ≤ _:=sls_ fun h hh=>by have:=hposH h (mfp hh).1;have:=(mfp hh).2;omega
     omega
    obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>(g.A h).card=1).card)
    exact ⟨h₁,(mfp hh1f).1,h₂,(mfp hh2f).1,hh12,(mfp hh1f).2,(mfp hh2f).2⟩
 have hno_L0:∀ cL∈g.Lg,1<=(g.A cL).card:=fun cL hcLL=>by
  by_contra h0
  have hBcS:∀ v∈Bc,v∈g.S cL:=fun v hvB=>by
   by_contra hvS;have hvnotA:v∉g.A cL:=fun h=>by have:=cpr_ ⟨v,h⟩;omega
   have:=hsw_L_Bc hvB hcLL hvS hvnotA;omega
  have hw4:g.w cL=4:=by
   have hw34:g.w cL=3\/g.w cL=4:=by have:=g.hw_ge3 cL;have:=(mfp hcLL).2;omega
   rcases hw34 with h3|h4
   . have ha0:g.a cL=0:=by have:=g.hw_eq cL;omega
     have hsub:Bc⊆g.P8:=fun v hvB=>by
      have hvP:=g.hAsub c (hBc_sub hvB)
      rcases hP5.1 v hvP with h8|h9
      . exact mfr ⟨hvP,h8⟩
      . exact absurd (hBcS v hvB) (g.n9a0 hvP h9 ha0)
     have:=clc hsub;omega
   . exact h4
  have hb0:g.b cL=0:=by have:=g.hw_eq cL;omega
  have hBcP9:Bc⊆g.P9:=fun v hvB=>by
   have hvP:=g.hAsub c (hBc_sub hvB)
   rcases hP5.1 v hvP with h8|h9
   . exact absurd (hBcS v hvB) (g.n8b0 hvP h8 hb0)
   . exact mfr ⟨hvP,h9⟩
  have hBc_eq:Bc=g.P9:=eoscl hBcP9 (by omega)
  have hb2:b=2:=by have:=clc hBcP9;omega
  have hP9_notSH:∀ v∈g.P9,∀ h∈g.Hv.erase c,v∉g.S h:=fun v hv9 h hhE hvSh=>by
   have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
   have hne:h≠cL:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp hcLL).2;rw [heq] at *;omega
   have hsub:({h,cL}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
    simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
    . exact mfr ⟨mu_ _,hvSh⟩
    . exact mfr ⟨mu_ _,hBcS v (hBc_eq.symm▸hv9)⟩
   have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
  rcases hH_split with ⟨h₀,hh0E,h0c⟩|⟨_,h₁,h1E,h₂,h2E,hne12,h1c,h2c⟩
  . have hs9:g.s∈g.P9:=mfr ⟨g.hsP,hP5.2.2.2.1⟩
    have hsB:g.s∈Bc:=hBc_eq.symm▸hs9;have hvb:=(mfp hsB).2;have hle:=g.dln R g.hsP;dsimp only [need] at hle;rw [if_pos rfl] at hle;exact hP9_kill_h0 hsB hP5.2.2.2.1 (by omega) hh0E h0c (hP9_notSH g.s hs9 h₀ hh0E)
  . obtain ⟨v,hvE⟩:=cpp (by
     have h1:(g.P9 \ (g.A h₁∪g.A h₂)).card>=g.P9.card - (g.A h₁∪g.A h₂).card:=le_card_sdiff _ _
     have h2:=cule (g.A h₁) (g.A h₂);omega:0 < (g.P9 \ (g.A h₁∪g.A h₂)).card)
    have hv9:=(mdp hvE).1;have hvnot:=(mdp hvE).2
    exact hP9_kill_pair (hBc_eq.symm▸hv9) (mfp hv9).2 h1E h2E hne12 h1c.le h2c.le
     (fun h=>hvnot (mem_union_left _ h)) (fun h=>hvnot (mem_union_right _ h)) (Or.inl hb2)
 have hno_L1:∀ cL∈g.Lg,2<=(g.A cL).card:=fun cL hcLL=>by
  by_contra hlt
  have hAcL1:(g.A cL).card=1:=by have:=hno_L0 cL hcLL;omega
  have hBc_cov:∀ v∈Bc,v∈g.A cL\/v∈g.S cL:=fun v hvB=>by
   by_contra h;push Not at h;have:=hsw_L_Bc hvB hcLL h.2 h.1;omega
  have hBcS_ge:Bc.card - 1<=(Bc.filter fun v=>v∈g.S cL).card:=by
   have hc:Bc.card<=(Bc.filter fun v=>v∈g.A cL).card+(Bc.filter fun v=>v∈g.S cL).card :=
    (clc fun v hv=>mn_.mpr (by rcases hBc_cov v hv with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
   have hA:(Bc.filter fun v=>v∈g.A cL).card<=(g.A cL).card:=clc fun v hv=>(mfp hv).2;omega
  have hw4:g.w cL=4:=by
   have hw34:g.w cL=3\/g.w cL=4:=by have:=g.hw_ge3 cL;have:=(mfp hcLL).2;omega
   rcases hw34 with h3|h4
   . have ha0:g.a cL=0:=by have:=g.hw_eq cL;omega
     have hsubP8:Bc.filter (fun v=>v∈g.S cL)⊆g.P8:=fun v hv=>by
      have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
      rcases hP5.1 v hvP with h8|h9
      . exact mfr ⟨hvP,h8⟩
      . exact absurd (mfp hv).2 (g.n9a0 hvP h9 ha0)
     have hle2:=(clc hsubP8).trans (by omega:g.P8.card<=2)
     have hBc3:Bc.card=3:=by omega
     have hP8_eq:Bc.filter (fun v=>v∈g.S cL)=g.P8:=eoscl hsubP8 (by omega);have hP8_sub_Bc:g.P8⊆Bc:=hP8_eq▸fs _ _
     have hAcL_sub_Bc:g.A cL⊆Bc:=by
      have hdisj:Disjoint (Bc.filter fun v=>v∈g.A cL) (Bc.filter fun v=>v∈g.S cL) :=
       dlp fun v h1 h2=>g.nms (mfp h1).2 (mfp h2).2
      have hhc:Bc.card<=(Bc.filter fun v=>v∈g.A cL).card+(Bc.filter fun v=>v∈g.S cL).card :=
       (clc fun v hv=>mn_.mpr (by rcases hBc_cov v hv with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
      have hA1:1<=(Bc.filter fun v=>v∈g.A cL).card:=by omega
      have heq:=eoscl (fun v hv=>(mfp hv).2:Bc.filter (fun v=>v∈g.A cL)⊆g.A cL) (by omega);rw [← heq];exact fs _ _
     obtain ⟨z,hzS⟩:=cpp (by rw [csos hBc_sub,hAc_eq4,hBc3];omega:0 < (g.A c \ Bc).card)
     have hzA:=(mdp hzS).1;have hznotB:=(mdp hzS).2;have hzP:=g.hAsub c hzA
     have hz9:z∈g.P9:=by
      rcases hP5.1 z hzP with h8|h9
      . exact absurd (hP8_sub_Bc (mfr ⟨hzP,h8⟩)) hznotB
      . exact mfr ⟨hzP,h9⟩
     have:=hsw_L_P9 hzA hz9 hcLL (g.n9a0 hzP (mfp hz9).2 ha0) (fun h=>hznotB (hAcL_sub_Bc h));omega
   . exact h4
  have hb0:g.b cL=0:=by have:=g.hw_eq cL;omega
  have hBcS_P9:Bc.filter (fun v=>v∈g.S cL)⊆g.P9:=fun v hv=>by
   have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
   rcases hP5.1 v hvP with h8|h9
   . exact absurd (mfp hv).2 (g.n8b0 hvP h8 hb0)
   . exact mfr ⟨hvP,h9⟩
  have hnotSH_of_ScL:∀ v∈Bc.filter (fun v=>v∈g.S cL),∀ h∈g.Hv.erase c,v∉g.S h :=
   fun v hv h hhE hvSh=>by
    have hv9:=hBcS_P9 hv;have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
    have hne:h≠cL:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp hcLL).2;rw [heq] at *;omega
    have hsub:({h,cL}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
     simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
     . exact mfr ⟨mu_ _,hvSh⟩
     . exact mfr ⟨mu_ _,(mfp hv).2⟩
    have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
  by_cases hb3:b=3
  . have hBc4:Bc.card=4:=by omega
    have hP9_eq:Bc.filter (fun v=>v∈g.S cL)=g.P9:=eoscl hBcS_P9 (by omega)
    rcases hH_split with ⟨h₀,hh0E,h0c⟩|⟨_,h₁,h1E,h₂,h2E,hne12,h1c,h2c⟩
    . have hs9:g.s∈g.P9:=mfr ⟨g.hsP,hP5.2.2.2.1⟩
      have hsf:g.s∈Bc.filter (fun v=>v∈g.S cL):=hP9_eq.symm▸hs9;have hsB:=(mfp hsf).1;have hvb:=(mfp hsB).2;have hle:=g.dln R g.hsP;dsimp only [need] at hle;rw [if_pos rfl] at hle;exact hP9_kill_h0 hsB hP5.2.2.2.1 (by omega) hh0E h0c (hnotSH_of_ScL g.s hsf h₀ hh0E)
    . obtain ⟨v,hvE⟩:=cpp (by
       have h1:(g.P9 \ (g.A h₁∪g.A h₂)).card>=g.P9.card - (g.A h₁∪g.A h₂).card:=le_card_sdiff _ _
       have h2:=cule (g.A h₁) (g.A h₂);omega:0 < (g.P9 \ (g.A h₁∪g.A h₂)).card)
      have hv9:=(mdp hvE).1;have hvnot:=(mdp hvE).2;have hvf:v∈Bc.filter (fun v=>v∈g.S cL):=hP9_eq.symm▸hv9
      exact hP9_kill_pair (mfp hvf).1 (mfp hv9).2 h1E h2E hne12 h1c.le h2c.le
       (fun h=>hvnot (mem_union_left _ h)) (fun h=>hvnot (mem_union_right _ h))
       (Or.inr ⟨hnotSH_of_ScL v hvf h₁ h1E,hnotSH_of_ScL v hvf h₂ h2E⟩)
  . have hb2:b=2:=by omega
    rcases hH_split with ⟨h₀,hh0E,h0c⟩|⟨_,h₁,h1E,h₂,h2E,hne12,h1c,h2c⟩
    . obtain ⟨v,hvf⟩:=cpp (by omega:0 < (Bc.filter fun v=>v∈g.S cL).card)
      have hvB:=(mfp hvf).1;have hv9:=hBcS_P9 hvf;have hvb:=(mfp hvB).2;have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2;have hle:=g.dln R hvP;dsimp only [need] at hle
      have hav4:g.av v c<=4:=by split_ifs at hle<;>omega
      exact hP9_kill_h0 hvB hd9 hav4 hh0E h0c (hnotSH_of_ScL v hvf h₀ hh0E)
    . by_cases hex:∃ v∈Bc.filter (fun v=>v∈g.S cL),v∉g.A h₁/\v∉g.A h₂
      . obtain ⟨v,hvf,h1n,h2n⟩:=hex
        exact hP9_kill_pair (mfp hvf).1 (mfp (hBcS_P9 hvf)).2 h1E h2E hne12 h1c.le h2c.le h1n h2n (Or.inl hb2)
      . push Not at hex
        have hsub12:Bc.filter (fun v=>v∈g.S cL)⊆g.A h₁∪g.A h₂:=fun v hv=>by
         by_cases h1:v∈g.A h₁;exact mem_union_left _ h1;exact mem_union_right _ (hex v hv h1)
        have hcard12:(g.A h₁∪g.A h₂).card<=2:=(cule _ _).trans (by omega)
        have hS_eq2:(Bc.filter fun v=>v∈g.S cL).card=2:=by have:=clc hsub12;omega
        have hU_eq:Bc.filter (fun v=>v∈g.S cL)=g.A h₁∪g.A h₂:=eoscl hsub12 (by omega)
        obtain ⟨w,hwE⟩:=cpp (by rw [csos (fs _ _)];omega:0 < (Bc \ Bc.filter (fun v=>v∈g.S cL)).card)
        have hwB:=(mdp hwE).1;have hwnotS:=fun hS=>(mdp hwE).2 (mfr ⟨hwB,hS⟩)
        have hwAcL:w∈g.A cL:=by rcases hBc_cov w hwB with h|h;exact h;exact absurd h hwnotS
        have hwnot12:w∉g.A h₁/\w∉g.A h₂:=by
         have hnotU:w∉g.A h₁∪g.A h₂:=hU_eq▸(mdp hwE).2;exact ⟨fun h=>hnotU (mem_union_left _ h),fun h=>hnotU (mem_union_right _ h)⟩
        have hwA:=(mfp hwB).1;have hwb:=(mfp hwB).2;have hwP:=g.hAsub c hwA
        rcases hP5.1 w hwP with hwd8|hwd9
        ·
         have hws:w≠g.s:=fun h=>by rw [h] at hwd8;omega
         have hdeg1:g.dR R w=1:=by
          have hdisj:Disjoint (R.filter fun x=>w∈g.A x) {cL} :=
           dsr.mpr fun h=>by have:=hR_heavy cL (mfp h).1;have:=(mfp hcLL).2;omega
          have hsub:(R.filter fun x=>w∈g.A x)∪{cL}⊆univ.filter fun x=>w∈g.A x :=
           usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
            (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hwAcL⟩)
          have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg w hwP,if_neg hws] at hle;have hpos:=g.dpma hcR hwA;dsimp only [dR,d2] at hpos hwd8 ⊢;omega
         have hwnotAH:∀ h∈g.Hv.erase c,w∉g.A h:=fun h hhE hwAh=>by
          have hne_ch:c≠h:=(mep hhE).1.symm
          have hne_cL:c≠cL:=fun heq=>by have:=(mfp hcLL).2;rw [← heq] at this;omega
          have hne_hL:h≠cL:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp hcLL).2;rw [heq] at *;omega
          have hsub:({c,h,cL}:Finset (Fin 6))⊆univ.filter fun x=>w∈g.A x:=fun x hx=>by
           simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl
           . exact mfr ⟨mu_ _,hwA⟩
           . exact mfr ⟨mu_ _,hwAh⟩
           . exact mfr ⟨mu_ _,hwAcL⟩
          have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_cL]),cpair hne_hL,g.hAdeg w hwP,if_neg hws] at hle;dsimp only [d2] at hwd8;omega
         have hex_notSh:∃ h∈g.Hv.erase c,w∉g.S h:=by
          by_contra hall;push Not at hall
          have hsub:g.Hv.erase c⊆univ.filter fun x=>w∈g.S x:=fun x hx=>mfr ⟨mu_ _,hall x hx⟩;have hle:=clc hsub;rw [hHe3,g.isc w] at hle;have:=g.d438 hwP hwd8;omega
         obtain ⟨h,hhE,hwnotSh⟩:=hex_notSh
         have hAh_le2:(g.A h).card<=2:=by
          by_cases h1:h=h₁;· rw [h1];omega
          by_cases h2:h=h₂;· rw [h2];omega
          have h1_eq1:(g.A h₁).card=1:=by
           have:=cule (g.A h₁) (g.A h₂);rw [← hU_eq,hS_eq2] at this;omega
          have h2_eq1:(g.A h₂).card=1:=by
           have:=cule (g.A h₁) (g.A h₂);rw [← hU_eq,hS_eq2] at this;omega
          have hadd1:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) h1E;have h2in:h₂∈(g.Hv.erase c).erase h₁:=mer ⟨hne12.symm,h2E⟩
          have hadd2:=ase_ ((g.Hv.erase c).erase h₁) (fun x=>(g.A x).card) h2in
          have hhin:h∈((g.Hv.erase c).erase h₁).erase h₂:=mer ⟨h2,mer ⟨h1,hhE⟩⟩
          have hle:=single_le_sum (f:=fun x=>(g.A x).card) (fun _ _=>Nat.zero_le _) hhin
          omega
         have hadd:=g.l2h hL2 hcH (mome hhE) (mep hhE).1.symm
          (g.nms hwA) hwnotSh
         have hsw:=g.swn hwP hwA (by omega) (hwnotAH h hhE) (by have:=(hHp h (mome hhE)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
        . exact hP9_kill_pair hwB hwd9 h1E h2E hne12 h1c.le h2c.le hwnot12.1 hwnot12.2 (Or.inl hb2)
 have hA4_ge2:=hno_L1 4 h4L;have hA5_ge2:=hno_L1 5 h5L
 by_cases hL4:(g.A 4).card=2/\(g.A 5).card=2
 ·
  have hcov45:∀ v∈Bc,(v∈g.A 4\/v∈g.S 4)/\(v∈g.A 5\/v∈g.S 5):=fun v hvB =>
   ⟨by by_contra h;push Not at h;have:=hsw_L_Bc hvB h4L h.2 h.1;omega,
    by by_contra h;push Not at h;have:=hsw_L_Bc hvB h5L h.2 h.1;omega⟩
  by_cases hb3:b=3
  . have hBc4:Bc.card=4:=by omega
    have hBcS4_ge2:2<=(Bc.filter fun v=>v∈g.S 4).card:=by
     have hc:Bc.card<=(Bc.filter fun v=>v∈g.A 4).card+(Bc.filter fun v=>v∈g.S 4).card :=
      (clc fun v hv=>mn_.mpr (by rcases (hcov45 v hv).1 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
     have hA:(Bc.filter fun v=>v∈g.A 4).card<=(g.A 4).card:=clc fun v hv=>(mfp hv).2;omega
    have hBcS5_ge2:2<=(Bc.filter fun v=>v∈g.S 5).card:=by
     have hc:Bc.card<=(Bc.filter fun v=>v∈g.A 5).card+(Bc.filter fun v=>v∈g.S 5).card :=
      (clc fun v hv=>mn_.mpr (by rcases (hcov45 v hv).2 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
     have hA:(Bc.filter fun v=>v∈g.A 5).card<=(g.A 5).card:=clc fun v hv=>(mfp hv).2;omega
    have hw4_4:g.w 4=4:=by have:=g.hw_sort 4 5 (by decide);have:=g.hw5_fix;have:=(mfp h4L).2;omega
    have hb4_0:g.b 4=0:=by have:=g.hw_eq 4;omega
    have hb5_0:g.b 5=0:=by have:=g.hw_eq 5;have:=g.hw5_fix;omega
    have hsub4:(Bc.filter fun v=>v∈g.S 4)⊆g.P9:=fun v hv=>by
     have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
     rcases hP5.1 v hvP with h8|h9;exact absurd (mfp hv).2 (g.n8b0 hvP h8 hb4_0);exact mfr ⟨hvP,h9⟩
    have hsub5:(Bc.filter fun v=>v∈g.S 5)⊆g.P9:=fun v hv=>by
     have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
     rcases hP5.1 v hvP with h8|h9;exact absurd (mfp hv).2 (g.n8b0 hvP h8 hb5_0);exact mfr ⟨hvP,h9⟩
    have hdisj:Disjoint (Bc.filter fun v=>v∈g.S 4) (Bc.filter fun v=>v∈g.S 5):=dlp fun v h1 h2=>by
     have hvP:=g.hAsub c (hBc_sub (mfp h1).1);have h9:=(mfp (hsub4 h1)).2
     have hle:=clc (show ({4,5}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.S y from fun y hy=>by
      simp only [mi_,ms_] at hy;rcases hy with rfl|rfl;exact mfr ⟨mu_ _,(mfp h1).2⟩;exact mfr ⟨mu_ _,(mfp h2).2⟩)
     rw [cpair (by decide:(4:Fin 6)≠5),g.isc v] at hle;have:=g.d439 hvP h9;omega
    have hle:=clc (usub hsub4 hsub5);rw [cuod hdisj] at hle;omega
  ·
   have hb2:b=2:=by omega
   have hBc3:3<=Bc.card:=by omega
   have hBc9_pos:1<=(Bc.filter fun v=>g.d2 v=9).card:=by
    have hP8:(Bc.filter fun v=>g.d2 v=8).card<=2 :=
     (clc (t:=g.P8) fun v hv=>mfr ⟨g.hAsub c (hBc_sub (mfp hv).1),(mfp hv).2⟩).trans (by omega)
    have hd:Disjoint (Bc.filter fun v=>g.d2 v=8) (Bc.filter fun v=>g.d2 v=9) :=
     dlp fun v h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
    have hu:(Bc.filter fun v=>g.d2 v=8)∪(Bc.filter fun v=>g.d2 v=9)=Bc:=by
     ext v;simp only [mn_,mf_]
     exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
      fun hvB=>by rcases hP5.1 v (g.hAsub c (hBc_sub hvB)) with h8|h9;exact Or.inl ⟨hvB,h8⟩;exact Or.inr ⟨hvB,h9⟩⟩
    have:=cuod hd;rw [hu] at this;omega
   rcases hH_split with ⟨h₀,hh0E,h0c⟩|⟨_,h₁,h1E,h₂,h2E,hne12,h1c,h2c⟩
   . obtain ⟨v,hv9f⟩:=cpp hBc9_pos
     have hvB:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA
     by_cases hvS0:v∈g.S h₀
     . have hvnotS_oth:∀ x:Fin 6,x≠h₀->v∉g.S x:=fun x hne hvSx=>by
        have hsub:({h₀,x}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.S y:=fun y hy=>by
         simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cpair hne.symm,g.isc v] at hle;have:=g.d439 hvP hd9;omega
       have hvA4:v∈g.A 4:=by
        rcases (hcov45 v hvB).1 with h|h;exact h
        exact absurd h (hvnotS_oth 4 fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;rw [← heq] at this;omega)
       have hvA5:v∈g.A 5:=by
        rcases (hcov45 v hvB).2 with h|h;exact h
        exact absurd h (hvnotS_oth 5 fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;rw [← heq] at this;omega)
       have hdeg1:g.dR R v=1:=by
        have hdisj:Disjoint (R.filter fun x=>v∈g.A x) g.Lg :=
         dlp fun x h1 h2=>by have:=hR_heavy x (mfp h1).1;have:=(mfp h2).2;omega
        have hsub:(R.filter fun x=>v∈g.A x)∪g.Lg⊆univ.filter fun x=>v∈g.A x :=
         usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
          (fun x hx=>by rw [hL_eq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
        have hle:=clc hsub;rw [cuod hdisj,hL2,g.hAdeg v hvP] at hle;have hpos:=g.dpma hcR hvA;dsimp only [dR,d2] at hpos hd9 ⊢;split_ifs at hle<;>omega
       have hher2:((g.Hv.erase c).erase h₀).card=2:=by rw [ceom hh0E,hHe3]
       have hmin2:∃ h₁∈(g.Hv.erase c).erase h₀,(g.A h₁).card<=2:=by
        by_contra hall;push Not at hall
        have hge6:6<=∑ h∈(g.Hv.erase c).erase h₀,(g.A h).card :=
         calc 6=∑ _h∈(g.Hv.erase c).erase h₀,3:=by simp [hher2]
          _ ≤ _:=sls_ fun h hh=>hall h hh
        have hadd:=ase_ (g.Hv.erase c) (fun h=>(g.A h).card) hh0E;omega
       obtain ⟨h₁,hh1E,hAh1_2⟩:=hmin2
       have hvnotAh1:v∉g.A h₁:=fun hvAh1=>by
        have hne_ch1:c≠h₁:=(mep (mome hh1E)).1.symm
        have hdisj:Disjoint ({c,h₁}:Finset (Fin 6)) g.Lg :=
         dlp fun x h1 h2=>by
          simp only [mi_,ms_] at h1;have hwL:=(mfp h2).2
          rcases h1 with rfl|rfl
          . omega
          . have:=(hHp x (mome (mome hh1E))).2.1;omega
        have hsub:({c,h₁}:Finset (Fin 6))∪g.Lg⊆univ.filter fun x=>v∈g.A x :=
         usub (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
          (fun x hx=>by rw [hL_eq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
        have hle:=clc hsub;rw [cuod hdisj,cpair hne_ch1,hL2,g.hAdeg v hvP] at hle;dsimp only [d2] at hd9;split_ifs at hle<;>omega
       have havh1:=g.a2p9 hvP hd9 (hHp h₁ (mome (mome hh1E))).2.2.1
        (hvnotS_oth h₁ (mep hh1E).1)
       have hsw:=g.swn hvP hvA (by omega) hvnotAh1 (by have:=(hHp h₁ (mome (mome hh1E))).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
     . have hle:=g.dln R hvP;dsimp only [need] at hle
       have hav4:g.av v c<=4:=by split_ifs at hle<;>omega
       exact hP9_kill_h0 hvB hd9 hav4 hh0E h0c hvS0
   . by_cases hex9:∃ v∈Bc.filter (fun v=>g.d2 v=9),v∉g.A h₁/\v∉g.A h₂
     . obtain ⟨v,hv9f,h1n,h2n⟩:=hex9
       exact hP9_kill_pair (mfp hv9f).1 (mfp hv9f).2 h1E h2E hne12 h1c.le h2c.le h1n h2n (Or.inl hb2)
     . push Not at hex9
       have hsub12:Bc.filter (fun v=>g.d2 v=9)⊆g.A h₁∪g.A h₂:=fun v hv=>by
        by_cases h1:v∈g.A h₁;exact mem_union_left _ h1;exact mem_union_right _ (hex9 v hv h1)
       obtain ⟨q,hqE⟩:=cpp (by
        have h1:(Bc \ (g.A h₁∪g.A h₂)).card>=Bc.card - (g.A h₁∪g.A h₂).card:=le_card_sdiff _ _
        have h2:=cule (g.A h₁) (g.A h₂);omega:0 < (Bc \ (g.A h₁∪g.A h₂)).card)
       have hqB:=(mdp hqE).1;have hqnot12:=(mdp hqE).2;have hqnotA1:q∉g.A h₁:=fun h=>hqnot12 (mem_union_left _ h);have hqnotA2:q∉g.A h₂:=fun h=>hqnot12 (mem_union_right _ h);have hqA:=(mfp hqB).1;have hqb:=(mfp hqB).2;have hqP:=g.hAsub c hqA
       have hqd8:g.d2 q=8:=by
        rcases hP5.1 q hqP with h8|h9;exact h8
        exact absurd (hsub12 (mfr ⟨hqB,h9⟩)) hqnot12
       have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
       by_cases hqAL:q∈g.A 4\/q∈g.A 5
       ·
        have hdeg1:g.dR R q=1:=by
         rcases hqAL with hq4|hq5
         . have hdisj:Disjoint (R.filter fun x=>q∈g.A x) {4} :=
            dsr.mpr fun h=>by have:=hR_heavy 4 (mfp h).1;omega
           have hsub:(R.filter fun x=>q∈g.A x)∪{4}⊆univ.filter fun x=>q∈g.A x :=
            usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
             (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hq4⟩)
           have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q hqP,if_neg hqs] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR,d2] at hpos hqd8 ⊢;omega
         . have hdisj:Disjoint (R.filter fun x=>q∈g.A x) {5} :=
            dsr.mpr fun h=>by have:=hR_heavy 5 (mfp h).1;omega
           have hsub:(R.filter fun x=>q∈g.A x)∪{5}⊆univ.filter fun x=>q∈g.A x :=
            usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
             (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hq5⟩)
           have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q hqP,if_neg hqs] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR,d2] at hpos hqd8 ⊢;omega
        have hqnotAH:∀ h∈g.Hv.erase c,q∉g.A h:=fun h hhE hqAh=>by
         have hne_ch:c≠h:=(mep hhE).1.symm
         rcases hqAL with hq4|hq5
         . have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
           have hne_h4:h≠4:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
           have hsub:({c,h,4}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
            simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
           have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_c4]),cpair hne_h4,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
         . have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
           have hne_h5:h≠5:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
           have hsub:({c,h,5}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
            simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
           have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_c5]),cpair hne_h5,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
        have hex_notSh:∃ h∈g.Hv.erase c,q∉g.S h:=by
         by_contra hall;push Not at hall
         have hsub:g.Hv.erase c⊆univ.filter fun x=>q∈g.S x:=fun x hx=>mfr ⟨mu_ _,hall x hx⟩;have hle:=clc hsub;rw [hHe3,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
        obtain ⟨h,hhE,hqnotSh⟩:=hex_notSh
        have hAh_le2:(g.A h).card<=2:=by
         by_cases h1:h=h₁;· rw [h1];omega
         by_cases h2:h=h₂;· rw [h2];omega
         have hadd1:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) h1E;have h2in:h₂∈(g.Hv.erase c).erase h₁:=mer ⟨hne12.symm,h2E⟩
         have hadd2:=ase_ ((g.Hv.erase c).erase h₁) (fun x=>(g.A x).card) h2in
         have hhin:h∈((g.Hv.erase c).erase h₁).erase h₂:=mer ⟨h2,mer ⟨h1,hhE⟩⟩
         have hle:=single_le_sum (f:=fun x=>(g.A x).card) (fun _ _=>Nat.zero_le _) hhin
         omega
        have hadd:=g.l2h hL2 hcH (mome hhE) (mep hhE).1.symm
         (g.nms hqA) hqnotSh
        have hsw:=g.swn hqP hqA (by omega) (hqnotAH h hhE) (by have:=(hHp h (mome hhE)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
       ·
        push Not at hqAL
        have hqS4:q∈g.S 4:=by rcases (hcov45 q hqB).1 with h|h;exact absurd h hqAL.1;exact h
        have hqS5:q∈g.S 5:=by rcases (hcov45 q hqB).2 with h|h;exact absurd h hqAL.2;exact h
        have hqnotSH:∀ h∈g.Hv.erase c,q∉g.S h:=fun h hhE hqSh=>by
         have hne_h4:h≠4:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
         have hne_h5:h≠5:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
         have hsub:({h,4,5}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.S x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cinm (by simp [hne_h4,hne_h5]),cpair (by decide),g.isc q] at hle;have:=g.d438 hqP hqd8;omega
        have hle:=g.dln R hqP;dsimp only [need] at hle;rw [if_neg hqs] at hle;exact hP8_kill_pair hqB hqd8 (by omega) h1E h2E hne12 h1c.le h2c.le hqnotA1 hqnotA2 (hqnotSH h₁ h1E) (hqnotSH h₂ h2E)
 ·
  have hL_ge5:5<=(g.A 4).card+(g.A 5).card:=by omega
  have hH_le3:∑ h∈g.Hv.erase c,(g.A h).card<=3:=by omega
  have hBc9_pos:1<=(Bc.filter fun v=>g.d2 v=9).card:=by
   have hP8:(Bc.filter fun v=>g.d2 v=8).card<=2 :=
    (clc (t:=g.P8) fun v hv=>mfr ⟨g.hAsub c (hBc_sub (mfp hv).1),(mfp hv).2⟩).trans (by omega)
   have hd:Disjoint (Bc.filter fun v=>g.d2 v=8) (Bc.filter fun v=>g.d2 v=9) :=
    dlp fun v h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
   have hu:(Bc.filter fun v=>g.d2 v=8)∪(Bc.filter fun v=>g.d2 v=9)=Bc:=by
    ext v;simp only [mn_,mf_]
    exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
     fun hvB=>by rcases hP5.1 v (g.hAsub c (hBc_sub hvB)) with h8|h9;exact Or.inl ⟨hvB,h8⟩;exact Or.inr ⟨hvB,h9⟩⟩
   have:=cuod hd;rw [hu] at this;omega
  have hsw_L_P8_deg1:∀ {q:Fin 13} {cL:Fin 6},q∈Bc->g.d2 q=8->g.dR R q=1 →
   cL∈g.Lg->q∉g.S cL->q∉g.A cL->4<=(g.A cL).card :=
   fun {q cL} hqB hd8 hdeg1 hcLL hqSL hqAL=>by
    have hqA:=(mfp hqB).1;have hqb:=(mfp hqB).2;have hqP:=g.hAsub c hqA;have havL:=g.ags q cL hqSL;have hwL:=(mfp hcLL).2
    by_cases h4:4<=(g.A cL).card
    . exact h4
    . have hsw:=g.swn hqP hqA (by omega) hqAL (by dsimp only [cap];omega)
      rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
  have hP8_kill_h012:∀ {q:Fin 13} {h₀ h₁ h₂:Fin 6},q∈Bc->g.d2 q=8->g.dR R q=1 →
   h₀∈g.Hv.erase c->h₁∈g.Hv.erase c->h₂∈g.Hv.erase c->h₁≠h₂ →
   (g.A h₀).card=0->(g.A h₁).card<=1->(g.A h₂).card<=2 →
   q∉g.A h₁->q∉g.A h₂->(q∉g.S h₀\/(q∉g.S h₁/\q∉g.S h₂))->False :=
   fun {q h₀ h₁ h₂} hqB hd8 hdeg1 hh0E hh1E hh2E hne12 h0c h1c h2c hqnotA1 hqnotA2 hcond=>by
    have hqA:=(mfp hqB).1;have hqb:=(mfp hqB).2;have hqP:=g.hAsub c hqA
    rcases hcond with hqnotS0|⟨hqnotS1,hqnotS2⟩
    . have hqnotA0:q∉g.A h₀:=fun h=>by have:=cpr_ ⟨q,h⟩;omega
      have hadd:=g.l2h hL2 hcH (mome hh0E) (mep hh0E).1.symm
       (g.nms hqA) hqnotS0
      have hsw:=g.swn hqP hqA (by omega) hqnotA0 (by have:=(hHp h₀ (mome hh0E)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
    . have hadd1:=g.l2h hL2 hcH (mome hh1E) (mep hh1E).1.symm (g.nms hqA) hqnotS1
      have hadd2:=g.l2h hL2 hcH (mome hh2E) (mep hh2E).1.symm (g.nms hqA) hqnotS2;have hsw1:=g.swn hqP hqA (by omega) hqnotA1 (by have:=(hHp h₁ (mome hh1E)).2.2.2;omega);have hsw2:=g.swn hqP hqA (by omega) hqnotA2 (by have:=(hHp h₂ (mome hh2E)).2.2.2;omega);have hadd:=g.l2h hL2 (mome hh1E) (mome hh2E) hne12 hqnotS1 hqnotS2;rw [g.hcAv] at hsw1 hsw2;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw1 hsw2<;>omega
  rcases hH_split with ⟨h₀,hh0E,h0c⟩|⟨hH_pos,h₁,h1E,h₂,h2E,hne12,h1c,h2c⟩
  ·
   have hher2:((g.Hv.erase c).erase h₀).card=2:=by rw [ceom hh0E,hHe3]
   obtain ⟨x₁,hx1,x₂,hx2,hx12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).erase h₀).card)
   have hpair_eq:(g.Hv.erase c).erase h₀={x₁,x₂} :=
    (eoscl (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>assumption)
     (by rw [cpair hx12,hher2])).symm
   have hsum12:(g.A x₁).card+(g.A x₂).card<=3:=by
    have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hh0E;rw [hpair_eq,sum_pair hx12] at hadd;omega
   have hord:∃ h₁∈(g.Hv.erase c).erase h₀,∃ h₂∈(g.Hv.erase c).erase h₀,
    h₁≠h₂/\(g.Hv.erase c).erase h₀={h₁,h₂}/\(g.A h₁).card<=1/\(g.A h₁).card+(g.A h₂).card<=3:=by
    by_cases hle:(g.A x₁).card<=1
    . exact ⟨x₁,hx1,x₂,hx2,hx12,hpair_eq,hle,hsum12⟩
    . exact ⟨x₂,hx2,x₁,hx1,hx12.symm,by rw [hpair_eq,pair_comm],by omega,by omega⟩
   obtain ⟨h₁,hh1E,h₂,hh2E,hne12,hpair12,h1c,hsum12_le3⟩:=hord
   have h1E:h₁∈g.Hv.erase c:=mome hh1E;have h2E:h₂∈g.Hv.erase c:=mome hh2E
   have hnotA0:∀ v,v∉g.A h₀:=fun v hv=>by have:=cpr_ ⟨v,hv⟩;omega
   have hHeq4:g.Hv={c,h₀,h₁,h₂}:=by
    have hne_c0:c≠h₀:=(mep hh0E).1.symm;have hne_c1:c≠h₁:=(mep h1E).1.symm;have hne_c2:c≠h₂:=(mep h2E).1.symm;have hne_01:h₀≠h₁:=(mep hh1E).1.symm;have hne_02:h₀≠h₂:=(mep hh2E).1.symm
    have hsub:({c,h₀,h₁,h₂}:Finset (Fin 6))⊆g.Hv:=fun x hx=>by
     simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl|rfl
     . exact hcH
     . exact mome hh0E
     . exact mome h1E
     . exact mome h2E
    have hc4:({c,h₀,h₁,h₂}:Finset (Fin 6)).card=4:=by
     rw [cinm (by simp [hne_c0,hne_c1,hne_c2]),
      cinm (by simp [hne_01,hne_02]),cpair hne12]
    have:=g.lhc;exact (eoscl hsub (by omega)).symm
   by_cases hex_notS0:∃ v∈Bc.filter (fun v=>g.d2 v=9),v∉g.S h₀
   . obtain ⟨v,hv9f,hvnotS0⟩:=hex_notS0
     have hvB:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA
     have hav5:g.av v c=5:=by
      by_contra hne5
      have hav_le5:g.av v c<=5:=by
       have h:=g.ald34 (g.nms hvA);rw [(hHp c hcH).1] at h;have:=g.d439 hvP hd9;omega
      exact hP9_kill_h0 hvB hd9 (by omega) hh0E h0c hvnotS0
     have hle_v:=g.dln R hvP;dsimp only [need] at hle_v
     have hvs:v≠g.s:=fun h=>by rw [if_pos h] at hle_v;omega
     rw [if_neg hvs] at hle_v
     have hb3:b=3:=by omega
     have hdeg3:g.dR R v=3:=by omega
     have hBc4:Bc.card=4:=by omega
     have hvA12:v∈g.A h₁/\v∈g.A h₂:=by
      have hsub:R.filter (fun x=>v∈g.A x)⊆{c,h₁,h₂}:=fun x hx=>by
       have hxH:=hR_subH (mfp hx).1;rw [hHeq4] at hxH;simp only [mi_,ms_] at hxH ⊢
       rcases hxH with rfl|rfl|rfl|rfl
       . exact Or.inl rfl
       . exact absurd (mfp hx).2 (hnotA0 v)
       . exact Or.inr (Or.inl rfl)
       . exact Or.inr (Or.inr rfl)
      have heq:R.filter (fun x=>v∈g.A x)={c,h₁,h₂} :=
       eoscl hsub (by
        rw [cinm (by simp [(mep h1E).1.symm,(mep h2E).1.symm]),cpair hne12]
        dsimp only [dR] at hdeg3;omega)
      have h1m:h₁∈R.filter (fun x=>v∈g.A x):=heq.symm▸by simp
      have h2m:h₂∈R.filter (fun x=>v∈g.A x):=heq.symm▸by simp
      exact ⟨(mfp h1m).2,(mfp h2m).2⟩
     have hA1_eq:g.A h₁={v}:=(eoscl (ssi.mpr hvA12.1) (by rw [csg];omega)).symm
     have hvnotAL:v∉g.A 4/\v∉g.A 5:=by
      have hkillL:∀ cL∈g.Lg,v∉g.A cL:=fun cL hcLL hvAL=>by
       have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL} :=
        dsr.mpr fun h=>by have:=hR_heavy cL (mfp h).1;have:=(mfp hcLL).2;omega
       have hsub:(R.filter fun x=>v∈g.A x)∪{cL}⊆univ.filter fun x=>v∈g.A x :=
        usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
         (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvAL⟩)
       have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP,if_neg hvs] at hle;dsimp only [dR,d2] at hdeg3 hd9;omega
      exact ⟨hkillL 4 h4L,hkillL 5 h5L⟩
     have hBc9_ge2:2<=(Bc.filter fun x=>g.d2 x=9).card:=by
      have hP8:(Bc.filter fun x=>g.d2 x=8).card<=2 :=
       (clc (t:=g.P8) fun x hx=>mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩).trans (by omega)
      have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
       dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
      have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
       ext x;simp only [mn_,mf_]
       exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
        fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
      have:=cuod hd;rw [hu] at this;omega
     obtain ⟨u,huE⟩:=cpp (by rw [ceom hv9f];omega:0 < ((Bc.filter fun x=>g.d2 x=9).erase v).card)
     have huv:=(mep huE).1;have hu9f:=mome huE;have huB:=(mfp hu9f).1;have hud9:=(mfp hu9f).2;have huA:=(mfp huB).1;have hub:=(mfp huB).2;have huP:=g.hAsub c huA;have hunotA1:u∉g.A h₁:=fun h=>huv (ms_.mp (hA1_eq▸h))
     have hdeg_u2:g.dR R u<=2:=by
      have hsub:R.filter (fun x=>u∈g.A x)⊆(g.Hv.erase h₀).erase h₁:=fun x hx =>
       mer ⟨fun heq=>hunotA1 (heq▸(mfp hx).2),
        mer ⟨fun heq=>hnotA0 u (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
      have hle:=clc hsub
      rw [ceom (mer ⟨(mep hh1E).1,mome h1E⟩),
       ceom (mome hh0E)] at hle
      have:=g.lhc;exact hle.trans (by omega)
     have huS0:u∈g.S h₀:=by
      by_contra hunotS0;exact hP9_kill_h0 huB hud9 (by omega) hh0E h0c hunotS0
     have hunotS_oth:∀ x:Fin 6,x≠h₀->u∉g.S x:=fun x hne huSx=>by
      have hsub:({h₀,x}:Finset (Fin 6))⊆univ.filter fun y=>u∈g.S y:=fun y hy=>by
       simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cpair hne.symm,g.isc u] at hle;have:=g.d439 huP hud9;omega
     by_cases hu45:u∈g.A 4/\u∈g.A 5
     . have hdeg1:g.dR R u=1:=by
        have hdisj:Disjoint (R.filter fun x=>u∈g.A x) g.Lg :=
         dlp fun x h1 h2=>by have:=hR_heavy x (mfp h1).1;have:=(mfp h2).2;omega
        have hsub:(R.filter fun x=>u∈g.A x)∪g.Lg⊆univ.filter fun x=>u∈g.A x :=
         usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
          (fun x hx=>by rw [hL_eq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by tauto⟩)
        have hle:=clc hsub;rw [cuod hdisj,hL2,g.hAdeg u huP] at hle;have hpos:=g.dpma hcR huA;dsimp only [dR,d2] at hpos hud9 ⊢;split_ifs at hle<;>omega
       exact hP9_kill_deg1 huB hud9 hdeg1 h1E h1c (hunotS_oth h₁ (mep hh1E).1) hunotA1
     . have hex_missL:∃ cL₁∈g.Lg,∃ cL₂∈g.Lg,cL₁≠cL₂/\u∉g.A cL₁:=by
        by_cases h4:u∈g.A 4
        . exact ⟨5,h5L,4,h4L,by decide,fun h5=>hu45 ⟨h4,h5⟩⟩
        . exact ⟨4,h4L,5,h5L,by decide,h4⟩
       obtain ⟨cL₁,h1L,cL₂,h2L,hneL,hunotA1L⟩:=hex_missL
       have hvnotA1L:v∉g.A cL₁:=by
        rw [hL_eq] at h1L;simp only [mi_,ms_] at h1L;rcases h1L with rfl|rfl;exact hvnotAL.1;exact hvnotAL.2
       have hvnotA2L:v∉g.A cL₂:=by
        rw [hL_eq] at h2L;simp only [mi_,ms_] at h2L;rcases h2L with rfl|rfl;exact hvnotAL.1;exact hvnotAL.2
       have hunotS1L:u∉g.S cL₁:=hunotS_oth cL₁ fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h1L).2;rw [← heq] at *;omega
       have hunotS2L:u∉g.S cL₂:=hunotS_oth cL₂ fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h2L).2;rw [← heq] at *;omega
       have hA1L_ge3:3<=(g.A cL₁).card:=hsw_L_Bc huB h1L hunotS1L hunotA1L
       have hA1L_sub:g.A cL₁⊆(g.P.erase v).erase u:=fun x hx =>
        mer ⟨by intro h;subst h;exact hunotA1L hx,
         mer ⟨by intro h;subst h;exact hvnotA1L hx,g.hAsub cL₁ hx⟩⟩
       have hPvu3:((g.P.erase v).erase u).card=3:=by
        rw [ceom (mer ⟨huv,huP⟩),ceom hvP,g.hP5]
       have hA1L_eq:g.A cL₁=(g.P.erase v).erase u:=eoscl hA1L_sub (by omega)
       have hBc8_pos:1<=(Bc.filter fun x=>g.d2 x=8).card:=by
        have hP9:(Bc.filter fun x=>g.d2 x=9).card<=3 :=
         (clc (t:=g.P9) fun x hx=>mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩).trans (by omega)
        have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
         dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
        have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
         ext x;simp only [mn_,mf_]
         exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
          fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
        have:=cuod hd;rw [hu] at this;omega
       obtain ⟨q,hq8f⟩:=cpp hBc8_pos
       have hqB:=(mfp hq8f).1;have hqd8:=(mfp hq8f).2;have hqA:=(mfp hqB).1;have hqP:=g.hAsub c hqA
       have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
       have hqA1L:q∈g.A cL₁:=hA1L_eq.symm▸mer ⟨fun h=>by rw [h] at hqd8;omega,mer ⟨fun h=>by rw [h] at hqd8;omega,hqP⟩⟩
       have huA2L:u∈g.A cL₂:=by
        by_contra hunotA2L
        have hA2L_ge3:3<=(g.A cL₂).card:=hsw_L_Bc huB h2L hunotS2L hunotA2L
        have hA2L_sub:g.A cL₂⊆(g.P.erase v).erase u:=fun x hx =>
         mer ⟨by intro h;subst h;exact hunotA2L hx,
          mer ⟨by intro h;subst h;exact hvnotA2L hx,g.hAsub cL₂ hx⟩⟩
        have hA2L_eq:g.A cL₂=(g.P.erase v).erase u:=eoscl hA2L_sub (by omega)
        have hqA2L:q∈g.A cL₂:=hA2L_eq.symm▸mer ⟨fun h=>by rw [h] at hqd8;omega,mer ⟨fun h=>by rw [h] at hqd8;omega,hqP⟩⟩
        have hne_c1:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
        have hne_c2:c≠cL₂:=fun heq=>by have:=(mfp h2L).2;rw [← heq] at this;omega
        have hsub:({c,cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
         simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cinm (by simp [hne_c1,hne_c2]),cpair hneL,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
       have huA2:u∈g.A h₂:=by
        by_contra hunotA2
        have hdeg1:g.dR R u=1:=by
         have hsub:R.filter (fun x=>u∈g.A x)⊆{c}:=fun x hx=>by
          have hxH:=hR_subH (mfp hx).1;rw [hHeq4] at hxH;simp only [mi_,ms_] at hxH ⊢
          rcases hxH with rfl|rfl|rfl|rfl
          . rfl
          . exact absurd (mfp hx).2 (hnotA0 u)
          . exact absurd (mfp hx).2 hunotA1
          . exact absurd (mfp hx).2 hunotA2
         have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR huA;dsimp only [dR] at hpos ⊢;omega
        exact hP9_kill_deg1 huB hud9 hdeg1 h1E h1c (hunotS_oth h₁ (mep hh1E).1) hunotA1
       have h2c:(g.A h₂).card<=2:=by
        have:1<=(g.A h₁).card:=cpr_ ⟨v,hvA12.1⟩;omega
       have hA2_eq:g.A h₂={v,u}:=(eoscl (fun x hx=>by
        simp only [mi_,ms_] at hx;rcases hx with rfl|rfl;exact hvA12.2;exact huA2)
        (by rw [cpair huv.symm];omega)).symm
       have hA2L_eq2:(g.A cL₂).card=2:=by
        have hLsum:(g.A cL₁).card+(g.A cL₂).card=(g.A 4).card+(g.A 5).card:=by
         rw [hL_eq] at h1L h2L;simp only [mi_,ms_] at h1L h2L
         rcases h1L with rfl|rfl<;>rcases h2L with rfl|rfl<;>omega
        have hadd1:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hh0E;rw [hpair12,sum_pair hne12] at hadd1
        have h1_1:(g.A h₁).card=1:=by rw [hA1_eq,csg]
        have h2_2:(g.A h₂).card=2:=by rw [hA2_eq,cpair huv.symm]
        have h1L_3:(g.A cL₁).card=3:=by rw [hA1L_eq,hPvu3]
        omega
       have hqnotA1:q∉g.A h₁:=fun h=>by rw [hA1_eq,ms_] at h;rw [h] at hqd8;omega
       have hqnotA2:q∉g.A h₂:=fun h=>by rw [hA2_eq,mi_,ms_] at h;rcases h with rfl|rfl<;>omega
       have hdeg_q1:g.dR R q=1:=by
        have hsub:R.filter (fun x=>q∈g.A x)⊆{c}:=fun x hx=>by
         have hxH:=hR_subH (mfp hx).1;rw [hHeq4] at hxH;simp only [mi_,ms_] at hxH ⊢
         rcases hxH with rfl|rfl|rfl|rfl
         . rfl
         . exact absurd (mfp hx).2 (hnotA0 q)
         . exact absurd (mfp hx).2 hqnotA1
         . exact absurd (mfp hx).2 hqnotA2
        have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR] at hpos ⊢;omega
       have hqnotA2L:q∉g.A cL₂:=fun hqA2L=>by
        have hne_c1:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
        have hne_c2:c≠cL₂:=fun heq=>by have:=(mfp h2L).2;rw [← heq] at this;omega
        have hsub:({c,cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
         simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cinm (by simp [hne_c1,hne_c2]),cpair hneL,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
       have hqS2L:q∈g.S cL₂:=by
        by_contra hqnotS2L;have:=hsw_L_Bc hqB h2L hqnotS2L hqnotA2L;omega
       by_cases hqS0:q∈g.S h₀
       . have hqnotS12:q∉g.S h₁/\q∉g.S h₂:=by
          have hkillS:∀ h∈({h₁,h₂}:Finset (Fin 6)),q∉g.S h:=fun h hm hqSh=>by
           have hhH:h∈g.Hv:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact mome h1E;exact mome h2E
           have hne_h0:h≠h₀:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact (mep hh1E).1;exact (mep hh2E).1
           have hne_hL:h≠cL₂:=fun heq=>by have:=(hHp h hhH).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
           have hne_0L:h₀≠cL₂:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
           have hsub:({h,h₀,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.S x:=fun x hx=>by
            simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
           have hle:=clc hsub;rw [cinm (by simp [hne_h0,hne_hL]),cpair hne_0L,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
          exact ⟨hkillS h₁ (by simp),hkillS h₂ (by simp)⟩
         exact hP8_kill_h012 hqB hqd8 hdeg_q1 hh0E h1E h2E hne12 h0c h1c h2c hqnotA1 hqnotA2 (Or.inr hqnotS12)
       . exact hP8_kill_h012 hqB hqd8 hdeg_q1 hh0E h1E h2E hne12 h0c h1c h2c hqnotA1 hqnotA2 (Or.inl hqS0)
   ·
    push Not at hex_notS0
    have hP9_notS_oth:∀ v∈Bc.filter (fun x=>g.d2 x=9),∀ x:Fin 6,x≠h₀->v∉g.S x :=
     fun v hv9f x hne hvSx=>by
      have hvB:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvP:=g.hAsub c (hBc_sub hvB)
      have hsub:({h₀,x}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.S y:=fun y hy=>by
       simp only [mi_,ms_] at hy;rcases hy with rfl|rfl
       . exact mfr ⟨mu_ _,hex_notS0 v hv9f⟩
       . exact mfr ⟨mu_ _,hvSx⟩
      have hle:=clc hsub;rw [cpair hne.symm,g.isc v] at hle;have:=g.d439 hvP hd9;omega
    by_cases hex45:∃ v∈Bc.filter (fun x=>g.d2 x=9),v∈g.A 4/\v∈g.A 5
    . obtain ⟨v,hv9f,hv4,hv5⟩:=hex45
      have hvB:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvA:=(mfp hvB).1;have hvP:=g.hAsub c hvA
      have hdeg1:g.dR R v=1:=by
       have hdisj:Disjoint (R.filter fun x=>v∈g.A x) g.Lg :=
        dlp fun x h1 h2=>by have:=hR_heavy x (mfp h1).1;have:=(mfp h2).2;omega
       have hsub:(R.filter fun x=>v∈g.A x)∪g.Lg⊆univ.filter fun x=>v∈g.A x :=
        usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
         (fun x hx=>by rw [hL_eq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
       have hle:=clc hsub;rw [cuod hdisj,hL2,g.hAdeg v hvP] at hle;have hpos:=g.dpma hcR hvA;dsimp only [dR,d2] at hpos hd9 ⊢;split_ifs at hle<;>omega
      have hvnotA1:v∉g.A h₁:=fun hvA1=>by
       have hne_c1:c≠h₁:=(mep h1E).1.symm
       have hdisj:Disjoint ({c,h₁}:Finset (Fin 6)) g.Lg :=
        dlp fun x h1 h2=>by
         simp only [mi_,ms_] at h1;have hwL:=(mfp h2).2
         rcases h1 with rfl|rfl
         . omega
         . have:=(hHp x (mome h1E)).2.1;omega
       have hsub:({c,h₁}:Finset (Fin 6))∪g.Lg⊆univ.filter fun x=>v∈g.A x :=
        usub (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
         (fun x hx=>by rw [hL_eq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
       have hle:=clc hsub;rw [cuod hdisj,cpair hne_c1,hL2,g.hAdeg v hvP] at hle;dsimp only [d2] at hd9;split_ifs at hle<;>omega
      exact hP9_kill_deg1 hvB hd9 hdeg1 h1E h1c (hP9_notS_oth v hv9f h₁ (mep hh1E).1) hvnotA1
    . push Not at hex45
      obtain ⟨v,hv9f⟩:=cpp hBc9_pos
      have hvB:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvA:=(mfp hvB).1;have hvb:=(mfp hvB).2;have hvP:=g.hAsub c hvA
      have hvnotS4:v∉g.S 4:=hP9_notS_oth v hv9f 4 fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;rw [← heq] at this;omega
      have hvnotS5:v∉g.S 5:=hP9_notS_oth v hv9f 5 fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;rw [← heq] at this;omega
      by_cases hL6:6<=(g.A 4).card+(g.A 5).card
      . have hsum12_2:(g.A h₁).card+(g.A h₂).card<=2:=by
         have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hh0E;rw [hpair12,sum_pair hne12] at hadd;omega
        have h12_eq1:(g.A h₁).card=1/\(g.A h₂).card=1:=by
         have hkill0:∀ h∈({h₁,h₂}:Finset (Fin 6)),(g.A h).card=0->False:=fun h hm h0h=>by
          have hhE:h∈g.Hv.erase c:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact h1E;exact h2E
          have hne_h0:h≠h₀:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact (mep hh1E).1;exact (mep hh2E).1
          have hvnotAh:v∉g.A h:=fun hA=>by have:=cpr_ ⟨v,hA⟩;omega
          have hdeg2:g.dR R v<=2:=by
           have hsub:R.filter (fun x=>v∈g.A x)⊆(g.Hv.erase h₀).erase h:=fun x hx =>
            mer ⟨fun heq=>hvnotAh (heq▸(mfp hx).2),
             mer ⟨fun heq=>hnotA0 v (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
           have hle:=clc hsub;rw [ceom (mer ⟨hne_h0,mome hhE⟩),ceom (mome hh0E)] at hle;have:=g.lhc;exact hle.trans (by omega)
          exact hP9_kill_h0 hvB hd9 (by omega) hhE h0h (hP9_notS_oth v hv9f h hne_h0)
         have h1pos:1<=(g.A h₁).card:=by by_contra h0;exact hkill0 h₁ (by simp) (by omega)
         have h2pos:1<=(g.A h₂).card:=by by_contra h0;exact hkill0 h₂ (by simp) (by omega)
         omega
        have hBc9_cov12:∀ x∈Bc.filter (fun y=>g.d2 y=9),x∈g.A h₁\/x∈g.A h₂:=fun x hx9=>by
         by_contra hnot;push Not at hnot
         exact hP9_kill_pair (mfp hx9).1 (mfp hx9).2 h1E h2E hne12 (by omega) (by omega) hnot.1 hnot.2
          (Or.inr ⟨hP9_notS_oth x hx9 h₁ (mep hh1E).1,hP9_notS_oth x hx9 h₂ (mep hh2E).1⟩)
        obtain ⟨q,hqE⟩:=cpp (by
         have h1:(Bc \ (g.A h₁∪g.A h₂)).card>=Bc.card - (g.A h₁∪g.A h₂).card:=le_card_sdiff _ _
         have h2:=cule (g.A h₁) (g.A h₂);omega:0 < (Bc \ (g.A h₁∪g.A h₂)).card)
        have hqB:=(mdp hqE).1;have hqnot12:=(mdp hqE).2;have hqnotA1:q∉g.A h₁:=fun h=>hqnot12 (mem_union_left _ h);have hqnotA2:q∉g.A h₂:=fun h=>hqnot12 (mem_union_right _ h);have hqA:=(mfp hqB).1;have hqP:=g.hAsub c hqA
        have hqd8:g.d2 q=8:=by
         rcases hP5.1 q hqP with h8|h9;exact h8
         rcases hBc9_cov12 q (mfr ⟨hqB,h9⟩) with h1|h2
         . exact absurd h1 hqnotA1
         . exact absurd h2 hqnotA2
        have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
        have hdeg_q1:g.dR R q=1:=by
         have hsub:R.filter (fun x=>q∈g.A x)⊆{c}:=fun x hx=>by
          have hxH:=hR_subH (mfp hx).1;rw [hHeq4] at hxH;simp only [mi_,ms_] at hxH ⊢
          rcases hxH with rfl|rfl|rfl|rfl
          . rfl
          . exact absurd (mfp hx).2 (hnotA0 q)
          . exact absurd (mfp hx).2 hqnotA1
          . exact absurd (mfp hx).2 hqnotA2
         have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR] at hpos ⊢;omega
        have hex_qnotL:∃ cL∈g.Lg,q∉g.A cL:=by
         by_contra hall;push Not at hall
         have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
         have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
         have hsub:({c,4,5}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl
          . exact mfr ⟨mu_ _,hqA⟩
          . exact mfr ⟨mu_ _,hall 4 h4L⟩
          . exact mfr ⟨mu_ _,hall 5 h5L⟩
         have hle:=clc hsub;rw [cinm (by simp [hne_c4,hne_c5]),cpair (by decide),g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
        obtain ⟨cL,hcLL,hqnotAL⟩:=hex_qnotL
        have hL_eq6:(g.A 4).card+(g.A 5).card=6:=by
         have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hh0E;rw [hpair12,sum_pair hne12] at hadd;omega
        have hAcL_le3:(g.A cL).card<=3:=by
         by_contra hgt
         have h4:(g.A cL).card=4:=by
          have hsub:g.A cL⊆g.P.erase q:=fun x hx=>mer ⟨by intro h;subst h;exact hqnotAL hx,g.hAsub cL hx⟩;have:=(clc hsub).trans (by rw [ceom hqP,g.hP5]);omega
         have hA_eq:g.A cL=g.P.erase q:=eoscl
          (fun x hx=>mer ⟨by intro h;subst h;exact hqnotAL hx,g.hAsub cL hx⟩)
          (by rw [ceom hqP,g.hP5,h4])
         have hvAL:v∈g.A cL:=hA_eq.symm▸mer ⟨fun h=>by rw [h] at hd9;omega,hvP⟩
         rw [hL_eq] at hcLL;simp only [mi_,ms_] at hcLL
         rcases hcLL with rfl|rfl
         . have hvnot5:v∉g.A 5:=fun h5=>hex45 v hv9f hvAL h5
           have:=hsw_L_Bc hvB h5L hvnotS5 hvnot5;omega
         . have hvnot4:v∉g.A 4:=fun h4=>hex45 v hv9f h4 hvAL
           have:=hsw_L_Bc hvB h4L hvnotS4 hvnot4;omega
        have hqSL:q∈g.S cL:=by
         by_contra hqnotSL;have:=hsw_L_P8_deg1 hqB hqd8 hdeg_q1 hcLL hqnotSL hqnotAL;omega
        by_cases hqS0:q∈g.S h₀
        . have hqnotS12:q∉g.S h₁/\q∉g.S h₂:=by
           have hkillS:∀ h∈({h₁,h₂}:Finset (Fin 6)),q∉g.S h:=fun h hm hqSh=>by
            have hhH:h∈g.Hv:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact mome h1E;exact mome h2E
            have hne_h0:h≠h₀:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact (mep hh1E).1;exact (mep hh2E).1
            have hne_hL:h≠cL:=fun heq=>by have:=(hHp h hhH).2.1;have:=(mfp hcLL).2;rw [heq] at *;omega
            have hne_0L:h₀≠cL:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp hcLL).2;rw [heq] at *;omega
            have hsub:({h,h₀,cL}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.S x:=fun x hx=>by
             simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
            have hle:=clc hsub;rw [cinm (by simp [hne_h0,hne_hL]),cpair hne_0L,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
           exact ⟨hkillS h₁ (by simp),hkillS h₂ (by simp)⟩
          exact hP8_kill_h012 hqB hqd8 hdeg_q1 hh0E h1E h2E hne12 h0c h1c (by omega) hqnotA1 hqnotA2 (Or.inr hqnotS12)
        . exact hP8_kill_h012 hqB hqd8 hdeg_q1 hh0E h1E h2E hne12 h0c h1c (by omega) hqnotA1 hqnotA2 (Or.inl hqS0)
      ·
       have hL_eq5:(g.A 4).card+(g.A 5).card=5:=by omega
       have hex32:∃ cL₁∈g.Lg,∃ cL₂∈g.Lg,cL₁≠cL₂/\(g.A cL₁).card=3/\(g.A cL₂).card=2:=by
        by_cases h43:(g.A 4).card=3
        . exact ⟨4,h4L,5,h5L,by decide,h43,by omega⟩
        . exact ⟨5,h5L,4,h4L,by decide,by omega,by omega⟩
       obtain ⟨cL₁,h1L,cL₂,h2L,hneL,hA1L_3,hA2L_2⟩:=hex32
       have hBc9_A2L:∀ x∈Bc.filter (fun y=>g.d2 y=9),x∈g.A cL₂/\x∉g.A cL₁:=fun x hx9=>by
        have hxnotS2:x∉g.S cL₂:=hP9_notS_oth x hx9 cL₂ fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h2L).2;rw [← heq] at *;omega
        have hxA2:x∈g.A cL₂:=by by_contra hnot;have:=hsw_L_Bc (mfp hx9).1 h2L hxnotS2 hnot;omega
        have hxnotA1:x∉g.A cL₁:=fun hxA1=>by
         rw [hL_eq] at h1L h2L;simp only [mi_,ms_] at h1L h2L
         rcases h1L with rfl|rfl<;>rcases h2L with rfl|rfl
         . exact hneL rfl
         . exact hex45 x hx9 hxA1 hxA2
         . exact hex45 x hx9 hxA2 hxA1
         . exact hneL rfl
        exact ⟨hxA2,hxnotA1⟩
       have hBc9_le2:(Bc.filter fun x=>g.d2 x=9).card<=2 :=
        (clc fun x hx=>(hBc9_A2L x hx).1).trans (by omega)
       have h12_12:(g.A h₁).card=1/\(g.A h₂).card=2:=by
        have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hh0E;rw [hpair12,sum_pair hne12] at hadd
        have h1pos:1<=(g.A h₁).card:=by
         by_contra h0
         have hdeg_v2:g.dR R v<=2:=by
          have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL₂} :=
           dsr.mpr fun h=>by have:=hR_heavy cL₂ (mfp h).1;have:=(mfp h2L).2;omega
          have hsub:(R.filter fun x=>v∈g.A x)∪{cL₂}⊆univ.filter fun x=>v∈g.A x :=
           usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
            (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸(hBc9_A2L v hv9f).1⟩)
          have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP] at hle;dsimp only [dR,d2] at hd9 ⊢;split_ifs at hle<;>omega
         exact hP9_kill_h0 hvB hd9 (by omega) h1E (by omega) (hP9_notS_oth v hv9f h₁ (mep hh1E).1)
        omega
       by_cases hb2:b=2
       ·
        have hdeg_v2:g.dR R v<=2:=by
         have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL₂} :=
          dsr.mpr fun h=>by have:=hR_heavy cL₂ (mfp h).1;have:=(mfp h2L).2;omega
         have hsub:(R.filter fun x=>v∈g.A x)∪{cL₂}⊆univ.filter fun x=>v∈g.A x :=
          usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
           (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸(hBc9_A2L v hv9f).1⟩)
         have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP] at hle;dsimp only [dR,d2] at hd9 ⊢;split_ifs at hle<;>omega
        have hvA1:v∈g.A h₁:=by
         by_contra hvnotA1
         have havh1:=g.a2p9 hvP hd9 (hHp h₁ (mome h1E)).2.2.1 (hP9_notS_oth v hv9f h₁ (mep hh1E).1);have hsw:=g.swn hvP hvA (by omega) hvnotA1 (by have:=(hHp h₁ (mome h1E)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
        have hA1_eq:g.A h₁={v}:=(eoscl (ssi.mpr hvA1) (by rw [csg];omega)).symm
        have hBc9_eq1:(Bc.filter fun x=>g.d2 x=9).card=1:=by
         by_contra hne1
         obtain ⟨u,huE⟩:=cpp (by rw [ceom hv9f];omega:0 < ((Bc.filter fun x=>g.d2 x=9).erase v).card)
         have huv:=(mep huE).1;have hu9f:=mome huE;have huB:=(mfp hu9f).1;have hud9:=(mfp hu9f).2;have huA:=(mfp huB).1;have hub:=(mfp huB).2;have huP:=g.hAsub c huA;have hunotA1:u∉g.A h₁:=fun h=>huv (ms_.mp (hA1_eq▸h))
         have hdeg_u2:g.dR R u<=2:=by
          have hsub:R.filter (fun x=>u∈g.A x)⊆(g.Hv.erase h₀).erase h₁:=fun x hx =>
           mer ⟨fun heq=>hunotA1 (heq▸(mfp hx).2),
            mer ⟨fun heq=>hnotA0 u (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
          have hle:=clc hsub;rw [ceom (mer ⟨(mep hh1E).1,mome h1E⟩),ceom (mome hh0E)] at hle;have:=g.lhc;exact hle.trans (by omega)
         have havh1:=g.a2p9 huP hud9 (hHp h₁ (mome h1E)).2.2.1 (hP9_notS_oth u hu9f h₁ (mep hh1E).1);have hsw:=g.swn huP huA (by omega) hunotA1 (by have:=(hHp h₁ (mome h1E)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
        have hP8_sub_Bc:g.P8⊆Bc:=by
         have hsub:Bc.filter (fun x=>g.d2 x=8)⊆g.P8:=fun x hx =>
          mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩
         have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
          dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
         have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
          ext x;simp only [mn_,mf_]
          exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
           fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
         have hcu:=cuod hd;rw [hu] at hcu;have heq:Bc.filter (fun x=>g.d2 x=8)=g.P8:=eoscl hsub (by omega);rw [← heq];exact fs _ _
        by_cases hP8_h2:g.P8⊆g.A h₂
        ·
         have hA1L_sub9:g.A cL₁⊆g.P9:=fun x hx=>by
          have hxP:=g.hAsub cL₁ hx
          rcases hP5.1 x hxP with h8|h9
          . have hxA:x∈g.A c:=hBc_sub (hP8_sub_Bc (mfr ⟨hxP,h8⟩))
            have hxA2:x∈g.A h₂:=hP8_h2 (mfr ⟨hxP,h8⟩)
            have hxs:x≠g.s:=fun h=>by rw [h] at h8;omega
            have hne_c2:c≠h₂:=(mep h2E).1.symm
            have hne_cL:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
            have hne_2L:h₂≠cL₁:=fun heq=>by have:=(hHp h₂ (mome h2E)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
            have hsub:({c,h₂,cL₁}:Finset (Fin 6))⊆univ.filter fun y=>x∈g.A y:=fun y hy=>by
             simp only [mi_,ms_] at hy;rcases hy with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
            have hle:=clc hsub;rw [cinm (by simp [hne_c2,hne_cL]),cpair hne_2L,g.hAdeg x hxP,if_neg hxs] at hle;dsimp only [d2] at h8;omega
          . exact mfr ⟨hxP,h9⟩
         have hA1L_eq9:g.A cL₁=g.P9:=eoscl hA1L_sub9 (by omega);exact (hBc9_A2L v hv9f).2 (hA1L_eq9.symm▸mfr ⟨hvP,hd9⟩)
        ·
         obtain ⟨q,hq8,hqnotA2⟩:=not_subset.mp hP8_h2
         have hqB:=hP8_sub_Bc hq8;have hqP:=(mfp hq8).1;have hqd8:=(mfp hq8).2;have hqA:=(mfp hqB).1;have hqb:=(mfp hqB).2
         have hqnotA1:q∉g.A h₁:=fun h=>by rw [hA1_eq,ms_] at h;rw [h] at hqd8;omega
         have hdeg1:g.dR R q=1:=by
          have hsub:R.filter (fun x=>q∈g.A x)⊆{c}:=fun x hx=>by
           have hxH:=hR_subH (mfp hx).1;rw [hHeq4] at hxH;simp only [mi_,ms_] at hxH ⊢
           rcases hxH with rfl|rfl|rfl|rfl
           . rfl
           . exact absurd (mfp hx).2 (hnotA0 q)
           . exact absurd (mfp hx).2 hqnotA1
           . exact absurd (mfp hx).2 hqnotA2
          have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR] at hpos ⊢;omega
         have hex_notSh:∃ h∈g.Hv.erase c,q∉g.S h:=by
          by_contra hall;push Not at hall
          have hsub:g.Hv.erase c⊆univ.filter fun x=>q∈g.S x:=fun x hx=>mfr ⟨mu_ _,hall x hx⟩;have hle:=clc hsub;rw [hHe3,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
         obtain ⟨h,hhE,hqnotSh⟩:=hex_notSh
         have hh_mem:h=h₀\/h=h₁\/h=h₂:=by
          by_cases h0:h=h₀;exact Or.inl h0
          have hm:h∈(g.Hv.erase c).erase h₀:=mer ⟨h0,hhE⟩;rw [hpair12] at hm;simp only [mi_,ms_] at hm;exact Or.inr hm
         have hqnotAh:q∉g.A h:=by rcases hh_mem with rfl|rfl|rfl;exact hnotA0 q;exact hqnotA1;exact hqnotA2
         have hAh_le2:(g.A h).card<=2:=by rcases hh_mem with rfl|rfl|rfl<;>omega
         have hadd:=g.l2h hL2 hcH (mome hhE) (mep hhE).1.symm (g.nms hqA) hqnotSh;have hsw:=g.swn hqP hqA (by omega) hqnotAh (by have:=(hHp h (mome hhE)).2.2.2;omega);rw [g.hcAv] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
       ·
        have hb3:b=3:=by omega
        have hBc4:Bc.card=4:=by omega
        have hBc9_eq2:(Bc.filter fun x=>g.d2 x=9).card=2:=by
         have hP8:(Bc.filter fun x=>g.d2 x=8).card<=2 :=
          (clc (t:=g.P8) fun x hx=>mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩).trans (by omega)
         have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
          dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
         have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
          ext x;simp only [mn_,mf_]
          exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
           fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
         have:=cuod hd;rw [hu] at this;omega
        have hP8_sub_Bc:g.P8⊆Bc:=by
         have hsub:Bc.filter (fun x=>g.d2 x=8)⊆g.P8:=fun x hx =>
          mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩
         have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
          dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
         have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
          ext x;simp only [mn_,mf_]
          exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
           fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
         have hcu:=cuod hd;rw [hu] at hcu;have heq:Bc.filter (fun x=>g.d2 x=8)=g.P8:=eoscl hsub (by omega);rw [← heq];exact fs _ _
        have hA2L_eq:g.A cL₂=Bc.filter (fun x=>g.d2 x=9) :=
         (eoscl (fun x hx=>(hBc9_A2L x hx).1) (by omega)).symm
        have hA1L_eq:g.A cL₁=g.P \ Bc.filter (fun x=>g.d2 x=9):=by
         have hsub:g.A cL₁⊆g.P \ Bc.filter (fun x=>g.d2 x=9):=fun x hx =>
          mdr ⟨g.hAsub cL₁ hx,fun hx9=>(hBc9_A2L x hx9).2 hx⟩
         have hsubP:Bc.filter (fun x=>g.d2 x=9)⊆g.P:=fun x hx=>g.hAsub c (hBc_sub (mfp hx).1);exact eoscl hsub (by rw [csos hsubP,g.hP5,hBc9_eq2];omega)
        obtain ⟨q,hq8⟩:=cpp (by omega:0 < g.P8.card)
        have hqB:=hP8_sub_Bc hq8;have hqP:=(mfp hq8).1;have hqd8:=(mfp hq8).2
        have hqA:=(mfp hqB).1;have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
        have hqA1L:q∈g.A cL₁:=hA1L_eq.symm▸mdr ⟨hqP,fun h=>by have:=(mfp h).2;omega⟩
        have hqnotA2L:q∉g.A cL₂:=fun h=>by rw [hA2L_eq] at h;have:=(mfp h).2;omega
        have hqS2L:q∈g.S cL₂:=by by_contra hqnotS2L;have:=hsw_L_Bc hqB h2L hqnotS2L hqnotA2L;omega
        have hqnotAH:∀ h∈g.Hv.erase c,q∉g.A h:=fun h hhE hqAh=>by
         have hne_ch:c≠h:=(mep hhE).1.symm
         have hne_cL:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
         have hne_hL:h≠cL₁:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
         have hsub:({c,h,cL₁}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_cL]),cpair hne_hL,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
        have hdeg_q1:g.dR R q=1:=by
         have hsub:R.filter (fun x=>q∈g.A x)⊆{c}:=fun x hx=>by
          have hxH:=hR_subH (mfp hx).1;rw [hHeq4] at hxH;simp only [mi_,ms_] at hxH ⊢
          rcases hxH with rfl|rfl|rfl|rfl
          . rfl
          . exact absurd (mfp hx).2 (hnotA0 q)
          . exact absurd (mfp hx).2 (hqnotAH x h1E)
          . exact absurd (mfp hx).2 (hqnotAH x h2E)
         have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR] at hpos ⊢;omega
        by_cases hqS0:q∈g.S h₀
        . have hqnotS12:q∉g.S h₁/\q∉g.S h₂:=by
           have hkillS:∀ h∈({h₁,h₂}:Finset (Fin 6)),q∉g.S h:=fun h hm hqSh=>by
            have hhH:h∈g.Hv:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact mome h1E;exact mome h2E
            have hne_h0:h≠h₀:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact (mep hh1E).1;exact (mep hh2E).1
            have hne_hL:h≠cL₂:=fun heq=>by have:=(hHp h hhH).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
            have hne_0L:h₀≠cL₂:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
            have hsub:({h,h₀,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.S x:=fun x hx=>by
             simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
            have hle:=clc hsub;rw [cinm (by simp [hne_h0,hne_hL]),cpair hne_0L,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
           exact ⟨hkillS h₁ (by simp),hkillS h₂ (by simp)⟩
          exact hP8_kill_h012 hqB hqd8 hdeg_q1 hh0E h1E h2E hne12 h0c h1c (by omega) (hqnotAH h₁ h1E) (hqnotAH h₂ h2E) (Or.inr hqnotS12)
        . exact hP8_kill_h012 hqB hqd8 hdeg_q1 hh0E h1E h2E hne12 h0c h1c (by omega) (hqnotAH h₁ h1E) (hqnotAH h₂ h2E) (Or.inl hqS0)
  ·
   have hall1:∀ h∈g.Hv.erase c,(g.A h).card=1:=fun h hhE=>by
    have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hhE
    have hher2:((g.Hv.erase c).erase h).card=2:=by rw [ceom hhE,hHe3]
    have hge2:2<=∑ x∈(g.Hv.erase c).erase h,(g.A x).card :=
     calc 2=∑ _x∈(g.Hv.erase c).erase h,1:=by simp [hher2]
      _ ≤ _:=sls_ fun x hx=>hH_pos x (mome hx)
    have:=hH_pos h hhE;omega
   have hL_eq5:(g.A 4).card+(g.A 5).card=5:=by
    have hge3:3<=∑ h∈g.Hv.erase c,(g.A h).card :=
     calc 3=∑ _h∈g.Hv.erase c,1:=by simp [hHe3]
      _ ≤ _:=sls_ fun h hh=>hH_pos h hh
    omega
   obtain ⟨h₃,hh3eq⟩:=ce1_.mp (by rw [ceom (mer ⟨hne12.symm,h2E⟩),ceom h1E,hHe3] :
    (((g.Hv.erase c).erase h₁).erase h₂).card=1)
   have hh3m:h₃∈((g.Hv.erase c).erase h₁).erase h₂:=by rw [hh3eq];exact mss h₃
   have hne32:=(mep hh3m).1;have hne31:=(mep (mome hh3m)).1;have h3E:h₃∈g.Hv.erase c:=mome (mome hh3m);have h3c:(g.A h₃).card=1:=hall1 h₃ h3E
   have hHe_eq3:g.Hv.erase c={h₁,h₂,h₃}:=by
    have hsub:({h₁,h₂,h₃}:Finset (Fin 6))⊆g.Hv.erase c:=fun x hx=>by
     simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl;exact h1E;exact h2E;exact h3E
    exact (eoscl hsub (by rw [cinm (by simp [hne12,hne31.symm]),cpair hne32.symm,hHe3])).symm
   by_cases hb2:b=2
   . obtain ⟨v,hv9f⟩:=cpp hBc9_pos
     have hvB:=(mfp hv9f).1;have hd9:=(mfp hv9f).2
     by_cases hmiss2:2<=((g.Hv.erase c).filter fun h=>v∉g.A h).card
     . obtain ⟨x₁,hx1f,x₂,hx2f,hx12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>v∉g.A h).card)
       exact hP9_kill_pair hvB hd9 (mfp hx1f).1 (mfp hx2f).1 hx12
        (by rw [hall1 x₁ (mfp hx1f).1]) (by rw [hall1 x₂ (mfp hx2f).1])
        (mfp hx1f).2 (mfp hx2f).2 (Or.inl hb2)
     ·
      have hin2:2<=((g.Hv.erase c).filter fun h=>v∈g.A h).card:=by
       have:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>v∈g.A h);omega
      obtain ⟨x₁,hx1f,x₂,hx2f,hx12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>v∈g.A h).card)
      have hx1E:=(mfp hx1f).1;have hvx1:=(mfp hx1f).2;have hx2E:=(mfp hx2f).1;have hvx2:=(mfp hx2f).2;have hAx1:g.A x₁={v}:=(eoscl (ssi.mpr hvx1) (by rw [csg,hall1 x₁ hx1E])).symm;have hAx2:g.A x₂={v}:=(eoscl (ssi.mpr hvx2) (by rw [csg,hall1 x₂ hx2E])).symm
      by_cases hex9:∃ u∈(Bc.filter fun x=>g.d2 x=9).erase v,True
      . obtain ⟨u,huE,_⟩:=hex9
        have huv:=(mep huE).1;have hu9f:=mome huE
        exact hP9_kill_pair (mfp hu9f).1 (mfp hu9f).2 hx1E hx2E hx12
         (by rw [hall1 x₁ hx1E]) (by rw [hall1 x₂ hx2E])
         (fun h=>huv (ms_.mp (hAx1▸h))) (fun h=>huv (ms_.mp (hAx2▸h))) (Or.inl hb2)
      . push Not at hex9
        have hBc9_eq1:(Bc.filter fun x=>g.d2 x=9).card=1:=by
         have h0:((Bc.filter fun x=>g.d2 x=9).erase v).card=0 :=
          card_eq_zero.mpr (eefn.mpr fun u hu=>hex9 u hu)
         rw [ceom hv9f] at h0;omega
        have hP8_sub_Bc:g.P8⊆Bc:=by
         have hsub:Bc.filter (fun x=>g.d2 x=8)⊆g.P8:=fun x hx =>
          mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩
         have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
          dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
         have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
          ext x;simp only [mn_,mf_]
          exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
           fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
         have hcu:=cuod hd;rw [hu] at hcu;have heq:Bc.filter (fun x=>g.d2 x=8)=g.P8:=eoscl hsub (by omega);rw [← heq];exact fs _ _
        obtain ⟨x₃,hx3eq⟩:=ce1_.mp (by rw [ceom (mer ⟨hx12.symm,hx2E⟩),ceom hx1E,hHe3] :
         (((g.Hv.erase c).erase x₁).erase x₂).card=1)
        have hx3m:x₃∈((g.Hv.erase c).erase x₁).erase x₂:=by rw [hx3eq];exact mss x₃
        have hx3E:x₃∈g.Hv.erase c:=mome (mome hx3m)
        obtain ⟨q,hqE⟩:=cpp (by
         have h1:(g.P8 \ g.A x₃).card>=g.P8.card - (g.A x₃).card:=le_card_sdiff _ _
         have:=hall1 x₃ hx3E;omega:0 < (g.P8 \ g.A x₃).card)
        have hq8:=(mdp hqE).1;have hqnotA3:=(mdp hqE).2;have hqB:=hP8_sub_Bc hq8;have hqP:=(mfp hq8).1;have hqd8:=(mfp hq8).2;have hqA:=(mfp hqB).1;have hqb:=(mfp hqB).2
        have hqnotA1:q∉g.A x₁:=fun h=>by rw [hAx1,ms_] at h;rw [h] at hqd8;omega
        have hqnotA2:q∉g.A x₂:=fun h=>by rw [hAx2,ms_] at h;rw [h] at hqd8;omega
        have hqnotAH:∀ h∈g.Hv.erase c,q∉g.A h:=fun h hhE=>by
         by_cases h1:h=x₁;· rw [h1];exact hqnotA1
         by_cases h2:h=x₂;· rw [h2];exact hqnotA2
         have hm:h∈((g.Hv.erase c).erase x₁).erase x₂:=mer ⟨h2,mer ⟨h1,hhE⟩⟩;rw [hx3eq,ms_] at hm;rw [hm];exact hqnotA3
        have hdeg1:g.dR R q=1:=by
         have hsub:R.filter (fun x=>q∈g.A x)⊆{c}:=fun x hx=>by
          by_contra hne
          exact hqnotAH x (mer ⟨ms_.not.mp hne,hR_subH (mfp hx).1⟩) (mfp hx).2
         have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR] at hpos ⊢;omega
        have hex_notSh:∃ h∈g.Hv.erase c,q∉g.S h:=by
         by_contra hall;push Not at hall
         have hsub:g.Hv.erase c⊆univ.filter fun x=>q∈g.S x:=fun x hx=>mfr ⟨mu_ _,hall x hx⟩;have hle:=clc hsub;rw [hHe3,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
        obtain ⟨h,hhE,hqnotSh⟩:=hex_notSh
        have hadd:=g.l2h hL2 hcH (mome hhE) (mep hhE).1.symm (g.nms hqA) hqnotSh;have hsw:=g.swn hqP hqA (by omega) (hqnotAH h hhE) (by have:=(hHp h (mome hhE)).2.2.2;rw [hall1 h hhE];omega);rw [g.hcAv,hall1 h hhE] at hsw;rcases g.cac with ⟨_,h20⟩|⟨_,h20⟩<;>rw [h20] at hsw<;>omega
   ·
    have hb3:b=3:=by omega
    have hBc4:Bc.card=4:=by omega
    have hex32:∃ cL₁∈g.Lg,∃ cL₂∈g.Lg,cL₁≠cL₂/\(g.A cL₁).card=3/\(g.A cL₂).card=2:=by
     by_cases h43:(g.A 4).card=3
     . exact ⟨4,h4L,5,h5L,by decide,h43,by omega⟩
     . exact ⟨5,h5L,4,h4L,by decide,by omega,by omega⟩
    obtain ⟨cL₁,h1L,cL₂,h2L,hneL,hA1L_3,hA2L_2⟩:=hex32
    have hBc_cov2:∀ v∈Bc,v∈g.A cL₂\/v∈g.S cL₂:=fun v hvB=>by
     by_contra h;push Not at h;have:=hsw_L_Bc hvB h2L h.2 h.1;omega
    have hBcS2_ge2:2<=(Bc.filter fun v=>v∈g.S cL₂).card:=by
     have hc:Bc.card<=(Bc.filter fun v=>v∈g.A cL₂).card+(Bc.filter fun v=>v∈g.S cL₂).card :=
      (clc fun v hv=>mn_.mpr (by rcases hBc_cov2 v hv with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
     have hA:(Bc.filter fun v=>v∈g.A cL₂).card<=(g.A cL₂).card:=clc fun v hv=>(mfp hv).2;omega
    have hw2_34:g.w cL₂=3\/g.w cL₂=4:=by have:=g.hw_ge3 cL₂;have:=(mfp h2L).2;omega
    rcases hw2_34 with hw2_3|hw2_4
    ·
     have ha0:g.a cL₂=0:=by have:=g.hw_eq cL₂;omega
     have hS2_P8:Bc.filter (fun v=>v∈g.S cL₂)⊆g.P8:=fun v hv=>by
      have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
      rcases hP5.1 v hvP with h8|h9;exact mfr ⟨hvP,h8⟩;exact absurd (mfp hv).2 (g.n9a0 hvP h9 ha0)
     have hS2_eq_P8:Bc.filter (fun v=>v∈g.S cL₂)=g.P8:=eoscl hS2_P8 (by omega);have hP8_sub_Bc:g.P8⊆Bc:=hS2_eq_P8▸fs _ _
     have hBc9_A2L:∀ p∈Bc.filter (fun x=>g.d2 x=9),p∈g.A cL₂:=fun p hp9=>by
      rcases hBc_cov2 p (mfp hp9).1 with h|h;exact h
      exact absurd h (g.n9a0 (g.hAsub c (hBc_sub (mfp hp9).1)) (mfp hp9).2 ha0)
     have hBc9_eq2:(Bc.filter fun x=>g.d2 x=9).card=2:=by
      have hd:Disjoint (Bc.filter fun x=>g.d2 x=8) (Bc.filter fun x=>g.d2 x=9) :=
       dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
      have hu:(Bc.filter fun x=>g.d2 x=8)∪(Bc.filter fun x=>g.d2 x=9)=Bc:=by
       ext x;simp only [mn_,mf_]
       exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
        fun hxB=>by rcases hP5.1 x (g.hAsub c (hBc_sub hxB)) with h8|h9;exact Or.inl ⟨hxB,h8⟩;exact Or.inr ⟨hxB,h9⟩⟩
      have hP8_eq:Bc.filter (fun x=>g.d2 x=8)=g.P8:=eoscl
       (fun x hx=>mfr ⟨g.hAsub c (hBc_sub (mfp hx).1),(mfp hx).2⟩)
       (clc fun x hx=>mfr ⟨hP8_sub_Bc hx,(mfp hx).2⟩)
      have hcu:=cuod hd;rw [hu,hP8_eq] at hcu;omega
     by_cases hex_in1L:∃ p∈Bc.filter (fun x=>g.d2 x=9),p∈g.A cL₁
     . obtain ⟨p,hp9f,hpA1L⟩:=hex_in1L
       have hpB:=(mfp hp9f).1;have hpd9:=(mfp hp9f).2;have hpA:=(mfp hpB).1;have hpP:=g.hAsub c hpA;have hpA2L:=hBc9_A2L p hp9f
       have hdeg1:g.dR R p=1:=by
        have hdisj:Disjoint (R.filter fun x=>p∈g.A x) g.Lg :=
         dlp fun x h1 h2=>by have:=hR_heavy x (mfp h1).1;have:=(mfp h2).2;omega
        have hsub:(R.filter fun x=>p∈g.A x)∪g.Lg⊆univ.filter fun x=>p∈g.A x :=
         usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
          (fun x hx=>by
           have hLeq:g.Lg={cL₁,cL₂}:=(eoscl (fun y hy=>by simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>assumption) (by rw [cpair hneL,hL2])).symm
           rw [hLeq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
        have hle:=clc hsub;rw [cuod hdisj,hL2,g.hAdeg p hpP] at hle;have hpos:=g.dpma hcR hpA;dsimp only [dR,d2] at hpos hpd9 ⊢;split_ifs at hle<;>omega
       have hex_notSh:∃ h∈g.Hv.erase c,p∉g.S h:=by
        by_contra hall;push Not at hall
        have hsub:g.Hv.erase c⊆univ.filter fun x=>p∈g.S x:=fun x hx=>mfr ⟨mu_ _,hall x hx⟩;have hle:=clc hsub;rw [hHe3,g.isc p] at hle;have:=g.d439 hpP hpd9;omega
       obtain ⟨h,hhE,hpnotSh⟩:=hex_notSh
       have hpnotAh:p∉g.A h:=fun hpAh=>by
        have hne_ch:c≠h:=(mep hhE).1.symm
        have hdisj:Disjoint ({c,h}:Finset (Fin 6)) g.Lg :=
         dlp fun x h1 h2=>by
          simp only [mi_,ms_] at h1;have hwL:=(mfp h2).2
          rcases h1 with rfl|rfl
          . omega
          . have:=(hHp x (mome hhE)).2.1;omega
        have hsub:({c,h}:Finset (Fin 6))∪g.Lg⊆univ.filter fun x=>p∈g.A x :=
         usub (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
          (fun x hx=>by
           have hLeq:g.Lg={cL₁,cL₂}:=(eoscl (fun y hy=>by simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>assumption) (by rw [cpair hneL,hL2])).symm
           rw [hLeq] at hx;simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
        have hle:=clc hsub;rw [cuod hdisj,cpair hne_ch,hL2,g.hAdeg p hpP] at hle;dsimp only [d2] at hpd9;split_ifs at hle<;>omega
       exact hP9_kill_deg1 hpB hpd9 hdeg1 hhE (by rw [hall1 h hhE]) hpnotSh hpnotAh
     . push Not at hex_in1L
       have hA1L_sub:g.A cL₁⊆g.P \ Bc.filter (fun x=>g.d2 x=9):=fun x hx =>
        mdr ⟨g.hAsub cL₁ hx,fun hx9=>hex_in1L x hx9 hx⟩
       have hsubP:Bc.filter (fun x=>g.d2 x=9)⊆g.P:=fun x hx=>g.hAsub c (hBc_sub (mfp hx).1)
       have hA1L_eq:g.A cL₁=g.P \ Bc.filter (fun x=>g.d2 x=9) :=
        eoscl hA1L_sub (by rw [csos hsubP,g.hP5,hBc9_eq2];omega)
       obtain ⟨q,hq8⟩:=cpp (by omega:0 < g.P8.card)
       have hqB:=hP8_sub_Bc hq8;have hqP:=(mfp hq8).1;have hqd8:=(mfp hq8).2
       have hqA:=(mfp hqB).1;have hqb:=(mfp hqB).2;have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
       have hqA1L:q∈g.A cL₁:=hA1L_eq.symm▸mdr ⟨hqP,fun h=>by have:=(mfp h).2;omega⟩
       have hqS2L:q∈g.S cL₂:=(mfp (hS2_eq_P8.symm▸hq8)).2
       have hqnotAH:∀ h∈g.Hv.erase c,q∉g.A h:=fun h hhE hqAh=>by
        have hne_ch:c≠h:=(mep hhE).1.symm
        have hne_cL:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
        have hne_hL:h≠cL₁:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
        have hsub:({c,h,cL₁}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
         simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_cL]),cpair hne_hL,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
       have hdeg1:g.dR R q=1:=by
        have hsub:R.filter (fun x=>q∈g.A x)⊆{c}:=fun x hx=>by
         by_contra hne;exact hqnotAH x (mer ⟨ms_.not.mp hne,hR_subH (mfp hx).1⟩) (mfp hx).2
        have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR] at hpos ⊢;omega
       have hnotS_ge2:2<=((g.Hv.erase c).filter fun h=>q∉g.S h).card:=by
        have hin1:((g.Hv.erase c).filter fun h=>q∈g.S h).card<=1:=by
         have hdisj:Disjoint ((g.Hv.erase c).filter fun h=>q∈g.S h) {cL₂} :=
          dsr.mpr fun h=>by have:=(hHp cL₂ (mome (mfp h).1)).2.1;omega
         have hsub:((g.Hv.erase c).filter fun h=>q∈g.S h)∪{cL₂}⊆univ.filter fun x=>q∈g.S x :=
          usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
           (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hqS2L⟩)
         have hle:=clc hsub;rw [cuod hdisj,csg,g.isc q] at hle;have:=g.d438 hqP hqd8;omega
        have:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>q∈g.S h);omega
       obtain ⟨x₁,hx1f,x₂,hx2f,hx12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>q∉g.S h).card)
       exact hP8_kill_pair hqB hqd8 (by omega) (mfp hx1f).1 (mfp hx2f).1 hx12
        (by rw [hall1 x₁ (mfp hx1f).1]) (by rw [hall1 x₂ (mfp hx2f).1])
        (hqnotAH x₁ (mfp hx1f).1) (hqnotAH x₂ (mfp hx2f).1)
        (mfp hx1f).2 (mfp hx2f).2
    ·
     have hb0:g.b cL₂=0:=by have:=g.hw_eq cL₂;omega
     have hS2_P9:Bc.filter (fun v=>v∈g.S cL₂)⊆g.P9:=fun v hv=>by
      have hvP:=g.hAsub c (hBc_sub (mfp hv).1)
      rcases hP5.1 v hvP with h8|h9;exact absurd (mfp hv).2 (g.n8b0 hvP h8 hb0);exact mfr ⟨hvP,h9⟩
     have hnotSH_S2:∀ v∈Bc.filter (fun x=>x∈g.S cL₂),∀ h∈g.Hv.erase c,v∉g.S h :=
      fun v hvf h hhE hvSh=>by
       have hv9:=hS2_P9 hvf;have hvP:=(mfp hv9).1;have hd9:=(mfp hv9).2
       have hne:h≠cL₂:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
       have hsub:({h,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
        simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
        . exact mfr ⟨mu_ _,hvSh⟩
        . exact mfr ⟨mu_ _,(mfp hvf).2⟩
       have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
     have hex_miss2:∃ v∈Bc.filter (fun x=>x∈g.S cL₂),2<=((g.Hv.erase c).filter fun h=>v∉g.A h).card:=by
      by_contra hall;push Not at hall
      have hge2_each:∀ v∈Bc.filter (fun x=>x∈g.S cL₂),2<=((g.Hv.erase c).filter fun h=>v∈g.A h).card :=
       fun v hv=>by
        have hlt:=hall v hv;have:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>v∈g.A h);omega
      have hsum_ge4:4<=∑ v∈Bc.filter (fun x=>x∈g.S cL₂),((g.Hv.erase c).filter fun h=>v∈g.A h).card :=
       calc 4<=2*(Bc.filter fun x=>x∈g.S cL₂).card:=by omega
        _ = ∑ _v∈Bc.filter (fun x=>x∈g.S cL₂),2:=by simp [mul_comm]
        _ ≤ _:=sls_ hge2_each
      have hswap_sum:∑ v∈Bc.filter (fun x=>x∈g.S cL₂),((g.Hv.erase c).filter fun h=>v∈g.A h).card =
       ∑ h∈g.Hv.erase c,((Bc.filter fun x=>x∈g.S cL₂).filter fun v=>v∈g.A h).card:=by
       simp only [card_filter];rw [sum_comm]
      have hle3:∑ h∈g.Hv.erase c,((Bc.filter fun x=>x∈g.S cL₂).filter fun v=>v∈g.A h).card<=3 :=
       calc _<=∑ h∈g.Hv.erase c,(g.A h).card:=sls_ fun h _=>clc fun v hv=>(mfp hv).2
        _ ≤ 3:=hH_le3
      omega
     obtain ⟨v,hvf,hmiss2⟩:=hex_miss2
     obtain ⟨x₁,hx1f,x₂,hx2f,hx12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>v∉g.A h).card)
     exact hP9_kill_pair (mfp hvf).1 (mfp (hS2_P9 hvf)).2
      (mfp hx1f).1 (mfp hx2f).1 hx12
      (by rw [hall1 x₁ (mfp hx1f).1]) (by rw [hall1 x₂ (mfp hx2f).1])
      (mfp hx1f).2 (mfp hx2f).2
      (Or.inr ⟨hnotSH_S2 v hvf x₁ (mfp hx1f).1,hnotSH_S2 v hvf x₂ (mfp hx2f).1⟩)
set_option maxHeartbeats 1200000 in
private lemma l232 {R:Finset (Fin 6)} (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) (hw5_4:g.w 5=4) {c:Fin 6} (hcR:c∈R)
 (hAc3:(g.A c).card=3):False:=by
 have hR_heavy:=g.nlr hstuck;have hR_subH:R⊆g.Hv:=fun x hx=>mfr ⟨mu_ x,hR_heavy x hx⟩
 obtain ⟨hH_eq,hL_eq,hHp⟩:=g.l2p hL2
 have hcH:c∈g.Hv:=hR_subH hcR;have hP5:=g.p5f
 have hcA22:g.cA=22:=by
  rcases g.cac with ⟨h3,_⟩|⟨_,h22⟩
  . omega
  . exact h22
 have h4L:(4:Fin 6)∈g.Lg:=by rw [hL_eq];decide
 have h5L:(5:Fin 6)∈g.Lg:=by rw [hL_eq];decide
 have hw4_4:g.w 4=4:=by have:=(mfp h4L).2;have:=g.hw_sort 4 5 (by decide);omega
 have hb0_4:g.b 4=0:=by have:=g.hw_eq 4;omega
 have hb0_5:g.b 5=0:=by have:=g.hw_eq 5;omega
 have h3H:(3:Fin 6)∈g.Hv:=by rw [hH_eq];decide
 have hw3_6:g.w 3=6:=by
  have hsw:=g.sum_w;rw [Fin.sum_univ_six] at hsw;have h0:=(hHp 0 (by rw [hH_eq];decide)).2.2.1;have h1:=(hHp 1 (by rw [hH_eq];decide)).2.2.1;have h2:=(hHp 2 (by rw [hH_eq];decide)).2.2.1;have h3l:=(hHp 3 h3H).2.1;have hs01:=g.hw_sort 0 1 (by decide);have hs12:=g.hw_sort 1 2 (by decide);have hs23:=g.hw_sort 2 3 (by decide);omega
 have ha0_3:g.a 3=0:=by have:=g.hw_eq 3;have:=(hHp 3 h3H).1;dsimp only [m] at this;omega
 have hwc6:=(hHp c hcH).2.1;have hwc8:=(hHp c hcH).2.2.1
 obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
 have hb_eq2:b=2:=by
  by_contra hne;exact g.l2b0 hstuck hL2 hcR (by omega) (by omega) hb_ge
 subst hb_eq2
 have hBc_eq:(g.A c).filter (fun v=>g.av v c+1<=g.dR R v+2)=g.A c :=
  eoscl (fs _ _) (by omega)
 have hall_b2:∀ v∈g.A c,g.av v c<=g.dR R v+1:=fun v hv=>by
  have:=(mfp (hBc_eq.symm▸hv)).2;omega
 have hnotS_P8_L:∀ cL∈g.Lg,∀ v∈g.P,g.d2 v=8->v∉g.S cL:=fun cL hcLL v hvP hd8=>by
  rw [hL_eq] at hcLL;simp only [mi_,ms_] at hcLL
  rcases hcLL with rfl|rfl
  . exact g.n8b0 hvP hd8 hb0_4
  . exact g.n8b0 hvP hd8 hb0_5
 have hsw_L:∀ {v:Fin 13} {cL:Fin 6},v∈g.A c->cL∈g.Lg->v∉g.S cL->v∉g.A cL →
  3<=(g.A cL).card:=fun {v cL} hvA hcLL hvSL hvAL=>by
  have hvP:=g.hAsub c hvA;have hvb:=hall_b2 v hvA;have havL:=g.ags v cL hvSL;have hwL:=(mfp hcLL).2;have hle:=g.dln R hvP;dsimp only [need] at hle;have h89:=hP5.1 v hvP
  by_cases h3:3<=(g.A cL).card
  . exact h3
  . have hsw:=g.swn hvP hvA (by rcases h89 with h8|h9<;>omega) hvAL (by dsimp only [cap];omega)
    rw [hcA22,g.hcAv] at hsw;rcases h89 with h8|h9<;>(split_ifs at hle<;>omega)
 have hsw_L_av2:∀ {v:Fin 13} {cL:Fin 6},v∈g.A c->g.av v c<=2->cL∈g.Lg →
  v∉g.S cL->v∉g.A cL->4<=(g.A cL).card:=fun {v cL} hvA hav2 hcLL hvSL hvAL=>by
  have hvP:=g.hAsub c hvA;have havL:=g.ags v cL hvSL;have hwL:=(mfp hcLL).2;have h89:=hP5.1 v hvP
  by_cases h4:4<=(g.A cL).card
  . exact h4
  . have hsw:=g.swn hvP hvA (by rcases h89 with h8|h9<;>omega) hvAL (by dsimp only [cap];omega)
    rw [hcA22,g.hcAv] at hsw;rcases h89 with h8|h9<;>omega
 have hsw_H_le1:∀ {v:Fin 13} {h:Fin 6},v∈g.A c->h∈g.Hv.erase c →
  (g.A h).card<=1->v∉g.A h->v∉g.S h →
  (g.A h).card=1/\g.dR R v=g.need v/\v≠g.s/\v∉g.A 4/\v∉g.A 5 :=
  fun {v h} hvA hhE hhc hvnotAh hvnotSh=>by
   have hvP:=g.hAsub c hvA;have hvb:=hall_b2 v hvA;have hle:=g.dln R hvP;dsimp only [need] at hle;have hcaph:=(hHp h (mome hhE)).2.2.2;have hwh8:=(hHp h (mome hhE)).2.2.1
   have hcore:(g.A h).card=1/\g.dR R v=g.need v/\v≠g.s:=by
    rcases hP5.1 v hvP with h8|h9
    . have hvs:v≠g.s:=fun heq=>by rw [heq] at h8;omega
      rw [if_neg hvs] at hle
      have hadd:=g.l2h hL2 hcH (mome hhE) (mep hhE).1.symm
       (g.nms hvA) hvnotSh
      have hsw:=g.swn hvP hvA (by omega) hvnotAh (by omega);rw [hcA22,g.hcAv] at hsw
      refine ⟨by omega,?_,hvs⟩;dsimp only [need];rw [if_neg hvs];omega
    . have havh:=g.a2p9 hvP h9 hwh8 hvnotSh
      have hsw:=g.swn hvP hvA (by omega) hvnotAh (by omega);rw [hcA22,g.hcAv] at hsw
      have hvs:v≠g.s:=fun heq=>by rw [if_pos heq] at hle;omega
      rw [if_neg hvs] at hle
      refine ⟨by omega,?_,hvs⟩;dsimp only [need];rw [if_neg hvs];omega
   have hnotL:∀ cL∈g.Lg,v∉g.A cL:=fun cL hcLL hvAL=>by
    have hdisj:Disjoint (R.filter fun x=>v∈g.A x) {cL} :=
     dsr.mpr fun hm=>by have:=hR_heavy cL (mfp hm).1;have:=(mfp hcLL).2;omega
    have hsub:(R.filter fun x=>v∈g.A x)∪{cL}⊆univ.filter fun x=>v∈g.A x :=
     usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
      (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hvAL⟩)
    have hle_c:=clc hsub;rw [cuod hdisj,csg,g.hAdeg v hvP] at hle_c;have hdeq:=hcore.2.1;dsimp only [dR,need,d2] at hdeq;omega
   exact ⟨hcore.1,hcore.2.1,hcore.2.2,hnotL 4 h4L,hnotL 5 h5L⟩
 have hsum_split:(g.A c).card+(∑ h∈g.Hv.erase c,(g.A h).card)+(g.A 4).card+(g.A 5).card=12:=by
  have hdisj:Disjoint g.Hv g.Lg:=dlp fun x h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  have hu:g.Hv∪g.Lg=univ:=by
   ext x;simp only [mn_,Hv,Lg,mf_,mu_,ta_,iff_true];have:=g.w_ne5 x;omega
  have hs:=g.sa12;rw [← hu,sum_union hdisj,← ase_ g.Hv _ hcH,hL_eq,sum_pair (by decide)] at hs;omega
 have hHe3:(g.Hv.erase c).card=3:=by have:=g.lhc;rw [ceom hcH];omega
 have hdeg1_P9_ge3:∀ {v:Fin 13},v∈g.A c->g.d2 v=9->g.dR R v=1->v∉g.A 3 →
  c≠3/\3<=(g.A 3).card:=fun {v} hvA hd9 hdeg1 hvnotA3=>by
  have hvP:=g.hAsub c hvA;have hvb:=hall_b2 v hvA
  have hne:c≠3:=fun heq=>by
   have:=g.ags v 3 (heq▸g.nms hvA);rw [heq] at hvb;omega
  have hvnotS3:v∉g.S 3:=g.n9a0 hvP hd9 ha0_3;have hav3:=g.ags v 3 hvnotS3
  refine ⟨hne,?_⟩
  by_cases h3:3<=(g.A 3).card
  . exact h3
  . have hsw:=g.swn hvP hvA (by omega) hvnotA3 (by have:=(hHp 3 h3H).2.2.2;omega)
    rw [hcA22,g.hcAv] at hsw;omega
 have hkill_s_L:g.s∈g.A c->(g.s∈g.A 4/\g.s∈g.S 5\/g.s∈g.A 5/\g.s∈g.S 4) →
  3<=(g.A 4).card+(g.A 5).card->False:=fun hsAc hsL hL3=>by
  have hdeg1:g.dR R g.s=1:=by
   rcases hsL with ⟨hs4,_⟩|⟨hs5,_⟩
   . have hdisj:Disjoint (R.filter fun x=>g.s∈g.A x) {4} :=
      dsr.mpr fun h=>by have:=hR_heavy 4 (mfp h).1;omega
     have hsub:(R.filter fun x=>g.s∈g.A x)∪{4}⊆univ.filter fun x=>g.s∈g.A x :=
      usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
       (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hs4⟩)
     have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg g.s g.hsP,if_pos rfl] at hle;have hpos:=g.dpma hcR hsAc;dsimp only [dR,d2] at hpos hP5 ⊢;omega
   . have hdisj:Disjoint (R.filter fun x=>g.s∈g.A x) {5} :=
      dsr.mpr fun h=>by have:=hR_heavy 5 (mfp h).1;omega
     have hsub:(R.filter fun x=>g.s∈g.A x)∪{5}⊆univ.filter fun x=>g.s∈g.A x :=
      usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
       (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hs5⟩)
     have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg g.s g.hsP,if_pos rfl] at hle;have hpos:=g.dpma hcR hsAc;dsimp only [dR,d2] at hpos hP5 ⊢;omega
  have hsnotAH:∀ h∈g.Hv.erase c,g.s∉g.A h:=fun h hhE hsAh=>by
   have hne_ch:c≠h:=(mep hhE).1.symm
   rcases hsL with ⟨hs4,_⟩|⟨hs5,_⟩
   . have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
     have hne_h4:h≠4:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
     have hsub:({c,h,4}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
      simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
     have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_c4]),cpair hne_h4,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
   . have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
     have hne_h5:h≠5:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
     have hsub:({c,h,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
      simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
     have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_c5]),cpair hne_h5,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
  have hsnotSH:∀ h∈g.Hv.erase c,g.s∉g.S h:=fun h hhE hsSh=>by
   rcases hsL with ⟨_,hsS5⟩|⟨_,hsS4⟩
   . have hne:h≠5:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
     have hsub:({h,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
      simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
     have hle:=clc hsub;rw [cpair hne,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
   . have hne:h≠4:=fun heq=>by have:=(hHp h (mome hhE)).2.1;rw [heq] at this;omega
     have hsub:({h,4}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
      simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
     have hle:=clc hsub;rw [cpair hne,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
  have hne_c3:c≠3:=fun heq=>by
   have hvb:=hall_b2 g.s hsAc;have:=g.ags g.s 3 (heq▸g.nms hsAc);rw [heq] at hvb;omega
  have h3E:(3:Fin 6)∈g.Hv.erase c:=mer ⟨hne_c3.symm,h3H⟩;have hA3_ge3:3<=(g.A 3).card:=(hdeg1_P9_ge3 hsAc hP5.2.2.2.1 hdeg1 (hsnotAH 3 h3E)).2
  have hher2:((g.Hv.erase c).erase 3).card=2:=by rw [ceom h3E,hHe3]
  have hmin1:∃ h∈(g.Hv.erase c).erase 3,(g.A h).card<=1:=by
   by_contra hall;push Not at hall
   have hge4:4<=∑ h∈(g.Hv.erase c).erase 3,(g.A h).card :=
    calc 4=∑ _h∈(g.Hv.erase c).erase 3,2:=by simp [hher2]
     _ ≤ _:=sls_ fun h hh=>hall h hh
   have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) h3E;omega
  obtain ⟨h,hhE,hhc⟩:=hmin1
  exact (hsw_H_le1 hsAc (mome hhE) hhc (hsnotAH h (mome hhE)) (hsnotSH h (mome hhE))).2.2.1 rfl
 by_cases hboth_le2:(g.A 4).card<=2/\(g.A 5).card<=2
 . have hcov:∀ v∈g.A c,(v∈g.A 4\/v∈g.S 4)/\(v∈g.A 5\/v∈g.S 5):=fun v hv =>
    ⟨by by_contra h;push Not at h;have:=hsw_L hv h4L h.2 h.1;omega,
     by by_contra h;push Not at h;have:=hsw_L hv h5L h.2 h.1;omega⟩
   have hAc_P9:g.A c⊆g.P9:=fun v hv=>by
    have hvP:=g.hAsub c hv
    rcases hP5.1 v hvP with h8|h9
    . have hv4:v∈g.A 4:=by rcases (hcov v hv).1 with h|h;exact h;exact absurd h (hnotS_P8_L 4 h4L v hvP h8)
      have hv5:v∈g.A 5:=by rcases (hcov v hv).2 with h|h;exact h;exact absurd h (hnotS_P8_L 5 h5L v hvP h8)
      have hvs:v≠g.s:=fun heq=>by rw [heq] at h8;omega
      have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
      have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
      have hsub:({c,4,5}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.A x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cinm (by simp [hne_c4,hne_c5]),cpair (by decide),g.hAdeg v hvP,if_neg hvs] at hle;dsimp only [d2] at h8;omega
    . exact mfr ⟨hvP,h9⟩
   have hAc_eq_P9:g.A c=g.P9:=eoscl hAc_P9 (by omega);have hsAc:g.s∈g.A c:=hAc_eq_P9.symm▸mfr ⟨g.hsP,hP5.2.2.2.1⟩
   have hL_ge3:3<=(g.A 4).card+(g.A 5).card:=by
    have hdisj:Disjoint (g.P9.filter fun v=>v∈g.S 4) (g.P9.filter fun v=>v∈g.S 5) :=
     dlp fun v h1 h2=>by
      have hvP:=(mfp (mfp h1).1).1;have hd9:=(mfp (mfp h1).1).2
      have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
       . exact mfr ⟨mu_ _,(mfp h1).2⟩
       . exact mfr ⟨mu_ _,(mfp h2).2⟩
      have hle:=clc hsub;rw [cpair (by decide),g.isc v] at hle;have:=g.d439 hvP hd9;omega
    have hS_le3:(g.P9.filter fun v=>v∈g.S 4).card+(g.P9.filter fun v=>v∈g.S 5).card<=3:=by
     rw [← cuod hdisj];exact (clc (usub (fs _ _) (fs _ _))).trans (by omega)
    have hc4:g.P9.card<=(g.P9.filter fun v=>v∈g.A 4).card+(g.P9.filter fun v=>v∈g.S 4).card :=
     (clc fun v hv=>mn_.mpr (by rcases (hcov v (hAc_eq_P9.symm▸hv)).1 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
    have hc5:g.P9.card<=(g.P9.filter fun v=>v∈g.A 5).card+(g.P9.filter fun v=>v∈g.S 5).card :=
     (clc fun v hv=>mn_.mpr (by rcases (hcov v (hAc_eq_P9.symm▸hv)).2 with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
    have hA4:(g.P9.filter fun v=>v∈g.A 4).card<=(g.A 4).card:=clc fun v hv=>(mfp hv).2;have hA5:(g.P9.filter fun v=>v∈g.A 5).card<=(g.A 5).card:=clc fun v hv=>(mfp hv).2;omega
   have hsL:g.s∈g.A 4/\g.s∈g.S 5\/g.s∈g.A 5/\g.s∈g.S 4:=by
    rcases (hcov g.s hsAc).1 with hs4|hsS4<;>rcases (hcov g.s hsAc).2 with hs5|hsS5
    . have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
      have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
      have hsub:({c,4,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cinm (by simp [hne_c4,hne_c5]),cpair (by decide),g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
    . exact Or.inl ⟨hs4,hsS5⟩
    . exact Or.inr ⟨hs5,hsS4⟩
    . have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
       simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cpair (by decide),g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
   exact hkill_s_L hsAc hsL hL_ge3
 ·
  have hexL:∃ cL₁∈g.Lg,∃ cL₂∈g.Lg,cL₁≠cL₂/\3<=(g.A cL₁).card:=by
   by_cases h43:3<=(g.A 4).card
   . exact ⟨4,h4L,5,h5L,by decide,h43⟩
   . exact ⟨5,h5L,4,h4L,by decide,by omega⟩
  obtain ⟨cL₁,h1L,cL₂,h2L,hneL,hA1L_ge3⟩:=hexL
  have hLsum_eq:(g.A cL₁).card+(g.A cL₂).card=(g.A 4).card+(g.A 5).card:=by
   rw [hL_eq] at h1L h2L;simp only [mi_,ms_] at h1L h2L
   rcases h1L with rfl|rfl<;>rcases h2L with rfl|rfl<;>omega
  by_cases hA2L_0:(g.A cL₂).card=0
  . have hAc_S2:∀ v∈g.A c,v∈g.S cL₂:=fun v hv=>by
     by_contra hvS;have hvnot:v∉g.A cL₂:=fun h=>by have:=cpr_ ⟨v,h⟩;omega
     have:=hsw_L hv h2L hvS hvnot;omega
    have hAc_P9:g.A c⊆g.P9:=fun v hv=>by
     have hvP:=g.hAsub c hv
     rcases hP5.1 v hvP with h8|h9
     . exact absurd (hAc_S2 v hv) (hnotS_P8_L cL₂ h2L v hvP h8)
     . exact mfr ⟨hvP,h9⟩
    have hAc_eq_P9:g.A c=g.P9:=eoscl hAc_P9 (by omega);have hsAc:g.s∈g.A c:=hAc_eq_P9.symm▸mfr ⟨g.hsP,hP5.2.2.2.1⟩
    by_cases hsA1L:g.s∈g.A cL₁
    . have hsL:g.s∈g.A 4/\g.s∈g.S 5\/g.s∈g.A 5/\g.s∈g.S 4:=by
       rw [hL_eq] at h1L h2L;simp only [mi_,ms_] at h1L h2L
       rcases h1L with rfl|rfl<;>rcases h2L with rfl|rfl
       . exact absurd rfl hneL
       . exact Or.inl ⟨hsA1L,hAc_S2 g.s hsAc⟩
       . exact Or.inr ⟨hsA1L,hAc_S2 g.s hsAc⟩
       . exact absurd rfl hneL
      exact hkill_s_L hsAc hsL (by omega)
    . have hsnotS1L:g.s∉g.S cL₁:=fun hsS1=>by
       have hsub:({cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
        simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
        . exact mfr ⟨mu_ _,hsS1⟩
        . exact mfr ⟨mu_ _,hAc_S2 g.s hsAc⟩
       have hle:=clc hsub;rw [cpair hneL,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
      have hvb:=hall_b2 g.s hsAc;have hle_s:=g.dln R g.hsP;dsimp only [need] at hle_s;rw [if_pos rfl] at hle_s;have havs1:=g.ags g.s cL₁ hsnotS1L;have hw1L:=(mfp h1L).2
      have hA1L_ge4:4<=(g.A cL₁).card:=by
       by_cases h4:4<=(g.A cL₁).card;exact h4
       have hsw:=g.swn g.hsP hsAc (by omega) hsA1L (by dsimp only [cap];omega);rw [hcA22,g.hcAv] at hsw;omega
      have hA1L_eq:g.A cL₁=g.P.erase g.s:=eoscl
       (fun x hx=>mer ⟨by intro h;subst h;exact hsA1L hx,g.hAsub cL₁ hx⟩)
       (by rw [ceom g.hsP,g.hP5];omega)
      have hH_ex1:∃ h₀∈g.Hv.erase c,(g.A h₀).card<=1:=by
       by_contra hall;push Not at hall
       have hge6:6<=∑ h∈g.Hv.erase c,(g.A h).card :=
        calc 6=∑ _h∈g.Hv.erase c,2:=by simp [hHe3]
         _ ≤ _:=sls_ fun h hh=>hall h hh
       omega
      obtain ⟨h₀,hh0E,h0c⟩:=hH_ex1
      obtain ⟨p,hpE⟩:=cpp (by
       have h1:(g.P9.erase g.s \ g.A h₀).card>=(g.P9.erase g.s).card - (g.A h₀).card:=le_card_sdiff _ _;have h93:g.P9.card=3:=hP5.2.1
       rw [ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),h93] at h1;omega:0 < (g.P9.erase g.s \ g.A h₀).card)
      have hp9E:=(mdp hpE).1;have hpnot0:=(mdp hpE).2;have hps:=(mep hp9E).1;have hp9:=mome hp9E;have hpP:=(mfp hp9).1;have hpd9:=(mfp hp9).2;have hpAc:p∈g.A c:=hAc_eq_P9.symm▸hp9
      have hpnotS0:p∉g.S h₀:=fun hpS0=>by
       have hne:h₀≠cL₂:=fun heq=>by have:=(hHp h₀ (mome hh0E)).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
       have hsub:({h₀,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>p∈g.S x:=fun x hx=>by
        simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
        . exact mfr ⟨mu_ _,hpS0⟩
        . exact mfr ⟨mu_ _,hAc_S2 p hpAc⟩
       have hle:=clc hsub;rw [cpair hne,g.isc p] at hle;have:=g.d439 hpP hpd9;omega
      have hres:=hsw_H_le1 hpAc hh0E h0c hpnot0 hpnotS0;have hpA1L:p∈g.A cL₁:=hA1L_eq.symm▸mer ⟨hps,hpP⟩;rw [hL_eq] at h1L;simp only [mi_,ms_] at h1L
      rcases h1L with rfl|rfl;exact hres.2.2.2.1 hpA1L;exact hres.2.2.2.2 hpA1L
  . by_cases hA2L_le2:(g.A cL₂).card<=2
    . have hcov2:∀ v∈g.A c,v∈g.A cL₂\/v∈g.S cL₂:=fun v hv=>by
       by_contra h;push Not at h;have:=hsw_L hv h2L h.2 h.1;omega
      have hP8_in_A2L:∀ q∈g.A c,g.d2 q=8->q∈g.A cL₂:=fun q hqA hd8=>by
       rcases hcov2 q hqA with h|h;exact h;exact absurd h (hnotS_P8_L cL₂ h2L q (g.hAsub c hqA) hd8)
      by_cases hexP8:∃ q∈g.A c,g.d2 q=8
      . obtain ⟨q,hqA,hqd8⟩:=hexP8
        have hqP:=g.hAsub c hqA;have hqA2L:=hP8_in_A2L q hqA hqd8
        have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
        have hdeg_q1:g.dR R q=1:=by
         have hdisj:Disjoint (R.filter fun x=>q∈g.A x) {cL₂} :=
          dsr.mpr fun h=>by have:=hR_heavy cL₂ (mfp h).1;have:=(mfp h2L).2;omega
         have hsub:(R.filter fun x=>q∈g.A x)∪{cL₂}⊆univ.filter fun x=>q∈g.A x :=
          usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
           (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hqA2L⟩)
         have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q hqP,if_neg hqs] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR,d2] at hpos hqd8 ⊢;omega
        have hqnotA1L:q∉g.A cL₁:=fun hqA1L=>by
         have hne_c1:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
         have hne_c2:c≠cL₂:=fun heq=>by have:=(mfp h2L).2;rw [← heq] at this;omega
         have hsub:({c,cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>q∈g.A x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cinm (by simp [hne_c1,hne_c2]),cpair hneL,g.hAdeg q hqP,if_neg hqs] at hle;dsimp only [d2] at hqd8;omega
        have hA1L_ge4:4<=(g.A cL₁).card :=
         hsw_L_av2 hqA (by have:=hall_b2 q hqA;omega) h1L (hnotS_P8_L cL₁ h1L q hqP hqd8) hqnotA1L
        have hA1L_eq:g.A cL₁=g.P.erase q:=eoscl
         (fun x hx=>mer ⟨by intro h;subst h;exact hqnotA1L hx,g.hAsub cL₁ hx⟩)
         (by rw [ceom hqP,g.hP5];omega)
        have hAcS2_ge:3 - (g.A cL₂).card<=((g.A c).filter fun v=>v∈g.S cL₂).card:=by
         have hc:(g.A c).card<=((g.A c).filter fun v=>v∈g.A cL₂).card+((g.A c).filter fun v=>v∈g.S cL₂).card :=
          (clc fun v hv=>mn_.mpr (by rcases hcov2 v hv with h|h;exact Or.inl (mfr ⟨hv,h⟩);exact Or.inr (mfr ⟨hv,h⟩))).trans (cule _ _)
         have hA:((g.A c).filter fun v=>v∈g.A cL₂).card<=(g.A cL₂).card:=clc fun v hv=>(mfp hv).2;omega
        have hS2_P9:∀ v∈(g.A c).filter (fun x=>x∈g.S cL₂),g.d2 v=9:=fun v hv=>by
         have hvP:=g.hAsub c (mfp hv).1
         rcases hP5.1 v hvP with h8|h9;exact absurd (mfp hv).2 (hnotS_P8_L cL₂ h2L v hvP h8);exact h9
        have hS2_notSH:∀ v∈(g.A c).filter (fun x=>x∈g.S cL₂),∀ h∈g.Hv.erase c,v∉g.S h :=
         fun v hv h hhE hvSh=>by
          have hvP:=g.hAsub c (mfp hv).1;have hd9:=hS2_P9 v hv
          have hne:h≠cL₂:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
          have hsub:({h,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.S x:=fun x hx=>by
           simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
           . exact mfr ⟨mu_ _,hvSh⟩
           . exact mfr ⟨mu_ _,(mfp hv).2⟩
          have hle:=clc hsub;rw [cpair hne,g.isc v] at hle;have:=g.d439 hvP hd9;omega
        have hkill_v_h:∀ v∈(g.A c).filter (fun x=>x∈g.S cL₂),∀ h∈g.Hv.erase c,
         (g.A h).card<=1->v∉g.A h->False:=fun v hv h hhE hhc hvnotAh=>by
         have hres:=hsw_H_le1 (mfp hv).1 hhE hhc hvnotAh (hS2_notSH v hv h hhE)
         have hvA1L:v∈g.A cL₁:=hA1L_eq.symm▸mer ⟨fun heq=>by have:=hS2_P9 v hv;rw [heq] at this;omega,g.hAsub c (mfp hv).1⟩
         rw [hL_eq] at h1L;simp only [mi_,ms_] at h1L
         rcases h1L with rfl|rfl;exact hres.2.2.2.1 hvA1L;exact hres.2.2.2.2 hvA1L
        by_cases h2_1:(g.A cL₂).card=1
        . have hH_ex1:∃ h₀∈g.Hv.erase c,(g.A h₀).card<=1:=by
           by_contra hall;push Not at hall
           have hge6:6<=∑ h∈g.Hv.erase c,(g.A h).card :=
            calc 6=∑ _h∈g.Hv.erase c,2:=by simp [hHe3]
             _ ≤ _:=sls_ fun h hh=>hall h hh
           omega
          obtain ⟨h₀,hh0E,h0c⟩:=hH_ex1
          obtain ⟨v,hvE⟩:=cpp (by
           have h1:(((g.A c).filter fun x=>x∈g.S cL₂) \ g.A h₀).card ≥
            ((g.A c).filter fun x=>x∈g.S cL₂).card - (g.A h₀).card:=le_card_sdiff _ _
           omega:0 < (((g.A c).filter fun x=>x∈g.S cL₂) \ g.A h₀).card)
          exact hkill_v_h v (mdp hvE).1 h₀ hh0E h0c (mdp hvE).2
        ·
         obtain ⟨v,hvf⟩:=cpp (by omega:0 < ((g.A c).filter fun x=>x∈g.S cL₂).card)
         have h2le:2<=((g.Hv.erase c).filter fun h=>(g.A h).card<=1).card:=by
          by_contra hlt
          have hcf:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>(g.A h).card<=1);have hsp:=sum_filter_add_sum_filter_not (g.Hv.erase c) (fun h=>(g.A h).card<=1) (fun h=>(g.A h).card)
          have h2:2*((g.Hv.erase c).filter fun h=>¬ (g.A h).card<=1).card ≤
           ∑ h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card<=1,(g.A h).card :=
           calc _=∑ _h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card<=1,2:=by simp [mul_comm]
            _ ≤ _:=sls_ fun h hh=>by have:=(mfp hh).2;omega
          omega
         obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>(g.A h).card<=1).card)
         have hvA1L:v∈g.A cL₁:=hA1L_eq.symm▸mer ⟨fun heq=>by have:=hS2_P9 v hvf;rw [heq] at this;omega,g.hAsub c (mfp hvf).1⟩
         by_cases hv1:v∈g.A h₁
         . by_cases hv2:v∈g.A h₂
           ·
            have hne_c1:c≠h₁:=(mep (mfp hh1f).1).1.symm;have hne_c2:c≠h₂:=(mep (mfp hh2f).1).1.symm
            have hne_cL:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
            have hne_1L:h₁≠cL₁:=fun heq=>by have:=(hHp h₁ (mome (mfp hh1f).1)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
            have hne_2L:h₂≠cL₁:=fun heq=>by have:=(hHp h₂ (mome (mfp hh2f).1)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
            have hsub:({c,h₁,h₂,cL₁}:Finset (Fin 6))⊆univ.filter fun x=>v∈g.A x:=fun x hx=>by
             simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl|rfl
             . exact mfr ⟨mu_ _,(mfp hvf).1⟩
             . exact mfr ⟨mu_ _,hv1⟩
             . exact mfr ⟨mu_ _,hv2⟩
             . exact mfr ⟨mu_ _,hvA1L⟩
            have hle:=clc hsub
            rw [cinm (by simp [hne_c1,hne_c2,hne_cL]),cinm (by simp [hh12,hne_1L]),
             cpair hne_2L,g.hAdeg v (g.hAsub c (mfp hvf).1)] at hle
            have hd9:=hS2_P9 v hvf;dsimp only [d2] at hd9;split_ifs at hle<;>omega
           . exact hkill_v_h v hvf h₂ (mfp hh2f).1 (mfp hh2f).2 hv2
         . exact hkill_v_h v hvf h₁ (mfp hh1f).1 (mfp hh1f).2 hv1
      ·
       push Not at hexP8
       have hAc_eq_P9:g.A c=g.P9:=eoscl
        (fun v hv=>by rcases hP5.1 v (g.hAsub c hv) with h8|h9;exact absurd h8 (hexP8 v hv);exact mfr ⟨g.hAsub c hv,h9⟩) (by omega)
       have hsAc:g.s∈g.A c:=hAc_eq_P9.symm▸mfr ⟨g.hsP,hP5.2.2.2.1⟩
       rcases hcov2 g.s hsAc with hsA2L|hsS2L
       ·
        have hdeg_s1:g.dR R g.s=1:=by
         have hdisj:Disjoint (R.filter fun x=>g.s∈g.A x) {cL₂} :=
          dsr.mpr fun h=>by have:=hR_heavy cL₂ (mfp h).1;have:=(mfp h2L).2;omega
         have hsub:(R.filter fun x=>g.s∈g.A x)∪{cL₂}⊆univ.filter fun x=>g.s∈g.A x :=
          usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
           (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hsA2L⟩)
         have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg g.s g.hsP,if_pos rfl] at hle;have hpos:=g.dpma hcR hsAc;dsimp only [dR,d2] at hpos hP5 ⊢;omega
        have hsnotAH:∀ h∈g.Hv.erase c,g.s∉g.A h:=fun h hhE hsAh=>by
         have hne_ch:c≠h:=(mep hhE).1.symm
         have hne_cL:c≠cL₂:=fun heq=>by have:=(mfp h2L).2;rw [← heq] at this;omega
         have hne_hL:h≠cL₂:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
         have hsub:({c,h,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cinm (by simp [hne_ch,hne_cL]),cpair hne_hL,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
        have hne_c3:c≠3:=fun heq=>by
         have hvb:=hall_b2 g.s hsAc;have:=g.ags g.s 3 (heq▸g.nms hsAc);rw [heq] at hvb;omega
        have h3E:(3:Fin 6)∈g.Hv.erase c:=mer ⟨hne_c3.symm,h3H⟩;have hA3_ge3:3<=(g.A 3).card:=(hdeg1_P9_ge3 hsAc hP5.2.2.2.1 hdeg_s1 (hsnotAH 3 h3E)).2
        have hher2:((g.Hv.erase c).erase 3).card=2:=by rw [ceom h3E,hHe3]
        obtain ⟨h₁,hh1E,h₂,hh2E,hne12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).erase 3).card)
        have hpair12:(g.Hv.erase c).erase 3={h₁,h₂} :=
         (eoscl (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>assumption)
          (by rw [cpair hne12,hher2])).symm
        have hsum12:(g.A h₁).card+(g.A h₂).card<=2:=by
         have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) h3E;rw [hpair12,sum_pair hne12] at hadd;omega
        have hboth1:(g.A h₁).card<=1/\(g.A h₂).card<=1:=by
         by_contra hnot
         have hex0:(g.A h₁).card=0\/(g.A h₂).card=0:=by omega
         have hsnotA1L:g.s∉g.A cL₁:=fun hsA1L=>by
          have hne_c1:c≠cL₁:=fun heq=>by have:=(mfp h1L).2;rw [← heq] at this;omega
          have hne_c2:c≠cL₂:=fun heq=>by have:=(mfp h2L).2;rw [← heq] at this;omega
          have hsub:({c,cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
           simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
          have hle:=clc hsub;rw [cinm (by simp [hne_c1,hne_c2]),cpair hneL,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
         have hkill0:∀ h∈({h₁,h₂}:Finset (Fin 6)),(g.A h).card=0->False:=fun h hm h0h=>by
          have hhE:h∈g.Hv.erase c:=by simp only [mi_,ms_] at hm;rcases hm with rfl|rfl;exact mome hh1E;exact mome hh2E
          by_cases hsSh:g.s∈g.S h
          . have hsnotS1L:g.s∉g.S cL₁:=fun hsS1=>by
             have hne:h≠cL₁:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp h1L).2;rw [heq] at *;omega
             have hsub:({h,cL₁}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
              simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
             have hle:=clc hsub;rw [cpair hne,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
            have h4:=hsw_L_av2 hsAc (by have:=hall_b2 g.s hsAc;omega) h1L hsnotS1L hsnotA1L;have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) h3E;rw [hpair12,sum_pair hne12] at hadd;omega
          . exact (hsw_H_le1 hsAc hhE (by omega) (hsnotAH h hhE) hsSh).2.2.1 rfl
         rcases hex0 with h10|h20
         . exact hkill0 h₁ (by simp) h10
         . exact hkill0 h₂ (by simp) h20
        have hex_notS:g.s∉g.S h₁\/g.s∉g.S h₂:=by
         by_contra hboth;push Not at hboth
         have hsub:({h₁,h₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl
          . exact mfr ⟨mu_ _,hboth.1⟩
          . exact mfr ⟨mu_ _,hboth.2⟩
         have hle:=clc hsub;rw [cpair hne12,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
        rcases hex_notS with hs1|hs2
        . exact (hsw_H_le1 hsAc (mome hh1E) hboth1.1 (hsnotAH h₁ (mome hh1E)) hs1).2.2.1 rfl
        . exact (hsw_H_le1 hsAc (mome hh2E) hboth1.2 (hsnotAH h₂ (mome hh2E)) hs2).2.2.1 rfl
       ·
        have hsnotSH:∀ h∈g.Hv.erase c,g.s∉g.S h:=fun h hhE hsSh=>by
         have hne:h≠cL₂:=fun heq=>by have:=(hHp h (mome hhE)).2.1;have:=(mfp h2L).2;rw [heq] at *;omega
         have hsub:({h,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
          simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
         have hle:=clc hsub;rw [cpair hne,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
        by_cases hsA1L:g.s∈g.A cL₁
        . have hsL:g.s∈g.A 4/\g.s∈g.S 5\/g.s∈g.A 5/\g.s∈g.S 4:=by
           rw [hL_eq] at h1L h2L;simp only [mi_,ms_] at h1L h2L
           rcases h1L with rfl|rfl<;>rcases h2L with rfl|rfl
           . exact absurd rfl hneL
           . exact Or.inl ⟨hsA1L,hsS2L⟩
           . exact Or.inr ⟨hsA1L,hsS2L⟩
           . exact absurd rfl hneL
          exact hkill_s_L hsAc hsL (by omega)
        ·
         have hsnotS1L:g.s∉g.S cL₁:=fun hsS1=>by
          have hsub:({cL₁,cL₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.S x:=fun x hx=>by
           simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
          have hle:=clc hsub;rw [cpair hneL,g.isc g.s] at hle;have:=g.d439 g.hsP hP5.2.2.2.1;omega
         have hvb:=hall_b2 g.s hsAc;have hle_s:=g.dln R g.hsP;dsimp only [need] at hle_s;rw [if_pos rfl] at hle_s;have havs1:=g.ags g.s cL₁ hsnotS1L;have hw1L:=(mfp h1L).2
         have hA1L_ge4:4<=(g.A cL₁).card:=by
          by_cases h4:4<=(g.A cL₁).card;exact h4
          have hsw:=g.swn g.hsP hsAc (by omega) hsA1L (by dsimp only [cap];omega);rw [hcA22,g.hcAv] at hsw;omega
         have hex_h_le1_miss:∃ h∈g.Hv.erase c,(g.A h).card<=1/\g.s∉g.A h:=by
          by_cases hex0:∃ h₀∈g.Hv.erase c,(g.A h₀).card=0
          . obtain ⟨h₀,hh0E,h0c⟩:=hex0
            exact ⟨h₀,hh0E,by omega,fun h=>by have:=cpr_ ⟨g.s,h⟩;omega⟩
          . push Not at hex0
            have h2le:2<=((g.Hv.erase c).filter fun h=>(g.A h).card<=1).card:=by
             by_contra hlt
             have hcf:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>(g.A h).card<=1);have hsp:=sum_filter_add_sum_filter_not (g.Hv.erase c) (fun h=>(g.A h).card<=1) (fun h=>(g.A h).card)
             have h1:((g.Hv.erase c).filter fun h=>(g.A h).card<=1).card ≤
              ∑ h∈(g.Hv.erase c).filter fun h=>(g.A h).card<=1,(g.A h).card :=
              calc _=∑ _h∈(g.Hv.erase c).filter fun h=>(g.A h).card<=1,1:=by simp
               _ ≤ _:=sls_ fun h hh=>Nat.pos_of_ne_zero (hex0 h (mfp hh).1)
             have h2:2*((g.Hv.erase c).filter fun h=>¬ (g.A h).card<=1).card ≤
              ∑ h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card<=1,(g.A h).card :=
              calc _=∑ _h∈(g.Hv.erase c).filter fun h=>¬ (g.A h).card<=1,2:=by simp [mul_comm]
               _ ≤ _:=sls_ fun h hh=>by have:=(mfp hh).2;omega
             omega
            obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>(g.A h).card<=1).card)
            by_cases hs1:g.s∈g.A h₁
            . have hsnot2:g.s∉g.A h₂:=fun hs2=>by
               have hne_c1:c≠h₁:=(mep (mfp hh1f).1).1.symm;have hne_c2:c≠h₂:=(mep (mfp hh2f).1).1.symm
               have hsub:({c,h₁,h₂}:Finset (Fin 6))⊆univ.filter fun x=>g.s∈g.A x:=fun x hx=>by
                simp only [mi_,ms_] at hx;rcases hx with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
               have hle:=clc hsub;rw [cinm (by simp [hne_c1,hne_c2]),cpair hh12,g.hAdeg g.s g.hsP,if_pos rfl] at hle;dsimp only [d2] at hP5;omega
              exact ⟨h₂,(mfp hh2f).1,(mfp hh2f).2,hsnot2⟩
            . exact ⟨h₁,(mfp hh1f).1,(mfp hh1f).2,hs1⟩
         obtain ⟨h,hhE,hhc,hsnotAh⟩:=hex_h_le1_miss
         exact (hsw_H_le1 hsAc hhE hhc hsnotAh (hsnotSH h hhE)).2.2.1 rfl
    ·
     have hA2L_ge3:3<=(g.A cL₂).card:=by omega
     have hH_le3:∑ h∈g.Hv.erase c,(g.A h).card<=3:=by omega
     have hAc9_pos:1<=((g.A c).filter fun v=>g.d2 v=9).card:=by
      have hP8:((g.A c).filter fun v=>g.d2 v=8).card<=2 :=
       (clc (t:=g.P8) fun v hv=>mfr ⟨g.hAsub c (mfp hv).1,(mfp hv).2⟩).trans (by omega)
      have hd:Disjoint ((g.A c).filter fun v=>g.d2 v=8) ((g.A c).filter fun v=>g.d2 v=9) :=
       dlp fun v h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
      have hu:((g.A c).filter fun v=>g.d2 v=8)∪((g.A c).filter fun v=>g.d2 v=9)=g.A c:=by
       ext v;simp only [mn_,mf_]
       exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
        fun hv=>by rcases hP5.1 v (g.hAsub c hv) with h8|h9;exact Or.inl ⟨hv,h8⟩;exact Or.inr ⟨hv,h9⟩⟩
      have:=cuod hd;rw [hu] at this;omega
     by_cases hex0:∃ h₀∈g.Hv.erase c,(g.A h₀).card=0
     . obtain ⟨h₀,hh0E,h0c⟩:=hex0
       have hnotA0:∀ v,v∉g.A h₀:=fun v hv=>by have:=cpr_ ⟨v,hv⟩;omega
       have hAc_S0:∀ v∈g.A c,v∈g.S h₀:=fun v hv=>by
        by_contra hvnotS0;have:=(hsw_H_le1 hv hh0E (by omega) (hnotA0 v) hvnotS0).1;omega
       obtain ⟨v,hv9f⟩:=cpp hAc9_pos
       have hvA:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvP:=g.hAsub c hvA
       have hvnotS_oth:∀ x:Fin 6,x≠h₀->v∉g.S x:=fun x hne hvSx=>by
        have hsub:({h₀,x}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.S y:=fun y hy=>by
         simp only [mi_,ms_] at hy;rcases hy with rfl|rfl
         . exact mfr ⟨mu_ _,hAc_S0 v hvA⟩
         . exact mfr ⟨mu_ _,hvSx⟩
        have hle:=clc hsub;rw [cpair hne.symm,g.isc v] at hle;have:=g.d439 hvP hd9;omega
       have hher2:((g.Hv.erase c).erase h₀).card=2:=by rw [ceom hh0E,hHe3]
       obtain ⟨x₁,hx1,x₂,hx2,hx12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).erase h₀).card)
       have hpair_eq:(g.Hv.erase c).erase h₀={x₁,x₂} :=
        (eoscl (fun x hx=>by simp only [mi_,ms_] at hx;rcases hx with rfl|rfl<;>assumption)
         (by rw [cpair hx12,hher2])).symm
       have hsum12:(g.A x₁).card+(g.A x₂).card<=3:=by
        have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hh0E;rw [hpair_eq,sum_pair hx12] at hadd;omega
       have hord:∃ h₁∈(g.Hv.erase c).erase h₀,∃ h₂∈(g.Hv.erase c).erase h₀,
        h₁≠h₂/\(g.Hv.erase c).erase h₀={h₁,h₂}/\(g.A h₁).card<=1/\(g.A h₁).card+(g.A h₂).card<=3:=by
        by_cases hle:(g.A x₁).card<=1
        . exact ⟨x₁,hx1,x₂,hx2,hx12,hpair_eq,hle,hsum12⟩
        . exact ⟨x₂,hx2,x₁,hx1,hx12.symm,by rw [hpair_eq,pair_comm],by omega,by omega⟩
       obtain ⟨h₁,hh1E,h₂,hh2E,hne12,hpair12,h1c,hsum12_le3⟩:=hord
       have h1E:h₁∈g.Hv.erase c:=mome hh1E;have h2E:h₂∈g.Hv.erase c:=mome hh2E
       have hP9_not1:∀ w∈g.A c,g.d2 w=9->w∉g.A h₁->w∉g.A 4/\w∉g.A 5:=fun w hwA hwd9 hwnot1=>by
        have hwnotS1:w∉g.S h₁:=fun hwS1=>by
         have hsub:({h₀,h₁}:Finset (Fin 6))⊆univ.filter fun y=>w∈g.S y:=fun y hy=>by
          simp only [mi_,ms_] at hy;rcases hy with rfl|rfl
          . exact mfr ⟨mu_ _,hAc_S0 w hwA⟩
          . exact mfr ⟨mu_ _,hwS1⟩
         have hle:=clc hsub;rw [cpair (mep hh1E).1.symm,g.isc w] at hle;have:=g.d439 (g.hAsub c hwA) hwd9;omega
        have hres:=hsw_H_le1 hwA h1E h1c hwnot1 hwnotS1;exact ⟨hres.2.2.2.1,hres.2.2.2.2⟩
       have hno_inter45:∀ x∈g.A c,¬ (x∈g.A 4/\x∈g.A 5):=fun x hxA ⟨hx4,hx5⟩=>by
        have hxP:=g.hAsub c hxA
        rcases hP5.1 x hxP with h8|h9
        . have hxs:x≠g.s:=fun h=>by rw [h] at h8;omega
          have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
          have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
          have hsub:({c,4,5}:Finset (Fin 6))⊆univ.filter fun y=>x∈g.A y:=fun y hy=>by
           simp only [mi_,ms_] at hy;rcases hy with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
          have hle:=clc hsub;rw [cinm (by simp [hne_c4,hne_c5]),cpair (by decide),g.hAdeg x hxP,if_neg hxs] at hle;dsimp only [d2] at h8;omega
        . have hxnot1:x∉g.A h₁:=fun hx1=>by
           have hne_c1:c≠h₁:=(mep h1E).1.symm
           have hne_c4:c≠4:=fun heq=>by rw [heq] at hwc6;omega
           have hne_c5:c≠5:=fun heq=>by rw [heq] at hwc6;omega
           have hne_14:h₁≠4:=fun heq=>by have:=(hHp h₁ (mome h1E)).2.1;rw [heq] at this;omega
           have hne_15:h₁≠5:=fun heq=>by have:=(hHp h₁ (mome h1E)).2.1;rw [heq] at this;omega
           have hsub:({c,h₁,4,5}:Finset (Fin 6))⊆univ.filter fun y=>x∈g.A y:=fun y hy=>by
            simp only [mi_,ms_] at hy;rcases hy with rfl|rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
           have hle:=clc hsub
           rw [cinm (by simp [hne_c1,hne_c4,hne_c5]),cinm (by simp [hne_14,hne_15]),
            cpair (by decide),g.hAdeg x hxP] at hle
           dsimp only [d2] at h9;split_ifs at hle<;>omega
          exact (hP9_not1 x hxA h9 hxnot1).1 hx4
       have h45_inter_sub:g.A 4∩g.A 5⊆g.P \ g.A c:=fun x hx =>
        mdr ⟨g.hAsub 4 (mtp hx).1,fun hxA=>hno_inter45 x hxA (mtp hx)⟩
       have h45_inter_le2:(g.A 4∩g.A 5).card<=2 :=
        (clc h45_inter_sub).trans (by rw [csos (g.hAsub c),g.hP5,hAc3])
       have h45_union_le5:(g.A 4∪g.A 5).card<=5 :=
        (clc (usub (g.hAsub 4) (g.hAsub 5))).trans (by rw [g.hP5])
       have h45_iu:=card_union_add_card_inter (g.A 4) (g.A 5)
       have hP8_L_forces4:∀ q∈g.A c,g.d2 q=8->(q∈g.A 4\/q∈g.A 5)->4<=(g.A 4).card\/4<=(g.A 5).card :=
        fun q hqA hqd8 hqL=>by
         have hqP:=g.hAsub c hqA;have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
         rcases hqL with hq4|hq5
         . have hdeg1:g.dR R q=1:=by
            have hdisj:Disjoint (R.filter fun x=>q∈g.A x) {4} :=
             dsr.mpr fun h=>by have:=hR_heavy 4 (mfp h).1;omega
            have hsub:(R.filter fun x=>q∈g.A x)∪{4}⊆univ.filter fun x=>q∈g.A x :=
             usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
              (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hq4⟩)
            have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q hqP,if_neg hqs] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR,d2] at hpos hqd8 ⊢;omega
           have hqnot5:q∉g.A 5:=fun hq5=>hno_inter45 q hqA ⟨hq4,hq5⟩;exact Or.inr (hsw_L_av2 hqA (by have:=hall_b2 q hqA;omega) h5L (hnotS_P8_L 5 h5L q hqP hqd8) hqnot5)
         . have hdeg1:g.dR R q=1:=by
            have hdisj:Disjoint (R.filter fun x=>q∈g.A x) {5} :=
             dsr.mpr fun h=>by have:=hR_heavy 5 (mfp h).1;omega
            have hsub:(R.filter fun x=>q∈g.A x)∪{5}⊆univ.filter fun x=>q∈g.A x :=
             usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
              (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hq5⟩)
            have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q hqP,if_neg hqs] at hle;have hpos:=g.dpma hcR hqA;dsimp only [dR,d2] at hpos hqd8 ⊢;omega
           have hqnot4:q∉g.A 4:=fun hq4=>hno_inter45 q hqA ⟨hq4,hq5⟩;exact Or.inl (hsw_L_av2 hqA (by have:=hall_b2 q hqA;omega) h4L (hnotS_P8_L 4 h4L q hqP hqd8) hqnot4)
       have h45_ge3:3<=(g.A 4).card/\3<=(g.A 5).card:=by
        rw [hL_eq] at h1L h2L;simp only [mi_,ms_] at h1L h2L
        rcases h1L with rfl|rfl<;>rcases h2L with rfl|rfl<;>omega
       have hnot_4:¬ (4<=(g.A 4).card\/4<=(g.A 5).card):=fun hbig4=>by
        have hL_ge7:7<=(g.A 4).card+(g.A 5).card:=by omega
        have hU_eq_P:g.A 4∪g.A 5=g.P:=eoscl (usub (g.hAsub 4) (g.hAsub 5)) (by rw [g.hP5];omega)
        have hAc9_in1:(g.A c).filter (fun x=>g.d2 x=9)⊆g.A h₁:=fun x hx=>by
         by_contra hxnot1
         have hnot45:=hP9_not1 x (mfp hx).1 (mfp hx).2 hxnot1;have hxU:x∈g.A 4∪g.A 5:=hU_eq_P.symm▸g.hAsub c (mfp hx).1
         rcases mn_.mp hxU with h4|h5;exact hnot45.1 h4;exact hnot45.2 h5
        have hAc9_eq1:((g.A c).filter fun x=>g.d2 x=9).card=1:=by
         have:=(clc hAc9_in1).trans h1c;omega
        have hP8_sub_Ac:g.P8⊆g.A c:=by
         have hsub:(g.A c).filter (fun x=>g.d2 x=8)⊆g.P8:=fun x hx =>
          mfr ⟨g.hAsub c (mfp hx).1,(mfp hx).2⟩
         have hd:Disjoint ((g.A c).filter fun x=>g.d2 x=8) ((g.A c).filter fun x=>g.d2 x=9) :=
          dlp fun x h1 h2=>by have:=(mfp h1).2;have:=(mfp h2).2;omega
         have hu:((g.A c).filter fun x=>g.d2 x=8)∪((g.A c).filter fun x=>g.d2 x=9)=g.A c:=by
          ext x;simp only [mn_,mf_]
          exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
           fun hx=>by rcases hP5.1 x (g.hAsub c hx) with h8|h9;exact Or.inl ⟨hx,h8⟩;exact Or.inr ⟨hx,h9⟩⟩
         have hcu:=cuod hd;rw [hu] at hcu;have heq:=eoscl hsub (by omega);rw [← heq];exact fs _ _
        obtain ⟨q,hq8⟩:=cpp (by omega:0 < g.P8.card)
        have hqA:=hP8_sub_Ac hq8;have hqP:=(mfp hq8).1;have hqd8:=(mfp hq8).2
        have hqs:q≠g.s:=fun h=>by rw [h] at hqd8;omega
        have hqU:q∈g.A 4∪g.A 5:=hU_eq_P.symm▸hqP;have hq_not_both:¬ (q∈g.A 4/\q∈g.A 5):=hno_inter45 q hqA
        have h4_eq4_of:∀ q'∈g.P8,q'∈g.A 4->4<=(g.A 5).card:=fun q' hq'8 hq'4=>by
         have hq'A:=hP8_sub_Ac hq'8;have hq'P:=(mfp hq'8).1;have hq'd8:=(mfp hq'8).2
         have hq's:q'≠g.s:=fun h=>by rw [h] at hq'd8;omega
         have hdeg1:g.dR R q'=1:=by
          have hdisj:Disjoint (R.filter fun x=>q'∈g.A x) {4} :=
           dsr.mpr fun h=>by have:=hR_heavy 4 (mfp h).1;omega
          have hsub:(R.filter fun x=>q'∈g.A x)∪{4}⊆univ.filter fun x=>q'∈g.A x :=
           usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
            (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hq'4⟩)
          have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q' hq'P,if_neg hq's] at hle;have hpos:=g.dpma hcR hq'A;dsimp only [dR,d2] at hpos hq'd8 ⊢;omega
         exact hsw_L_av2 hq'A (by have:=hall_b2 q' hq'A;omega) h5L (hnotS_P8_L 5 h5L q' hq'P hq'd8) (fun h5=>hno_inter45 q' hq'A ⟨hq'4,h5⟩)
        have h5_eq4_of:∀ q'∈g.P8,q'∈g.A 5->4<=(g.A 4).card:=fun q' hq'8 hq'5=>by
         have hq'A:=hP8_sub_Ac hq'8;have hq'P:=(mfp hq'8).1;have hq'd8:=(mfp hq'8).2
         have hq's:q'≠g.s:=fun h=>by rw [h] at hq'd8;omega
         have hdeg1:g.dR R q'=1:=by
          have hdisj:Disjoint (R.filter fun x=>q'∈g.A x) {5} :=
           dsr.mpr fun h=>by have:=hR_heavy 5 (mfp h).1;omega
          have hsub:(R.filter fun x=>q'∈g.A x)∪{5}⊆univ.filter fun x=>q'∈g.A x :=
           usub (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
            (fun x hx=>mfr ⟨mu_ _,(ms_.mp hx)▸hq'5⟩)
          have hle:=clc hsub;rw [cuod hdisj,csg,g.hAdeg q' hq'P,if_neg hq's] at hle;have hpos:=g.dpma hcR hq'A;dsimp only [dR,d2] at hpos hq'd8 ⊢;omega
         exact hsw_L_av2 hq'A (by have:=hall_b2 q' hq'A;omega) h4L (hnotS_P8_L 4 h4L q' hq'P hq'd8) (fun h4=>hno_inter45 q' hq'A ⟨h4,hq'5⟩)
        obtain ⟨q₁,hq1,q₂,hq2,hq12⟩:=oltc.mp (by omega:1 < g.P8.card)
        have hq1U:q₁∈g.A 4∪g.A 5:=hU_eq_P.symm▸(mfp hq1).1;have hq2U:q₂∈g.A 4∪g.A 5:=hU_eq_P.symm▸(mfp hq2).1
        rcases mn_.mp hq1U with h14|h15<;>rcases mn_.mp hq2U with h24|h25
        . have h5ge4:=h4_eq4_of q₁ hq1 h14
          have hsub5:g.A 5⊆(g.P.erase q₁).erase q₂:=fun x hx =>
           mer ⟨by intro h;subst h;exact hno_inter45 x (hP8_sub_Ac hq2) ⟨h24,hx⟩,
            mer ⟨by intro h;subst h;exact hno_inter45 x (hP8_sub_Ac hq1) ⟨h14,hx⟩,g.hAsub 5 hx⟩⟩
          have hle3:=clc hsub5;rw [ceom (mer ⟨hq12.symm,(mfp hq2).1⟩),ceom (mfp hq1).1,g.hP5] at hle3;omega
        . have:=h4_eq4_of q₁ hq1 h14;have:=h5_eq4_of q₂ hq2 h25;omega
        . have:=h5_eq4_of q₁ hq1 h15;have:=h4_eq4_of q₂ hq2 h24;omega
        . have h4ge4:=h5_eq4_of q₁ hq1 h15
          have hsub4:g.A 4⊆(g.P.erase q₁).erase q₂:=fun x hx =>
           mer ⟨by intro h;subst h;exact hno_inter45 x (hP8_sub_Ac hq2) ⟨hx,h25⟩,
            mer ⟨by intro h;subst h;exact hno_inter45 x (hP8_sub_Ac hq1) ⟨hx,h15⟩,g.hAsub 4 hx⟩⟩
          have hle3:=clc hsub4;rw [ceom (mer ⟨hq12.symm,(mfp hq2).1⟩),ceom (mfp hq1).1,g.hP5] at hle3;omega
       have h45_eq3:(g.A 4).card=3/\(g.A 5).card=3:=by omega
       have hP8_not45:∀ q∈g.A c,g.d2 q=8->q∉g.A 4/\q∉g.A 5:=fun q hqA hqd8 =>
        ⟨fun h4=>hnot_4 (hP8_L_forces4 q hqA hqd8 (Or.inl h4)),fun h5=>hnot_4 (hP8_L_forces4 q hqA hqd8 (Or.inr h5))⟩
       have hU_inter_sub:(g.A 4∪g.A 5)∩g.A c⊆g.A h₁:=fun x hx=>by
        have hxU:=(mtp hx).1;have hxA:=(mtp hx).2
        rcases hP5.1 x (g.hAsub c hxA) with h8|h9
        . rcases mn_.mp hxU with h4|h5
          . exact absurd h4 (hP8_not45 x hxA h8).1
          . exact absurd h5 (hP8_not45 x hxA h8).2
        . by_contra hxnot1
          have hnot:=hP9_not1 x hxA h9 hxnot1
          rcases mn_.mp hxU with h4|h5;exact hnot.1 h4;exact hnot.2 h5
       have hU_inter_le1:((g.A 4∪g.A 5)∩g.A c).card<=1:=(clc hU_inter_sub).trans h1c
       have hU_sdiff_le2:((g.A 4∪g.A 5) \ g.A c).card<=2 :=
        (clc fun x hx=>mdr ⟨(usub (g.hAsub 4) (g.hAsub 5)) (mdp hx).1,(mdp hx).2⟩).trans
         (by rw [csos (g.hAsub c),g.hP5,hAc3])
       have:=csaci (g.A 4∪g.A 5) (g.A c);omega
     ·
      push Not at hex0
      have hall1:∀ h∈g.Hv.erase c,(g.A h).card=1:=fun h hhE=>by
       have hpos:∀ x∈g.Hv.erase c,1<=(g.A x).card:=fun x hx=>Nat.pos_of_ne_zero (hex0 x hx);have hadd:=ase_ (g.Hv.erase c) (fun x=>(g.A x).card) hhE
       have hher2:((g.Hv.erase c).erase h).card=2:=by rw [ceom hhE,hHe3]
       have hge2:2<=∑ x∈(g.Hv.erase c).erase h,(g.A x).card :=
        calc 2=∑ _x∈(g.Hv.erase c).erase h,1:=by simp [hher2]
         _ ≤ _:=sls_ fun x hx=>hpos x (mome hx)
       have:=hpos h hhE;omega
      obtain ⟨v,hv9f⟩:=cpp hAc9_pos
      have hvA:=(mfp hv9f).1;have hd9:=(mfp hv9f).2;have hvP:=g.hAsub c hvA
      have hnotS_ge2:2<=((g.Hv.erase c).filter fun h=>v∉g.S h).card:=by
       have hin1:((g.Hv.erase c).filter fun h=>v∈g.S h).card<=1 :=
        (clc fun h hh=>mfr ⟨mu_ _,(mfp hh).2⟩).trans
         (by rw [g.isc v];have:=g.d439 hvP hd9;omega)
       have:=cfacfn (s:=g.Hv.erase c) (p:=fun h=>v∈g.S h);omega
      obtain ⟨h₁,hh1f,h₂,hh2f,hh12⟩:=oltc.mp (by omega:1 < ((g.Hv.erase c).filter fun h=>v∉g.S h).card)
      have h1E:=(mfp hh1f).1;have hvnotS1:=(mfp hh1f).2;have h2E:=(mfp hh2f).1;have hvnotS2:=(mfp hh2f).2
      have hex_pair_v:∃ x₁∈g.Hv.erase c,∃ x₂∈g.Hv.erase c,x₁≠x₂/\g.A x₁={v}/\g.A x₂={v}:=by
       by_cases hv1:v∈g.A h₁
       . by_cases hv2:v∈g.A h₂
         . exact ⟨h₁,h1E,h₂,h2E,hh12,
            (eoscl (ssi.mpr hv1) (by rw [csg,hall1 h₁ h1E])).symm,
            (eoscl (ssi.mpr hv2) (by rw [csg,hall1 h₂ h2E])).symm⟩
         . have hdeg3:=(hsw_H_le1 hvA h2E (by rw [hall1 h₂ h2E]) hv2 hvnotS2).2.1
           have hvs:=(hsw_H_le1 hvA h2E (by rw [hall1 h₂ h2E]) hv2 hvnotS2).2.2.1
           obtain ⟨h₃,hh3eq⟩:=ce1_.mp (by rw [ceom (mer ⟨hh12.symm,h2E⟩),ceom h1E,hHe3] :
            (((g.Hv.erase c).erase h₁).erase h₂).card=1)
           have hh3m:h₃∈((g.Hv.erase c).erase h₁).erase h₂:=by rw [hh3eq];exact mss h₃
           have h3E:h₃∈g.Hv.erase c:=mome (mome hh3m)
           have hv3:v∈g.A h₃:=by
            by_contra hvnot3
            have hsub:R.filter (fun x=>v∈g.A x)⊆(g.Hv.erase h₂).erase h₃:=fun x hx =>
             mer ⟨fun heq=>hvnot3 (heq▸(mfp hx).2),
              mer ⟨fun heq=>hv2 (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
            have hle:=clc hsub;rw [ceom (mer ⟨(mep hh3m).1,mome h3E⟩),ceom (mome h2E)] at hle;have:=g.lhc;dsimp only [dR,need] at hdeg3;rw [if_neg hvs] at hdeg3;omega
           exact ⟨h₁,h1E,h₃,h3E,(mep (mome hh3m)).1.symm,
            (eoscl (ssi.mpr hv1) (by rw [csg,hall1 h₁ h1E])).symm,
            (eoscl (ssi.mpr hv3) (by rw [csg,hall1 h₃ h3E])).symm⟩
       . have hdeg3:=(hsw_H_le1 hvA h1E (by rw [hall1 h₁ h1E]) hv1 hvnotS1).2.1
         have hvs:=(hsw_H_le1 hvA h1E (by rw [hall1 h₁ h1E]) hv1 hvnotS1).2.2.1
         obtain ⟨h₃,hh3eq⟩:=ce1_.mp (by rw [ceom (mer ⟨hh12.symm,h2E⟩),ceom h1E,hHe3] :
          (((g.Hv.erase c).erase h₁).erase h₂).card=1)
         have hh3m:h₃∈((g.Hv.erase c).erase h₁).erase h₂:=by rw [hh3eq];exact mss h₃
         have h3E:h₃∈g.Hv.erase c:=mome (mome hh3m)
         have hv2:v∈g.A h₂:=by
          by_contra hvnot2
          have hsub:R.filter (fun x=>v∈g.A x)⊆(g.Hv.erase h₁).erase h₂:=fun x hx =>
           mer ⟨fun heq=>hvnot2 (heq▸(mfp hx).2),
            mer ⟨fun heq=>hv1 (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
          have hle:=clc hsub;rw [ceom (mer ⟨hh12.symm,mome h2E⟩),ceom (mome h1E)] at hle;have:=g.lhc;dsimp only [dR,need] at hdeg3;rw [if_neg hvs] at hdeg3;omega
         have hv3:v∈g.A h₃:=by
          by_contra hvnot3
          have hsub:R.filter (fun x=>v∈g.A x)⊆(g.Hv.erase h₁).erase h₃:=fun x hx =>
           mer ⟨fun heq=>hvnot3 (heq▸(mfp hx).2),
            mer ⟨fun heq=>hv1 (heq▸(mfp hx).2),hR_subH (mfp hx).1⟩⟩
          have hle:=clc hsub;rw [ceom (mer ⟨(mep (mome hh3m)).1,mome h3E⟩),ceom (mome h1E)] at hle;have:=g.lhc;dsimp only [dR,need] at hdeg3;rw [if_neg hvs] at hdeg3;omega
         exact ⟨h₂,h2E,h₃,h3E,(mep hh3m).1.symm,
          (eoscl (ssi.mpr hv2) (by rw [csg,hall1 h₂ h2E])).symm,
          (eoscl (ssi.mpr hv3) (by rw [csg,hall1 h₃ h3E])).symm⟩
      obtain ⟨x₁,hx1E,x₂,hx2E,hx12,hAx1,hAx2⟩:=hex_pair_v
      obtain ⟨x₃,hx3eq⟩:=ce1_.mp (by rw [ceom (mer ⟨hx12.symm,hx2E⟩),ceom hx1E,hHe3] :
       (((g.Hv.erase c).erase x₁).erase x₂).card=1)
      have hx3m:x₃∈((g.Hv.erase c).erase x₁).erase x₂:=by rw [hx3eq];exact mss x₃
      have hx3E:x₃∈g.Hv.erase c:=mome (mome hx3m)
      obtain ⟨w,hwE⟩:=cpp (by
       have h1:((g.A c).erase v \ g.A x₃).card>=((g.A c).erase v).card - (g.A x₃).card:=le_card_sdiff _ _
       rw [ceom hvA,hAc3,hall1 x₃ hx3E] at h1;omega:0 < ((g.A c).erase v \ g.A x₃).card)
      have hwv:=(mep (mdp hwE).1).1;have hwA:=mome (mdp hwE).1;have hwnot3:=(mdp hwE).2;have hwP:=g.hAsub c hwA
      have hwnotAH:∀ h∈g.Hv.erase c,w∉g.A h:=fun h hhE=>by
       by_cases h1:h=x₁;· rw [h1,hAx1,ms_];exact hwv
       by_cases h2:h=x₂;· rw [h2,hAx2,ms_];exact hwv
       have hm:h∈((g.Hv.erase c).erase x₁).erase x₂:=mer ⟨h2,mer ⟨h1,hhE⟩⟩;rw [hx3eq,ms_] at hm;rw [hm];exact hwnot3
      have hdeg_w1:g.dR R w=1:=by
       have hsub:R.filter (fun x=>w∈g.A x)⊆{c}:=fun x hx=>by
        by_contra hne;exact hwnotAH x (mer ⟨ms_.not.mp hne,hR_subH (mfp hx).1⟩) (mfp hx).2
       have hle:=clc hsub;rw [csg] at hle;have hpos:=g.dpma hcR hwA;dsimp only [dR] at hpos ⊢;omega
      have hex_notSh:∃ h∈g.Hv.erase c,w∉g.S h:=by
       by_contra hall;push Not at hall
       have hsub:g.Hv.erase c⊆univ.filter fun x=>w∈g.S x:=fun x hx=>mfr ⟨mu_ _,hall x hx⟩;have hle:=clc hsub;rw [hHe3,g.isc w] at hle
       rcases hP5.1 w hwP with h8|h9
       . have:=g.d438 hwP h8;omega
       . have:=g.d439 hwP h9;omega
      obtain ⟨h,hhE,hwnotSh⟩:=hex_notSh
      have hres:=hsw_H_le1 hwA hhE (by rw [hall1 h hhE]) (hwnotAH h hhE) hwnotSh;have hdeq:=hres.2.1;dsimp only [need] at hdeq
      rcases hP5.1 w hwP with h8|h9<;>(split_ifs at hdeq<;>omega)
set_option maxHeartbeats 1200000 in
private lemma l2c2 {R:Finset (Fin 6)} (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) {c:Fin 6} (hcR:c∈R):(g.A c).card<=2:=by
 by_contra hgt
 by_cases h4:4<=(g.A c).card
 . exact g.l2c4 hstuck hL2 hcR h4
 . exact g.l232 hstuck hL2 g.hw5_fix hcR (by omega)
private lemma l2a2 {R:Finset (Fin 6)} (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) {c:Fin 6} (hcR:c∈R) {v:Fin 13} (hvA:v∈g.A c) :
 2<=g.av v c:=by
 by_contra hlt
 have hav1:g.av v c=1:=by
  have hpos:=g.hAval c v hvA;change 1<=g.av v c at hpos;omega
 have hR_heavy:=g.nlr hstuck
 have hR_subH:R⊆g.Hv:=fun x hx =>
  mfr ⟨mu_ _,by have:=hR_heavy x hx;have:=g.w_ne5 x;omega⟩
 obtain ⟨hH_eq,hL_eq,hHp⟩:=g.l2p hL2
 have hcH:c∈g.Hv:=hR_subH hcR;have hwc8:g.w c<=8:=(hHp c hcH).2.2.1;have hP5:=g.p5f;have hvP:=g.hAsub c hvA
 have hvd8:g.d2 v=8:=by
  rcases hP5.1 v hvP with h8|h9
  . exact h8
  . have:=g.a2p9 hvP h9 hwc8 (g.nms hvA);omega
 have hvs:v≠g.s:=fun h=>by rw [h] at hvd8;omega
 have hAc_le2:=g.l2c2 hstuck hL2 hcR;have hAc_ge1:1<=(g.A c).card:=cpr_ ⟨v,hvA⟩
 have h4L:(4:Fin 6)∈g.Lg:=hL_eq.symm▸by simp
 have h5L:(5:Fin 6)∈g.Lg:=hL_eq.symm▸by simp
 have h4notR:(4:Fin 6)∉R:=fun h=>by have:=hR_heavy 4 h;have:=(mfp h4L).2;omega
 have h5notR:(5:Fin 6)∉R:=fun h=>by have:=hR_heavy 5 h;have:=(mfp h5L).2;omega
 have hneed_v:(univ.filter fun y:Fin 6=>v∈g.A y).card=2:=by
  rw [g.hAdeg v hvP,if_neg hvs];dsimp only [d2] at hvd8;omega
 have hkill_two_full:(g.A c).card=2 →
  ∀ y₁ y₂:Fin 6,y₁≠y₂->y₁∉R->y₂∉R →
  g.A y₁=g.P.erase v->g.A y₂=g.P.erase v->False:=by
  intro hAc2 y₁ y₂ hy12 hy1R hy2R hAy1 hAy2
  have hdeg_le:∀ z∈g.P.erase v,g.dR R z+2<=g.need z:=fun z hz=>by
   have hzP:=(mep hz).2
   have hdisj:Disjoint (R.filter fun y=>z∈g.A y) {y₁,y₂} :=
    dlp fun y h1 h2=>by
     simp only [mi_,ms_] at h2
     rcases h2 with rfl|rfl;exact hy1R (mfp h1).1;exact hy2R (mfp h1).1
   have hsub:(R.filter fun y=>z∈g.A y)∪{y₁,y₂}⊆univ.filter fun y=>z∈g.A y :=
    usub (fun y hy=>mfr ⟨mu_ _,(mfp hy).2⟩)
     (fun y hy=>mfr ⟨mu_ _,by
      simp only [mi_,ms_] at hy
      rcases hy with rfl|rfl;rw [hAy1];exact hz;rw [hAy2];exact hz⟩)
   have hle:=clc hsub;rw [cuod hdisj,cpair hy12,g.hAdeg z hzP] at hle;exact hle
  obtain ⟨u,huE⟩:=cpp (by rw [ceom hvA,hAc2];omega:0 < ((g.A c).erase v).card)
  have huv:u≠v:=(mep huE).1;have huA:u∈g.A c:=mome huE;have huP:=g.hAsub c huA;have hu_er:u∈g.P.erase v:=mer ⟨huv,huP⟩;have hdegu_pos:=g.dpma hcR huA;have hdegu_le:=hdeg_le u hu_er
  have hud9:g.d2 u=9:=by
   rcases hP5.1 u huP with h8|h9
   . dsimp only [need,d2] at hdegu_le h8;split_ifs at hdegu_le<;>omega
   . exact h9
  have hdegu1:g.dR R u=1:=by dsimp only [need,d2] at hdegu_le hud9;split_ifs at hdegu_le<;>omega
  have havu2:2<=g.av u c:=g.a2p9 huP hud9 hwc8 (g.nms huA)
  have hAc_eq:g.A c={u,v} :=
   (eoscl (fun z hz=>by simp only [mi_,ms_] at hz;rcases hz with rfl|rfl;exact huA;exact hvA)
    (by rw [cpair huv,hAc2])).symm
  obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
  have hunotB:u∉(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=fun h=>by
   have:=(mfp h).2;omega
  have hb0:b=0:=by
   have hsubB:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)⊆(g.A c).erase u :=
    fun w hw=>mer ⟨fun heq=>hunotB (heq▸hw),(mfp hw).1⟩
   have:=clc hsubB;rw [ceom huA,hAc2] at this;omega
  have hvB:v∈(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=by
   by_contra hnot
   have hsubB:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=∅ :=
    eefn.mpr fun w hw=>by
     have hwA:=(mfp hw).1;rw [hAc_eq,mi_,ms_] at hwA
     rcases hwA with rfl|rfl;exact hunotB hw;exact hnot hw
   rw [hsubB,cemp] at hb_ge;omega
  have hdegv_ge2:2<=g.dR R v:=by have:=(mfp hvB).2;omega
  have hdegv_eq2:g.dR R v=2:=by
   have:=g.dln R hvP;dsimp only [need,d2] at this hvd8;rw [if_neg hvs] at this;omega
  have hex_c':∃ c'∈R.erase c,v∈g.A c':=by
   have heq_er:(R.erase c).filter (fun x=>v∈g.A x)=R.filter (fun x=>x≠c/\v∈g.A x):=by
    ext x;simp only [mf_,me_];tauto
   have hpos:0 < ((R.erase c).filter fun x=>v∈g.A x).card:=by
    rw [heq_er];have:=g.dee hcR hvA;omega
   obtain ⟨c',hc'f⟩:=cpp hpos;exact ⟨c',(mfp hc'f).1,(mfp hc'f).2⟩
  obtain ⟨c',hc'E,hvAc'⟩:=hex_c'
  have hc'R:=mome hc'E;have hc'ne:c'≠c:=(mep hc'E).1
  have hav_c'3:3<=g.av v c':=by
   have:=g.l2h hL2 hcH (hR_subH hc'R) hc'ne.symm (g.nms hvA) (g.nms hvAc');omega
  have hAc'_le2:=g.l2c2 hstuck hL2 hc'R
  obtain ⟨b',hb'_lt,hb'_ge⟩:=g.stw hc'R (hstuck c' hc'R)
  have hvnotB':v∉(g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b':=fun h=>by
   have:=(mfp h).2;omega
  have hsubB':((g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b')⊆(g.A c').erase v :=
   fun w hw=>mer ⟨fun heq=>hvnotB' (heq▸hw),(mfp hw).1⟩
  have hleB':=clc hsubB';rw [ceom hvAc'] at hleB'
  have hb'0:b'=0:=by omega
  obtain ⟨z,hzB'⟩:=cpp (by omega:0 < ((g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b').card)
  have hzE:=hsubB' hzB';have hzv:z≠v:=(mep hzE).1;have hzA:=mome hzE;have hzb:=(mfp hzB').2;have hzP:=g.hAsub c' hzA;have hdegz_le:=hdeg_le z (mer ⟨hzv,hzP⟩);have hzpos:=g.hAval c' z hzA;change 1<=g.av z c' at hzpos
  rcases hP5.1 z hzP with h8|h9
  . dsimp only [need,d2] at hdegz_le h8;split_ifs at hdegz_le<;>omega
  . dsimp only [need,d2] at hdegz_le h9;split_ifs at hdegz_le<;>omega
 by_cases hAc1:(g.A c).card=1
 . have hAc_eq:g.A c={v}:=(eoscl (ssi.mpr hvA) (by rw [csg];omega)).symm
   obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
   have hb0:b=0:=by omega
   obtain ⟨w₀,hw₀B⟩:=cpp (by omega:0 < ((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b).card)
   have hw₀v:w₀=v:=ms_.mp (hAc_eq▸(mfp hw₀B).1)
   have hdegv_ge2:2<=g.dR R v:=by have:=(mfp hw₀B).2;rw [hw₀v] at this;omega
   have hdegv_eq2:g.dR R v=2:=by
    have:=g.dln R hvP;dsimp only [need,d2] at this hvd8;rw [if_neg hvs] at this;omega
   have hvnot_out:∀ y:Fin 6,y∉R->v∉g.A y:=fun y hyR hvy=>by
    have hsub:insert y (R.filter fun x=>v∈g.A x)⊆univ.filter fun x=>v∈g.A x :=
     isub (mfr ⟨mu_ _,hvy⟩) (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
    have hle:=clc hsub;rw [cinm (fun h=>hyR (mfp h).1),hneed_v] at hle;dsimp only [dR] at hdegv_eq2;omega
   have hvnot4:v∉g.A 4:=hvnot_out 4 h4notR;have hvnot5:v∉g.A 5:=hvnot_out 5 h5notR
   have hex_c':∃ c'∈R.erase c,v∈g.A c':=by
    have heq_er:(R.erase c).filter (fun x=>v∈g.A x)=R.filter (fun x=>x≠c/\v∈g.A x):=by
     ext x;simp only [mf_,me_];tauto
    have hpos:0 < ((R.erase c).filter fun x=>v∈g.A x).card:=by
     rw [heq_er];have:=g.dee hcR hvA;omega
    obtain ⟨c',hc'f⟩:=cpp hpos;exact ⟨c',(mfp hc'f).1,(mfp hc'f).2⟩
   obtain ⟨c',hc'E,hvAc'⟩:=hex_c'
   have hc'R:=mome hc'E;have hc'ne:c'≠c:=(mep hc'E).1;have hc'H:=hR_subH hc'R
   have hav_c'3:3<=g.av v c':=by
    have:=g.l2h hL2 hcH hc'H hc'ne.symm (g.nms hvA) (g.nms hvAc');omega
   have hAc'_le2:=g.l2c2 hstuck hL2 hc'R
   obtain ⟨b',hb'_lt,hb'_ge⟩:=g.stw hc'R (hstuck c' hc'R)
   have hvnotB':v∉(g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b':=fun h=>by
    have:=(mfp h).2;omega
   have hsubB':((g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b')⊆(g.A c').erase v :=
    fun w hw=>mer ⟨fun heq=>hvnotB' (heq▸hw),(mfp hw).1⟩
   have hleB':=clc hsubB';rw [ceom hvAc'] at hleB'
   have hAc'_eq2:(g.A c').card=2:=by omega
   have hb'0:b'=0:=by omega
   obtain ⟨u,huB'⟩:=cpp (by omega:0 < ((g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b').card)
   have huE:=hsubB' huB';have huv:u≠v:=(mep huE).1;have huA:=mome huE;have hub:=(mfp huB').2;have huP:=g.hAsub c' huA
   have hu_not_light:∀ cL∈g.Lg,u∉g.A cL->u∉g.S cL->False:=by
    intro cL hcLL hunotA hunotS
    have hwcL4:=(mfp hcLL).2
    have hcapL:8<=g.cap cL:=by dsimp only [cap];omega
    have hAcL_le3:(g.A cL).card<=3:=by
     have hvnotL:v∉g.A cL:=by rw [hL_eq] at hcLL;simp only [mi_,ms_] at hcLL;rcases hcLL with rfl|rfl;exact hvnot4;exact hvnot5
     have hsub:g.A cL⊆(g.P.erase u).erase v:=fun z hz =>
      mer ⟨fun h=>hvnotL (h▸hz),mer ⟨fun h=>hunotA (h▸hz),g.hAsub cL hz⟩⟩
     have hle:=clc hsub;rw [ceom (mer ⟨huv.symm,hvP⟩),ceom huP,g.hP5] at hle;exact hle
    have havL:=g.ags u cL hunotS;have hsw:=g.swn huP huA (by rcases hP5.1 u huP with h8|h9<;>omega) hunotA (by omega)
    rcases hP5.1 u huP with h8|h9
    . have hpos:=g.hAval c' u huA;change 1<=g.av u c' at hpos
      have hdegu_le:=g.dln R huP;dsimp only [need] at hdegu_le;rw [h8] at hdegu_le
      rcases g.cac with ⟨_,hcA⟩|⟨_,hcA⟩<;>(rw [hcA,g.hcAv] at hsw;split_ifs at hdegu_le<;>omega)
    . have hav2:=g.a2p9 huP h9 (hHp c' hc'H).2.2.1 (g.nms huA)
      have hdegu_le:=g.dln R huP;dsimp only [need] at hdegu_le;rw [h9] at hdegu_le
      rcases g.cac with ⟨_,hcA⟩|⟨_,hcA⟩<;>(rw [hcA,g.hcAv] at hsw;split_ifs at hdegu_le<;>omega)
   rcases hP5.1 u huP with hud8|hud9
   ·
    have hus:u≠g.s:=fun h=>by rw [h] at hud8;omega
    have hdegu_eq2:g.dR R u=2:=by
     have h1:=g.dln R huP;have h2:=g.hAval c' u huA;change 1<=g.av u c' at h2;dsimp only [need,d2] at h1 hud8;rw [if_neg hus] at h1;omega
    have hunot_out:∀ y:Fin 6,y∉R->u∉g.A y:=fun y hyR huy=>by
     have hsub:insert y (R.filter fun x=>u∈g.A x)⊆univ.filter fun x=>u∈g.A x :=
      isub (mfr ⟨mu_ _,huy⟩) (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
     have hle:=clc hsub;rw [cinm (fun h=>hyR (mfp h).1),g.hAdeg u huP,if_neg hus] at hle;dsimp only [dR,d2] at hdegu_eq2 hud8;omega
    by_cases huS4:u∈g.S 4
    . by_cases huS5:u∈g.S 5
      ·
       have hw4_3:=g.w3l8 huP hud8 (mfp h4L).2 huS4;have hw5_3:=g.w3l8 huP hud8 (mfp h5L).2 huS5
       have hcA20:g.cA=20:=by rw [g.hcA,if_pos hw5_3]
       have hvnotS4:v∉g.S 4:=fun hvS4=>by
        have hle1:=g.lsi1 (by decide:(4:Fin 6)≠5) (by omega) (by omega)
        by_cases hvS5:v∈g.S 5
        . have hsub:({u,v}:B13)⊆g.S 4∩g.S 5:=fun z hz=>by
           simp only [mi_,ms_] at hz;rcases hz with rfl|rfl
           exact mtr ⟨huS4,huS5⟩;exact mtr ⟨hvS4,hvS5⟩
          have:=clc hsub;rw [cpair huv] at this;omega
        ·
         have hav5:=g.ags v 5 hvS5;have hle4:(g.A 5).card<=4:=(clc (t:=g.P.erase v) (fun z hz=>mer ⟨fun h=>hvnot5 (h▸hz),g.hAsub 5 hz⟩)).trans (by rw [ceom hvP,g.hP5]);have hsw:=g.swn hvP hvA (by omega) hvnot5 (by dsimp only [cap];omega);rw [hcA20,g.hcAv] at hsw;omega
       have hav4:=g.ags v 4 hvnotS4;have hle4:(g.A 4).card<=4:=(clc (t:=g.P.erase v) (fun z hz=>mer ⟨fun h=>hvnot4 (h▸hz),g.hAsub 4 hz⟩)).trans (by rw [ceom hvP,g.hP5]);have hsw:=g.swn hvP hvA (by omega) hvnot4 (by dsimp only [cap];omega);rw [hcA20,g.hcAv] at hsw;omega
      . exact hu_not_light 5 h5L (hunot_out 5 h5notR) huS5
    . exact hu_not_light 4 h4L (hunot_out 4 h4notR) huS4
   ·
    have havu2:=g.a2p9 huP hud9 (hHp c' hc'H).2.2.1 (g.nms huA);have hdegu_le:=g.dln R huP
    have hus:u≠g.s:=fun h=>by dsimp only [need,d2] at hdegu_le hud9;rw [if_pos h] at hdegu_le;omega
    have hdegu_eq3:g.dR R u=3:=by dsimp only [need,d2] at hdegu_le hud9;rw [if_neg hus] at hdegu_le;omega
    have hunot_out:∀ y:Fin 6,y∉R->u∉g.A y:=fun y hyR huy=>by
     have hsub:insert y (R.filter fun x=>u∈g.A x)⊆univ.filter fun x=>u∈g.A x :=
      isub (mfr ⟨mu_ _,huy⟩) (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
     have hle:=clc hsub;rw [cinm (fun h=>hyR (mfp h).1),g.hAdeg u huP,if_neg hus] at hle;dsimp only [dR,d2] at hdegu_eq3 hud9;omega
    have hinS1:(univ.filter fun y:Fin 6=>u∈g.S y).card=1:=by
     rw [g.isc u];have:=g.d439 huP hud9;omega
    by_cases huS4:u∈g.S 4
    . have huS5:u∉g.S 5:=fun h5=>by
       have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun y=>u∈g.S y:=fun y hy=>by
        simp only [mi_,ms_] at hy;rcases hy with rfl|rfl;exact mfr ⟨mu_ _,huS4⟩;exact mfr ⟨mu_ _,h5⟩
       have:=clc hsub;rw [cpair (by decide:(4:Fin 6)≠5),hinS1] at this;omega
      exact hu_not_light 5 h5L (hunot_out 5 h5notR) huS5
    . exact hu_not_light 4 h4L (hunot_out 4 h4notR) huS4
 ·
  have hAc2:(g.A c).card=2:=by omega
  have hsw_full_L:∀ cL∈g.Lg,v∉g.S cL->v∉g.A cL->g.A cL=g.P.erase v:=by
   intro cL hcLL hvSL hvAL
   have hwcL4:=(mfp hcLL).2
   have hcapL:8<=g.cap cL:=by dsimp only [cap];omega
   have hsub:g.A cL⊆g.P.erase v:=fun z hz=>mer ⟨fun h=>hvAL (h▸hz),g.hAsub cL hz⟩;have hle4:(g.A cL).card<=4:=(clc hsub).trans (by rw [ceom hvP,g.hP5]);have havL:=g.ags v cL hvSL;have hsw:=g.swn hvP hvA (by omega) hvAL (by omega)
   have hge4:4<=(g.A cL).card:=by
    rcases g.cac with ⟨_,hcA⟩|⟨_,hcA⟩<;>(rw [hcA,g.hcAv] at hsw;omega)
   exact eoscl hsub (by rw [ceom hvP,g.hP5];omega)
  rcases g.cac with ⟨hw5_3,hcA20⟩|⟨hw5_4,hcA22⟩
  . have:=g.hw5_fix;omega
  ·
   have hw4_4:g.w 4=4:=by have:=g.hw_sort 4 5 (by decide);have:=(mfp h4L).2;omega
   have hb0_4:g.b 4=0:=by have:=g.hw_eq 4;omega
   have hb0_5:g.b 5=0:=by have:=g.hw_eq 5;omega
   have hvS4:v∉g.S 4:=g.n8b0 hvP hvd8 hb0_4;have hvS5:v∉g.S 5:=g.n8b0 hvP hvd8 hb0_5
   by_cases hv45:v∉g.A 4/\v∉g.A 5
   . exact hkill_two_full hAc2 4 5 (by decide) h4notR h5notR
      (hsw_full_L 4 h4L hvS4 hv45.1) (hsw_full_L 5 h5L hvS5 hv45.2)
   ·
    have hex_L12:∃ cL1 cL2:Fin 6,cL1∈g.Lg/\cL2∈g.Lg/\cL1≠cL2 ∧
     v∈g.A cL1/\v∉g.A cL2/\g.b cL1=0/\g.b cL2=0:=by
     by_cases hv4:v∈g.A 4
     . have hvnot5:v∉g.A 5:=fun hv5=>by
        have hne_c4:c≠4:=fun h=>by have:=(hHp c hcH).2.1;rw [h] at this;omega
        have hne_c5:c≠5:=fun h=>by have:=(hHp c hcH).2.1;rw [h] at this;omega
        have hsub:({c,4,5}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.A y:=fun y hy=>by
         simp only [mi_,ms_] at hy;rcases hy with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
        have hle:=clc hsub;rw [cinm (by simp [hne_c4,hne_c5]),cpair (by decide:(4:Fin 6)≠5),hneed_v] at hle;omega
       exact ⟨4,5,h4L,h5L,by decide,hv4,hvnot5,hb0_4,hb0_5⟩
     . have hv5:v∈g.A 5:=by tauto
       exact ⟨5,4,h5L,h4L,by decide,hv5,hv4,hb0_5,hb0_4⟩
    obtain ⟨cL1,cL2,hcL1,hcL2,hL12,hvL1,hvnotL2,hb0_L1,hb0_L2⟩:=hex_L12
    have hL1notR:cL1∉R:=fun h=>by have:=hR_heavy cL1 h;have:=(mfp hcL1).2;omega
    have hL2notR:cL2∉R:=fun h=>by have:=hR_heavy cL2 h;have:=(mfp hcL2).2;omega
    have hAL2_eq:g.A cL2=g.P.erase v:=hsw_full_L cL2 hcL2 (g.n8b0 hvP hvd8 hb0_L2) hvnotL2
    have hAL2_4:(g.A cL2).card=4:=by rw [hAL2_eq,ceom hvP,g.hP5]
    have hne_cL1:c≠cL1:=fun h=>by have h1:=(hHp c hcH).2.1;have h2:=(mfp hcL1).2;rw [h] at h1;omega
    have hne_cL2:c≠cL2:=fun h=>by have h1:=(hHp c hcH).2.1;have h2:=(mfp hcL2).2;rw [h] at h1;omega
    have hv_only_cL1:∀ y:Fin 6,v∈g.A y->y=c\/y=cL1:=fun y hvy=>by
     have heq:univ.filter (fun z=>v∈g.A z)={c,cL1} :=
      (eoscl (fun z hz=>by simp only [mi_,ms_] at hz;rcases hz with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩)
       (by rw [cpair hne_cL1,hneed_v])).symm
     have hm:y∈({c,cL1}:Finset (Fin 6)):=heq▸mfr ⟨mu_ _,hvy⟩
     simp only [mi_,ms_] at hm;exact hm
    have hdegv1:g.dR R v=1:=by
     have heq:R.filter (fun y=>v∈g.A y)={c}:=by
      ext y;simp only [mf_,ms_];constructor
      . rintro ⟨hyR,hvy⟩;rcases hv_only_cL1 y hvy with rfl|rfl;rfl;exact absurd hyR hL1notR
      . rintro rfl;exact ⟨hcR,hvA⟩
     dsimp only [dR];rw [heq,csg]
    have hex_h0:∃ h₀∈g.Hv.erase c,v∉g.S h₀:=by
     by_contra hall;push Not at hall
     have hsub:g.Hv.erase c⊆univ.filter fun y=>v∈g.S y:=fun y hy=>mfr ⟨mu_ _,hall y hy⟩;have hle:=clc hsub
     have hH4:g.Hv.card=4:=by have:=g.lhc;omega
     rw [ceom hcH,hH4,g.isc v] at hle;have:=g.d438 hvP hvd8;omega
    obtain ⟨h₀,hh0E,hvSh0⟩:=hex_h0
    have hh0H:=mome hh0E;have hh0ne:h₀≠c:=(mep hh0E).1
    have hvnotAh0:v∉g.A h₀:=fun h=>by
     rcases hv_only_cL1 h₀ h with heq|heq
     . exact hh0ne heq
     . have h1:=(hHp h₀ hh0H).2.1;have h2:=(mfp hcL1).2;rw [heq] at h1;omega
    have hAh0_ge3:3<=(g.A h₀).card:=by
     have hcap4:=(hHp h₀ hh0H).2.2.2
     by_cases hfull:g.cap h₀<=(g.A h₀).card
     . omega
     . have hav3:3<=g.av v h₀:=by
        have:=g.l2h hL2 hcH hh0H hh0ne.symm (g.nms hvA) hvSh0;omega
       have hsw:=g.swn hvP hvA (by omega) hvnotAh0 (by omega);rw [hcA22,g.hcAv] at hsw;omega
    obtain ⟨u,huE⟩:=cpp (by rw [ceom hvA,hAc2];omega:0 < ((g.A c).erase v).card)
    have huv:u≠v:=(mep huE).1;have huA:=mome huE;have huP:=g.hAsub c huA;have huAL2:u∈g.A cL2:=hAL2_eq.symm▸mer ⟨huv,huP⟩
    have hAc_eq:g.A c={u,v} :=
     (eoscl (fun z hz=>by simp only [mi_,ms_] at hz;rcases hz with rfl|rfl;exact huA;exact hvA)
      (by rw [cpair huv,hAc2])).symm
    have hdegu_le:g.dR R u+1<=g.need u:=by
     have hsub:insert cL2 (R.filter fun y=>u∈g.A y)⊆univ.filter fun y=>u∈g.A y :=
      isub (mfr ⟨mu_ _,huAL2⟩) (fun y hy=>mfr ⟨mu_ _,(mfp hy).2⟩)
     have hle:=clc hsub;rw [cinm (fun h=>hL2notR (mfp h).1),g.hAdeg u huP] at hle;exact hle
    obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
    rcases hP5.1 u huP with hud8|hud9
    ·
     have hus:u≠g.s:=fun h=>by rw [h] at hud8;omega
     have hdegu1:g.dR R u=1:=by
      have hpos:=g.dpma hcR huA;dsimp only [need,d2] at hdegu_le hud8;rw [if_neg hus] at hdegu_le;omega
     have hb1:b=1:=by
      by_contra hne1;have hb0:b=0:=by omega
      have hBemp:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=∅ :=
       eefn.mpr fun w hw=>by
        have hwA:=(mfp hw).1;have hwb:=(mfp hw).2;have hpos:=g.hAval c w hwA;change 1<=g.av w c at hpos;rw [hAc_eq,mi_,ms_] at hwA;rcases hwA with rfl|rfl<;>omega
      rw [hBemp,cemp] at hb_ge;omega
     have hBeq:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=g.A c :=
      eoscl (fs _ _) (by omega)
     have havu1:g.av u c=1:=by
      have huB:u∈(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=hBeq.symm▸huA;have hwb:=(mfp huB).2;have hpos:=g.hAval c u huA;change 1<=g.av u c at hpos;omega
     have hunotAL1:u∉g.A cL1:=fun huAL1=>by
      have hsub:({c,cL1,cL2}:Finset (Fin 6))⊆univ.filter fun y=>u∈g.A y:=fun y hy=>by
       simp only [mi_,ms_] at hy;rcases hy with rfl|rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have hle:=clc hsub;rw [cinm (by simp [hne_cL1,hne_cL2]),cpair hL12,g.hAdeg u huP,if_neg hus] at hle;dsimp only [d2] at hud8;omega
     have hAL1_ge4:4<=(g.A cL1).card:=by
      have hle4:(g.A cL1).card<=4:=(clc (t:=g.P.erase u) (fun z hz=>mer ⟨fun h=>hunotAL1 (h▸hz),g.hAsub cL1 hz⟩)).trans (by rw [ceom huP,g.hP5]);have hwcL1:=(mfp hcL1).2;have havL1:=g.ags u cL1 (g.n8b0 huP hud8 hb0_L1);have hsw:=g.swn huP huA (by omega) hunotAL1 (by dsimp only [cap];omega);rw [hcA22,g.hcAv] at hsw;omega
     have hne_h0L1:h₀≠cL1:=fun h=>by have h1:=(hHp h₀ hh0H).2.1;have h2:=(mfp hcL1).2;rw [h] at h1;omega
     have hne_h0L2:h₀≠cL2:=fun h=>by have h1:=(hHp h₀ hh0H).2.1;have h2:=(mfp hcL2).2;rw [h] at h1;omega
     have hsub4:({c,h₀,cL1,cL2}:Finset (Fin 6))⊆univ:=suniv _;have hsum:=sum_le_sum_of_subset (f:=fun x=>(g.A x).card) hsub4
     rw [sum_insert (by simp [hh0ne.symm,hne_cL1,hne_cL2]),
      sum_insert (by simp [hne_h0L1,hne_h0L2]),
      sum_pair hL12,g.sa12] at hsum;omega
    ·
     have havu2:=g.a2p9 huP hud9 hwc8 (g.nms huA)
     have hdegu_le2:g.dR R u<=2:=by dsimp only [need,d2] at hdegu_le hud9;split_ifs at hdegu_le<;>omega
     have hb1:b=1:=by
      by_contra hne1;have hb0:b=0:=by omega
      have hBemp:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=∅ :=
       eefn.mpr fun w hw=>by
        have hwA:=(mfp hw).1;have hwb:=(mfp hw).2;rw [hAc_eq,mi_,ms_] at hwA;rcases hwA with rfl|rfl<;>omega
      rw [hBemp,cemp] at hb_ge;omega
     have hBeq:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=g.A c :=
      eoscl (fs _ _) (by omega)
     have huB:u∈(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=hBeq.symm▸huA;have hub:=(mfp huB).2
     have hdegu2:g.dR R u=2:=by omega
     have havu_eq2:g.av u c=2:=by omega
     have hex_c':∃ c'∈R.erase c,u∈g.A c':=by
      have heq_er:(R.erase c).filter (fun x=>u∈g.A x)=R.filter (fun x=>x≠c/\u∈g.A x):=by
       ext x;simp only [mf_,me_];tauto
      have hpos:0 < ((R.erase c).filter fun x=>u∈g.A x).card:=by
       rw [heq_er];have:=g.dee hcR huA;omega
      obtain ⟨c',hc'f⟩:=cpp hpos;exact ⟨c',(mfp hc'f).1,(mfp hc'f).2⟩
     obtain ⟨c',hc'E,huAc'⟩:=hex_c'
     have hc'R:=mome hc'E;have hc'ne:c'≠c:=(mep hc'E).1;have hc'H:=hR_subH hc'R
     have hav_c'3:3<=g.av u c':=by
      have:=g.l2h hL2 hcH hc'H hc'ne.symm (g.nms huA) (g.nms huAc');omega
     have hAc'_le2:=g.l2c2 hstuck hL2 hc'R
     obtain ⟨b',hb'_lt,hb'_ge⟩:=g.stw hc'R (hstuck c' hc'R)
     have hunotB':u∉(g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b':=fun h=>by
      have:=(mfp h).2;omega
     have hsubB':((g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b')⊆(g.A c').erase u :=
      fun w hw=>mer ⟨fun heq=>hunotB' (heq▸hw),(mfp hw).1⟩
     have hleB':=clc hsubB';rw [ceom huAc'] at hleB'
     have hb'0:b'=0:=by omega
     obtain ⟨z,hzB'⟩:=cpp (by omega:0 < ((g.A c').filter fun w=>g.av w c'+1<=g.dR R w+b').card)
     have hzE:=hsubB' hzB';have hzA:=mome hzE;have hzb:=(mfp hzB').2;have hzP:=g.hAsub c' hzA
     have hzv:z≠v:=fun heq=>by
      rcases hv_only_cL1 c' (heq▸hzA) with h1|h2
      . exact hc'ne h1
      . exact hL1notR (h2▸hc'R)
     have hzAL2:z∈g.A cL2:=hAL2_eq.symm▸mer ⟨hzv,hzP⟩
     have hdegz_le:g.dR R z+1<=g.need z:=by
      have hsub:insert cL2 (R.filter fun y=>z∈g.A y)⊆univ.filter fun y=>z∈g.A y :=
       isub (mfr ⟨mu_ _,hzAL2⟩) (fun y hy=>mfr ⟨mu_ _,(mfp hy).2⟩)
      have hle:=clc hsub;rw [cinm (fun h=>hL2notR (mfp h).1),g.hAdeg z hzP] at hle;exact hle
     rcases hP5.1 z hzP with h8|h9
     . have hpos:=g.hAval c' z hzA;change 1<=g.av z c' at hpos
       dsimp only [need,d2] at hdegz_le h8;split_ifs at hdegz_le<;>omega
     . have havz2:=g.a2p9 hzP h9 (hHp c' hc'H).2.2.1 (g.nms hzA)
       dsimp only [need,d2] at hdegz_le h9;split_ifs at hdegz_le<;>omega
private lemma l2b2 {R:Finset (Fin 6)} (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) {c:Fin 6} (hcR:c∈R) (hAc2:(g.A c).card=2)
 {v:Fin 13} (hvA:v∈g.A c):g.dR R v < g.av v c+1:=by
 by_contra hle;push Not at hle
 have hR_heavy:=g.nlr hstuck
 have hR_subH:R⊆g.Hv:=fun x hx =>
  mfr ⟨mu_ _,by have:=hR_heavy x hx;have:=g.w_ne5 x;omega⟩
 obtain ⟨_,hL_eq,hHp⟩:=g.l2p hL2
 have hcH:=hR_subH hcR;have hP5:=g.p5f;have hvP:=g.hAsub c hvA
 have h4L:(4:Fin 6)∈g.Lg:=hL_eq.symm▸by simp
 have h5L:(5:Fin 6)∈g.Lg:=hL_eq.symm▸by simp
 have h4notR:(4:Fin 6)∉R:=fun h=>by have:=hR_heavy 4 h;have:=(mfp h4L).2;omega
 have h5notR:(5:Fin 6)∉R:=fun h=>by have:=hR_heavy 5 h;have:=(mfp h5L).2;omega
 have hav2:=g.l2a2 hstuck hL2 hcR hvA;have hdegv_le:=g.dln R hvP
 have hvd9:g.d2 v=9:=by
  rcases hP5.1 v hvP with h8|h9
  . dsimp only [need,d2] at hdegv_le h8;split_ifs at hdegv_le<;>omega
  . exact h9
 have hvs:v≠g.s:=fun h=>by dsimp only [need,d2] at hdegv_le hvd9;rw [if_pos h] at hdegv_le;omega
 have hdegv3:g.dR R v=3:=by dsimp only [need,d2] at hdegv_le hvd9;rw [if_neg hvs] at hdegv_le;omega
 have hav_eq2:g.av v c=2:=by omega
 have hvnot_out:∀ y:Fin 6,y∉R->v∉g.A y:=fun y hyR hvy=>by
  have hsub:insert y (R.filter fun x=>v∈g.A x)⊆univ.filter fun x=>v∈g.A x :=
   isub (mfr ⟨mu_ _,hvy⟩) (fun x hx=>mfr ⟨mu_ _,(mfp hx).2⟩)
  have hle':=clc hsub;rw [cinm (fun h=>hyR (mfp h).1),g.hAdeg v hvP,if_neg hvs] at hle';dsimp only [dR,d2] at hdegv3 hvd9;omega
 have hinS1:(univ.filter fun y:Fin 6=>v∈g.S y).card=1:=by
  rw [g.isc v];have:=g.d439 hvP hvd9;omega
 have hex_cL:∃ cL∈g.Lg,v∉g.S cL:=by
  by_cases hvS4:v∈g.S 4
  . refine ⟨5,h5L,fun hvS5=>?_⟩
    have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun y=>v∈g.S y:=fun y hy=>by
     simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
    have:=clc hsub;rw [cpair (by decide:(4:Fin 6)≠5),hinS1] at this;omega
  . exact ⟨4,h4L,hvS4⟩
 obtain ⟨cL,hcLL,hvSL⟩:=hex_cL
 have hcLnotR:cL∉R:=fun h=>by have:=hR_heavy cL h;have:=(mfp hcLL).2;omega
 have hvnotAL:v∉g.A cL:=hvnot_out cL hcLnotR
 have hAL_eq:g.A cL=g.P.erase v:=by
  have hsub:g.A cL⊆g.P.erase v:=fun z hz=>mer ⟨fun h=>hvnotAL (h▸hz),g.hAsub cL hz⟩;have hle4:(g.A cL).card<=4:=(clc hsub).trans (by rw [ceom hvP,g.hP5]);have hwcL4:=(mfp hcLL).2;have havL:=g.ags v cL hvSL;have hsw:=g.swn hvP hvA (by omega) hvnotAL (by dsimp only [cap];omega)
  have hge4:4<=(g.A cL).card:=by
   rcases g.cac with ⟨_,hcA⟩|⟨_,hcA⟩<;>(rw [hcA,g.hcAv] at hsw;omega)
  exact eoscl hsub (by rw [ceom hvP,g.hP5];omega)
 have her2:((R.erase c).filter fun x=>v∈g.A x).card=2:=by
  have heq_er:(R.erase c).filter (fun x=>v∈g.A x)=R.filter (fun x=>x≠c/\v∈g.A x):=by
   ext x;simp only [mf_,me_];tauto
  rw [heq_er];have:=g.dee hcR hvA;omega
 obtain ⟨c₁,hc1f,c₂,hc2f,hc12⟩:=oltc.mp (by omega:1 < ((R.erase c).filter fun x=>v∈g.A x).card)
 have hci_hit:∀ x∈(R.erase c).filter fun y=>v∈g.A y,
  ∃ p∈(g.P9.erase g.s).erase v,p∈g.A x/\g.av p x=2:=by
  intro x hxf
  have hxE:=(mfp hxf).1;have hvAx:=(mfp hxf).2;have hxR:=mome hxE;have hxne:x≠c:=(mep hxE).1;have hxH:=hR_subH hxR
  have havx3:3<=g.av v x:=by
   have:=g.l2h hL2 hcH hxH hxne.symm (g.nms hvA) (g.nms hvAx);omega
  have hAx_le2:=g.l2c2 hstuck hL2 hxR
  obtain ⟨bx,hbx_lt,hbx_ge⟩:=g.stw hxR (hstuck x hxR)
  have hbx1:bx=1:=by
   by_contra hne1;have hbx0:bx=0:=by omega
   have hvnotBx:v∉(g.A x).filter fun w=>g.av w x+1<=g.dR R w+bx:=fun h=>by
    have:=(mfp h).2;omega
   have hsubBx:((g.A x).filter fun w=>g.av w x+1<=g.dR R w+bx)⊆(g.A x).erase v :=
    fun w hw=>mer ⟨fun heq=>hvnotBx (heq▸hw),(mfp hw).1⟩
   obtain ⟨z,hzBx⟩:=cpp (by omega:0 < ((g.A x).filter fun w=>g.av w x+1<=g.dR R w+bx).card)
   have hzE:=hsubBx hzBx;have hzv:z≠v:=(mep hzE).1;have hzA:=mome hzE;have hzb:=(mfp hzBx).2;have hzP:=g.hAsub x hzA;have hzAL:z∈g.A cL:=hAL_eq.symm▸mer ⟨hzv,hzP⟩
   have hdegz_le:g.dR R z+1<=g.need z:=by
    have hsub:insert cL (R.filter fun y=>z∈g.A y)⊆univ.filter fun y=>z∈g.A y :=
     isub (mfr ⟨mu_ _,hzAL⟩) (fun y hy=>mfr ⟨mu_ _,(mfp hy).2⟩)
    have hle':=clc hsub;rw [cinm (fun h=>hcLnotR (mfp h).1),g.hAdeg z hzP] at hle';exact hle'
   have havz2:=g.l2a2 hstuck hL2 hxR hzA
   rcases hP5.1 z hzP with h8|h9
   . dsimp only [need,d2] at hdegz_le h8;split_ifs at hdegz_le<;>omega
   . dsimp only [need,d2] at hdegz_le h9;split_ifs at hdegz_le<;>omega
  have hAx_eq2:(g.A x).card=2:=by omega
  have hBxeq:((g.A x).filter fun w=>g.av w x+1<=g.dR R w+bx)=g.A x :=
   eoscl (fs _ _) (by omega)
  obtain ⟨p,hpE⟩:=cpp (by rw [ceom hvAx,hAx_eq2];omega:0 < ((g.A x).erase v).card)
  have hpv:p≠v:=(mep hpE).1;have hpA:=mome hpE;have hpP:=g.hAsub x hpA;have hpAL:p∈g.A cL:=hAL_eq.symm▸mer ⟨hpv,hpP⟩
  have hdegp_le:g.dR R p+1<=g.need p:=by
   have hsub:insert cL (R.filter fun y=>p∈g.A y)⊆univ.filter fun y=>p∈g.A y :=
    isub (mfr ⟨mu_ _,hpAL⟩) (fun y hy=>mfr ⟨mu_ _,(mfp hy).2⟩)
   have hle':=clc hsub;rw [cinm (fun h=>hcLnotR (mfp h).1),g.hAdeg p hpP] at hle';exact hle'
  have hpB:p∈(g.A x).filter fun w=>g.av w x+1<=g.dR R w+bx:=hBxeq.symm▸hpA;have hpb:=(mfp hpB).2;have havp2:=g.l2a2 hstuck hL2 hxR hpA
  have hpd9:g.d2 p=9:=by
   rcases hP5.1 p hpP with h8|h9
   . dsimp only [need,d2] at hdegp_le h8;split_ifs at hdegp_le<;>omega
   . exact h9
  have hps:p≠g.s:=fun h=>by dsimp only [need,d2] at hdegp_le hpd9;rw [if_pos h] at hdegp_le;omega
  have havp_eq2:g.av p x=2:=by dsimp only [need,d2] at hdegp_le hpd9;rw [if_neg hps] at hdegp_le;omega
  exact ⟨p,mer ⟨hpv,mer ⟨hps,mfr ⟨hpP,hpd9⟩⟩⟩,hpA,havp_eq2⟩
 obtain ⟨p₁,hp1m,hp1A,havp1⟩:=hci_hit c₁ hc1f
 obtain ⟨p₂,hp2m,hp2A,havp2⟩:=hci_hit c₂ hc2f
 have hcard1:((g.P9.erase g.s).erase v).card=1:=by
  rw [ceom (mer ⟨hvs,mfr ⟨hvP,hvd9⟩⟩),
   ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),hP5.2.1]
 have hp12:p₁=p₂:=by
  obtain ⟨w₀,hw₀⟩:=ce1_.mp hcard1
  rw [hw₀,ms_] at hp1m hp2m;exact hp1m.trans hp2m.symm
 have hp1d9:g.d2 p₁=9:=(mfp (mome (mome hp1m))).2;have hc1H:=hR_subH (mome (mfp hc1f).1);have hc2H:=hR_subH (mome (mfp hc2f).1);have hadd:=g.l2h hL2 hc1H hc2H hc12 (g.nms hp1A) (g.nms (hp12▸hp2A));rw [hp12] at havp1 hadd hp1d9;omega
private lemma rl2ok {R:Finset (Fin 6)} (hRne:R.Nonempty) (hstuck:∀ x∈R,¬ g.CanLast R x)
 (hL2:g.Lg.card=2) :
 2<=R.card/\(g.PR R).card=2/\∀ c∈R,∀ v∈g.A c,2<=g.av v c:=by
 have hR_heavy:=g.nlr hstuck
 have hR_subH:R⊆g.Hv:=fun x hx =>
  mfr ⟨mu_ _,by have:=hR_heavy x hx;have:=g.w_ne5 x;omega⟩
 obtain ⟨_,hL_eq,hHp⟩:=g.l2p hL2
 have hP5:=g.p5f
 have h4L:(4:Fin 6)∈g.Lg:=hL_eq.symm▸by simp
 have h5L:(5:Fin 6)∈g.Lg:=hL_eq.symm▸by simp
 have h4notR:(4:Fin 6)∉R:=fun h=>by have:=hR_heavy 4 h;have:=(mfp h4L).2;omega
 have h5notR:(5:Fin 6)∉R:=fun h=>by have:=hR_heavy 5 h;have:=(mfp h5L).2;omega
 have hav_ge2:∀ c∈R,∀ v∈g.A c,2<=g.av v c :=
  fun c hcR v hvA=>g.l2a2 hstuck hL2 hcR hvA
 have hav_le_deg:∀ c∈R,∀ v∈g.A c,g.av v c<=g.dR R v:=by
  intro c hcR v hvA
  have hAc_le2:=g.l2c2 hstuck hL2 hcR
  obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
  by_cases hAc2:(g.A c).card=2
  . have hb1:b=1:=by
     by_contra hne1;have hb0:b=0:=by omega
     obtain ⟨w,hwB⟩:=cpp (by omega:0 < ((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b).card)
     have:=g.l2b2 hstuck hL2 hcR hAc2 (mfp hwB).1;have:=(mfp hwB).2;omega
    have hBeq:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=g.A c :=
     eoscl (fs _ _) (by omega)
    have hvB:v∈(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=hBeq.symm▸hvA;have:=(mfp hvB).2;omega
  . have hAc1:(g.A c).card=1:=by have:=cpr_ ⟨v,hvA⟩;omega
    have hBeq:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)=g.A c :=
     eoscl (fs _ _) (by omega)
    have hvB:v∈(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=hBeq.symm▸hvA;have:=(mfp hvB).2;omega
 have hdeg_ge2:∀ v∈g.PR R,2<=g.dR R v:=fun v hv=>by
  obtain ⟨c,hcR,hvA⟩:=mbu_.mp hv
  have:=hav_ge2 c hcR v hvA;have:=hav_le_deg c hcR v hvA;omega
 have hR_ge2:2<=R.card:=by
  obtain ⟨c0,hc0R⟩:=hRne
  obtain ⟨v0,hv0A⟩:=g.anes hc0R (hstuck c0 hc0R)
  have h2:=hdeg_ge2 v0 (mbu_.mpr ⟨c0,hc0R,hv0A⟩);exact h2.trans (clc (fs _ _))
 have hd8_of_deg2:∀ v∈g.PR R,g.dR R v=2->g.d2 v=8:=by
  intro v hv hdeg2
  obtain ⟨c₁,hc1f,c₂,hc2f,hc12⟩:=oltc.mp (by dsimp only [dR] at hdeg2;omega:1 < (R.filter fun x=>v∈g.A x).card)
  have hc1R:=(mfp hc1f).1;have hv1:=(mfp hc1f).2;have hc2R:=(mfp hc2f).1;have hv2:=(mfp hc2f).2;have hav1_le:=hav_le_deg c₁ hc1R v hv1;have hav2_le:=hav_le_deg c₂ hc2R v hv2
  have hadd:=g.l2h hL2 (hR_subH hc1R) (hR_subH hc2R) hc12
   (g.nms hv1) (g.nms hv2)
  have hvP:=g.hAsub c₁ hv1
  rcases hP5.1 v hvP with h8|h9;exact h8;omega
 have hs_not_PR:g.s∉g.PR R:=fun hsPR=>by
  have h2:=hdeg_ge2 g.s hsPR;have hsd9:g.d2 g.s=9:=hP5.2.2.2.1;have hle:=g.dln R g.hsP;dsimp only [need] at hle;rw [if_pos rfl,hsd9] at hle;have:=hd8_of_deg2 g.s hsPR (by omega);omega
 have hdeg_P9:∀ p∈g.PR R,g.d2 p=9->g.dR R p=3:=fun p hp h9=>by
  have h2:=hdeg_ge2 p hp
  have hpP:p∈g.P:=by obtain ⟨c,_,hvA⟩:=mbu_.mp hp;exact g.hAsub c hvA
  have hle:=g.dln R hpP;have hne:p≠g.s:=fun h=>hs_not_PR (h▸hp);dsimp only [need] at hle;rw [if_neg hne,h9] at hle
  by_cases h2eq:g.dR R p=2;· have:=hd8_of_deg2 p hp h2eq;omega
  . omega
 have hdeg_P8:∀ q∈g.PR R,g.d2 q=8->g.dR R q=2:=fun q hq h8=>by
  have h2:=hdeg_ge2 q hq
  have hqP:q∈g.P:=by obtain ⟨c,_,hvA⟩:=mbu_.mp hq;exact g.hAsub c hvA
  have hle:=g.dln R hqP;have hne:q≠g.s:=fun h=>hs_not_PR (h▸hq);dsimp only [need,d2] at hle h8;rw [if_neg hne] at hle;omega
 have hPR_ne1:(g.PR R).card≠1:=fun h1=>by
  obtain ⟨v,hv_eq⟩:=ce1_.mp h1
  have hAll_eq:∀ c∈R,g.A c={v}:=fun c hcR=>by
   obtain ⟨w,hwA⟩:=g.anes hcR (hstuck c hcR)
   have hsub:g.A c⊆{v}:=fun z hz=>hv_eq▸mbu_.mpr ⟨c,hcR,hz⟩;exact eoscl hsub (by rw [csg];exact cpr_ ⟨w,hwA⟩)
  obtain ⟨c₁,hc1R,c₂,hc2R,hc12⟩:=oltc.mp (by omega:1 < R.card)
  have hv1:v∈g.A c₁:=hAll_eq c₁ hc1R▸mss v;have hv2:v∈g.A c₂:=hAll_eq c₂ hc2R▸mss v
  have hav_le2:∀ c∈R,g.av v c<=2:=fun c hcR=>by
   obtain ⟨b,hb_lt,hb_ge⟩:=g.stw hcR (hstuck c hcR)
   have hAc1:(g.A c).card=1:=by rw [hAll_eq c hcR,csg]
   have hb0:b=0:=by omega
   have hBeq:((g.A c).filter fun w=>g.av w c+1<=g.dR R w+b)={v} :=
    (eoscl (by rw [hAll_eq c hcR];exact fs _ _) (by rw [csg];omega))
   have hvB:v∈(g.A c).filter fun w=>g.av w c+1<=g.dR R w+b:=hBeq.symm▸mss v;have hwb:=(mfp hvB).2;have hle:=g.dln R (g.hAsub c₁ hv1)
   rcases hP5.1 v (g.hAsub c₁ hv1) with h8|h9
   . dsimp only [need,d2] at hle h8;split_ifs at hle<;>omega
   . dsimp only [need,d2] at hle h9;split_ifs at hle<;>omega
  have h1_le:=hav_le2 c₁ hc1R;have h2_le:=hav_le2 c₂ hc2R
  have hadd:=g.l2h hL2 (hR_subH hc1R) (hR_subH hc2R) hc12
   (g.nms hv1) (g.nms hv2)
  obtain ⟨b₁,hb1_lt,hb1_ge⟩:=g.stw hc1R (hstuck c₁ hc1R)
  have hAc1:(g.A c₁).card=1:=by rw [hAll_eq c₁ hc1R,csg]
  have hB1eq:((g.A c₁).filter fun w=>g.av w c₁+1<=g.dR R w+b₁)={v} :=
   eoscl (by rw [hAll_eq c₁ hc1R];exact fs _ _) (by rw [csg];omega)
  have hvB1:v∈(g.A c₁).filter fun w=>g.av w c₁+1<=g.dR R w+b₁:=hB1eq.symm▸mss v;have hwb1:=(mfp hvB1).2;have hav1_2:=hav_ge2 c₁ hc1R v hv1;have hvP:=g.hAsub c₁ hv1;have hdeg_le:=g.dln R hvP
  rcases hP5.1 v hvP with h8|h9
  . dsimp only [need,d2] at hdeg_le h8;split_ifs at hdeg_le<;>omega
  . omega
 have hPR_le2:(g.PR R).card<=2:=by
  by_contra hgt;push Not at hgt
  let PR9:=(g.PR R).filter fun v=>g.d2 v=9
  let PR8:=(g.PR R).filter fun v=>g.d2 v=8
  have hdisj:Disjoint PR9 PR8:=dlp fun v h1 h2=>by
   have:=(mfp h1).2;have:=(mfp h2).2;omega
  have hunion:PR9∪PR8=g.PR R:=by
   ext v;simp only [PR9,PR8,mn_,mf_]
   exact ⟨fun h=>by rcases h with ⟨h,_⟩|⟨h,_⟩<;>exact h,
    fun hv=>by
     have hvP:v∈g.P:=by obtain ⟨c,_,hvA⟩:=mbu_.mp hv;exact g.hAsub c hvA
     rcases hP5.1 v hvP with h8|h9;exact Or.inr ⟨hv,h8⟩;exact Or.inl ⟨hv,h9⟩⟩
  have hPR_split:PR9.card+PR8.card=(g.PR R).card:=by rw [← cuod hdisj,hunion]
  have hPR9_sub:PR9⊆g.P9.erase g.s:=fun v hv=>by
   have hvPR:=(mfp hv).1;have h9:=(mfp hv).2
   have hvP:v∈g.P:=by obtain ⟨c,_,hvA⟩:=mbu_.mp hvPR;exact g.hAsub c hvA
   exact mer ⟨fun h=>hs_not_PR (h▸hvPR),mfr ⟨hvP,h9⟩⟩
  have hPR8_sub:PR8⊆g.P8:=fun v hv=>by
   have hvPR:=(mfp hv).1;have h8:=(mfp hv).2
   have hvP:v∈g.P:=by obtain ⟨c,_,hvA⟩:=mbu_.mp hvPR;exact g.hAsub c hvA
   exact mfr ⟨hvP,h8⟩
  have hPR9_le2:PR9.card<=2:=(clc hPR9_sub).trans
   (by rw [ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),hP5.2.1])
  have hPR8_le2:PR8.card<=2:=(clc hPR8_sub).trans (by omega)
  have hdc:∑ v∈g.PR R,g.dR R v=∑ c∈R,(g.A c).card:=by
   calc ∑ v∈g.PR R,g.dR R v
     = ∑ v∈g.PR R,∑ c∈R,(if v∈g.A c then 1 else 0) :=
      sc_ rfl fun v _=>by dsimp only [dR];rw [card_filter]
    _ = ∑ c∈R,∑ v∈g.PR R,(if v∈g.A c then 1 else 0):=sum_comm
    _ = ∑ c∈R,(g.A c).card:=sc_ rfl fun c hcR=>by
     rw [← card_filter]
     congr 1;ext v;simp only [mf_]
     exact ⟨fun h=>h.2,fun hvA=>⟨mbu_.mpr ⟨c,hcR,hvA⟩,hvA⟩⟩
  have hsum_deg:∑ v∈g.PR R,g.dR R v=3*PR9.card+2*PR8.card:=by
   rw [← hunion,sum_union hdisj,
    sc_ rfl (fun v hv=>hdeg_P9 v (mfp hv).1 (mfp hv).2),
    sc_ rfl (fun v hv=>hdeg_P8 v (mfp hv).1 (mfp hv).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul];dsimp only [PR9,PR8];omega
  have hsum_R_le:∑ c∈R,(g.A c).card<=2*R.card:=by
   calc ∑ c∈R,(g.A c).card<=∑ _c∈R,2:=sls_ fun c hcR=>g.l2c2 hstuck hL2 hcR
    _ = 2*R.card:=by rw [sum_const,smul_eq_mul];omega
  have hH4:g.Hv.card=4:=by have:=g.lhc;omega
  have hR_le4:R.card<=4:=(clc hR_subH).trans (by omega);have hR_eqH:R=g.Hv:=eoscl hR_subH (by omega)
  by_cases hPR9_eq1:PR9.card=1
  ·
   have hex_p2:∃ p₂∈g.P9.erase g.s,p₂∉PR9:=by
    have hpos:0 < ((g.P9.erase g.s) \ PR9).card:=by
     rw [csos hPR9_sub,ceom (mfr ⟨g.hsP,hP5.2.2.2.1⟩),hP5.2.1];omega
    obtain ⟨p₂,hp2s⟩:=cpp hpos;exact ⟨p₂,(mdp hp2s).1,(mdp hp2s).2⟩
   obtain ⟨p₂,hp2m,hp2not⟩:=hex_p2
   have hp2s:p₂≠g.s:=(mep hp2m).1;have hp2P:=(mfp (mome hp2m)).1;have hp2d9:=(mfp (mome hp2m)).2
   have hsubL:univ.filter (fun y:Fin 6=>p₂∈g.A y)⊆g.Lg:=fun y hy=>by
    by_contra hynotL
    have hyR:y∈R:=hR_eqH.symm▸mfr ⟨mu_ _,by have:=g.w_ne5 y;simp only [Lg,mf_,mu_,ta_] at hynotL;omega⟩
    exact hp2not (mfr ⟨mbu_.mpr ⟨y,hyR,(mfp hy).2⟩,hp2d9⟩)
   have hle:=clc hsubL;rw [g.hAdeg p₂ hp2P,if_neg hp2s,hL2] at hle;dsimp only [d2] at hp2d9;omega
  ·
   have hPR9_eq2:PR9.card=2:=by omega
   have hPR8_eq1:PR8.card=1:=by omega
   have hall_Ac2:∀ c∈R,(g.A c).card=2:=fun c hcR=>by
    by_contra hne2
    have hle1:(g.A c).card<=1:=by have:=g.l2c2 hstuck hL2 hcR;omega
    have hsum_lt:∑ x∈R,(g.A x).card < 2*R.card:=by
     rw [← ase_ _ _ hcR]
     have her:∑ x∈R.erase c,(g.A x).card<=2*(R.erase c).card:=by
      calc ∑ x∈R.erase c,(g.A x).card<=∑ _x∈R.erase c,2 :=
        sls_ fun x hx=>g.l2c2 hstuck hL2 (mome hx)
       _ = 2*(R.erase c).card:=by rw [sum_const,smul_eq_mul];omega
     rw [ceom hcR] at her;omega
    omega
   have hPR_notL:∀ cL∈g.Lg,∀ v∈g.PR R,v∉g.A cL:=by
    intro cL hcLL v hvPR hvAL
    have hcLnotR:cL∉R:=fun h=>by have:=hR_heavy cL h;have:=(mfp hcLL).2;omega
    have hvP:v∈g.P:=by obtain ⟨c,_,hvA⟩:=mbu_.mp hvPR;exact g.hAsub c hvA
    have hvs:v≠g.s:=fun h=>hs_not_PR (h▸hvPR)
    have hsub:insert cL (R.filter fun y=>v∈g.A y)⊆univ.filter fun y=>v∈g.A y :=
     isub (mfr ⟨mu_ _,hvAL⟩) (fun y hy=>mfr ⟨mu_ _,(mfp hy).2⟩)
    have hle:=clc hsub;rw [cinm (fun h=>hcLnotR (mfp h).1),g.hAdeg v hvP,if_neg hvs] at hle
    rcases hP5.1 v hvP with h8|h9
    . have:=hdeg_P8 v hvPR h8;dsimp only [dR,d2] at this h8;omega
    . have:=hdeg_P9 v hvPR h9;dsimp only [dR,d2] at this h9;omega
   have hAL_le2:∀ cL∈g.Lg,(g.A cL).card<=2:=fun cL hcLL=>by
    have hsub:g.A cL⊆g.P \ g.PR R:=fun v hv=>mdr ⟨g.hAsub cL hv,fun hvPR=>hPR_notL cL hcLL v hvPR hv⟩
    have hPRsubP:g.PR R⊆g.P:=fun v hv=>by obtain ⟨c,_,hvA⟩:=mbu_.mp hv;exact g.hAsub c hvA
    have hle:=clc hsub;rw [csos hPRsubP,g.hP5] at hle;omega
   obtain ⟨p₁,hp1f⟩:=cpp (by omega:0 < PR9.card)
   have hp1PR:=(mfp hp1f).1;have hp1d9:=(mfp hp1f).2
   obtain ⟨c,hcR,hp1Ac⟩:=mbu_.mp hp1PR
   have hp1P:=g.hAsub c hp1Ac
   have hinS1:(univ.filter fun y:Fin 6=>p₁∈g.S y).card=1:=by
    rw [g.isc p₁];have:=g.d439 hp1P hp1d9;omega
   have hex_cL:∃ cL∈g.Lg,p₁∉g.S cL:=by
    by_cases h4S:p₁∈g.S 4
    . refine ⟨5,h5L,fun h5S=>?_⟩
      have hsub:({4,5}:Finset (Fin 6))⊆univ.filter fun y=>p₁∈g.S y:=fun y hy=>by
       simp only [mi_,ms_] at hy;rcases hy with rfl|rfl<;>exact mfr ⟨mu_ _,by assumption⟩
      have:=clc hsub;rw [cpair (by decide:(4:Fin 6)≠5),hinS1] at this;omega
    . exact ⟨4,h4L,h4S⟩
   obtain ⟨cL,hcLL,hp1SL⟩:=hex_cL
   have hAc2:=hall_Ac2 c hcR;have hAL2:=hAL_le2 cL hcLL;have hwcL4:=(mfp hcLL).2
   have hnecL:c≠cL:=fun heq=>by have:=(hHp c (hR_subH hcR)).2.1;rw [heq] at this;omega
   have hav_le3:g.av p₁ c<=3:=(hav_le_deg c hcR p₁ hp1Ac).trans (by rw [hdeg_P9 p₁ hp1PR hp1d9])
   have havL5:5<=g.av p₁ cL:=by have:=g.ags p₁ cL hp1SL;omega
   have hsw:=g.swn hp1P hp1Ac (by omega) (hPR_notL cL hcLL p₁ hp1PR) (by dsimp only [cap];omega)
   rcases g.cac with ⟨_,hcA⟩|⟨_,hcA⟩<;>(rw [hcA,g.hcAv] at hsw;omega)
 have hPR_pos:1<=(g.PR R).card:=by
  obtain ⟨c0,hc0R⟩:=hRne
  obtain ⟨v0,hv0A⟩:=g.anes hc0R (hstuck c0 hc0R)
  exact cpr_ ⟨v0,mbu_.mpr ⟨c0,hc0R,hv0A⟩⟩
 exact ⟨hR_ge2,by omega,hav_ge2⟩
private lemma bp_l2 (hL2:g.Lg.card=2) :
 ∃ N0:Fin 6->Finset B13,
  (∀ c,N0 c⊆g.L.filter fun e=>e.card=2) ∧
  (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂->Disjoint e₁ e₂) ∧
  (∀ (B:↑g.L3) (e:B13),e∈N0 (g.c3 B)->Disjoint B.1 e) ∧
  (∀ c₁ c₂,c₁≠c₂->Disjoint (N0 c₁) (N0 c₂)) ∧
  (∀ v∈g.P,g.need v<=((g.L.filter fun e=>e.card=2/\v∈e)∩univ.biUnion N0).card):=by
 obtain ⟨R,m,cols,hcols_inj,hcols_out,hcols_surj,hstuck,hpeel⟩ :=
  epoc g.CanLast
 have hbase:∃ N_base:Fin 6->Finset B13,
  (∀ c,N_base c⊆g.L.filter fun e=>e.card=2) ∧
  (∀ c,∀ e₁∈N_base c,∀ e₂∈N_base c,e₁≠e₂->Disjoint e₁ e₂) ∧
  (∀ c,∀ e∈N_base c,Disjoint e (g.S c)) ∧
  (∀ c₁ c₂,c₁≠c₂->Disjoint (N_base c₁) (N_base c₂)) ∧
  (∀ c,c∉R->N_base c=∅) ∧
  (∀ c∈R,∀ v∈g.A c,∃ e∈N_base c,v∈e):=by
  by_cases hRne:R.Nonempty
  . obtain ⟨hR2,hPR2,hav2⟩:=g.rl2ok hRne hstuck hL2
    obtain ⟨v₁,v₂,hv12,hv12eq⟩:=card_eq_two.mp hPR2
    have hR_heavy:=g.nlr hstuck
    have hR_subH:R⊆g.Hv:=fun x hx =>
     mfr ⟨mu_ _,by have:=hR_heavy x hx;have:=g.w_ne5 x;omega⟩
    have hHp:=(g.l2p hL2).2.2;have hP5:=g.p5f
    refine bmtv g.L g.hlin g.S R g.A v₁ v₂ hv12
     (fun c hcR v hvA=>hv12eq▸mbu_.mpr ⟨c,hcR,hvA⟩)
     (fun c _ v hvA=>g.nms hvA)
     ⟨hR2,hav2,fun v _ c₁ hc1R c₂ hc2R hc12 hv1 _=>?_⟩
    have hub:=aupb g.L g.L3 g.hL3_def g.hlin g.c3 g.S g.hS_def v c₁ c₂ hc12
    have hm1:(g.L3.attach.filter fun A=>g.c3 A=c₁).card=2:=by
     rw [cbcab g.L g.L3 g.hL3_def g.hb4 g.c3 c₁,← g.ha_def c₁,← g.hb_def c₁];exact (hHp c₁ (hR_subH hc1R)).1
    have hm2:(g.L3.attach.filter fun A=>g.c3 A=c₂).card=2:=by
     rw [cbcab g.L g.L3 g.hL3_def g.hb4 g.c3 c₂,← g.ha_def c₂,← g.hb_def c₂];exact (hHp c₂ (hR_subH hc2R)).1
    rw [hm1,hm2] at hub;have hvP:=g.hAsub c₁ hv1;have hdeg_le:=g.dln R hvP
    rcases hP5.1 v hvP with h8|h9
    . dsimp only [dR,need,d2] at hdeg_le h8 ⊢;split_ifs at hdeg_le<;>omega
    . dsimp only [dR,need,d2] at hdeg_le h9 ⊢;split_ifs at hdeg_le<;>omega
  . rw [not_nonempty_iff_eq_empty] at hRne
    exact ⟨fun _=>∅,fun _=>esub _,fun _ _ h=>absurd h (nme _),
     fun _ _ h=>absurd h (nme _),fun _ _ _=>del _,fun _ _=>rfl,
     fun _ hc=>absurd (hRne▸hc) (nme _)⟩
 obtain ⟨N_base,hNb_sub,hNb_match,hNb_disjS,hNb_pdisj,hNb_out,hNb_cov⟩:=hbase
 let needP : Fin 13->ℕ:=fun v=>if v∈g.P then g.need v else 0
 have hneedP:∀ v:Fin 13,needP v ≤
  (R.filter fun c=>v∈g.A c).card+(univ.filter fun t:Fin m=>v∈g.A (cols t)).card:=by
  intro v;dsimp only [needP];split_ifs with hvP
  . have himg_eq:(univ.filter fun t:Fin m=>v∈g.A (cols t)).image cols =
     (univ \ R).filter fun c=>v∈g.A c:=by
     ext c;simp only [mim_,mf_,mu_,ta_,md_]
     constructor
     . rintro ⟨t,ht,rfl⟩;exact ⟨hcols_out t,ht⟩
     . rintro ⟨hc_out,hvA⟩;obtain ⟨t,rfl⟩:=hcols_surj c hc_out;exact ⟨t,hvA,rfl⟩
    have hcard_img:(univ.filter fun t:Fin m=>v∈g.A (cols t)).card =
     ((univ \ R).filter fun c=>v∈g.A c).card:=by
     rw [← himg_eq,cioi _ hcols_inj]
    have hdisj:Disjoint (R.filter fun c=>v∈g.A c) ((univ \ R).filter fun c=>v∈g.A c) :=
     dlp fun c h1 h2=>(mdp (mfp h2).1).2 (mfp h1).1
    have hunion:(R.filter fun c=>v∈g.A c)∪((univ \ R).filter fun c=>v∈g.A c) =
     univ.filter fun c:Fin 6=>v∈g.A c:=by
     ext c;simp only [mn_,mf_,md_,mu_,ta_]
     by_cases hcR:c∈R<;>tauto
    rw [hcard_img,← cuod hdisj,hunion,g.hAdeg v hvP]
  . omega
 have hstair:∀ t:Fin m,∃ (r:ℕ) (f:Fin r->Fin 13),
  Function.Injective f/\g.A (cols t)=univ.image f ∧
  ∀ i:Fin r,
   (i.1+1)+((R.filter fun c=>f i∈g.A c).card +
    (univ.filter fun t':Fin m=>t'.1 < t.1/\f i∈g.A (cols t')).card) ≤
   ((g.L.filter fun e=>e.card=2/\f i∈e).filter fun e=>Disjoint e (g.S (cols t))).card:=by
  intro t
  let U:=R∪(univ.filter fun t':Fin m=>t'.1<=t.1).image cols
  let prev:Fin 13->ℕ:=fun v =>
   (R.filter fun c=>v∈g.A c).card+(univ.filter fun t':Fin m=>t'.1 < t.1/\v∈g.A (cols t')).card
  have hprev_eq:∀ v:Fin 13,(U.filter fun c'=>c'≠cols t/\v∈g.A c').card=prev v:=fun v=>by
   have himg:(univ.filter fun t':Fin m=>t'.1 < t.1/\v∈g.A (cols t')).image cols =
    ((univ.filter fun t':Fin m=>t'.1<=t.1).image cols).filter fun c'=>c'≠cols t/\v∈g.A c':=by
    ext c;simp only [mim_,mf_,mu_,ta_]
    constructor
    . rintro ⟨t',⟨hlt,hvA⟩,rfl⟩
      exact ⟨⟨t',by omega,rfl⟩,fun h=>by have:=hcols_inj h;omega,hvA⟩
    . rintro ⟨⟨t',hle,rfl⟩,hne,hvA⟩
      have hlt:t'.1 < t.1:=by
       by_contra hge;exact hne (congrArg cols (Fin.ext (by omega)))
      exact ⟨t',⟨hlt,hvA⟩,rfl⟩
   have hdisj:Disjoint (R.filter fun c'=>v∈g.A c')
    (((univ.filter fun t':Fin m=>t'.1<=t.1).image cols).filter fun c'=>c'≠cols t/\v∈g.A c') :=
    dlp fun c h1 h2=>by
     obtain ⟨t',_,rfl⟩:=mim_.mp (mfp h2).1
     exact hcols_out t' (mfp h1).1
   have hunion:U.filter (fun c'=>c'≠cols t/\v∈g.A c') =
    (R.filter fun c'=>v∈g.A c') ∪
    (((univ.filter fun t':Fin m=>t'.1<=t.1).image cols).filter fun c'=>c'≠cols t/\v∈g.A c'):=by
    ext c;simp only [U,mf_,mn_]
    constructor
    . rintro ⟨hR|hI,hne,hvA⟩
      . exact Or.inl ⟨hR,hvA⟩
      . exact Or.inr ⟨hI,hne,hvA⟩
    . rintro (⟨hR,hvA⟩|⟨hI,hne,hvA⟩)
      . exact ⟨Or.inl hR,fun h=>hcols_out t (h▸hR),hvA⟩
      . exact ⟨Or.inr hI,hne,hvA⟩
   rw [hunion,cuod hdisj,← himg,cioi _ hcols_inj]
  let score:Fin 13->ℕ:=fun v=>g.av v (cols t) - prev v
  have hcnt:∀ b:ℕ,((g.A (cols t)).filter fun v=>score v<=b).card<=b:=fun b=>by
   have heq:(g.A (cols t)).filter (fun v=>score v<=b) =
    (g.A (cols t)).filter fun v=>g.av v (cols t) < (U.filter fun c'=>c'≠cols t/\v∈g.A c').card+(b+1):=by
    ext v;simp only [mf_,score,hprev_eq v];exact and_congr_right fun _=>by omega
   rw [heq];exact hpeel t b
  obtain ⟨r,f,hfinj,hfimg,hsc⟩:=ese_ (g.A (cols t)) score hcnt
  refine ⟨r,f,hfinj,hfimg,fun i=>?_⟩
  have hi:=hsc i;dsimp only [score,prev,C5.av] at hi;omega
 obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,hN0_pdisj,hN0_cov⟩ :=
  bpfb g.L g.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
   g.A hNb_cov cols hcols_inj hcols_out needP hneedP hstair
 refine ⟨N0,hN0_sub,hN0_match,fun B e he=>?_,hN0_pdisj,fun v hvP=>by
  have:=hN0_cov v;dsimp only [needP] at this;rw [if_pos hvP] at this;exact this⟩
 have hsub:B.1⊆g.S (g.c3 B):=by
  rw [g.hS_def (g.c3 B)];exact subset_biUnion_of_mem (u:=fun X:↑g.L3=>X.1) (mfr ⟨mat_ _ _,rfl⟩)
 exact (hN0_disjS (g.c3 B) e he).symm.mono_left hsub
end C5
end E19N45K6Mid
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
 intro L L3 hsize hlin hcov hMcore hL3eq10 hLlo hLhi hW12 hb4 hn4 hno3 h6c hP5ge
 exfalso
 let d2:=fun v:Fin 13=>(L.filter fun e=>e.card=2/\v∈e).card
 let P:=univ.filter fun v:Fin 13=>8<=d2 v
 have hstar_w:∀ u:Fin 13,u∉P->∀ w:Fin 13,w∉P->u≠w →
  6 - 2 < (2*(L.filter fun b=>b.card=4/\u∈b).card+(L.filter fun b=>b.card=3/\u∈b).card) +
   (2*(L.filter fun b=>b.card=4/\w∈b).card+(L.filter fun b=>b.card=3/\w∈b).card):=by
  intro u hu w hw _
  have hdu7:d2 u<=7:=by by_contra h;exact hu (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hdw7:d2 w<=7:=by by_contra h;exact hw (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have h1:=deg_eq_12_gen L hsize hlin hcov hb4 u;have h2:=deg_eq_12_gen L hsize hlin hcov hb4 w
  change d2 u+3*(L.filter fun b=>b.card=4/\u∈b).card+2*(L.filter fun b=>b.card=3/\u∈b).card=12 at h1
  change d2 w+3*(L.filter fun b=>b.card=4/\w∈b).card+2*(L.filter fun b=>b.card=3/\w∈b).card=12 at h2
  omega
 have hno_over_gen:∀ (N0:Fin 6->Finset (Finset (Fin 13))) (c3:↑L3->Fin 6)
  (N:Fin 6->Finset (Finset (Fin 13))),
  let L2:=L.filter fun e=>e.card=2
  let rem:=fun (F:Fin 6->Finset (Finset (Fin 13))) (v:Fin 13) =>
   ((L.filter fun e=>e.card=2/\v∈e) \ Finset.univ.biUnion F).card
  let Phi:=fun (F:Fin 6->Finset (Finset (Fin 13)))=>∑ v:Fin 13,(rem F v - (13 - 6))
  let Valid:=fun (F:Fin 6->Finset (Finset (Fin 13))) =>
   (∀ c,F c⊆L2) ∧
   (∀ c,∀ e₁∈F c,∀ e₂∈F c,e₁≠e₂->Disjoint e₁ e₂) ∧
   (∀ A,∀ e∈F (c3 A),Disjoint A.1 e) ∧
   (∀ c₁ c₂,c₁≠c₂->Disjoint (F c₁) (F c₂)) ∧
   (∀ v∈P,rem F v<=rem N0 v)
  Valid N →
  (∀ N',Valid N'->100*Phi N+(78 - (Finset.univ.biUnion N).card) ≤
   100*Phi N'+(78 - (Finset.univ.biUnion N').card)) →
  ∀ u:Fin 13,u∉P->rem N u<=13 - 6:=by
  intro N0 c3 N _ rem _ _ _ _ u hu
  have hdu7:d2 u<=7:=by by_contra h;exact hu (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  exact (card_le_card sdiff_subset).trans hdu7
 obtain ⟨c0,hc0,hc0_min,hL2le,hall_ge4⟩:=h6c
 obtain ⟨c3,hc3,hw_sort,hw_eq,ha_le2,hsum_a,hsum_b,_,hw_ge3,hw_le13,hw2_inter,hlight_one,hm_le3_of_w3,hLcard_eq,hw_from_c0,hw_to_c0⟩ :=
  E19N45K6Mid.sgw2 L L3 rfl hb4 hn4 (by change 10<=L3.card;omega) (by change L3.card<=11;omega) hno3 c0 hc0 hc0_min
 dsimp only at hw_sort hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw_le13 hw2_inter hlight_one hm_le3_of_w3 hLcard_eq hw_from_c0 hw_to_c0
 let S:=fun c:Fin 6=>(L3.attach.filter fun A=>c3 A=c).biUnion fun A=>A.1
 let a:=fun c:Fin 6=>(L3.attach.filter fun A=>c3 A=c/\A.1.card=4).card
 let b:=fun c:Fin 6=>(L3.attach.filter fun A=>c3 A=c/\A.1.card=3).card
 let w:=fun c:Fin 6=>(S c).card
 have hn3_5:(L.filter fun x=>x.card=3).card=5:=by
  let L4:=L.filter fun x=>x.card=4
  let L3_3:=L.filter fun x=>x.card=3
  have hu:L3=L4∪L3_3:=by
   ext x;simp only [L3,L4,L3_3,mem_filter,mem_union]
   constructor
   . rintro ⟨hxL,hx3⟩;have:=hb4 x hxL;by_cases h4:x.card=4;exact Or.inl ⟨hxL,h4⟩;exact Or.inr ⟨hxL,by omega⟩
   . rintro (⟨hxL,h4⟩|⟨hxL,h3⟩)<;>exact ⟨hxL,by omega⟩
  have hd:Disjoint L4 L3_3:=disjoint_left.mpr fun x h1 h2=>by
   have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
  have hc:L3.card=L4.card+L3_3.card:=by rw [hu,card_union_of_disjoint hd]
  change L4.card=5 at hn4;change L3_3.card=5;omega
 have hsum_b5:∑ c:Fin 6,b c=5:=by
  change ∑ c:Fin 6,b c=(L.filter fun x=>x.card=3).card at hsum_b;rw [hsum_b,hn3_5]
 have hP5:P.card=5:=by
  have hPb:=E19N45K6Mid.pcb56 L hsize hlin hcov hb4 hn4 hW12 (by change 10<=L3.card;omega) (by change L3.card<=11;omega);dsimp only at hPb;have hle5:=hPb.2.2.2.2.2.1 hn3_5
  change P.card<=5 at hle5;change 5<=P.card at hP5ge;omega
 have hPne:P.Nonempty:=card_pos.mp (by omega)
 obtain ⟨s,hsP,hsmax⟩:=P.exists_max_image d2 hPne
 have hs00:∀ v∈P,d2 v=12->v=s:=fun v hvP h12=>by
  by_contra hne
  have hs12:d2 s=12:=by
   have hge:=h12▸hsmax v hvP;have hd12:=deg_eq_12_gen L hsize hlin hcov hb4 s
   change d2 s+3*(L.filter fun b=>b.card=4/\s∈b).card+2*(L.filter fun b=>b.card=3/\s∈b).card=12 at hd12
   omega
  have hnotW:∀ x:Fin 13,d2 x=12->x∉L3.biUnion id:=fun x hx12 hxW=>by
   obtain ⟨B,hBL3,hxB⟩:=mem_biUnion.mp hxW
   have hBL:=(mem_filter.mp hBL3).1;have hB3:=(mem_filter.mp hBL3).2;have hB4:=hb4 B hBL;have hd12:=deg_eq_12_gen L hsize hlin hcov hb4 x
   change d2 x+3*(L.filter fun b=>b.card=4/\x∈b).card+2*(L.filter fun b=>b.card=3/\x∈b).card=12 at hd12
   by_cases h4:B.card=4
   . have:0 < (L.filter fun b=>b.card=4/\x∈b).card:=card_pos.mpr ⟨B,mem_filter.mpr ⟨hBL,h4,hxB⟩⟩;omega
   . have:0 < (L.filter fun b=>b.card=3/\x∈b).card:=card_pos.mpr ⟨B,mem_filter.mpr ⟨hBL,by omega,hxB⟩⟩;omega
  have hsub:L3.biUnion id⊆(univ.erase v).erase s:=fun x hx =>
   mem_erase.mpr ⟨fun h=>hnotW s hs12 (h▸hx),mem_erase.mpr ⟨fun h=>hnotW v h12 (h▸hx),mem_univ x⟩⟩
  have hle:=card_le_card hsub;rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne,mem_univ s⟩),card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin] at hle;omega
 obtain ⟨A0,hA0sub,hA0val,hA0deg,hA0cap⟩ :=
  E19N45K6Mid.seg_ L L3 rfl hsize hlin hcov hb4 hn4 hW12
   (by change 10<=L3.card;omega) (by change L3.card<=11;omega) hno3
   c3 hc3 S (fun _=>rfl) a b w (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
   hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw2_inter hlight_one hm_le3_of_w3 s hsP hs00
 dsimp only at hA0sub hA0val hA0deg hA0cap
 have hav_le13:∀ (v:Fin 13) (c:Fin 6),
  ((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card<=13:=fun v c=>by
  have hle:((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card ≤
   (L.filter fun e=>e.card=2/\v∈e).card:=card_le_card (filter_subset _ _)
  have hd12:=deg_eq_12_gen L hsize hlin hcov hb4 v
  change (L.filter fun e=>e.card=2/\v∈e).card +
   3*(L.filter fun b=>b.card=4/\v∈b).card +
   2*(L.filter fun b=>b.card=3/\v∈b).card=12 at hd12
  omega
 let cA_val : ℕ:=if w 5=3 then 20 else 22
 obtain ⟨A,hAsub,hAval,hAdeg,hAcap,_,hswap⟩ :=
  E19N45K6Mid.epms P
   (fun v c=>((L.filter fun e=>e.card=2/\v∈e).filter fun e=>Disjoint e (S c)).card)
   (fun v=>if v=s then d2 v - 7 else d2 v - 6)
   (fun c=>2*((13 - w c) / 2))
   hav_le13 cA_val 21 ∅ (fun _=>∅)
   ⟨A0,hA0sub,hA0val,hA0deg,hA0cap,fun _ h=>absurd h (notMem_empty _)⟩
 have hweq:∀ c:Fin 6,w c=4*a c+3*b c:=hw_eq;have hsum_a5:∑ c:Fin 6,a c=5:=hsum_a
 have hw5_fix:w 5=4:=by
  obtain ⟨c0_i,hwc⟩:=hw_to_c0 5
  have hge4:4<=w 5:=by dsimp only [w,S];rw [hwc];convert hall_ge4 c0_i
  have hw5_le4:w 5<=4:=by
   by_contra hgt
   have hall6:∀ c:Fin 6,6<=w c:=fun c=>by
    have h1:=hw_sort c 5 (Fin.le_last c);have h2:=hweq c;change w 5<=w c at h1;omega
   have hsum35:∑ c:Fin 6,w c=35:=by
    calc ∑ c:Fin 6,w c=∑ c:Fin 6,(4*a c+3*b c):=sum_congr rfl fun c _=>hweq c
     _ = 4*∑ c:Fin 6,a c+3*∑ c:Fin 6,b c:=by rw [sum_add_distrib,← mul_sum,← mul_sum]
     _ = 35:=by rw [hsum_a5,hsum_b5]
   have hge36:36<=∑ c:Fin 6,w c:=by
    calc 36=∑ _c:Fin 6,6:=by simp
     _ ≤ ∑ c:Fin 6,w c:=sum_le_sum fun c _=>hall6 c
   omega
  omega
 have hL2_fix:(univ.filter fun c:Fin 6=>w c<=4).card=2:=by
  have hle2:(univ.filter fun c:Fin 6=>w c<=4).card<=2:=by rw [hLcard_eq];exact hL2le
  have hge2:2<=(univ.filter fun c:Fin 6=>w c<=4).card:=by
   by_contra hlt
   have hall6:∀ c:Fin 6,c≠5->6<=w c:=fun c hc5=>by
    have hnot4:¬ w c<=4:=fun hc4=>by
     have hsub:({c,5}:Finset (Fin 6))⊆univ.filter fun x=>w x<=4:=fun x hx=>by
      simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl
      exact mem_filter.mpr ⟨mem_univ _,hc4⟩;exact mem_filter.mpr ⟨mem_univ _,by omega⟩
     have:=card_le_card hsub;rw [card_pair hc5] at this;omega
    have:=hweq c;omega
   have hsm:∑ c:Fin 6,(a c+b c)=10:=by rw [sum_add_distrib,hsum_a5,hsum_b5]
   have hge11:11<=∑ c:Fin 6,(a c+b c):=by
    rw [← add_sum_erase _ _ (mem_univ (5:Fin 6))]
    have h1:1<=a 5+b 5:=by have:=hweq 5;omega
    have h2:10<=∑ c∈univ.erase (5:Fin 6),(a c+b c):=by
     calc 10=∑ _c∈univ.erase (5:Fin 6),2:=by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];rfl
      _ ≤ _:=sum_le_sum fun c hc=>by have:=hall6 c (mem_erase.mp hc).1;have:=hweq c;omega
    omega
   omega
  omega
 let ctx:E19N45K6Mid.C5 :=
  { L:=L,L3:=L3,hL3_def:=rfl,hsize:=hsize,hlin:=hlin,hcov:=hcov,hb4:=hb4,
    hn4:=hn4,hW12:=hW12,hL3_eq10:=hL3eq10,hno3:=hno3,
    c3:=c3,hc3:=hc3,S:=S,hS_def:=fun _=>rfl,a:=a,b:=b,w:=w,
    ha_def:=fun _=>rfl,hb_def:=fun _=>rfl,hw_def:=fun _=>rfl,
    hw_sort:=hw_sort,hw_eq:=hw_eq,ha_le2:=ha_le2,hsum_a:=hsum_a,hsum_b:=hsum_b5,
    hw_ge3:=hw_ge3,hw_le13:=hw_le13,hw2_inter:=hw2_inter,hlight_one:=hlight_one,
    hm_le3_of_w3:=hm_le3_of_w3,s:=s,hsP:=hsP,hsmax:=hsmax,hP5:=hP5,
    A:=A,cA:=cA_val,cAv:=21,hcA:=rfl,hcAv:=rfl,hw5_fix:=hw5_fix,hL2_fix:=hL2_fix,
    hAsub:=hAsub,hAval:=hAval,hAdeg:=hAdeg,hAcap:=hAcap,
    hswap:=fun v hvP c₁ c₂ hne hv1 hav2 hv2 hroom=>(hswap v hvP c₁ c₂ hne (notMem_empty _) (notMem_empty _) hv1 hav2 hv2 hroom).1 }
 obtain ⟨N0,hN0_sub,hN0_match,hN0_disjB,hN0_pdisj,hN0_cov⟩:=ctx.bp_l2 hL2_fix
 refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 N0
  hN0_sub hN0_match hN0_disjB hN0_pdisj P s ?_ ?_ hstar_w (hno_over_gen N0 c3)
 . intro v hv
   have hsp:=card_sdiff_add_card_inter (L.filter fun e=>e.card=2/\v∈e) (univ.biUnion N0)
   have hc : (if v=s then d2 v - 7 else d2 v - 6) ≤
    ((L.filter fun e=>e.card=2/\v∈e)∩univ.biUnion N0).card:=by
    convert hN0_cov v hv
   have hle:((L.filter fun e=>e.card=2/\v∈e) \ univ.biUnion N0).card<=13 - 6:=by
    dsimp only [d2] at hc;split_ifs at hc<;>omega
   convert hle
 . intro v hv hne
   have hsp:=card_sdiff_add_card_inter (L.filter fun e=>e.card=2/\v∈e) (univ.biUnion N0)
   have hc : (if v=s then d2 v - 7 else d2 v - 6) ≤
    ((L.filter fun e=>e.card=2/\v∈e)∩univ.biUnion N0).card:=by
    convert hN0_cov v hv
   have hle:((L.filter fun e=>e.card=2/\v∈e) \ univ.biUnion N0).card<=12 - 6:=by
    dsimp only [d2] at hc;rw [if_neg hne] at hc;omega
   convert hle
end
