import OMAStatements.S_arxiv_2410_17902
/-
Exceptional groups of order p^6. Proof guide for this single-file version.
Short labels keep the full argument within the file size limit.

Start at ExG.combined. A catalogue Bd gives representatives with proofs of
soundness, coverage and pairwise nonisomorphism. The two catalogues split
at faithful degree p^3. Theorem JM converts the classification to encard.

The first part computes faithful degree from the successive intersections
of stabilizers on the central socle. UV bounds the class by four.
In ExG.Laz, exp and log implement the required correspondence at p >= 5.
See bridgeOf, Bq for degree transfer and Bt for isomorphism transfer.

high_count gives 2p+8 classes by examining the possible quotient witnesses.
For the remaining (7p+91)/2, see Coord.XD. The data WF record powers,
brackets of lifts and the action on the Frattini subgroup. NB tests low
degree by separation by linear forms. The central count MH uses ternary_count
and four_count. The two noncentral counts are count3 and binary_count.
-/
open OMA.S_arxiv_2410_17902
noncomputable section
namespace ExG
open Nat renaming card→ nC
open LinearMap renaming ker→ lk
open LinearMap renaming range→ lr
open Submodule renaming span→ spn
open Subgroup renaming center→ sgZ
abbrev Fp:=ZMod
abbrev PP(p:ℕ):=Fact p.Prime
open Function (Injective Surjective Bijective)
alias mA':=map_add
alias mS':=map_sub
alias mM':=map_mul
alias ms':=map_smul
alias mn':=map_nsmul
alias mz':=map_zsmul
alias mN':=map_neg
alias m0':=map_zero
alias a0':=add_zero
alias za':=zero_add
alias s0':=sub_zero
alias ss':=sub_self
alias zs0:=zero_smul
alias sz0:=smul_zero
alias os1:=one_smul
alias ssm:=smul_smul
alias sa':=smul_add
alias as':=add_smul
alias ms0:=mul_smul
alias sc':=smul_comm
alias sm':=smul_eq_mul
alias sz':=smul_eq_zero
alias mc':=mul_comm
alias ma':=mul_assoc
alias me0:=mul_eq_zero
alias mu0:=mul_zero
alias zm0:=zero_mul
alias om1:=one_mul
alias mo1:=mul_one
alias mn0:=mul_ne_zero
alias on0:=one_ne_zero
alias ipw:=Int.natCast_pow
alias nzs:=natCast_zsmul
alias zsl:=zsmul_lie
alias lzs:=lie_zsmul
alias lad:=lie_add
alias adl:=add_lie
alias npw:=Nat.pow_le_pow_right
alias npt:=Nat.pow_lt_pow_right
alias npl:=Nat.pow_lt_pow_iff_right
alias nlr:=Nat.le_of_mul_le_mul_right
alias nsp:=Nat.le_self_pow
alias ncf:=Nat.card_eq_fintype_card
alias ncr:=Nat.card_congr
alias ncin:=Nat.card_le_card_of_injective
alias ncz:=Nat.card_zmod
alias nlp:=Nat.log_pow
alias ssl':=Submodule.mem_span_singleton
alias ssl:=Submodule.span_le
alias sss':=Submodule.subset_span
alias lmk:=LinearMap.mem_ker
alias leb:=LinearEquiv.ofBijective
alias foi:=Finite.of_injective
alias sez:=sub_eq_zero
alias acm:=add_comm
alias ngz:=neg_zero
alias lanti:=le_antisymm
alias dmc:=div_mul_cancel₀
alias nnz:=neg_ne_zero
alias inz:=inv_ne_zero
alias psc:=pow_succ
alias pad:=pow_add
alias p1':=pow_one
alias p0':=pow_zero
alias ppo:=pow_pos
alias ple:=Nat.pow_le_pow_iff_right
alias nml:=Nat.mul_le_mul_left
alias nmr:=Nat.mul_le_mul_right
alias ncp:=Nat.card_prod
alias ncs:=Nat.card_le_card_of_surjective
alias nbi:=Nat.bijective_iff_injective_and_card
alias nbs:=Nat.bijective_iff_surjective_and_card
alias lsur:=LinearMap.surjective_iff_ne_zero
alias lap:=LinearMap.add_apply
alias lsp:=LinearMap.smul_apply
alias lzp:=LinearMap.zero_apply
alias lcp:=LinearMap.comp_apply
alias lsb:=LinearMap.sub_apply
alias lex':=LinearMap.ext
alias cadd:=AddSubgroup.card_le_of_le
alias qeo:=QuotientGroup.eq_one_iff
alias qez:=QuotientAddGroup.eq_zero_iff
alias ce1:=commutatorElement_eq_one_iff_mul_comm
alias sgc':=Subgroup.mem_center_iff
alias adz':=addOrderOf_dvd_iff_nsmul_eq_zero
alias odp':=orderOf_dvd_iff_pow_eq_one
alias fsc:=Finset.sum_congr
alias fsl:=Finset.sum_le_sum
alias ca':=congrArg
alias cf':=congrFun
alias pe':=Prod.ext
alias se':=Subtype.ext
section
open MulAction
variable {G:Type*} [Group G] {p:ℕ}
def soc (p:ℕ) (G:Type*) [Group G]:Subgroup G where
 carrier:={z | z∈sgZ G∧z^p=1}
 one_mem':=⟨(sgZ G).one_mem,one_pow _⟩
 mul_mem':=fun {a b} ha hb=>by
   refine⟨(sgZ G).mul_mem ha.1 hb.1,?_⟩
   rw[Commute.mul_pow (show Commute a b from sgc'.mp hb.1 a),
     ha.2,hb.2,om1]
 inv_mem':=fun {a} ha=>⟨(sgZ G).inv_mem ha.1,by rw[inv_pow,ha.2,inv_one]⟩
variable [Finite G]
lemma Ja [PP p] (hp:IsPGroup p G)
   (N:Subgroup G) [N.Normal] (hn:∀z∈soc p G,z∈N→ z=1):N=⊥:=by
 by_contra h
 have:=(Subgroup.nontrivial_iff_ne_bot N).mpr h
 obtain⟨k,hk,hcard⟩:=(hp.to_subgroup N).nontrivial_iff_card.mp inferInstance
 have hd:p∣nC N:=hcard.symm▸dvd_pow_self _ hk.ne'
 obtain⟨b,hb,hne⟩:=(hp.of_equiv ConjAct.toConjAct
   ).exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd
     (a:=1) (fun g=>smul_one g)
 have hc:(b:G)∈sgZ G:=by
   change (b:G)∈(↑(sgZ G):Set G)
   rw[←ConjAct.fixedPoints_eq_center]
   exact fun g=>ca' (fun u:N=>(u:G)) (hb g)
 obtain⟨m,hm⟩:=hp b
 have aux:∀n:ℕ,(b:G)^p^n=1→(b:G)=1:=by
   intro n
   induction n with
   | zero=>simp
   | succ i ih=>
     rw[psc,pow_mul]
     exact fun hi=>ih (hn _ ⟨(sgZ G).pow_mem hc _,hi⟩ (N.pow_mem b.property _))
 exact hne (se' (aux m hm).symm)
omit [Finite G] in
lemma Jb {X:Type*} [Finite X] (f:G→*Equiv.Perm X)
   (hf:Injective f):faithfulDegree G≤ nC X:=
 Nat.sInf_le (s:={n | ∃φ:G→*Equiv.Perm (Fin n),Injective φ})
   ⟨(Finite.equivFin X).permCongrHom.toMonoidHom.comp f,
     (Finite.equivFin X).permCongrHom.injective.comp hf⟩
lemma Jc (G:Type*) [Group G] [Finite G]:
   ∃f:G→*Equiv.Perm (Fin (faithfulDegree G)),Injective f:=by
 apply Nat.sInf_mem (s:={n | ∃f:G→*Equiv.Perm (Fin n),Injective f})
 exact⟨nC G,(Finite.equivFin G).permCongrHom.toMonoidHom.comp (toPermHom G G),
   (Finite.equivFin G).permCongrHom.injective.comp toPerm_injective⟩
def Jd {ι:Type*} (p:ℕ) (H:ι→ Subgroup G):Prop:=
 ∀z∈soc p G,(∀i,z∈H i)→ z=1
theorem upper [PP p] (hp:IsPGroup p G) {ι:Type*} [Fintype ι]
   (H:ι→ Subgroup G) (h:Jd p H):
   faithfulDegree G≤∑ i,(H i).index:=by
 let X:=Σ i,G ⧸ H i
 let f:=toPermHom G X
 have hin:Injective f:=by
   apply (MonoidHom.ker_eq_bot_iff f).mp
   apply Ja hp
   intro z hz hz'
   apply h z hz
   intro i
   have he:=Equiv.Perm.ext_iff.mp (show f z=1 from hz') (⟨i,(1:G)⟩:X)
   change (⟨i,(↑(z*1):G ⧸ H i)⟩:X)=⟨i,(1:G)⟩ at he
   have hq:=(Sigma.mk.inj he).2
   have hq':(↑(z*1):G ⧸ H i)=↑(1:G):=eq_of_heq hq
   simpa using (QuotientGroup.eq.mp hq'.symm)
 simpa only[X,Nat.card_sigma,Subgroup.index_eq_card] using Jb f hin
theorem lower {b:ℕ} (p:ℕ)
   (h:∀(ι:Type) [Fintype ι] (H:ι→ Subgroup G),Jd p H→
     b≤∑ i,(H i).index):b≤ faithfulDegree G:=by
 classical
 obtain⟨f,hf⟩:=Jc G
 let X:=Fin (faithfulDegree G)
 let:=MulAction.compHom X f
 let ι:=Quotient (orbitRel G X)
 let:Fintype ι:=Fintype.ofFinite _
 let H:ι→ Subgroup G:=fun i=>stabilizer G i.out
 have hh:Jd p H:=by
   intro z hz haz
   apply hf
   rw[map_one]
   ext a:1
   change z•a=a
   let i:ι:=Quotient.mk (orbitRel G X) a
   have ha:(orbitRel G X) a i.out:=Quotient.exact (Quotient.out_eq i).symm
   obtain⟨g,hg⟩:=orbitRel_apply.mp ha
   rw[←hg]
   rw[←ms0,←sgc'.mp hz.1 g,ms0,
     mem_stabilizer_iff.mp (haz i)]
 refine (h ι H hh).trans_eq ?_
 have hc:=ncr (selfEquivSigmaOrbitsQuotientStabilizer G X)
 rw[Nat.card_sigma,Nat.card_fin] at hc
 exact hc.symm
end
section
open Subgroup
variable {G:Type*} [Group G] {p:ℕ}
def invisible (G:Type*) [Group G] (i:ℕ):Subgroup G:=
 ⨅ H:Subgroup G,⨅ (_:H.index≤ i),H
def rk (p:ℕ) (H:Subgroup G):ℕ:=Nat.log p (nC H)
def cost (p:ℕ) (M:Subgroup G):ℕ:=
 ∑ i∈Finset.range (nC G),rk p (invisible G i⊓M)
lemma Je (H:Subgroup G) {i:ℕ} (hi:H.index≤ i):invisible G i≤ H:=
 iInf₂_le H hi
lemma Jf (H K:Subgroup G):
   nC ↥(H⊓K)*H.relIndex K=nC K:=by
 simpa only[relIndex_bot_left,bot_inf_eq] using relIndex_inf_mul_relIndex ⊥ H K
variable [Finite G]
lemma Jg (p:ℕ) {M K:Subgroup G} (h:M≤ K):rk p M≤ rk p K:=
 Nat.log_monotone (Subgroup.card_le_of_le h)
variable [hp:PP p] (pg:IsPGroup p G)
include pg
lemma Jh (H:Subgroup G):nC H=p^rk p H:=by
 obtain⟨k,h⟩:=(pg.to_subgroup H).exists_card_eq
 rw[rk,h,nlp hp.out.one_lt]
lemma Ji (H K:Subgroup G) (h:¬ K≤ H):p∣H.relIndex K:=by
 have hd:=H.relIndex_dvd_card K
 rw[Jh pg K] at hd
 obtain⟨k,-,he⟩:=(Nat.dvd_prime_pow hp.out).mp hd
 rw[he]
 apply dvd_pow_self
 rintro rfl
 exact h (relIndex_eq_one.mp (he.trans (p0' _)))
lemma Jj {H K:Subgroup G} (h:H< K):rk p H< rk p K:=by
 have hpos:1< H.relIndex K:=hp.out.one_lt.trans_le (Nat.le_of_dvd
   (Nat.pos_of_dvd_of_pos (H.relIndex_dvd_card K) Nat.card_pos) (Ji pg H K h.not_ge))
 have hh:nC H< nC K:=by
   have he:=Jf H K
   rw[inf_of_le_left h.le] at he
   exact (lt_mul_of_one_lt_right Nat.card_pos hpos).trans_eq he
 rw[Jh pg H,Jh pg K] at hh
 exact lt_of_not_ge fun hn=>hh.not_ge (npw hp.out.pos hn)
lemma Jk {H M:Subgroup G} (h:H.relIndex M≤ p):
   rk p M≤ rk p (H⊓M)+1:=by
 have hh:=(Jf H M).symm.trans_le (nml _ h)
 rw[Jh pg M,Jh pg (H⊓M),←psc] at hh
 exact le_of_not_gt fun hg=>hh.not_gt (npt hp.out.one_lt hg)
lemma Jl {H M:Subgroup G} (h:H.relIndex M≤ p):
   cost p M≤ H.index+cost p (H⊓M):=by
 let f:=fun i:ℕ=>if i< H.index then 1 else 0
 have hf:∑ i∈Finset.range (nC G),f i=H.index:=by
   have hle:H.index≤ nC G:=Nat.le_of_dvd Nat.card_pos H.index_dvd_card
   rw[←Nat.add_sub_of_le hle,Finset.sum_range_add]
   simp[f]
   rw[Finset.filter_true_of_mem (fun _ hi=>Finset.mem_range.mp hi),Finset.card_range]
 unfold cost
 rw[←hf,←Finset.sum_add_distrib]
 refine fsl fun i _=>?_
 by_cases hi:i< H.index
 · rw[show f i=1 by simp[f,hi],acm,inf_left_comm]
   exact Jk pg ((relIndex_le_of_le_right inf_le_right
     (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (H.relIndex_dvd_card M))).trans h)
 · rw[show f i=0 by simp[f,hi],za',←inf_assoc,
     inf_of_le_left (Je H (le_of_not_gt hi))]
omit pg in
lemma extend {z:G} (hs:z∈soc p G) (H:Subgroup G) (hz:z∉H):
   H.relIndex (H⊔zpowers z)=p:=by
 let Z:=zpowers z
 have hzc:Z≤ center G:=zpowers_le.mpr hs.1
 have:Z.Normal:=by
   constructor
   intro a ha b
   rw[sgc'.mp (hzc ha) b,mul_inv_cancel_right]
   exact ha
 have hd:H.relIndex (H⊔Z)∣p:=by
   refine Dvd.dvd.trans ?_ (show nC Z∣p by
     rw[show Z=zpowers z by rfl,Nat.card_zpowers]
     exact odp'.mpr hs.2)
   refine dvd_of_mul_left_eq (nC ↥(Z⊓H)) ?_
   apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (Z.relIndex_dvd_card H) Nat.card_pos)
   rw[mul_right_comm,Jf,←relIndex_sup_right H Z]
   have h1:=Jf H (H⊔Z)
   have h2:=Jf Z (H⊔Z)
   rw[inf_of_le_left le_sup_left] at h1
   rw[inf_of_le_left le_sup_right] at h2
   exact h1.trans h2.symm
 exact (hp.out.eq_one_or_self_of_dvd _ hd).resolve_left fun he=>
   hz ((show Z≤ H from le_sup_right.trans (relIndex_eq_one.mp he)) (mem_zpowers z))
omit pg in
lemma Jm {H M:Subgroup G} (hm:M≤ soc p G) (h:p< H.relIndex M):
   ∃K L:Subgroup G,K⊓L=H∧p*K.index=H.index∧p*L.index=H.index:=by
 have hm':¬ M≤ H:=fun hle=>hp.out.one_lt.not_ge
   (h.le.trans (relIndex_eq_one.mpr hle).le)
 obtain⟨z,hz,hz'⟩:=Set.not_subset.mp (show ¬ (M:Set G) ⊆ H from hm')
 let K:=H⊔zpowers z
 have hk:H.relIndex K=p:=extend (hm hz) H hz'
 have hmk:¬ M≤ K:=fun hle=>h.not_ge
   ((relIndex_le_of_le_right hle
     (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (H.relIndex_dvd_card K))).trans hk.le)
 obtain⟨w,hw,hw'⟩:=Set.not_subset.mp (show ¬ (M:Set G) ⊆ K from hmk)
 let L:=H⊔zpowers w
 have hl:H.relIndex L=p:=extend (hm hw) H (fun h'=>hw' ((show H≤ K from le_sup_left) h'))
 have h1:H≤ K:=le_sup_left
 have h2:H≤ L:=le_sup_left
 refine⟨K,L,?_,hk▸relIndex_mul_index h1,hl▸relIndex_mul_index h2⟩
 have hn:¬ L≤ K:=fun he=>hw' (he ((show zpowers w≤ L from le_sup_right) (mem_zpowers w)))
 have hd:=relIndex_mul_relIndex H (K⊓L) L (le_inf h1 h2) inf_le_right
 rw[hl,inf_relIndex_right] at hd
 have hd':=hp.out.eq_one_or_self_of_dvd _ (dvd_of_mul_right_eq _ hd)
 rcases hd' with he|he
 · exact lanti (relIndex_eq_one.mp he) (le_inf h1 h2)
 · rw[he,mul_eq_left₀ hp.out.ne_zero] at hd
   exact (hn (relIndex_eq_one.mp hd)).elim
lemma drop (H M:Subgroup G) (hm:M≤ soc p G):
   cost p M≤ H.index+cost p (H⊓M):=by
 by_cases ht:H.relIndex M≤ p
 · exact Jl pg ht
 obtain⟨K,L,he,hk,hl⟩:=Jm hm (lt_of_not_ge ht)
 have h2:=hp.out.two_le
 have hu:2*K.index≤ H.index:=(nmr _ h2).trans_eq hk
 have hv:2*L.index≤ H.index:=(nmr _ h2).trans_eq hl
 have hK:=Nat.pos_of_dvd_of_pos K.index_dvd_card Nat.card_pos
 have hL:=Nat.pos_of_dvd_of_pos L.index_dvd_card Nat.card_pos
 have a:=drop K M hm
 have b:=drop L (K⊓M) (inf_le_right.trans hm)
 rw[←inf_assoc,inf_comm L K,he] at b
 omega
termination_by H.index
decreasing_by all_goals omega
end
section
open Subgroup
variable {G:Type*} [Group G] [Finite G] {p:ℕ} [hp:PP p] (pg:IsPGroup p G)
include pg
lemma Jn {ι:Type*} (H:ι→ Subgroup G) (s:Finset ι)
   (M:Subgroup G) (hm:M≤ soc p G)
   (hs:∀z∈M,(∀i∈s,z∈H i)→ z=1):
   cost p M≤∑ i∈s,(H i).index:=by
 classical
 induction s using Finset.induction_on generalizing M with
 | empty=>
   have:M=⊥:=le_bot_iff.mp fun z hz=>hs z hz (by simp)
   simp[this,cost,rk]
 | @insert i s hi ih=>
   rw[Finset.sum_insert hi]
   refine (drop pg (H i) M hm).trans (Nat.add_le_add_left (ih (H i⊓M) (inf_le_right.trans hm) ?_) _)
   intro z hz h
   exact hs z hz.2 (by simpa using And.intro (show z∈H i from hz.1) h)
lemma Jo (H M:Subgroup G) (h:¬ M≤ H)
   (hm:∀K:Subgroup G,¬ M≤ K→ H.index≤ K.index):
   H.index+cost p (H⊓M)≤ cost p M:=by
 let f:=fun i:ℕ=>if i< H.index then 1 else 0
 have hf:∑ i∈Finset.range (nC G),f i=H.index:=by
   have hle:H.index≤ nC G:=Nat.le_of_dvd Nat.card_pos H.index_dvd_card
   rw[←Nat.add_sub_of_le hle,Finset.sum_range_add]
   simp[f]
   rw[Finset.filter_true_of_mem (fun _ hi=>Finset.mem_range.mp hi),Finset.card_range]
 have ht:H⊓M< M:=lt_of_le_not_ge inf_le_right (fun he=>h (he.trans inf_le_left))
 unfold cost
 rw[←hf,←Finset.sum_add_distrib]
 refine fsl fun i _=>?_
 by_cases hi:i< H.index
 · have hm':M≤ invisible G i:=
     le_iInf₂ fun K hk=>by_contra fun hn=>hi.not_ge ((hm K hn).trans hk)
   rw[show f i=1 by simp[f,hi],acm,inf_of_le_right hm',
     inf_of_le_right (inf_le_right.trans hm')]
   exact Jj pg ht
 · rw[show f i=0 by simp[f,hi],za']
   exact Jg p (inf_le_inf_left _ inf_le_right)
lemma Jp (M:Subgroup G):
   ∃(ι:Type) (_:Fintype ι) (H:ι→ Subgroup G),
   (∀z∈M,(∀i,z∈H i)→ z=1)∧(∑ i,(H i).index)≤ cost p M:=by
 by_cases hb:M=⊥
 · exact⟨Empty,inferInstance,fun _=>⊤,by simp[hb]⟩
 let s:={n | ∃K:Subgroup G,¬ M≤ K∧K.index=n}
 have hs:s.Nonempty:=⟨_,⊥,fun h=>hb (le_bot_iff.mp h),rfl⟩
 obtain⟨K,hk,he⟩:=(show ∃K:Subgroup G,¬ M≤ K∧K.index=sInf s from Nat.sInf_mem hs)
 have hmin:∀L:Subgroup G,¬ M≤ L→ K.index≤ L.index:=
   fun L hn=>he.trans_le (Nat.sInf_le (s:=s) ⟨L,hn,rfl⟩)
 have hlt:K⊓M< M:=lt_of_le_not_ge inf_le_right (fun h=>hk (h.trans inf_le_left))
 obtain⟨ι,hi,H,hsep,hcost⟩:=Jp (K⊓M)
 let F:Option ι→ Subgroup G:=fun i=>i.elim K H
 refine⟨Option ι,inferInstance,F,?_,?_⟩
 · exact fun z hz ha=>hsep z ⟨ha none,hz⟩ (fun i=>ha (some i))
 · rw[Fintype.sum_option]
   exact (Nat.add_le_add_left hcost K.index).trans (Jo pg K M hk hmin)
termination_by rk p M
decreasing_by exact Jj pg hlt
theorem Jq:faithfulDegree G=cost p (soc p G):=by
 apply lanti
 · obtain⟨ι,hi,H,hsep,hcost⟩:=Jp pg (soc p G)
   exact (upper pg H hsep).trans hcost
 · apply lower p
   intro ι hi H hs
   exact Jn pg H Finset.univ _ le_rfl fun z hz h=>hs z hz (fun i=>h i (Finset.mem_univ _))
end
section
open Subgroup
variable {G:Type*} [Group G] {p:ℕ}
def layer (p:ℕ) (G:Type*) [Group G] (a:ℕ):=
 invisible G (p^a)⊓soc p G
def Jr (p:ℕ) (G:Type*) [Group G]:=layer p G 2=⊥
def part (p:ℕ) (G:Type*) [Group G] (n:ℕ):=
 ∑ i∈Finset.range n,rk p (invisible G i⊓soc p G)
lemma Js {i j:ℕ} (h:i≤ j):invisible G j≤ invisible G i:=
 le_iInf₂ fun H hH=>Je H (hH.trans h)
lemma Jt {i j:ℕ} (h:i≤ j):part p G i≤ part p G j:=
 Finset.sum_le_sum_of_subset (Finset.range_mono h)
lemma Ju {i j:ℕ} (h:invisible G i⊓soc p G=⊥) (hij:i≤ j):
   part p G j=part p G i:=by
 symm
 apply Finset.sum_subset (Finset.range_mono hij)
 intro a _ ha
 have he:=le_bot_iff.mp ((inf_le_inf_left (soc p G) (Js
   (le_of_not_gt (mt Finset.mem_range.mpr ha)))).trans (by rw[inf_comm];exact h.le))
 rw[inf_comm,he]
 simp[rk]
variable [Finite G] [hp:PP p] (pg:IsPGroup p G)
include pg
lemma Jv (H:Subgroup G):∃k:ℕ,H.index=p^k:=by
 obtain⟨n,hn⟩:=pg.exists_card_eq
 have hd:=H.index_dvd_card
 rw[hn] at hd
 obtain⟨k,-,he⟩:=(Nat.dvd_prime_pow hp.out).mp hd
 exact⟨k,he⟩
lemma Jw {i:ℕ} (hi:i< p):invisible G i=⊤:=by
 apply top_unique
 refine le_iInf₂ fun H h=>?_
 obtain⟨k,hk⟩:=Jv pg H
 have he:k=0:=by
   by_contra hn
   have hu:=Nat.le_of_dvd (ppo hp.out.pos k) (dvd_pow_self p hn)
   exact hi.not_ge (hu.trans (hk.symm.trans_le h))
 rw[he,p0'] at hk
 exact (index_eq_one.mp hk).ge
lemma Jx {a i:ℕ} (h₁:p^a≤ i) (h₂:i< p^(a+1)):
   invisible G i=invisible G (p^a):=by
 refine lanti (Js h₁) (le_iInf₂ fun H h=>Je H ?_)
 obtain⟨k,hk⟩:=Jv pg H
 rw[hk] at h ⊢
 exact npw hp.out.pos (Nat.le_of_lt_succ
   (lt_of_not_ge fun hn=>h₂.not_ge ((npw hp.out.pos hn).trans h)))
lemma Jy:part p G p=p*rk p (soc p G):=by
 unfold part
 rw[fsc (s₂:=Finset.range p) (g:=fun _=>rk p (soc p G)) rfl
   (fun i hi=>by rw[Jw pg (Finset.mem_range.mp hi),top_inf_eq])]
 simp
lemma Jz (a:ℕ):part p G (p^(a+1))=part p G (p^a)+
   (p^(a+1)-p^a)*rk p (layer p G a):=by
 have hle:p^a≤ p^(a+1):=npw hp.out.pos (Nat.le_succ _)
 unfold part
 conv_lhs=>rw[←Nat.add_sub_of_le hle,Finset.sum_range_add]
 congr 1
 rw[fsc (s₂:=Finset.range (p^(a+1)-p^a))
   (g:=fun _=>rk p (layer p G a)) rfl (fun i hi=>by
     have h:=Finset.mem_range.mp hi
     rw[Jx pg (Nat.le_add_right (p^a) i) (by omega)]
     rfl)]
 simp
lemma JA (i:ℕ):part p G i≤ faithfulDegree G:=by
 rw[Jq pg]
 change part p G i≤ part p G (nC G)
 rcases le_total i (nC G) with h|h
 · exact Jt h
 have he:invisible G (nC G)≤⊥:=Je ⊥ (by simp)
 exact (Ju (le_bot_iff.mp (inf_le_left.trans he)) h).le
lemma JB {i:ℕ} (h:invisible G i⊓soc p G=⊥):
   faithfulDegree G=part p G i:=by
 refine lanti ?_ (JA pg i)
 rw[Jq pg]
 rcases le_total i (nC G) with he|he
 · exact (Ju h he).le
 · exact Jt he
lemma JC (h:Jr p G):faithfulDegree G=
   p*rk p (soc p G)+(p^2-p)*rk p (layer p G 1):=by
 rw[JB pg (i:=p^2) h,Jz pg 1,p1',Jy pg]
end
section
variable {G R:Type*} [Group G] [Group R]
def JD (G:Type*) [g:Group G]:=IsExceptional g
lemma JE (e:G≃*R):faithfulDegree G=faithfulDegree R:=by
 unfold faithfulDegree
 congr 1
 ext n
 exact⟨fun⟨f,hf⟩=>⟨f.comp e.symm.toMonoidHom,hf.comp e.symm.injective⟩,
   fun⟨f,hf⟩=>⟨f.comp e.toMonoidHom,hf.comp e.injective⟩⟩
lemma JF (f:G→*R) (hs:Surjective f)
   (hlt:faithfulDegree G< faithfulDegree R):JD G:=by
 refine⟨f.ker,inferInstance,?_⟩
 change faithfulDegree G< faithfulDegree (G ⧸ f.ker)
 rwa[JE (QuotientGroup.quotientKerEquivOfSurjective f hs)]
lemma JG (e:G≃*R) (h:JD R):JD G:=by
 obtain⟨N,hn,hlt⟩:=h
 exact JF ((QuotientGroup.mk' N).comp e.toMonoidHom)
   ((QuotientGroup.mk'_surjective N).comp e.surjective) ((JE e).trans_lt hlt)
def cls (n:ℕ) (G:Type*) [Group G]:Set (Group (Fin n)):=
 {g | Nonempty (@MulEquiv G (Fin n) _ g.toMul)}
lemma JH (n:ℕ) (e:G≃*R):cls n G=cls n R:=by
 ext g
 let:=g
 let:Mul (Fin n):=g.toMul
 exact⟨fun⟨f⟩=>⟨e.symm.trans f⟩,fun⟨f⟩=>⟨e.trans f⟩⟩
lemma JI {B:Type*} (g h:Group B):
   (∃e:Equiv.Perm B,∀a b:B,e (groupProduct g a b)=groupProduct h (e a) (e b))↔
   Nonempty (@MulEquiv B B g.toMul h.toMul):=by
 refine⟨fun⟨e,he⟩=>⟨@MulEquiv.mk' _ _ g.toMul h.toMul e he⟩,?_⟩
 intro hne
 exact Nonempty.elim hne (fun e=>⟨@MulEquiv.toEquiv B B g.toMul h.toMul e,
   @MulEquiv.map_mul' B B g.toMul h.toMul e⟩)
lemma JJ {n:ℕ} (g:Group (Fin n)):
   isomorphismClass g=@cls n (Fin n) g:=by
 exact Set.ext fun h=>JI g h
lemma JK [Finite G] {n:ℕ} (hc:nC G=n) (h:JD G):
   cls n G∈exceptionalClasses n:=by
 let e:=(Finite.equivFinOfCardEq hc).symm
 let g:=e.group
 let:=g
 let:Mul (Fin n):=g.toMul
 have f:@MulEquiv (Fin n) G g.toMul _:=e.mulEquiv
 exact⟨g,JG f h,(JJ g).trans (JH n f)⟩
lemma JL [Finite G] {n:ℕ} (hc:nC G=n) (he:cls n G=cls n R):
   Nonempty (G≃*R):=by
 let e:=(Finite.equivFinOfCardEq hc).symm
 let g:=e.group
 let:=g
 let:Mul (Fin n):=g.toMul
 have f:@MulEquiv (Fin n) G g.toMul _:=e.mulEquiv
 have hh:g∈cls n G:=⟨f.symm⟩
 rw[he] at hh
 obtain⟨f'⟩:=hh
 exact⟨f.symm.trans f'.symm⟩
theorem JM {ι:Type*} [Finite ι] {n:ℕ} (A:ι→ Type*)
   [∀i,Group (A i)] [∀i,Finite (A i)]
   (hc:∀i,nC (A i)=n) (he:∀i,JD (A i))
   (hd:∀i j,Nonempty (A i≃*A j)→ i=j)
   (hall:∀(B:Type) [Group B] [Finite B],nC B=n→ JD B→
     ∃i,Nonempty (A i≃*B)):
   (exceptionalClasses n).encard=(nC ι:ℕ∞):=by
 let F:ι→ exceptionalClasses n:=fun i=>⟨cls n (A i),JK (hc i) (he i)⟩
 have hin:Injective F:=fun i j h=>hd i j
   (JL (hc i) (ca' Subtype.val h))
 have hsurj:Surjective F:=by
   rintro⟨s,g,hg,rfl⟩
   let:=g
   obtain⟨i,⟨e⟩⟩:=hall (Fin n) (Nat.card_fin n) hg
   exact⟨i,se' ((JH n e).trans (JJ g).symm)⟩
 change ENat.card (exceptionalClasses n)=_
 rw[←ENat.card_congr (Equiv.ofBijective F ⟨hin,hsurj⟩),ENat.card_eq_coe_natCard]
end
section
open Subgroup
variable {G:Type*} [Group G] {p:ℕ}
lemma JN {z:G} {i:ℕ}:
   z∈invisible G i↔∀H:Subgroup G,H.index≤ i→ z∈H:=by
 simp only[invisible,mem_iInf]
instance inv_normal (G:Type*) [Group G] (i:ℕ):(invisible G i).Normal:=by
 constructor
 intro x hx g
 apply JN.mpr
 intro H hH
 let f:=(MulAut.conj g).toMonoidHom
 have h:(H.comap f).index≤ i:=by
   rw[index_comap,MonoidHom.range_eq_top.mpr (MulAut.conj g).surjective,relIndex_top_right]
   exact hH
 exact JN.mp hx (H.comap f) h
variable [Finite G] [hp:PP p] (pg:IsPGroup p G)
include pg
lemma JO:Jr p G↔invisible G (p^2)=⊥:=by
 constructor
 · intro hc
   refine Ja pg _ fun z hz h=>?_
   have he:z∈layer p G 2:=⟨h,hz⟩
   rw[show layer p G 2=⊥ from hc] at he
   exact he
 · intro h
   simp[Jr,layer,h]
lemma JP {A:Subgroup G} (ha:IsCoatom A):A.index=p:=by
 have:A.Normal:=((Group.isNilpotent_of_finite_tfae (G:=G)).out 0 2 |>.mp pg.isNilpotent:∀K:Subgroup G,IsCoatom K→ K.Normal) A ha
 have hd:p∣nC (G ⧸ A):=by
   rw[←index_eq_card,←relIndex_top_right]
   exact Ji pg A ⊤ fun h=>ha.1 (top_unique h)
 obtain⟨z,hz⟩:=exists_prime_orderOf_dvd_card' p hd
 let f:=QuotientGroup.mk' A
 have h1:A≤(zpowers z).comap f:=by
   intro x hx
   change f x∈zpowers z
   rw[show f x=1 from (qeo x).mpr hx]
   exact one_mem _
 have h2:(zpowers z).comap f=⊤:=by
   refine ha.2 _ (lt_of_le_not_ge h1 ?_)
   intro hc
   obtain⟨x,hx⟩:=QuotientGroup.mk'_surjective A z
   have hA:x∈A:=hc (show f x∈zpowers z from hx.symm▸mem_zpowers z)
   have he:=(qeo x).mpr hA
   have he':z=1:=hx.symm.trans he
   exact hp.out.ne_one (hz.symm.trans (by rw[he',orderOf_one]))
 have h3:zpowers z=⊤:=by
   refine top_unique fun y _=>?_
   obtain⟨x,rfl⟩:=QuotientGroup.mk'_surjective A y
   exact show x∈(zpowers z).comap f by rw[h2];trivial
 rw[index_eq_card,←card_top,←h3,Nat.card_zpowers,hz]
omit [Finite G] pg in
lemma JQ {H:Subgroup G} (h:H.index=p):IsCoatom H:=by
 refine⟨fun he=>hp.out.ne_one (h.symm.trans (by rw[he,index_top])),?_⟩
 intro K hK
 have he:=(relIndex_mul_index hK.le).trans h
 have hd:=hp.out.eq_one_or_self_of_dvd _ (dvd_of_mul_right_eq _ he)
 rw[hd.resolve_left (fun ho=>hK.not_ge (relIndex_eq_one.mp ho)),mul_eq_left₀ hp.out.ne_zero] at he
 exact index_eq_one.mp he
lemma JR {A:Subgroup G} (h:A.index=p):A.Normal:=
 ((Group.isNilpotent_of_finite_tfae (G:=G)).out 0 2 |>.mp pg.isNilpotent:∀K:Subgroup G,IsCoatom K→ K.Normal) A (JQ h)
lemma JS:invisible G p=frattini G:=by
 apply lanti
 · simp only[frattini,Order.radical,le_iInf_iff]
   intro A hA
   exact Je A (JP pg hA).le
 · refine le_iInf₂ fun H hH=>?_
   rcases eq_top_or_exists_le_coatom H with rfl|⟨A,ha,hle⟩
   · exact le_top
   · have hd:p∣H.index:=(JP pg ha)▸index_dvd_of_le hle
     exact frattini_le_coatom (JQ (lanti hH
       (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos H.index_dvd_card Nat.card_pos) hd)))
lemma JT {H:Subgroup G} (h:H.index≤ p^2) (hne:H≠⊤):
   ∃A:Subgroup G,H≤ A∧A.index=p∧(H.subgroupOf A).index≤ p:=by
 obtain⟨A,ha,hle⟩:=(eq_top_or_exists_le_coatom H).resolve_left hne
 have he:=JP pg ha
 refine⟨A,hle,he,?_⟩
 change H.relIndex A≤ p
 rw[sq,←relIndex_mul_index hle,he] at h
 exact nlr h hp.out.pos
end
section
open Subgroup
open scoped commutatorElement
variable {G:Type*} [Group G] [Finite G] {p:ℕ} [hp:PP p] (pg:IsPGroup p G)
include pg
lemma JU {A:Subgroup G} (ha:A.index≤ p):A=⊤∨A.index=p:=by
 by_cases h:A=⊤
 · exact .inl h
 have hd:=Ji pg A ⊤ (fun ht=>h (top_unique ht))
 rw[relIndex_top_right] at hd
 exact .inr (lanti ha (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos A.index_dvd_card Nat.card_pos) hd))
lemma JV {A:Subgroup G} (ha:A.index≤ p) (x:G):x^p∈A:=by
 rcases JU pg ha with rfl|h
 · trivial
 have:=JR pg h
 rw[←h]
 exact A.pow_index_mem x
lemma JW {A:Subgroup G} (ha:A.index≤ p) (x y:G):⁅x,y⁆∈A:=by
 rcases JU pg ha with rfl|h
 · trivial
 have:=JR pg h
 have:IsCyclic (G ⧸ A):=isCyclic_of_prime_card (A.index_eq_card.symm.trans h)
 apply (qeo _).mp
 change (QuotientGroup.mk' A) ⁅x,y⁆=1
 rw[map_commutatorElement,ce1]
 exact IsCyclic.commGroup.mul_comm _ _
lemma JX (x:G):x^p∈frattini G:=by
 rw[←JS pg,JN]
 exact fun _ h=>JV pg h x
lemma JY (x y:G):⁅x,y⁆∈frattini G:=by
 rw[←JS pg,JN]
 exact fun _ h=>JW pg h x y
lemma JZ (hc:Jr p G) (z:G)
   (ht:∀A H:Subgroup G,A.index=p→ H≤ A→(H.subgroupOf A).index≤ p→ z∈H):
   z=1:=by
 suffices z∈invisible G (p^2) by
   rw[(JO pg).mp hc] at this
   exact this
 refine JN.mpr fun H hH=>?_
 by_cases hn:H=⊤
 · rw[hn];trivial
 obtain⟨A,hle,he,h⟩:=JT pg hH hn
 exact ht A H he hle h
lemma Ua (hc:Jr p G) {w:G} (hw:w∈frattini G):w^p=1:=by
 refine JZ pg hc _ fun A H he _ h=>?_
 exact JV (pg.to_subgroup A) h (⟨w,frattini_le_coatom (JQ he) hw⟩:A)
lemma Ub (hc:Jr p G) {w v:G} (hw:w∈frattini G)
   (hv:v∈frattini G):Commute w v:=by
 apply commutatorElement_eq_one_iff_commute.mp
 refine JZ pg hc _ fun A H he _ h=>?_
 have hl:=frattini_le_coatom (JQ he)
 exact JW (pg.to_subgroup A) h (⟨w,hl hw⟩:A) (⟨v,hl hv⟩:A)
end
section
open Subgroup MulAction
variable {G:Type*} [Group G] [Finite G] {p:ℕ} [hp:PP p] (pg:IsPGroup p G)
lemma Uc {n:ℕ} (h:faithfulDegree G≤ n):invisible G n=⊥:=by
 obtain⟨f,hf⟩:=Jc G
 let X:=Fin (faithfulDegree G)
 let:=MulAction.compHom X f
 refine le_bot_iff.mp fun z hz=>?_
 change z=1
 apply hf
 rw[map_one]
 ext x:1
 have hs:(stabilizer G x).index≤ n:=by
   rw[index_eq_card,←ncr (orbitEquivQuotientStabilizer G x)]
   exact (ncin _ (Subtype.val_injective:
     Injective (fun i:orbit G x=>i.val))).trans ((Nat.card_fin _).trans_le h)
 exact mem_stabilizer_iff.mp (Je _ hs hz)
include pg
lemma Ud (x:G) {n a:ℕ} (h:n< p^(a+1)):
   x^(p^a)∈invisible G n:=by
 refine JN.mpr fun H hn=>?_
 let C:=zpowers x
 have hle:H.relIndex C≤ H.index:=by
   rw[←relIndex_top_right]
   exact relIndex_le_of_le_right le_top
     (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (H.relIndex_dvd_card ⊤))
 obtain⟨k,hk⟩:=(pg.to_subgroup C).index (H.subgroupOf C)
 have hk':k≤ a:=by
   apply Nat.le_of_lt_succ
   apply lt_of_not_ge
   intro he
   exact h.not_ge (((npw hp.out.pos he).trans_eq hk.symm).trans (hle.trans hn))
 obtain⟨m,hm⟩:=pow_dvd_pow p hk'
 have hx:x^(p^k)∈H:=by
   rw[←hk]
   exact (H.subgroupOf C).pow_index_mem (⟨x,mem_zpowers _⟩:C)
 rw[hm,pow_mul]
 exact H.pow_mem hx _
lemma Ue {a:ℕ} (h:faithfulDegree G< p^(a+1)) (x:G):
   x^(p^a)=1:=by
 have hx:=Ud pg x h
 rw[Uc le_rfl] at hx
 exact hx
lemma Uf (h:faithfulDegree G< p^3):Jr p G:=by
 rw[JO pg]
 exact le_bot_iff.mp ((Jx pg (a:=2)
   (le_max_left _ (faithfulDegree G))
   (max_lt (npt hp.out.one_lt (by decide)) h)).symm.le.trans
   (Uc (le_max_right _ _)).le)
end
section
open Group Subgroup
variable {G R:Type*} [Group G] [Group R] {p:ℕ} [hp:PP p]
def Ug (p:ℕ) (G:Type*) [Group G] (a:ℕ):Prop:=
 nC G=p^(a+3)∧a+2≤ nilpotencyClass G
variable [Finite G] (pg:IsPGroup p G)
include pg
lemma Uh:
   ∃z q:ℕ,nC (center G)=p^z∧nC (G ⧸ center G)=p^q∧
     nC G=p^(z+q):=by
 obtain⟨z,he⟩:=(pg.to_subgroup (center G)).exists_card_eq
 obtain⟨q,hq⟩:=(pg.to_quotient (center G)).exists_card_eq
 exact⟨z,q,he,hq,by rw[pad,←he,←hq,←index_eq_card,card_mul_index]⟩
lemma Ui (hn:2≤ nilpotencyClass G) {z q:ℕ}
   (hz:nC (center G)=p^z) (hq:nC (G ⧸ center G)=p^q):
   1≤ z∧2≤ q:=by
 have hnil:=pg.isNilpotent
 have hna:¬ IsMulCommutative G:=fun h=>
   (show ¬ 2≤1 by decide) (hn.trans (Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr h))
 have:Nontrivial G:=not_subsingleton_iff_nontrivial.mp fun h=>
   hna (isMulCommutative_iff.mpr fun a b=>Subsingleton.elim _ _)
 constructor
 · by_contra! h
   rw[show z=0 by omega,p0'] at hz
   exact pg.bot_lt_center.ne' (card_eq_one.mp hz)
 · by_contra! h
   have:IsCyclic (G ⧸ center G):=by
     rcases (show q=0∨q=1 by omega) with h0|h1
     · rw[h0,p0'] at hq
       have:=(Nat.card_eq_one_iff_unique.mp hq).1
       exact⟨1,fun x=>by rw[Subsingleton.elim x 1];exact (zpowers _).one_mem⟩
     · rw[h1,p1'] at hq
       exact isCyclic_of_prime_card hq
   exact hna
     (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (center G))
       (QuotientGroup.ker_mk' _).le)
lemma Uj {a n:ℕ} (hn:a+2≤ nilpotencyClass G) (ho:nC G=p^n):
   a+3≤ n:=by
 induction a generalizing G n with
 | zero=>
   obtain⟨z,q,hz,hq,he⟩:=Uh pg
   have h:=Ui pg hn hz hq
   have:=Nat.pow_right_injective hp.out.one_lt (he.symm.trans ho)
   omega
 | succ a ih=>
   obtain⟨z,q,hz,hq,he⟩:=Uh pg
   have h:=Ui pg (by omega) hz hq
   have h1:=Nat.pow_right_injective hp.out.one_lt (he.symm.trans ho)
   have h2:=ih (pg.to_quotient (center G)) (by rw[Group.nilpotencyClass_quotient_center];omega) hq
   omega
lemma Uk {a:ℕ} (hm:Ug p G a):
   nC (center G)=p∧nC (G ⧸ center G)=p^(a+2):=by
 obtain⟨ho,hn⟩:=hm
 obtain⟨z,q,hz,hq,he⟩:=Uh pg
 have h:=Ui pg (by omega) hz hq
 have h1:=Nat.pow_right_injective hp.out.one_lt (he.symm.trans ho)
 have h2:a+2≤ q:=by
   cases a with
   | zero=>exact h.2
   | succ b=>
     exact Uj (pg.to_quotient (center G)) (a:=b)
       (by rw[Group.nilpotencyClass_quotient_center];omega) hq
 rw[show z=1 by omega,p1'] at hz
 rw[show q=a+2 by omega] at hq
 exact⟨hz,hq⟩
lemma Ul {a:ℕ} (hm:Ug p G (a+1)):Ug p (G ⧸ center G) a:=
 ⟨(Uk pg hm).2,by
   have:=hm.2
   rw[Group.nilpotencyClass_quotient_center]
   omega⟩
lemma Um {a:ℕ} (hm:Ug p G a) {N:Subgroup G} [N.Normal]
   (hne:N≠⊥):center G≤ N:=by
 by_contra h
 have hd:=Ji pg N (center G) h
 have he:=Jf N (center G)
 rw[(Uk pg hm).1] at he
 have hu:=(hp.out.eq_one_or_self_of_dvd _ (dvd_of_mul_left_eq _ he)).resolve_left
   (fun hh=>h (relIndex_eq_one.mp hh))
 rw[hu,mul_eq_right₀ hp.out.ne_zero] at he
 apply hne
 refine Ja pg N fun z hz hN=>?_
 have h1:z∈N⊓center G:=⟨hN,hz.1⟩
 rw[card_eq_one.mp he] at h1
 exact h1
lemma Un [Finite R] {a:ℕ} (hm:Ug p G a) (f:G→*R) (hs:Surjective f):
   nC R≤ p^2∨∃b≤ a,Ug p R b:=by
 induction a generalizing G with
 | _=>
   by_cases hn:f.ker=⊥
   · let e:=MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hn,hs⟩
     have:=(pg.of_equiv e).isNilpotent
     exact .inr ⟨_,le_rfl,(ncr e.toEquiv.symm).trans hm.1,
       hm.2.trans (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)⟩
   have hl:=Um pg hm hn
   have hs':=QuotientGroup.lift_surjective_of_surjective (center G) f hs hl
   first
   | exact .inl ((ncs _ hs').trans_eq (Uk pg hm).2)
   | rename_i ih _ _
     exact (ih (pg.to_quotient (center G)) (Ul pg hm) _ hs').imp_right
       fun⟨b,hb,h⟩=>⟨b,Nat.le_succ_of_le hb,h⟩
end
section
open Subgroup
open scoped commutatorElement
variable {G R:Type*} [Group G] [Group R] {p:ℕ} [hp:PP p]
def Uo (p:ℕ) (A:Subgroup G):=
 (∀x∈A,x^p=1)∧∀x∈A,∀y∈A,Commute x y
omit hp in
lemma Uo.map {A:Subgroup G} (h:Uo p A) (f:G→*R):
   Uo p (A.map f):=by
 constructor
 · rintro _ ⟨x,hx,rfl⟩
   rw[←map_pow,h.1 x hx,map_one]
 · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   exact (h.2 x hx y hy).map f
variable [Finite G]
lemma Up (he:(⊤:Subgroup G)≤ soc p G) (x:G) (hx:x≠1):
   ∃H:Subgroup G,H.index≤ p∧x∉H:=by
 let s:={n | ∃K:Subgroup G,x∉K∧K.index=n}
 have hs:s.Nonempty:=⟨_,⊥,hx,rfl⟩
 obtain⟨K,hk,heq⟩:=(show ∃K:Subgroup G,x∉K∧K.index=sInf s from Nat.sInf_mem hs)
 refine⟨K,?_,hk⟩
 by_contra! hl
 rw[←relIndex_top_right] at hl
 obtain⟨A,B,hAB,hA,hB⟩:=Jm he hl
 have ht (H:Subgroup G) (h:p*H.index=K.index):x∈H:=by
   by_contra hn
   have hu:K.index≤ H.index:=heq.trans_le (Nat.sInf_le (s:=s) ⟨H,hn,rfl⟩)
   exact hu.not_gt (h.symm.trans_gt
     (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hp.out.one_lt))
 exact hk (hAB▸(show x∈A⊓B from⟨ht A hA,ht B hB⟩))
variable (pg:IsPGroup p G)
include pg
lemma Uq {A:Subgroup G} (hi:A.index≤ p) (hA:Uo p A):
   Jr p G:=by
 rw[JO pg]
 refine le_bot_iff.mp fun x hx=>?_
 have hxA:=(Je A (hi.trans (nsp (by decide) p))) hx
 change x=1
 by_contra hn
 have he:(⊤:Subgroup A)≤ soc p A:=by
   intro a _
   refine⟨mem_center_iff.mpr fun b=>se' (hA.2 b b.property a a.property).eq,?_⟩
   exact se' (hA.1 a a.property)
 obtain⟨K,hK,hxK⟩:=Up he (⟨x,hxA⟩:A) (fun e=>hn (ca' Subtype.val e))
 have hle:(K.map A.subtype).index≤ p^2:=by
   rw[index_map_subtype,sq]
   exact Nat.mul_le_mul hK hi
 obtain⟨y,hy,heq⟩:=mem_map.mp (Je _ hle hx)
 exact hxK ((show y=(⟨x,hxA⟩:A) from se' heq)▸hy)
lemma Ur {H A:Subgroup G} (hc:H.normalCore=⊥)
   (he:A.index=p) (hs:(H.subgroupOf A).index≤ p):Uo p A:=by
 have hN:=JR pg he
 constructor
 · intro x hx
   change x^p∈(⊥:Subgroup G)
   rw[←hc]
   intro g
   change MulAut.conj g (x^p)∈H
   rw[map_pow]
   exact JV (pg.to_subgroup A) hs (⟨_,hN.conj_mem x hx g⟩:A)
 · intro x hx y hy
   apply commutatorElement_eq_one_iff_commute.mp
   change ⁅x,y⁆∈(⊥:Subgroup G)
   rw[←hc]
   intro g
   change MulAut.conj g ⁅x,y⁆∈H
   rw[map_commutatorElement]
   exact JW (pg.to_subgroup A) hs (⟨_,hN.conj_mem x hx g⟩:A)
     (⟨_,hN.conj_mem y hy g⟩:A)
lemma Us {a:ℕ} (hm:Ug p G a) (hc:Jr p G):
   ∃A:Subgroup G,A.index=p∧Uo p A:=by
 have hn:¬ center G≤ invisible G (p^2):=by
   rw[(JO pg).mp hc]
   exact fun h=>hp.out.ne_one ((Uk pg hm).1.symm.trans (card_eq_one.mpr (le_bot_iff.mp h)))
 obtain⟨z,hz,hz'⟩:=Set.not_subset.mp (show ¬ (center G:Set G) ⊆ invisible G (p^2) from hn)
 change z∉invisible G (p^2) at hz'
 rw[JN] at hz'
 push Not at hz'
 obtain⟨K,hK,hzK⟩:=hz'
 have hcore:K.normalCore=⊥:=by
   by_contra hh
   exact hzK (K.normalCore_le ((Um pg hm hh) hz))
 obtain⟨A,-,he,hs⟩:=JT pg hK (fun h=>hzK (h▸mem_top _))
 exact⟨A,he,Ur pg hcore he hs⟩
end
section
open Subgroup
open scoped commutatorElement
variable {G R:Type*} [Group G] [Group R] [Finite G] {p:ℕ} [hp:PP p] (pg:IsPGroup p G)
lemma Ut (G:Type*) [Group G] [Finite G]:faithfulDegree G≤ nC G:=
 Jb (MulAction.toPermHom G G) MulAction.toPerm_injective
include pg
lemma Uu (hna:¬ IsMulCommutative G):p^2≤ faithfulDegree G:=by
 by_contra! h
 have ht:invisible G p=⊥:=by
   have he:=Jx pg (a:=1) (i:=max p (faithfulDegree G))
     (by rw[p1'];exact le_max_left _ _)
     (max_lt (by simpa using npt hp.out.one_lt (show 1<2 by decide)) h)
   rw[p1'] at he
   exact he.symm.trans (Uc (le_max_right _ _))
 apply hna
 apply isMulCommutative_iff.mpr
 intro x y
 have hh:=JY pg x y
 rw[←JS pg,ht] at hh
 exact ce1.mp hh
lemma Uv {a:ℕ} (hm:Ug p G a):p^2≤ faithfulDegree G:=by
 have:=pg.isNilpotent
 exact Uu pg fun h=>
   (show ¬ a+2≤1 by omega) (hm.2.trans (Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr h))
lemma Uw {a:ℕ} (hm:Ug p G a) (hc:Jr p G):
   faithfulDegree G≤ p^2:=by
 have hr:rk p (center G)=1:=by
   rw[rk,(Uk pg hm).1]
   simpa using nlp hp.out.one_lt 1
 have hs:rk p (soc p G)≤1:=(Jg p
   (show soc p G≤ center G from fun _ hz=>hz.1)).trans_eq hr
 have hl:rk p (layer p G 1)≤1:=(Jg p inf_le_right).trans hs
 rw[JC pg hc]
 have h₁:=nml p hs
 have h₂:=nml (p^2-p) hl
 have h₃:p≤ p^2:=nsp (by decide) p
 omega
lemma Ux [Finite R] {a:ℕ} (hm:Ug p G a) (hc:Jr p G)
   (f:G→*R) (hs:Surjective f):faithfulDegree R≤ p^2:=by
 rcases Un pg hm f hs with ht|⟨b,-,hb⟩
 · exact (Ut R).trans ht
 obtain⟨A,hi,he⟩:=Us pg hm hc
 have hpr:=pg.of_surjective f hs
 exact Uw hpr hb (Uq hpr
   ((Nat.le_of_dvd (Nat.pos_of_ne_zero A.index_ne_zero_of_finite) (A.index_map_dvd hs)).trans_eq hi)
   (he.map f))
lemma Uy {a:ℕ} (hm:Ug p G a) (hc:Jr p G):
   ¬ JD G:=by
 rintro⟨N,hN,hlt⟩
 exact hlt.not_ge ((Ux pg hm hc (QuotientGroup.mk' N)
   (QuotientGroup.mk'_surjective N)).trans (Uv pg hm))
end
section
open Subgroup
open scoped commutatorElement
variable {G:Type*} [Group G] {p:ℕ} [hp:PP p] [Finite G] (pg:IsPGroup p G)
abbrev U (G:Type*) [Group G]:=Subgroup.upperCentralSeries G
include pg
lemma Uz {a i:ℕ} (hm:Ug p G a) (hi:i≤ a+1):
   nC (U G i)=p^i:=by
 induction i generalizing G a with
 | zero=>simp[U]
 | succ i ih=>
   cases i with
   | zero=>simpa[U] using (Uk pg hm).1
   | succ i=>
     cases a with
     | zero=>omega
     | succ a=>
       have he:=ih (pg.to_quotient (center G)) (Ul pg hm) (by omega)
       have hcard:=(U (G ⧸ center G) (i+1)).index_mul_card
       rw[he,(Uk pg hm).2] at hcard
       have hu:(U G (i+1+1)).index=(U (G ⧸ center G) (i+1)).index:=by
         unfold U
         rw[←Subgroup.comap_upperCentralSeries_quotient_center]
         exact index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
       apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (U G (i+1+1)).index_ne_zero_of_finite)
       rw[index_mul_card,hm.1,hu,psc p (i+1),←ma',hcard,←psc]
lemma UA {a:ℕ} (hm:Ug p G a) (x:G):x^p∈U G (a+1):=by
 induction a generalizing G with
 | zero=>
   have hnil:=pg.isNilpotent
   have hq:=(Uk pg hm).2
   let f:=QuotientGroup.mk' (center G)
   have hd:=_root_.orderOf_dvd_natCard (f x)
   rw[hq] at hd
   obtain⟨k,hk,he⟩:=(Nat.dvd_prime_pow hp.out).mp hd
   have hlt:k≤1:=by
     by_contra hn
     have:IsCyclic (G ⧸ center G):=
       isCyclic_of_orderOf_eq_card (f x) (by rw[he,hq,show k=2 by omega])
     have hh:=Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr
       (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center f (QuotientGroup.ker_mk' _).le)
     exact (show ¬ 2≤1 by decide) (hm.2.trans hh)
   rw[U,Subgroup.upperCentralSeries_one]
   apply (qeo _).mp
   change f (x^p)=1
   rw[map_pow,←odp',he]
   simpa using pow_dvd_pow p hlt
 | succ a ih=>
   unfold U
   rw[←Subgroup.comap_upperCentralSeries_quotient_center,mem_comap,map_pow]
   exact ih (pg.to_quotient (center G)) (Ul pg hm) _
lemma UB {a i:ℕ} (hm:Ug p G a) (hi:i≤ a):U G i< U G (i+1):=by
 refine lt_of_le_not_ge (Subgroup.upperCentralSeries_mono _ (Nat.le_succ _)) ?_
 intro hh
 have h:=card_le_of_le hh
 rw[Uz pg hm (by omega),Uz pg hm (by omega),ple hp.out.one_lt] at h
 omega
lemma UC {a i:ℕ} (hm:Ug p G a) (hi:i≤ a) {K:Subgroup G} (hk:U G i≤ K)
   (hn:¬ U G (i+1)≤ K):U G (i+1)⊓K≤ U G i:=by
 have hu:=UB pg hm hi
 have hc:=Jf (U G i) (U G (i+1))
 rw[inf_of_le_left hu.le,Uz pg hm (by omega),Uz pg hm (by omega),psc,
   mul_right_inj' (pow_ne_zero _ hp.out.ne_zero)] at hc
 have he:=relIndex_mul_relIndex _ _ _ (le_inf hu.le hk)
   (show U G (i+1)⊓K≤ U G (i+1) from inf_le_left)
 rw[inf_relIndex_left,hc] at he
 have hd:=hp.out.eq_one_or_self_of_dvd _ (dvd_of_mul_left_eq _ he)
 rw[hd.resolve_left (fun ho=>hn (relIndex_eq_one.mp ho)),mul_eq_right₀ hp.out.ne_zero] at he
 exact relIndex_eq_one.mp he
lemma UD (h5:5≤ p) (A B C:Subgroup G) (ha:A≠⊤) (hb:B≠⊤) (hc:C≠⊤):
   ∃x:G,x∉A∧x∉B∧x∉C:=by
 have bound (H:Subgroup G) (h:H≠⊤):5*(H:Set G).ncard≤ nC G:=by
   have hd:=Ji pg H ⊤ fun ht=>h (top_unique ht)
   rw[relIndex_top_right] at hd
   rw[←Nat.card_coe_set_eq]
   exact (nmr _ (h5.trans (Nat.le_of_dvd
     (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hd))).trans_eq H.index_mul_card
 by_contra! h
 have he:(A:Set G) ∪ B ∪ C=Set.univ:=by
   ext x
   by_cases hx:x∈A
   · exact iff_of_true (.inl (.inl hx)) trivial
   by_cases hy:x∈B
   · exact iff_of_true (.inl (.inr hy)) trivial
   exact iff_of_true (.inr (h x hx hy)) trivial
 have h1:=Set.ncard_union_le ((A:Set G) ∪ B) C
 rw[he,Set.ncard_univ] at h1
 have h2:=Set.ncard_union_le (A:Set G) B
 have h3:=bound A ha
 have h4:=bound B hb
 have h6:=bound C hc
 have h7:0< nC G:=Nat.card_pos
 omega
end
section
open Subgroup
open scoped commutatorElement
variable {G:Type*} [Group G] {p:ℕ} [hp:PP p] [Finite G] (pg:IsPGroup p G)
def centMod (S:Set G) (i:ℕ):Subgroup G:=
 let f:=QuotientGroup.mk' (U G i)
 (centralizer (f '' S)).comap f
omit [Finite G] in
lemma UE {S:Set G} {x:G} {i:ℕ}:
   x∈centMod S i↔∀y∈S,⁅y,x⁆∈U G i:=by
 let f:=QuotientGroup.mk' (U G i)
 change f x∈centralizer (f '' S)↔_
 rw[mem_centralizer_iff,Set.forall_mem_image]
 apply forall_congr'
 intro y
 apply forall_congr'
 intro _
 rw[←ce1,←map_commutatorElement]
 exact qeo _
omit [Finite G] in
lemma UF {i:ℕ} (x:G) {y:G} (hy:y∈U G (i+1)):⁅x,y⁆∈U G i:=by
 rw[←commutatorElement_inv]
 exact (U G i).inv_mem (Subgroup.mem_upperCentralSeries_succ_iff.mp hy x)
def bad (G:Type*) [Group G] (i:ℕ):=centMod (G:=G) (U G (i+2)) i
include pg
lemma UG {a i:ℕ} (hm:Ug p G a) (hi:i+1≤ a):bad G i≠⊤:=by
 intro h
 apply (UB pg hm hi).not_ge
 intro y hy
 exact Subgroup.mem_upperCentralSeries_succ_iff.mpr fun x=>
   UE.mp (show x∈bad G i by rw[h];trivial) y hy
lemma UH {a i:ℕ} (hm:Ug p G a) (hi:i+1≤ a) {x:G} (h:x∉bad G i)
   {y:G} (hy:y∈U G (i+2)) (he:⁅x,y⁆∈U G i):y∈U G (i+1):=by
 let K:=centMod {x} i
 have hk:U G (i+1)≤ K:=by
   intro v hv
   apply UE.mpr
   rintro _ rfl
   exact UF _ hv
 have hn:¬ U G (i+2)≤ K:=by
   intro hu
   apply h
   apply UE.mpr
   intro v hv
   rw[←commutatorElement_inv]
   exact (U G i).inv_mem (UE.mp (hu hv) x rfl)
 apply UC pg hm hi hk hn
 refine⟨hy,UE.mpr ?_⟩
 rintro _ rfl
 exact he
lemma UI {a:ℕ} (hm:Ug p G a):U G (a+1)≠⊤:=by
 intro h
 have he:=Uz pg hm (le_refl _)
 rw[h,card_top,hm.1] at he
 have:=Nat.pow_right_injective hp.out.one_lt he
 omega
lemma UJ (h5:5≤ p) (hm:Ug p G 2):
   ∃x t:G,x^p∈center G∧⁅x,t⁆∈U G 3∧⁅x,t⁆∉U G 2∧
     ⁅x,⁅x,t⁆⁆∈U G 2∧⁅x,⁅x,t⁆⁆∉U G 1:=by
 obtain⟨x,hx,h0,h1⟩:=UD pg h5 _ _ _ (UI pg hm)
   (UG pg hm (i:=0) (by decide)) (UG pg hm (i:=1) (by decide))
 have hx3:=UA pg hm x
 have hx2:=UH pg hm (by decide) h1 hx3 (by simp[((Commute.refl x).pow_right p).commutator_eq])
 have hx1:=UH pg hm (by decide) h0 hx2 (by simp[((Commute.refl x).pow_right p).commutator_eq])
 rw[U,Subgroup.upperCentralSeries_one] at hx1
 have hh:∃t:G,⁅x,t⁆∉U G 2:=by
   by_contra! ht
   exact hx (Subgroup.mem_upperCentralSeries_succ_iff.mpr ht)
 obtain⟨t,ht⟩:=hh
 have hu:U G 4=⊤:=by
   have:=pg.isNilpotent
   apply Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
   by_contra! hg
   have h:=Uj pg (a:=3) hg hm.1
   omega
 have hc:=UF x (show t∈U G (3+1) by rw[hu];trivial)
 exact⟨x,t,hx1,hc,ht,UF _ hc,fun he=>ht (UH pg hm (by decide) h1 hc he)⟩
end
section
open Subgroup
open scoped commutatorElement
variable {G:Type*} [Group G]
lemma UK {d:G} (hd:d∈U G 2) (x t:G):Commute d ⁅x,t⁆:=by
 have hc (v:G):⁅d,v⁆∈center G:=by
   rw[←Subgroup.upperCentralSeries_one]
   exact Subgroup.mem_upperCentralSeries_succ_iff.mp hd v
 let f:G→*G:={
   toFun:=fun v=>⁅d,v⁆
   map_one':=by simp
   map_mul':=fun a b=>by
     rw[commutatorElement_mul_right_eq_mul_conj,ma' _ a ⁅d,b⁆,
       mem_center_iff.mp (hc b) a,←ma',mul_inv_cancel_right] }
 apply commutatorElement_eq_one_iff_commute.mp
 change f ⁅x,t⁆=1
 rw[map_commutatorElement,ce1]
 exact mem_center_iff.mp (hc t) _
lemma UL (x t c d e:G)
   (ht:⁅x,t⁆=c) (hc:⁅x,c⁆=d) (hd:⁅x,d⁆=e)
   (he:e∈center G) (hcd:Commute c d) (n:ℕ):
   MulAut.conj (x^n) d=e^n*d∧
   MulAut.conj (x^n) c=e^(n.choose 2)*(d^n*c)∧
   MulAut.conj (x^n) t=e^(n.choose 3)*(d^(n.choose 2)*(c^n*t)):=by
 have hfix (k:ℕ):MulAut.conj (x^k) e=e:=by
   rw[MulAut.conj_apply,mem_center_iff.mp he,mul_inv_cancel_right]
 have hce:Commute c e:=mem_center_iff.mp he _
 have hde:Commute d e:=mem_center_iff.mp he _
 induction n with
 | zero=>simp
 | succ n ih=>
   have hrec (v:G):
       MulAut.conj (x^(n+1)) v=
       MulAut.conj (x^n) ⁅x,v⁆*MulAut.conj (x^n) v:=by
     rw[psc,mM',MulAut.mul_apply,conj_eq_commutatorElement_mul (g₁:=x),mM']
   refine⟨?_,?_,?_⟩
   · rw[hrec,hd,hfix,ih.1,pow_succ',ma']
   · rw[hrec,hc,ih.1,ih.2.1,Nat.choose_succ_succ n 1,Nat.choose_one_right,pad,
       pow_succ' d,ma',ma',ma',(hde.pow_right _).left_comm]
   · rw[hrec,ht,ih.2.1,ih.2.2,Nat.choose_succ_succ n 2,Nat.choose_succ_succ n 1,
       Nat.choose_one_right,pad,pad,pow_succ' c]
     simp only[ma']
     rw[(hce.pow_right _).left_comm,((hde.pow_left _).pow_right _).left_comm,
       (hcd.pow_right _).left_comm]
lemma UM {p:ℕ} [hp:PP p] (h5:5≤ p) (x t c d:G)
   (ht:⁅x,t⁆=c) (hc:⁅x,c⁆=d) (hd:d∈U G 2) (hx:x^p∈center G):
   c^p=1∧d^p=1:=by
 let e:=⁅x,d⁆
 have he:e∈center G:=by
   rw[←Subgroup.upperCentralSeries_one]
   exact UF _ hd
 have hs:=UL x t c d e ht hc rfl he (ht▸(UK hd x t).symm) p
 have hfix (v:G):MulAut.conj (x^p) v=v:=by
   rw[MulAut.conj_apply,←mem_center_iff.mp hx v,mul_inv_cancel_right]
 simp only[hfix] at hs
 obtain⟨h1,h2,h3⟩:=hs
 have hpe:e^p=1:=mul_right_cancel (h1.symm.trans (om1 d).symm)
 have he2:e^(p.choose 2)=1:=odp'.mp
   ((odp'.mpr hpe).trans (hp.out.dvd_choose_self (by decide) (by omega)))
 have he3:e^(p.choose 3)=1:=odp'.mp
   ((odp'.mpr hpe).trans (hp.out.dvd_choose_self (by decide) (by omega)))
 rw[he2,om1] at h2
 have hpd:d^p=1:=mul_right_cancel (h2.symm.trans (om1 c).symm)
 have hd2:d^(p.choose 2)=1:=odp'.mp
   ((odp'.mpr hpd).trans (hp.out.dvd_choose_self (by decide) (by omega)))
 rw[he3,om1,hd2,om1] at h3
 exact⟨mul_right_cancel (h3.symm.trans (om1 t).symm),hpd⟩
end
section
open Subgroup
open scoped commutatorElement
variable {G:Type*} [Group G] [Finite G] {p:ℕ} [hp:PP p] (pg:IsPGroup p G)
include pg
lemma UN {a i:ℕ} (hm:Ug p G a) (hi:i≤ a)
   {x:G} (hx:x∈U G (i+1)) (hn:x∉U G i):U G i⊔zpowers x=U G (i+1):=by
 refine lanti (sup_le (UB pg hm hi).le (zpowers_le.mpr hx)) ?_
 by_contra h
 exact hn (UC pg hm hi le_sup_left h
   ⟨hx,(show zpowers x≤ U G i⊔zpowers x from le_sup_right) (mem_zpowers _)⟩)
lemma UO {a i:ℕ} (hm:Ug p G a) (hi:i≤ a)
   {x:G} (hx:x∈U G (i+1)) (hn:x∉U G i) (he:Uo p (U G i))
   (hpw:x^p=1) (hc:∀y∈U G i,Commute x y):Uo p (U G (i+1)):=by
 rw[←UN pg hm hi hx hn]
 constructor
 · intro y hy
   obtain⟨z,hz,t,⟨n,rfl⟩,rfl⟩:=mem_sup_of_normal_left.mp hy
   rw[((hc z hz).symm.zpow_right n).mul_pow,he.1 z hz,om1,←zpow_natCast,
     ←zpow_mul,mc',zpow_mul,zpow_natCast,hpw,one_zpow]
 · intro y hy v hv
   obtain⟨z,hz,t,⟨m,rfl⟩,rfl⟩:=mem_sup_of_normal_left.mp hy
   obtain⟨w,hw,u,⟨n,rfl⟩,rfl⟩:=mem_sup_of_normal_left.mp hv
   exact ((he.2 z hz w hw).mul_right ((hc z hz).symm.zpow_right n)).mul_left
     (((hc w hw).zpow_left m).mul_right (((Commute.refl x).zpow_left m).zpow_right n))
lemma UP {a:ℕ} (hm:Ug p G a):Uo p (U G 1):=by
 rw[U,Subgroup.upperCentralSeries_one]
 refine⟨fun x hx=>?_,fun x _ y hy=>mem_center_iff.mp hy _⟩
 rw[←(Uk pg hm).1]
 exact odp'.mp ((center G).orderOf_dvd_natCard hx)
lemma UQ (h5:5≤ p) (hm:Ug p G 2):Uo p (U G 3):=by
 obtain⟨x,t,hx,hc,hcn,hd,hdn⟩:=UJ pg h5 hm
 obtain⟨hpc,hpd⟩:=UM h5 x t _ _ rfl rfl hd hx
 have he:=UO pg hm (by decide) hd hdn (UP pg hm) hpd (by
   rw[U,Subgroup.upperCentralSeries_one]
   exact fun _ hy=>mem_center_iff.mp hy _)
 exact UO pg hm (by decide) hc hcn he hpc (fun y hy=>(UK hy x t).symm)
lemma UR (h5:5≤ p) (hm:Ug p G 1):Uo p (U G 2):=by
 obtain⟨x,hx,h0,-⟩:=UD pg h5 _ _ _ (UI pg hm)
   (UG pg hm (i:=0) (by decide)) (UI pg hm)
 have hx1:=UH pg hm (by decide) h0 (UA pg hm x) (by
   simp[((Commute.refl x).pow_right p).commutator_eq])
 rw[U,Subgroup.upperCentralSeries_one] at hx1
 have hh:∃t:G,⁅x,t⁆∉U G 1:=by
   by_contra! ht
   exact hx (Subgroup.mem_upperCentralSeries_succ_iff.mpr ht)
 obtain⟨t,ht⟩:=hh
 have hu:U G 3=⊤:=by
   have:=pg.isNilpotent
   apply Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
   by_contra! hg
   have h:=Uj pg (a:=2) hg hm.1
   omega
 have hc:=UF x (show t∈U G (2+1) by rw[hu];trivial)
 have hd:⁅x,⁅x,t⁆⁆∈U G 2:=(UB pg hm (i:=1) (by decide)).le (UF x hc)
 have hpw:=(UM h5 x t _ _ rfl rfl hd hx1).1
 refine UO pg hm (by decide) hc ht (UP pg hm) hpw ?_
 rw[U,Subgroup.upperCentralSeries_one]
 exact fun _ hy=>mem_center_iff.mp hy _
end
section
open Subgroup
variable {G R:Type*} [Group G] [Group R] [Finite G] [Finite R]
 {p:ℕ} [hp:PP p] (pg:IsPGroup p G)
include pg
lemma US {a:ℕ} (hm:Ug p G a) (he:Uo p (U G (a+1))):
   faithfulDegree G≤ p^3:=by
 let A:=U G (a+1)
 have hi:A.index=p^2:=by
   apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=A))
   rw[card_mul_index,hm.1,Uz pg hm (le_refl _),←pad]
 have hs:(⊤:Subgroup A)≤ soc p A:=by
   intro x _
   exact⟨mem_center_iff.mpr fun y=>se' (he.2 y y.property x x.property).eq,
     se' (he.1 x x.property)⟩
 have hc:invisible G (p^3)⊓soc p G=⊥:=by
   refine le_bot_iff.mp fun z hz=>?_
   have hz1:z∈U G 1:=by rw[U,Subgroup.upperCentralSeries_one];exact hz.2.1
   have hzA:z∈A:=Subgroup.upperCentralSeries_mono G (show 1≤ a+1 by omega) hz1
   change z=1
   by_contra hn
   obtain⟨K,hK,hzK⟩:=Up hs (⟨z,hzA⟩:A) (fun e=>hn (ca' Subtype.val e))
   have hle:(K.map A.subtype).index≤ p^3:=by
     rw[index_map_subtype,hi,pow_succ' p 2]
     exact nmr _ hK
   obtain⟨y,hy,heq⟩:=mem_map.mp (Je _ hle hz.1)
   exact hzK ((show y=(⟨z,hzA⟩:A) from se' heq)▸hy)
 have hr:rk p (center G)=1:=by
   rw[rk,(Uk pg hm).1]
   simpa using nlp hp.out.one_lt 1
 rw[JB pg hc]
 calc
   _≤∑ _i∈Finset.range (p^3),1:=fsl fun i _=>
     (Jg p (show invisible G i⊓soc p G≤ center G from fun _ hz=>hz.2.1)).trans_eq hr
   _=_:=by simp
lemma UT (h5:5≤ p) {a:ℕ} (ha:a≤2) (hm:Ug p G a):
   faithfulDegree G≤ p^3:=by
 interval_cases a
 · exact (Ut G).trans_eq hm.1
 · exact US pg hm (UR pg h5 hm)
 · exact US pg hm (UQ pg h5 hm)
lemma UU (h5:5≤ p) (hm:Ug p G 3)
   (f:G→*R) (hs:Surjective f) (hn:f.ker≠⊥):
   faithfulDegree R≤ p^3:=by
 have hl:=Um pg hm hn
 have hf:=QuotientGroup.lift_surjective_of_surjective (center G) f hs hl
 rcases Un (pg.to_quotient (center G)) (Ul pg hm) _ hf with h | ⟨a,ha,hh⟩
 · exact (Ut R).trans (h.trans (npw hp.out.pos (by decide)))
 · exact UT (pg.of_surjective f hs) h5 ha hh
lemma UV (h5:5≤ p) (ho:nC G=p^6) (he:JD G):
   (⊤:Subgroup G).lowerCentralSeries 4=⊥:=by
 have:=pg.isNilpotent
 apply Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
 by_contra! h
 have hm:Ug p G 3:=⟨ho,h⟩
 have hn:p^3≤ faithfulDegree G:=
   le_of_not_gt fun hh=>Uy pg hm (Uf pg hh) he
 obtain⟨N,hN,hl⟩:=he
 let f:=QuotientGroup.mk' N
 have hs:=QuotientGroup.mk'_surjective N
 have hk:f.ker≠⊥:=by
   intro hk
   have e:=MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff _).mp hk,hs⟩
   exact hl.ne (JE e)
 exact hl.not_ge ((UU pg h5 hm f hs hk).trans hn)
end
section
variable {G R:Type*} [Group G] [Group R]
lemma UW [Finite G] (f:R→*G) (hi:Injective f):
   faithfulDegree R≤ faithfulDegree G:=by
 obtain⟨e,he⟩:=Jc G
 simpa only[Nat.card_fin] using Jb (e.comp f) (he.comp hi)
lemma UX {A B:Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
   (f:A→*B) (hs:Surjective f):faithfulDegree B≤ faithfulDegree A:=by
 obtain⟨eA⟩:=CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
 obtain⟨eB⟩:=CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B ℂ
 let pre:(B→*ℂˣ)→*(A→*ℂˣ):=
   { toFun:=fun g=>g.comp f,map_one':=rfl,map_mul':=fun _ _=>rfl }
 have hi:Injective pre:=by
   intro g h he
   ext b:1
   obtain⟨a,rfl⟩:=hs b
   exact DFunLike.congr_fun he a
 exact UW (eA.toMonoidHom.comp (pre.comp eB.symm.toMonoidHom))
   (eA.injective.comp (hi.comp eB.symm.injective))
lemma UY [Finite G] (hc:IsMulCommutative G):¬ JD G:=by
 let:CommGroup G:={ (inferInstance:Group G) with mul_comm:=hc.is_comm.comm }
 rintro⟨N,hN,hlt⟩
 exact hlt.not_ge (UX (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N))
end
section
open Subgroup
variable {G R:Type*} [Group G] [Group R] [Finite G] {p:ℕ} [hp:PP p]
   (pg:IsPGroup p G)
include pg
lemma UZ (f:G→*R) (hs:Surjective f):
   ∃B:Subgroup G,Surjective (f.comp B.subtype)∧B⊓f.ker≤ frattini G:=by
 let P:Subgroup G→ Prop:=fun H=>∀z:R,∃x∈H,f x=z
 have htop:P ⊤:=by
   intro z
   obtain⟨x,hx⟩:=hs z
   exact⟨x,mem_top _,hx⟩
 obtain⟨B,-,hB,hm⟩:=Finite.exists_le_minimal (p:=P) htop
 refine⟨B,?_,?_⟩
 · intro z
   obtain⟨x,hx,he⟩:=hB z
   exact⟨⟨x,hx⟩,he⟩
 rw[←JS pg]
 intro x hx
 apply JN.mpr
 intro A hi
 rcases JU pg hi with rfl|he
 · trivial
 have:=JR pg he
 by_contra hn
 have hsup:A⊔zpowers x=⊤:=
   (JQ he).2 _ (lt_of_le_not_ge le_sup_left fun hh=>
     hn (zpowers_le.mp (le_sup_right.trans hh)))
 have hcut:P (B⊓A):=by
   intro z
   obtain⟨v,hv,hz⟩:=hB z
   obtain⟨y,hy,w,hw,rfl⟩:=mem_sup_of_normal_left.mp
     (show v∈A⊔zpowers x by rw[hsup];trivial)
   have hwB:=(show zpowers x≤ B from zpowers_le.mpr hx.1) hw
   have hwf:=(show zpowers x≤ f.ker from zpowers_le.mpr hx.2) hw
   rw[mM',MonoidHom.mem_ker.mp hwf,mo1] at hz
   exact⟨y,⟨(B.mul_mem_cancel_right hwB).mp hv,hy⟩,hz⟩
 exact hn ((hm hcut inf_le_left hx.1).2)
lemma Ba (f:G→*R) (hs:Surjective f):
   faithfulDegree R≤ faithfulDegree (G ⧸ (f.ker⊓frattini G)):=by
 obtain⟨B,hB,hle⟩:=UZ pg f hs
 let g:=f.comp B.subtype
 let N:=f.ker⊓frattini G
 let j:=(QuotientGroup.mk' N).comp B.subtype
 have he:g.ker=j.ker:=by
   ext x
   change f x=1↔(QuotientGroup.mk (x:G):G ⧸ N)=1
   rw[qeo]
   exact⟨fun h=>⟨h,hle ⟨x.property,h⟩⟩,fun h=>h.1⟩
 let q:=QuotientGroup.lift g.ker j he.le
 have hq:Injective q:=by
   rw[←MonoidHom.ker_eq_bot_iff,QuotientGroup.ker_lift,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
   exact he.ge
 let e:=QuotientGroup.quotientKerEquivOfSurjective g hB
 exact UW (q.comp e.symm.toMonoidHom) (hq.comp e.symm.injective)
lemma Bb (h:JD G):
   ∃(N:Subgroup G) (_:N.Normal),N≠⊥∧N≤ frattini G∧
     faithfulDegree G< faithfulDegree (G ⧸ N):=by
 obtain⟨K,hK,hlt⟩:=h
 let f:=QuotientGroup.mk' K
 let N:=f.ker⊓frattini G
 have hh:faithfulDegree G< faithfulDegree (G ⧸ N):=
   hlt.trans_le (Ba pg f (QuotientGroup.mk'_surjective K))
 refine⟨N,inferInstance,?_,inf_le_right,hh⟩
 intro he
 have hi:Injective (QuotientGroup.mk' N):=
   (MonoidHom.ker_eq_bot_iff _).mp ((QuotientGroup.ker_mk' N).trans he)
 have e:=MulEquiv.ofBijective (QuotientGroup.mk' N) ⟨hi,QuotientGroup.mk'_surjective N⟩
 exact hh.ne (JE e)
end
section
variable {L:Type} [LieRing L]
def Five (L:Type) [LieRing L]:Prop:=
 ∀x y z w v:L,⁅⁅⁅⁅x,y⁆,z⁆,w⁆,v⁆=0
def lindex (H:LieSubalgebra ℤ L):ℕ:=nC L/nC H
def lsoc (p:ℕ) (L:Type) [LieRing L]:AddSubgroup L where
 carrier:={z:L | (∀x:L,⁅z,x⁆=0)∧p•z=0}
 zero_mem':=by simp
 add_mem':=fun {x y} hx hy=>⟨fun z=>by rw[adl,hx.1,hy.1,a0'],
   by rw[sa',hx.2,hy.2,a0']⟩
 neg_mem':=fun {x} hx=>⟨fun z=>by rw[neg_lie,hx.1,ngz],
   by rw[smul_neg,hx.2,ngz]⟩
def linvis (L:Type) [LieRing L] (n:ℕ):AddSubgroup L:=
 ⨅ H:LieSubalgebra ℤ L,⨅ (_:lindex H≤ n),H.toSubmodule.toAddSubgroup
def lFr (p:ℕ) (L:Type) [LieRing L]:=linvis L p
def lLayer (p:ℕ) (L:Type) [LieRing L] (a:ℕ):=linvis L (p^a)⊓lsoc p L
def lrk (p:ℕ) (H:AddSubgroup L):ℕ:=Nat.log p (nC H)
def ldeg (p:ℕ) (L:Type) [LieRing L]:ℕ:=
 ∑ i∈Finset.range (nC L),lrk p (linvis L i⊓lsoc p L)
def LEx (p:ℕ) (L:Type) [LieRing L]:Prop:=
 ∃(Q:Type) (_:LieRing Q) (f:L→ₗ⁅ℤ⁆ Q),
   Surjective f∧ldeg p L< ldeg p Q
def Bc (p:ℕ) (L:Type) [LieRing L]:Prop:=
 nC L=p^6∧Five L∧LEx p L
structure Bd (p:ℕ) (high:Bool) where
 I:Type
 [fin:Finite I]
 obj:I→ Type
 [lie:∀i,LieRing (obj i)]
 sound:∀i,Bc p (obj i)
 part:∀i,(p^3≤ ldeg p (obj i)↔high=true)
 inj:∀i j,Nonempty (obj i≃ₗ⁅ℤ⁆ obj j)→ i=j
 all:∀(L:Type) [LieRing L] [Finite L],Bc p L→
   (p^3≤ ldeg p L↔high=true)→∃i,Nonempty (obj i≃ₗ⁅ℤ⁆ L)
instance {p:ℕ} {b:Bool} (C:Bd p b):Finite C.I:=C.fin
instance {p:ℕ} {b:Bool} (C:Bd p b) (i:C.I):LieRing (C.obj i):=C.lie i
end
section
class Be (p:ℕ) where
 pair:{G L:Type}→ [Group G]→ [LieRing L]→(G≃ L)→ Prop
 log:∀(G:Type) [Group G] [Finite G],nC G∣p^6→
   (⊤:Subgroup G).lowerCentralSeries 4=⊥→
   ∃(L:Type) (_:LieRing L) (e:G≃ L),pair e
 exp:∀(L:Type) [LieRing L] [Finite L],nC L∣p^6→ Five L→
   ∃(G:Type) (_:Group G) (e:G≃ L),pair e
 five:∀{G L:Type} [Group G] [LieRing L] {e:G≃ L},pair e→ Five L
 pow:∀{G L:Type} [Group G] [LieRing L] {e:G≃ L},pair e→
   ∀x n,e (x^(n:ℕ))=n•e x
 comm:∀{G L:Type} [Group G] [LieRing L] {e:G≃ L},pair e→
   ∀x y,Commute x y↔⁅e x,e y⁆=0
 sub:∀{G L:Type} [Group G] [LieRing L] {e:G≃ L},pair e→
   ∀H:Subgroup G,∃K:LieSubalgebra ℤ L,∀x,e x∈K↔x∈H
 grp:∀{G L:Type} [Group G] [LieRing L] {e:G≃ L},pair e→
   ∀K:LieSubalgebra ℤ L,∃H:Subgroup G,∀x,e x∈K↔x∈H
 hom:∀{G L R Q:Type} [Group G] [LieRing L] [Group R] [LieRing Q]
   {e:G≃ L} {d:R≃ Q},pair e→ pair d→∀f:G→ R,
   let F:=d∘ f∘ e.symm
   (∀x y,f (x*y)=f x*f y)↔
   ((∀x y,F (x+y)=F x+F y)∧∀x y,F ⁅x,y⁆=⁅F x,F y⁆)
def lpart (p:ℕ) (L:Type) [LieRing L] (n:ℕ):=
 ∑ i∈Finset.range n,lrk p (linvis L i⊓lsoc p L)
structure Bf (p:ℕ) (L:Type) [LieRing L]:Prop where
 card:nC L∣p^6
 five:Five L
lemma Bc.small {p:ℕ} {L:Type} [LieRing L] (h:Bc p L):Bf p L:=
 ⟨dvd_of_eq h.1,h.2.1⟩
end
section
variable {G L R Q:Type} [Group G] [LieRing L] [Group R] [LieRing Q]
 {p:ℕ} [b:Be p] {e:G≃ L} {d:R≃ Q}
lemma Bg {x:L} {n:ℕ}:
   x∈linvis L n↔∀H:LieSubalgebra ℤ L,lindex H≤ n→ x∈H:=by
 simp only[linvis,AddSubgroup.mem_iInf]
 rfl
lemma Bh [Finite L] (H:LieSubalgebra ℤ L):lindex H*nC H=nC L:=
 Nat.div_mul_cancel (dvd_of_mul_right_eq _ H.toSubmodule.toAddSubgroup.card_mul_index)
lemma Bi [Finite G] (e:G≃ L) {H:Subgroup G} {K:LieSubalgebra ℤ L}
   (he:∀x,e x∈K↔x∈H):lindex K=H.index:=by
 have hc:nC H=nC K:=ncr
   (e.subtypeEquiv (p:=fun x=>x∈H) (q:=fun y=>y∈K) fun x=>(he x).symm)
 rw[lindex,←hc,←ncr e,←H.index_mul_card,Nat.mul_div_cancel _ Nat.card_pos]
lemma Bj (he:b.pair e):e 1=0:=by simpa using b.pow he 1 0
lemma Bk (he:b.pair e) (x:G):e x∈lsoc p L↔x∈soc p G:=by
 change ((∀y:L,⁅e x,y⁆=0)∧p•e x=0)↔x∈sgZ G∧x^p=1
 rw[sgc',←b.pow he,←Bj he,e.injective.eq_iff]
 simp only[Bj he]
 exact and_congr (Iff.intro
   (fun h y=>((b.comm he x y).mpr (h _)).symm.eq)
   (fun h y=>by
     obtain⟨z,rfl⟩:=e.surjective y
     exact (b.comm he x z).mp (Commute.symm (h z)))) Iff.rfl
variable [Finite G]
lemma Bl (he:b.pair e) (x:G) (n:ℕ):
   e x∈linvis L n↔x∈invisible G n:=by
 rw[Bg,JN]
 constructor
 · intro h H hh
   obtain⟨K,hK⟩:=b.sub he H
   exact (hK x).mp (h K ((Bi e hK).trans_le hh))
 · intro h K hk
   obtain⟨H,hH⟩:=b.grp he K
   exact (hH x).mpr (h H ((Bi e hH).symm.trans_le hk))
omit b [Finite G] in
lemma Bm (e:G≃ L) {H:Subgroup G} {K:AddSubgroup L}
   (he:∀x,e x∈K↔x∈H):lrk p K=rk p H:=by
 have hc:nC H=nC K:=ncr
   (e.subtypeEquiv (p:=fun x=>x∈H) (q:=fun y=>y∈K) fun x=>(he x).symm)
 rw[rk,lrk,hc]
lemma Bn (he:b.pair e) (n:ℕ):
   lrk p (linvis L n⊓lsoc p L)=rk p (invisible G n⊓soc p G):=
 Bm e fun x=>and_congr (Bl he x n) (Bk he x)
lemma Bo (he:b.pair e) (n:ℕ):lpart p L n=part p G n:=
 fsc rfl fun i _=>Bn he i
lemma Bp (he:b.pair e) (n:ℕ):
   linvis L n⊓lsoc p L=⊥↔invisible G n⊓soc p G=⊥:=by
 rw[←le_bot_iff,←le_bot_iff]
 constructor
 · intro h x hx
   apply e.injective
   rw[Bj he]
   exact h ⟨(Bl he x n).mpr hx.1,(Bk he x).mpr hx.2⟩
 · intro h y hy
   obtain⟨x,rfl⟩:=e.surjective y
   have hx:x=1:=h ⟨(Bl he x n).mp hy.1,(Bk he x).mp hy.2⟩
   exact hx▸Bj he
lemma Bq [PP p] (he:b.pair e) (pg:IsPGroup p G):
   ldeg p L=faithfulDegree G:=by
 rw[Jq pg,ldeg,cost,←ncr e]
 exact fsc rfl fun i _=>Bn he i
omit [Finite G] in
def Br (he:b.pair e) (hd:b.pair d) (f:G→*R):L→ₗ⁅ℤ⁆ Q:=
 let h:=(b.hom he hd f).mp (mM' f)
 ⟨(AddMonoidHom.mk' _ h.1).toIntLinearMap,fun {_ _}=>h.2 _ _⟩
omit [Finite G] in
def Bs (he:b.pair e) (hd:b.pair d) (f:L→ₗ⁅ℤ⁆ Q):G→*R:=by
 let g:G→ R:=d.symm∘ f∘ e
 refine MonoidHom.mk' g ((b.hom he hd g).mpr ?_)
 have hh:d∘ g∘ e.symm=⇑f:=by ext;simp[g]
 rw[hh]
 exact⟨mA' f,f.map_lie⟩
omit [Finite G] in
lemma Bt (he:b.pair e) (hd:b.pair d):
   Nonempty (G≃*R)↔Nonempty (L≃ₗ⁅ℤ⁆ Q):=
 ⟨fun⟨f⟩=>⟨LieEquiv.ofBijective (Br he hd f.toMonoidHom)
   (d.bijective.comp (f.bijective.comp e.symm.bijective))⟩,
   fun⟨f⟩=>⟨MulEquiv.ofBijective (Bs he hd f.toLieHom)
     (d.symm.bijective.comp (f.bijective.comp e.bijective))⟩⟩
end
section
variable {G L Q:Type} [Group G] [LieRing L] [LieRing Q] {p:ℕ} [hp:PP p]
 [b:Be p]
omit b in
lemma Bf.finite (h:Bf p L):Finite L:=
 Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero 6 hp.out.ne_zero) h.card)
include b
lemma realize (h:Bf p L):
   ∃(G:Type) (_:Group G) (_:Finite G) (e:G≃ L),b.pair e∧IsPGroup p G:=by
 have:=h.finite
 obtain⟨G,g,e,he⟩:=b.exp L h.card h.five
 obtain⟨n,-,hn⟩:=(Nat.dvd_prime_pow hp.out).mp h.card
 exact⟨G,g,e.finite_iff.mpr h.finite,e,he,IsPGroup.of_card ((ncr e).trans hn)⟩
lemma Bu (h:Bf p L) (i:ℕ):lpart p L i≤ ldeg p L:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 rw[Bo he,Bq he pg]
 exact JA pg i
lemma Bv (h:Bf p L) {i:ℕ} (hi:linvis L i⊓lsoc p L=⊥):
   ldeg p L=lpart p L i:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 rw[Bo he,Bq he pg]
 exact JB pg ((Bp he i).mp hi)
lemma Bw (h:Bf p L):lpart p L p=p*lrk p (lsoc p L):=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 rw[Bo he,Bm e (Bk he),Jy pg]
lemma Bx (h:Bf p L) (a:ℕ):lpart p L (p^(a+1))=lpart p L (p^a)+
   (p^(a+1)-p^a)*lrk p (lLayer p L a):=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 rw[Bo he,Bo he,lLayer,Bn he]
 exact Jz pg a
lemma By (h:Bf p L) {a:ℕ} (hd:ldeg p L< p^(a+1)) (x:L):
   (p^a:ℕ)•x=0:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 obtain⟨x,rfl⟩:=e.surjective x
 rw[Bq he pg] at hd
 rw[←b.pow he,Ue pg hd,Bj he]
lemma lupper (h:Bf p L) {ι:Type} [Fintype ι] (K:ι→ LieSubalgebra ℤ L)
   (hs:∀z∈lsoc p L,(∀i,z∈K i)→ z=0):ldeg p L≤∑ i,lindex (K i):=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 choose H hH using fun i=>b.grp he (K i)
 have hsep:Jd p H:=by
   intro z hz ha
   apply e.injective
   rw[Bj he]
   exact hs _ ((Bk he z).mpr hz) fun i=>(hH i z).mpr (ha i)
 rw[Bq he pg]
 exact (upper pg H hsep).trans_eq (fsc rfl fun i _=>(Bi e (hH i)).symm)
lemma Bz (h:Bf p L) (hQ:Bf p Q)
   (f:L→ₗ⁅ℤ⁆ Q) (hi:Injective f):ldeg p L≤ ldeg p Q:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 obtain⟨R,r,finR,d,hd,pr⟩:=realize hQ
 rw[Bq he pg,Bq hd pr]
 exact UW (Bs he hd f) (d.symm.injective.comp (hi.comp e.injective))
lemma BA (h:Bf p L) (hQ:Bf p Q)
   (e:L≃ₗ⁅ℤ⁆ Q):ldeg p L=ldeg p Q:=
 lanti (Bz h hQ e.toLieHom e.injective)
   (Bz hQ h e.symm.toLieHom e.symm.injective)
lemma lcube (h:Bf p L) (h5:5≤ p) (hr:lrk p (lsoc p L)≤4):
   ldeg p L< p^3↔lLayer p L 2=⊥:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 rw[Bq he pg,lLayer,Bp he]
 refine⟨Uf pg,fun hc=>?_⟩
 rw[Bm e (Bk he)] at hr
 have hu:rk p (layer p G 1)≤4:=(Jg p inf_le_right).trans hr
 rw[JC pg hc]
 have hle:p≤ p^2:=nsp (by decide) p
 calc
   _≤ p*4+(p^2-p)*4:=Nat.add_le_add (nml _ hr) (nml _ hu)
   _=p^2*4:=by rw[←add_mul,Nat.add_sub_of_le hle]
   _< p^3:=by rw[psc p 2];exact Nat.mul_lt_mul_of_pos_left h5 (ppo hp.out.pos _)
end
section
open Subgroup
variable {G L Q:Type} [Group G] [LieRing L] [LieRing Q]
 {p:ℕ} [hp:PP p] [b:Be p]
omit hp b in
lemma Bf.image (h:Bf p L) (f:L→ₗ⁅ℤ⁆ Q) (hs:Surjective f):
   Bf p Q:=by
 refine⟨(AddSubgroup.card_dvd_of_surjective f.toLinearMap.toAddMonoidHom hs).trans h.card,?_⟩
 intro x y z w v
 obtain⟨x,rfl⟩:=hs x
 obtain⟨y,rfl⟩:=hs y
 obtain⟨z,rfl⟩:=hs z
 obtain⟨w,rfl⟩:=hs w
 obtain⟨v,rfl⟩:=hs v
 simp only[←f.map_lie]
 rw[h.five x y z w v,m0']
lemma BB [Finite G] {e:G≃ L} (he:b.pair e) (h:Bc p L):
   JD G:=by
 have pg:=IsPGroup.of_card ((ncr e).trans h.1)
 obtain⟨Q,q,f,hs,hl⟩:=h.2.2
 obtain⟨R,r,finR,d,hd,pr⟩:=realize (h.small.image f hs)
 rw[Bq he pg,Bq hd pr] at hl
 exact JF (Bs he hd f)
   (d.symm.surjective.comp (hs.comp e.surjective)) hl
omit b in
lemma BC {a:ℕ} [Finite G] (ho:nC G=p^(a+1))
   (N:Subgroup G) (hn:N≠⊥):∃n≤ a,nC (G ⧸ N)=p^n:=by
 obtain⟨k,hk⟩:=(IsPGroup.of_card ho).index N
 have hu:k≤ a:=by
   by_contra! ha
   have ht:nC G≤ N.index:=by
     rw[ho,hk]
     exact npw hp.out.pos ha
   have hlt:1< nC N:=
     lt_of_le_of_ne Nat.card_pos (fun h=>hn (card_eq_one.mp h.symm))
   exact ht.not_gt ((lt_mul_of_one_lt_right
     (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) hlt).trans_eq N.index_mul_card)
 exact⟨k,hu,N.index_eq_card.symm.trans hk⟩
omit b hp in
lemma BD {R:Type} [Group R] (f:G→*R) (hs:Surjective f)
   (h:(⊤:Subgroup G).lowerCentralSeries 4=⊥):
   (⊤:Subgroup R).lowerCentralSeries 4=⊥:=by
 rw[←map_top_of_surjective f hs,←map_lowerCentralSeries,h,Subgroup.map_bot]
lemma BE [Finite G] {e:G≃ L} (he:b.pair e) (h5:5≤ p)
   (ho:nC G=p^6) (hx:JD G):
   ∃(Q:Type) (_:LieRing Q) (f:L→ₗ⁅ℤ⁆ Q),Surjective f∧
     (∃n≤5,nC Q=p^n)∧Five Q∧
     (∀x,f x=0→ x∈lFr p L)∧ldeg p L< ldeg p Q:=by
 have pg:=IsPGroup.of_card ho
 obtain⟨N,hN,hn,hfr,hl⟩:=Bb pg hx
 let g:=QuotientGroup.mk' N
 have hs:Surjective g:=QuotientGroup.mk'_surjective _
 have h4:=BD g hs (UV pg h5 ho hx)
 obtain⟨n,hn5,hc⟩:=BC (a:=5) ho N hn
 have hdv:nC (G ⧸ N)∣p^6:=by rw[hc];exact pow_dvd_pow _ (by omega)
 obtain⟨Q,q,d,hd⟩:=b.log (G ⧸ N) hdv h4
 refine⟨Q,q,Br he hd g,d.surjective.comp (hs.comp e.symm.surjective),
   ⟨n,hn5,(ncr d).symm.trans hc⟩,b.five hd,?_,?_⟩
 · intro x h
   change d (g (e.symm x))=0 at h
   have hxN:e.symm x∈N:=(qeo _).mp
     (d.injective (h.trans (Bj hd).symm))
   have ht:=hfr hxN
   rw[←JS pg,←Bl he,e.apply_symm_apply] at ht
   exact ht
 · rw[Bq he pg,Bq hd (pg.to_quotient N)]
   exact hl
include b
lemma BF (h5:5≤ p) (h:Bc p L):
   ∃(Q:Type) (_:LieRing Q) (f:L→ₗ⁅ℤ⁆ Q),Surjective f∧
     (∃n≤5,nC Q=p^n)∧Five Q∧
     (∀x,f x=0→ x∈lFr p L)∧ldeg p L< ldeg p Q:=by
 obtain⟨G,g,fin,e,he,-⟩:=realize h.small
 exact BE he h5 ((ncr e).trans h.1) (BB he h)
lemma BG (h:Bc p L):∃x y:L,⁅x,y⁆≠0:=by
 obtain⟨G,g,fin,e,he,-⟩:=realize h.small
 by_contra! hn
 exact UY (isMulCommutative_iff.mpr fun x y=>
   ((b.comm he x y).mpr (hn _ _)).eq) (BB he h)
lemma BH (h:Bc p L):lrk p (lsoc p L)≤4:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h.small
 have ho:=(ncr e).trans h.1
 have:=pg.isNilpotent
 have hn:2≤ Group.nilpotencyClass G:=by
   by_contra! hc
   exact UY (Group.IsNilpotent.nilpotencyClass_le_one_iff.mp
     (show Group.nilpotencyClass G≤1 by omega)) (BB he h)
 obtain⟨z,q,hz,hq,hc⟩:=Uh pg
 have hb:=Ui pg hn hz hq
 have hu:=Nat.pow_right_injective hp.out.one_lt (hc.symm.trans ho)
 rw[Bm e (Bk he)]
 refine (Jg p (show soc p G≤ center G from fun _ hx=>hx.1)).trans ?_
 rw[rk,hz,nlp hp.out.one_lt]
 omega
end
section
variable {L:Type} [LieRing L] {p:ℕ} [hp:PP p] [b:Be p]
omit hp b in
def asSub (A:AddSubgroup L) (hb:∀x∈A,∀y∈A,⁅x,y⁆∈A):LieSubalgebra ℤ L:=
 { carrier:=A
   zero_mem':=A.zero_mem
   add_mem':=A.add_mem
   smul_mem':=fun n _ h=>A.zsmul_mem h n
   lie_mem':=fun hx hy=>hb _ hx _ hy }
omit hp b in
lemma BI [Finite L] (H:LieSubalgebra ℤ L):
   lindex H=H.toSubmodule.toAddSubgroup.index:=by
 exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=H))
   ((Bh H).trans H.toSubmodule.toAddSubgroup.index_mul_card.symm)
omit b in
lemma BJ {A:Type} [AddCommGroup A] [Finite A]
   (h:∀x:A,p•x=0) {z:A} (hz:z≠0):
   ∃K:AddSubgroup A,K.index≤ p∧z∉K:=by
 have ht:(⊤:Subgroup (Multiplicative A))≤ soc p (Multiplicative A):=
   fun x _=>⟨sgc'.mpr (fun _=>mc' _ _),h x.toAdd⟩
 obtain⟨H,hi,hn⟩:=Up ht (Multiplicative.ofAdd z) hz
 exact⟨Subgroup.toAddSubgroup H,(Subgroup.index_toAddSubgroup (H:=H)).trans_le hi,hn⟩
omit b in
lemma BK [Finite L] {A:AddSubgroup L} (hpw:∀x:L,p•x∈A)
   (hbr:∀x y:L,⁅x,y⁆∈A):lFr p L≤ A:=by
 intro z hz
 by_contra hn
 let f:=QuotientAddGroup.mk' A
 have hs:Surjective f:=QuotientAddGroup.mk'_surjective _
 have ht:∀y:L ⧸ A,p•y=0:=by
   intro y
   obtain⟨x,rfl⟩:=hs y
   rw[←mn']
   exact (qez _).mpr (hpw x)
 have hn':f z≠0:=fun he=>hn ((qez z).mp he)
 obtain⟨K,hK,hzK⟩:=BJ ht hn'
 have hbr':∀x∈K.comap f,∀y∈K.comap f,⁅x,y⁆∈K.comap f:=by
   intro x _ y _
   change f ⁅x,y⁆∈K
   rw[show f ⁅x,y⁆=0 from (qez _).mpr (hbr x y)]
   exact K.zero_mem
 let T:=asSub (K.comap f) hbr'
 have hi:lindex T≤ p:=by
   rw[BI]
   exact (K.index_comap_of_surjective hs).trans_le hK
 exact hzK (Bg.mp hz T hi)
include b
lemma BL (h:Bf p L) (x:L):p•x∈lFr p L:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 obtain⟨x,rfl⟩:=e.surjective x
 rw[←b.pow he,lFr,Bl he,JS pg]
 exact JX pg x
lemma BM (h:Bf p L) (x y:L):⁅x,y⁆∈lFr p L:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 apply Bg.mpr
 intro K hi
 obtain⟨H,hH⟩:=b.grp he K
 rw[Bi e hH] at hi
 rcases JU pg hi with htop|hsq
 · obtain⟨z,hz⟩:=e.surjective ⁅x,y⁆
   rw[←hz,hH,htop]
   trivial
 have:=JR pg hsq
 have ho:nC (G ⧸ H)=p:=H.index_eq_card.symm.trans hsq
 have:IsCyclic (G ⧸ H):=isCyclic_of_prime_card ho
 have h4:(⊤:Subgroup (G ⧸ H)).lowerCentralSeries 4=⊥:=by
   apply le_bot_iff.mp
   exact ((⊤:Subgroup (G ⧸ H)).lowerCentralSeries_antitone (show 1≤4 by decide)).trans
     (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr IsCyclic.isMulCommutative).le
 obtain⟨Q,q,d,hd⟩:=b.log (G ⧸ H) (by rw[ho];exact dvd_pow_self _ (by decide)) h4
 let f:=Br he hd (QuotientGroup.mk' H)
 have hz:f ⁅x,y⁆=0:=by
   rw[f.map_lie]
   obtain⟨a,ha⟩:=d.surjective (f x)
   obtain⟨c,hc⟩:=d.surjective (f y)
   rw[←ha,←hc]
   exact (b.comm hd a c).mp (IsCyclic.commGroup.mul_comm _ _)
 have ha:e.symm ⁅x,y⁆∈H:=(qeo _).mp
   (d.injective (hz.trans (Bj hd).symm))
 simpa only[e.apply_symm_apply] using (hH _).mpr ha
lemma BN (h:Bf p L):lFr p L=AddSubgroup.closure
   (Set.range (fun x:L=>p•x) ∪ {z:L | ∃x y:L,⁅x,y⁆=z}):=by
 have:=h.finite
 refine lanti (BK (fun x=>AddSubgroup.subset_closure (.inl ⟨x,rfl⟩))
   (fun x y=>AddSubgroup.subset_closure (.inr ⟨x,y,rfl⟩))) ((AddSubgroup.closure_le _).mpr ?_)
 rintro _ (⟨x,rfl⟩|⟨x,y,rfl⟩)
 · exact BL h x
 · exact BM h x y
end
section
variable {L:Type} [LieRing L] {p:ℕ} [hp:PP p] [b:Be p]
omit b hp in
lemma BO [Finite L] (A:LieSubalgebra ℤ L) (K:LieSubalgebra ℤ A):
   lindex (K.map A.incl)=lindex K*lindex A:=by
 have h:=K.equivMapOfInjective A.incl (show Injective A.incl from Subtype.val_injective)
 apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=↥(K.map A.incl)))
 rw[Bh,←ncr (Equiv.ofBijective h h.bijective),mc' (lindex K),ma',
   Bh,Bh]
omit b hp in
lemma BP [Finite L] (A K:LieSubalgebra ℤ L) (h:K≤ A):
   lindex (K.comap A.incl)*lindex A=lindex K:=by
 rw[←BO]
 congr 1
 ext x
 exact⟨fun⟨_,hy,he⟩=>he▸(show A.incl _∈K from hy),
   fun hx=>⟨⟨x,h hx⟩,hx,rfl⟩⟩
omit b hp in
lemma Bf.subalgebra (h:Bf p L) (A:LieSubalgebra ℤ L):Bf p A:=by
 exact⟨(dvd_of_mul_right_eq _ A.toSubmodule.toAddSubgroup.card_mul_index).trans h.card,
   fun x y z w v=>se' (h.five x y z w v)⟩
include b
lemma BQ (h:Bf p L) {n:ℕ}:
   linvis L n⊓lsoc p L=⊥↔linvis L n=⊥:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 refine⟨fun hh=>?_,fun hh=>by rw[hh,bot_inf_eq]⟩
 have ht:=(Bp he n).mp hh
 have hu:invisible G n=⊥:=by
   apply Ja pg
   intro x hx hi
   have hz:x∈invisible G n⊓soc p G:=⟨hi,hx⟩
   rw[ht] at hz
   exact hz
 refine le_bot_iff.mp fun z hz=>?_
 obtain⟨x,rfl⟩:=e.surjective z
 rw[Bl he,hu,Subgroup.mem_bot] at hz
 exact hz▸Bj he
lemma BR (h:Bf p L) {z:L} (hz:z∈lFr p L):
   z∈linvis L (p^2)↔∀A:LieSubalgebra ℤ L,lindex A=p→
     ∀h:z∈A,(⟨z,h⟩:A)∈lFr p A:=by
 have:=h.finite
 constructor
 · intro ht A ha hza
   apply Bg.mpr
   intro K hk
   have hs:lindex (K.map A.incl)≤ p^2:=by
     rw[BO,ha,sq]
     exact nmr _ hk
   obtain⟨y,hy,he⟩:=(LieSubalgebra.mem_map _ _ _).mp (Bg.mp ht _ hs)
   exact (show y=(⟨z,hza⟩:A) from se' he)▸hy
 · intro ht
   apply Bg.mpr
   intro K hk
   obtain⟨G,g,fin,e,he,pg⟩:=realize h
   obtain⟨H,hH⟩:=b.grp he K
   rw[Bi e hH] at hk
   by_cases hn:H=⊤
   · obtain⟨x,rfl⟩:=e.surjective z
     rw[hH,hn];trivial
   obtain⟨B,hHB,hB,hidx⟩:=JT pg hk hn
   obtain⟨A,hA⟩:=b.sub he B
   have ha:=(Bi e hA).trans hB
   have hka:K≤ A:=by
     intro x hx
     obtain⟨y,rfl⟩:=e.surjective x
     exact (hA y).mpr (hHB ((hH y).mp hx))
   have hi:lindex (K.comap A.incl)≤ p:=by
     apply nlr _ hp.out.pos
     rw[←ha,BP _ _ hka,ha,←sq,Bi e hH]
     exact hk
   have hza:z∈A:=Bg.mp hz _ ha.le
   exact Bg.mp (ht A ha hza) _ hi
end
namespace Laz
open Subgroup
open scoped commutatorElement IsMulCommutative
variable {G:Type*} [Group G]
def BS (r:ℤ) (G:Type*) [Group G]:=∀x:G,(x^r)^(12:ℤ)=x
def pre (r:ℤ) (x y:G):G:=
 ((⁅x,y⁆^(-6:ℤ)*⁅y,⁅x,y⁆⁆*⁅x,⁅x,y⁆⁆⁻¹)^r)*(x*y)
def plus (r:ℤ) (x y:G):G:=
 (pre r x y*(pre r x⁻¹ y⁻¹)⁻¹)^(6*r)
abbrev lg (G:Type*) [Group G] (i:ℕ):=(⊤:Subgroup G).lowerCentralSeries i
class BT (G:Type*) [Group G]:Prop where
 eq:lg G 3=⊥
namespace C3
variable [BT G]
lemma cent:lg G 2≤ center G:=commutator_top_right_eq_bot_iff_le_center.mp BT.eq
lemma ab:⁅lg G 1,lg G 1⁆=⊥:=by
 apply commutator_commutator_eq_bot_of_rotate
 · rw[commutator_comm ⊤ (lg G 1)]
   exact BT.eq
 · exact BT.eq
local instance:IsMulCommutative (lg G 1):=
 isMulCommutative_iff.mpr fun a b=>se' (mem_centralizer_iff.mp
   (commutator_eq_bot_iff_le_centralizer.mp ab b.property) _ a.property)
abbrev K (G:Type*) [Group G]:=Additive (lg G 1)
def v (a:K G):G:=a.toMul.val
lemma vinj:Injective (v (G:=G)):=fun _ _ h=>Additive.toMul.injective (se' h)
lemma va (a b:K G):v (a+b)=v a*v b:=rfl
lemma vn (a:K G):v (-a)=(v a)⁻¹:=rfl
lemma vz (n:ℤ) (a:K G):v (n•a)=(v a)^n:=rfl
lemma v0:v (0:K G)=1:=rfl
def C (x y:G):K G:=Additive.ofMul ⟨⁅x,y⁆,commutator_mem_commutator (mem_top x) (mem_top y)⟩
lemma vc (x y:G):v (C x y)=⁅x,y⁆:=rfl
lemma swap (x y:G):C y x=-C x y:=vinj (commutatorElement_inv x y).symm
lemma ck (a b:K G):C (v a) (v b)=0:=
 vinj (ce1.mpr (ca' v (acm a b)))
lemma cd (x:G) (a:K G):v (C x (v a))∈center G:=by
 apply cent
 change ⁅x,v a⁆∈⁅lg G 1,⊤⁆
 rw[commutator_comm]
 exact commutator_mem_commutator (mem_top x) a.toMul.property
def D (x:G):K G→+K G where
 toFun a:=C x (v a)
 map_zero':=by apply vinj;rw[vc,v0];simp
 map_add' a b:=by
   apply vinj
   rw[va,va,vc,vc,vc]
   have h:=mem_center_iff.mp (cd x b) (v a)
   rw[vc] at h
   calc
     _=⁅x,v a⁆*(v a*⁅x,v b⁆)*(v a)⁻¹:=by simp only[commutatorElement_def];group
     _=_:=by rw[h];group
lemma dd (x y:G) (a:K G):D x (D y a)=0:=
 vinj (ce1.mpr (mem_center_iff.mp (cd y a) x))
lemma cv (x:G) (a:K G):C (v a) x=-D x a:=swap _ _
lemma dv (a b:K G):D (v a) b=0:=ck a b
lemma cm (x y z:G):C (x*y) z=C x z+C y z+D x (C y z):=by
 rw[acm _ (D _ _),acm (C x z),←add_assoc]
 apply vinj
 simp only[va,D,AddMonoidHom.coe_mk,ZeroHom.coe_mk,vc,commutatorElement_def]
 group
lemma dm (x y:G) (a:K G):D (x*y) a=D x a+D y a:=by
 change C (x*y) (v a)=_
 rw[cm,show C y (v a)=D y a from rfl,dd,a0'];rfl
lemma jac (x y z:G):D x (C y z)+D z (C x y)=D y (C x z):=by
 have h:x*y=v (C x y)*(y*x):=by rw[vc,commutatorElement_def];group
 have e:=ca' (fun t=>C t z) h
 rw[cm,cm (v _),cv,dv,cm,a0'] at e
 calc
   _=(C x z+C y z+D x (C y z))+(D z (C x y)-C x z-C y z):=by abel
   _=_:=by rw[e];abel
def F (r:ℤ) (x y:G):K G:=
 r•((-6:ℤ)•C x y+D y (C x y)-D x (C x y))
variable {r:ℤ}
lemma BU (r:ℤ) (x y:G):pre r x y=v (F r x y)*(x*y):=by
 unfold F pre
 rw[vz,sub_eq_add_neg,va,va,vn,vz];rfl
lemma cf (r:ℤ) (x y z:G):
   C (pre r x y) z=C x z+C y z+D x (C y z)-D z (F r x y):=by
 rw[BU,cm,cv,dv,cm,a0'];abel
lemma df (r:ℤ) (x y:G) (a:K G):D (pre r x y) a=D x a+D y a:=by
 rw[BU,dm,dv,dm,za']
variable (hr:BS r G)
include hr
lemma cancel12:Injective (fun a:K G=>(12:ℤ)•a):=by
 have h (a:K G):r•((12:ℤ)•a)=a:=by
   rw[sc']
   apply vinj
   rw[vz,vz,hr]
 exact Function.LeftInverse.injective (f:=fun a:K G=>(12:ℤ)•a) (g:=(r•·)) h
lemma f12 (x y:G):
   (12:ℤ)•F r x y=(-6:ℤ)•C x y+D y (C x y)-D x (C x y):=by
 unfold F
 apply vinj
 rw[vz,vz,hr]
lemma d6 (x y z:G):(6:ℤ)•D x (F r y z)=(-3:ℤ)•D x (C y z):=by
 apply cancel12 hr
 change (12:ℤ)•_=(12:ℤ)•_
 rw[sc',←mz',f12 hr,mS',mA',mz',dd,dd]
 abel
lemma BV (x y:G):pre r x y=pre r y x:=by
 have h:F r x y+C x y=F r y x:=by
   apply cancel12 hr
   simp only[sa',f12 hr,swap x y,mN'];abel
 have e:x*y=v (C x y)*(y*x):=by rw[vc,commutatorElement_def];group
 rw[BU,BU,e,←ma',←va,h]
lemma BW (x y z:G):pre r (pre r x y) z=pre r x (pre r y z):=by
 have h:F r (pre r x y) z+F r x y=F r x (pre r y z)+(D x (F r y z)+F r y z):=by
   apply cancel12 hr
   have j:=jac x y z
   simp only[sa',f12 hr,cf,swap (pre r y z) x,df,swap x y,swap x z,mN',
     mA',mS',dd]
   simp only[sa',smul_sub,smul_neg,neg_smul,d6 hr]
   rw[←mz' (D x) (12:ℤ),f12 hr,mS',mA',mz',dd,dd,←j]
   abel
 have e:x*v (F r y z)=v (D x (F r y z)+F r y z)*x:=by
   rw[va,show v (D x (F r y z))=⁅x,v (F r y z)⁆ from rfl,commutatorElement_def];group
 rw[BU,BU r x (pre r y z)]
 have l:pre r x y*z=v (F r x y)*(x*(y*z)):=by rw[BU,ma',ma']
 have m:x*pre r y z=v (D x (F r y z)+F r y z)*(x*(y*z)):=by
   rw[BU,←ma',e,ma']
 rw[l,m,←ma',←ma' (v (F r x (pre r y z))),←va,←va,h]
end C3
lemma BX (r:ℤ) {x y:G} (h:Commute x y):pre r x y=x*y:=by
 simp[pre,h.commutator_eq]
lemma BY {r:ℤ} (hr:BS r G) {x y:G} (h:Commute x y):plus r x y=x*y:=by
 rw[plus,BX r h,BX r h.inv_left.inv_right,mul_inv_rev,inv_inv,inv_inv,←h.eq,
   ←sq,←zpow_natCast,←zpow_mul,show ((2:ℕ):ℤ)*(6*r)=r*12 by ring,zpow_mul,hr]
lemma C3.correct [BT G] {r:ℤ} (hr:BS r G) (x y:G):plus r x y=pre r x y:=by
 have h:pre r (pre r x y) (pre r x⁻¹ y⁻¹)=1:=by
   rw[BW hr,←BW hr y,BV hr y,BW hr x⁻¹,BX r (Commute.refl y).inv_right,
     mul_inv_cancel,BX r (Commute.one_right _),mo1,BX r (Commute.refl x).inv_right,mul_inv_cancel]
 have e:pre r x⁻¹ y⁻¹=(pre r x y)⁻¹:=by
   calc
     _=pre r (pre r (pre r x y)⁻¹ (pre r x y)) (pre r x⁻¹ y⁻¹):=by
         rw[BX r (Commute.refl _).inv_left,inv_mul_cancel,BX r (Commute.one_left _),om1]
     _=_:=by rw[BW hr,h,BX r (Commute.one_right _),mo1]
 rw[plus,e,inv_inv,←sq,←zpow_natCast,←zpow_mul,show ((2:ℕ):ℤ)*(6*r)=r*12 by ring,zpow_mul,hr]
end Laz
namespace Laz
open Subgroup
open scoped commutatorElement
variable {G J:Type*} [Group G] [Group J] {r:ℤ}
lemma BZ (f:G→*J) (r:ℤ) (x y:G):
   f (pre r x y)=pre r (f x) (f y):=by simp only[pre,mM',map_inv,map_zpow,map_commutatorElement]
lemma Ya (f:G→*J) (r:ℤ) (x y:G):
   f (plus r x y)=plus r (f x) (f y):=by simp only[plus,BZ,map_zpow,mM',map_inv]
lemma Yb (r:ℤ) (x y:G):plus r x⁻¹ y⁻¹=(plus r x y)⁻¹:=by
 rw[plus,plus,inv_inv,inv_inv,←inv_zpow,mul_inv_rev,inv_inv]
lemma BS.inj (h:BS r G):Injective (fun x:G=>x^2):=by
 have e (x:G):(x^2)^(6*r)=x:=by
   rw[←zpow_natCast,←zpow_mul,show ((2:ℕ):ℤ)*(6*r)=r*12 by ring,zpow_mul,h]
 exact Function.LeftInverse.injective (f:=fun x:G=>x^2) (g:=(·^(6*r))) e
lemma Yc {S:Set G} (hs:closure S=⊤) (n:ℕ) {x:G}
   (h:∀y∈S,⁅x,y⁆∈Subgroup.upperCentralSeries G n):x∈Subgroup.upperCentralSeries G (n+1):=by
 let N:=Subgroup.upperCentralSeries G n
 let q:=QuotientGroup.mk' N
 have l:closure S≤(centralizer {q x}).comap q:=by
   refine (closure_le _).mpr ?_
   intro y hy
   apply mem_centralizer_iff.mpr
   rintro _ rfl
   rw[←ce1,←map_commutatorElement]
   exact (qeo _).mpr (h _ hy)
 rw[hs] at l
 intro y
 apply (qeo (N:=N) _).mp
 change q ⁅x,y⁆=1
 rw[map_commutatorElement,ce1]
 exact mem_centralizer_iff.mp (show q y∈centralizer {q x} from l (mem_top y)) _ rfl
lemma Yd (S:Set J)
   (h:∀a∈S,∀b∈S,∀c∈S,∀d∈S,⁅⁅⁅a,b⁆,c⁆,d⁆=1):
   BT (closure S):=by
 constructor
 rw[lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top,eq_top_iff,←closure_preimage_eq_top S]
 refine (closure_le _).mpr ?_
 intro a ha
 apply Yc (closure_preimage_eq_top S) 2
 intro b hb
 apply Yc (closure_preimage_eq_top S) 1
 intro c hc
 apply Yc (closure_preimage_eq_top S) 0
 intro d hd
 exact (mem_bot.mpr (se' (h _ ha _ hb _ hc _ hd)))
lemma flip1 {a b:G} (hc:⁅a,b⁆∈center G):⁅a,b⁻¹⁆=⁅a,b⁆⁻¹:=by
 rw[commutatorElement_inv_right,←commutatorElement_inv,
   mem_center_iff.mp ((center G).inv_mem hc) b⁻¹,ma',inv_mul_cancel,mo1]
lemma flip2 {a b:G} (hc:⁅a,b⁆∈center G):⁅a⁻¹,b⁻¹⁆=⁅a,b⁆:=by
 rw[commutatorElement_inv_left,←commutatorElement_inv,flip1 hc,inv_inv,
   mem_center_iff.mp hc a⁻¹,ma',inv_mul_cancel,mo1]
lemma Ye (N:Subgroup G) [N.Normal] {a b a':G}
   (ha:∀z:G,⁅a⁻¹*a',z⁆∈N)
   (hc:∀z:G,⁅⁅a,b⁆,z⁆∈N):
   (QuotientGroup.mk' N) ⁅a',b⁻¹⁆=(QuotientGroup.mk' N) ⁅a,b⁆⁻¹:=by
 let q:=QuotientGroup.mk' N
 have c (w:G) (hw:∀z:G,⁅w,z⁆∈N):q w∈center _:=by
   apply mem_center_iff.mpr
   intro z
   obtain⟨t,rfl⟩:=QuotientGroup.mk_surjective z
   symm
   change q w*q t=q t*q w
   rw[←ce1,←map_commutatorElement]
   exact (qeo _).mpr (hw t)
 have h:=c _ hc
 rw[map_commutatorElement] at h
 have e:a'=a*(a⁻¹*a'):=(mul_inv_cancel_left _ _).symm
 change q _=q _
 conv_lhs=>rw[e,map_commutatorElement,mM',map_inv,commutatorElement_mul_left_eq_conj_mul,
   (ce1.mpr (mem_center_iff.mp (c _ ha) _).symm),
   mo1,mul_inv_cancel,om1,flip1 h]
 rw[map_inv,map_commutatorElement]
lemma flip4 (hg:lg G 4=⊥) (a b c d:G):
   ⁅⁅⁅a⁻¹,b⁻¹⁆,c⁻¹⁆,d⁻¹⁆=⁅⁅⁅a,b⁆,c⁆,d⁆:=by
 have t:⁅a,b⁆∈lg G 1:=commutator_mem_commutator (mem_top a) (mem_top b)
 have u:⁅⁅a,b⁆,c⁆∈lg G 2:=commutator_mem_commutator t (mem_top c)
 have v:lg G 3≤ center G:=commutator_top_right_eq_bot_iff_le_center.mp hg
 have e:⁅a,b⁆⁻¹*⁅a⁻¹,b⁻¹⁆∈lg G 2:=by
   let q:=QuotientGroup.mk' (lg G 2)
   apply QuotientGroup.eq.mp
   change q _=q _
   simp only[map_commutatorElement,map_inv]
   symm
   apply flip2
   apply mem_center_iff.mpr
   intro z
   obtain⟨x,rfl⟩:=QuotientGroup.mk_surjective z
   symm
   change _*q x=q x*_
   rw[←ce1,←map_commutatorElement,←map_commutatorElement]
   exact (qeo _).mpr (commutator_mem_commutator t (mem_top x))
 have f:=Ye (lg G 3) (a:=⁅a,b⁆) (a':=⁅a⁻¹,b⁻¹⁆) (b:=c)
   (fun z=>commutator_mem_commutator e (mem_top z)) (fun z=>commutator_mem_commutator u (mem_top z))
 have h:=v (QuotientGroup.eq.mp f.symm)
 set X:=⁅⁅a,b⁆,c⁆
 set Y:=⁅⁅a⁻¹,b⁻¹⁆,c⁻¹⁆
 have w:⁅X,d⁆∈center G:=v (commutator_mem_commutator u (mem_top d))
 have eq:Y=X⁻¹*((X⁻¹)⁻¹*Y):=(mul_inv_cancel_left _ _).symm
 rw[eq,commutatorElement_mul_left_eq_conj_mul,
   ce1.mpr (mem_center_iff.mp h _).symm,
   mo1,mul_inv_cancel,om1,flip2 w]
def diag (G:Type*) [Group G]:Subgroup (G×G) where
 carrier:={p | p.1=p.2∧p.1∈center G}
 one_mem':=⟨rfl,(center G).one_mem⟩
 mul_mem':=fun ha hb=>⟨congrArg₂ (·*·) ha.1 hb.1,(center G).mul_mem ha.2 hb.2⟩
 inv_mem':=fun ha=>⟨ca' Inv.inv ha.1,(center G).inv_mem ha.2⟩
instance:(diag G).Normal where
 conj_mem p hp g:=by
   have c:g*p=p*g:=by
     apply pe'
     · exact mem_center_iff.mp hp.2 _
     · change g.2*p.2=p.2*g.2
       rw[←hp.1];exact mem_center_iff.mp hp.2 _
   rwa[c,mul_inv_cancel_right]
def tw (x:G):=(QuotientGroup.mk' (diag G)) (x,x⁻¹)
abbrev H (G:Type*) [Group G]:=closure (Set.range (tw (G:=G)))
def t (x:G):H G:=⟨tw x,subset_closure ⟨x,rfl⟩⟩
lemma Yf (hg:lg G 4=⊥):BT (H G):=by
 apply Yd
 rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩
 unfold tw
 rw[←map_commutatorElement,←map_commutatorElement,←map_commutatorElement]
 apply (qeo _).mpr
 refine⟨(flip4 hg a b c d).symm,?_⟩
 have v:lg G 3≤ center G:=commutator_top_right_eq_bot_iff_le_center.mp hg
 exact v (commutator_mem_commutator (commutator_mem_commutator
   (commutator_mem_commutator (mem_top a) (mem_top b)) (mem_top c)) (mem_top d))
lemma tinj (hr:BS r G):Injective (t (G:=G)):=by
 intro x y e
 have h:x⁻¹*y=(x⁻¹)⁻¹*y⁻¹:=(show (x,x⁻¹)⁻¹*(y,y⁻¹)∈diag G from
   QuotientGroup.eq.mp (ca' Subtype.val e)).1
 apply hr.inj
 change x^2=y^2
 rw[sq,sq]
 calc
   _=x*((x⁻¹)⁻¹*y⁻¹)*y:=by group
   _=_:=by rw[←h];group
lemma tplus (r:ℤ) (x y:G):t (plus r x y)=plus r (t x) (t y):=by
 apply se'
 change tw _=(H G).subtype (plus _ _ _)
 rw[Ya]
 change tw _=plus r (tw x) (tw y)
 unfold tw
 rw[←Ya]
 congr 1
 apply pe'
 · exact (Ya (MonoidHom.fst G G) r (x,x⁻¹) (y,y⁻¹)).symm
 · exact (Yb r x y).symm.trans (Ya (MonoidHom.snd G G) r (x,x⁻¹) (y,y⁻¹)).symm
lemma Yg (hr:BS r G):BS r (H G):=by
 intro x
 apply se'
 change (x.val^r)^(12:ℤ)=x.val
 obtain⟨⟨a,b⟩,h⟩:=QuotientGroup.mk'_surjective (diag G) x.val
 rw[←h,←map_zpow,←map_zpow,show (((a,b)^r)^(12:ℤ))=(a,b) from pe' (hr a) (hr b)]
class Yh (r:ℤ) (G:Type*) [Group G]:Prop where
 roots:BS r G
 four:lg G 4=⊥
lemma Yi {r:ℤ} [h:Yh r G] (x y:G):plus r x y=plus r y x:=by
 letI:=Yf h.four
 apply tinj h.roots
 rw[tplus,tplus,C3.correct (Yg h.roots),C3.correct (Yg h.roots),C3.BV (Yg h.roots)]
lemma Yj {r:ℤ} [h:Yh r G] (x y z:G):
   plus r (plus r x y) z=plus r x (plus r y z):=by
 letI:=Yf h.four
 apply tinj h.roots
 simp only[tplus,C3.correct (Yg h.roots),C3.BW (Yg h.roots)]
end Laz
namespace Laz
variable {L:Type*} [LieRing L] {r:ℤ}
class Yk (r:ℤ) (L:Type*) [LieRing L]:Prop where
 roots:∀x:L,(12:ℤ)•(r•x)=x
 five:∀x y z w v:L,⁅⁅⁅⁅x,y⁆,z⁆,w⁆,v⁆=0
def bch (x y:L):L:=
 x+y+(6:ℤ)•⁅x,y⁆+(12:ℤ)•⁅⁅x,y⁆,y-x⁆-(72:ℤ)•⁅⁅⁅x,y⁆,x⁆,y⁆
lemma skew (x y:L):⁅x,y⁆=-⁅y,x⁆:=by rw[lie_skew]
lemma rightLie (x y z:L):⁅x,⁅y,z⁆⁆=⁅⁅x,y⁆,z⁆-⁅⁅x,z⁆,y⁆:=by
 rw[leibniz_lie,skew y ⁅x,z⁆,sub_eq_add_neg]
lemma jac3 (x y z:L):⁅⁅y,z⁆,x⁆=⁅⁅x,z⁆,y⁆-⁅⁅x,y⁆,z⁆:=by
 rw[skew ⁅y,z⁆,rightLie];abel
lemma jac4 (a b c d:L):⁅⁅⁅a,b⁆,c⁆,d⁆=⁅⁅⁅a,b⁆,d⁆,c⁆-⁅⁅⁅c,d⁆,a⁆,b⁆+⁅⁅⁅c,d⁆,b⁆,a⁆:=by
 have h:=skew ⁅a,b⁆ ⁅c,d⁆
 rw[rightLie,rightLie] at h
 rw[←sub_add_cancel ⁅⁅⁅a,b⁆,c⁆,d⁆ ⁅⁅⁅a,b⁆,d⁆,c⁆,h];abel
variable (r) [h:Yk r L]
include h
lemma five (x y z w v:L):⁅⁅⁅⁅x,y⁆,z⁆,w⁆,v⁆=0:=h.five _ _ _ _ _
lemma Yl (x y z:L):⁅bch x y,z⁆=
   ⁅x,z⁆+⁅y,z⁆+(6:ℤ)•⁅⁅x,y⁆,z⁆+(12:ℤ)•⁅⁅⁅x,y⁆,y-x⁆,z⁆:=by
 simp only[bch,adl,sub_lie,zsl,five r,sz0,s0']
lemma Ym (x y z:L):⁅x,bch y z⁆=
   ⁅x,y⁆+⁅x,z⁆-(6:ℤ)•⁅⁅y,z⁆,x⁆-(12:ℤ)•⁅⁅⁅y,z⁆,z-y⁆,x⁆:=by
 rw[skew,Yl r,skew y x,skew z x];abel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
lemma Yn (x y z:L):bch (bch x y) z=bch x (bch y z):=by
 conv_lhs=>rw[bch]
 conv_rhs=>rw[bch]
 simp only[lie_sub,Yl r,Ym r,adl,sub_lie,zsl,
   five r,sz0,a0',s0']
 simp only[bch,adl,sub_lie,lad,lie_sub,lzs,zero_lie,
   rightLie,five r,sz0,a0',s0']
 simp only[jac4 x y y z,jac4 x y x z,jac3 x y z,sub_lie]
 abel
lemma cross (x y:L):⁅⁅⁅x,y⁆,y⁆,x⁆=⁅⁅⁅x,y⁆,x⁆,y⁆:=by
 have t:=rightLie ⁅x,y⁆ x y
 rw[lie_self,eq_comm,sez] at t
 exact t.symm
def ex (x y:L):L:=y+(12:ℤ)•⁅x,y⁆-(72:ℤ)•⁅⁅x,y⁆,x⁆+(288:ℤ)•⁅⁅⁅x,y⁆,x⁆,x⁆
def cb (x y:L):L:=⁅x,y⁆-(6:ℤ)•(⁅⁅x,y⁆,x⁆+⁅⁅x,y⁆,y⁆)+
 (24:ℤ)•(⁅⁅⁅x,y⁆,x⁆,x⁆+⁅⁅⁅x,y⁆,y⁆,y⁆)+(36:ℤ)•⁅⁅⁅x,y⁆,x⁆,y⁆
set_option maxHeartbeats 900000 in
lemma Yo (x y:L):bch (bch x y) (-x)=ex x y:=by
 rw[bch]
 simp only[lie_sub,lie_neg,Yl r,Ym r,adl,sub_lie,zsl,
   neg_lie,five r,sz0,a0',s0',lie_self,zero_lie]
 simp only[bch,ex,skew y x,adl,sub_lie,neg_lie,lie_neg,zsl,lie_zero,ngz,a0',za',zero_lie,lad,lie_sub,lzs,lie_self,rightLie,five r,sz0,s0',cross r x y]
 abel
lemma Yp (x y:L):bch (ex x y) (-y)=(12:ℤ)•cb x y:=by
 simp only[bch,ex,cb,lie_neg,lie_sub,lad,lzs,adl,sub_lie,neg_lie,zsl,
   lie_self,zero_lie,five r,rightLie,sz0,a0',za',s0',ngz]
 abel
def Exp (r:ℤ) (L:Type*):=L
def unexp (r:ℤ):Exp r L≃ L:=Equiv.refl _
def exp (r:ℤ):L≃ Exp r L:=(unexp r).symm
omit h in
lemma Yq {x y:L} (h:⁅x,y⁆=0):bch x y=x+y:=by simp[bch,h]
instance:Group (Exp r L) where
 mul:=bch (L:=L)
 one:=(0:L)
 inv:=Neg.neg (α:=L)
 mul_assoc:=Yn r (L:=L)
 one_mul x:=by change bch (0:L) (unexp r x)=unexp r x;rw[Yq (zero_lie _),za']
 mul_one x:=by change bch (unexp r x) (0:L)=unexp r x;rw[Yq (lie_zero _),a0']
 inv_mul_cancel x:=by
   change bch (-(unexp r x)) (unexp r x)=(0:L)
   rw[Yq (by rw[neg_lie,lie_self,ngz]),neg_add_cancel]
lemma Yr {x y:L} (hx:⁅x,y⁆=0):exp r x*exp r y=exp r (x+y):=
 ca' (exp r) (Yq hx)
lemma Ys (x:L):(exp r x)⁻¹=exp r (-x):=rfl
lemma Yt:exp r (0:L)=1:=rfl
lemma Yu (n:ℤ) (x:L):exp r x^n=exp r (n•x):=by
 let f:Multiplicative ℤ→*Exp r L:={
   toFun:=fun n=>exp r (n.toAdd•x)
   map_one':=by change exp r ((0:ℤ)•x)=_;rw[zs0,Yt]
   map_mul':=fun a b=>by
     change exp r ((a.toAdd+b.toAdd)•x)=_
     rw[as',Yr r (by rw[zsl,lzs,lie_self,sz0,sz0])] }
 have e:=(map_zpow f (Multiplicative.ofAdd 1) n).symm
 change exp r ((1:ℤ)•x)^n=exp r ((n•(1:ℤ))•x) at e
 simpa using e
open scoped commutatorElement in
lemma Yv (x y:L):⁅exp r x,exp r y⁆=exp r ((12:ℤ)•cb x y):=by
 rw[commutatorElement_def]
 change exp r (bch (bch (bch x y) (-x)) (-y))=_
 rw[Yo r,Yp r]
end Laz
namespace Laz
open Subgroup
open scoped commutatorElement
variable {L:Type*} [LieRing L] (r:ℤ) [h:Yk r L]
include h
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma Yw (x y z:L):cb ((12:ℤ)•cb x y) z=
   (12:ℤ)•(⁅⁅x,y⁆,z⁆-(6:ℤ)•(⁅⁅⁅x,y⁆,x⁆,z⁆+⁅⁅⁅x,y⁆,y⁆,z⁆+⁅⁅⁅x,y⁆,z⁆,z⁆)):=by
 simp only[cb,lie_sub,lad,lzs,adl,sub_lie,zsl,
   lie_self,zero_lie,lie_zero,five r,rightLie,sz0,a0',za',s0',ngz]
 abel
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma Yx (x y z w u:L):
   ⁅⁅⁅⁅exp r x,exp r y⁆,exp r z⁆,exp r w⁆,exp r u⁆=1:=by
 simp only[Yv r,Yw r]
 simp only[cb,lie_sub,lad,lzs,adl,sub_lie,zsl,
   zero_lie,lie_zero,five r,rightLie,sz0,a0',za',s0',Yt r]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma Yy:Yh r (Exp r L) where
 roots x:=by
   obtain⟨a,rfl⟩:=(exp r (L:=L)).surjective x
   rw[Yu,Yu,h.roots]
 four:=by
   rw[lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top,eq_top_iff]
   intro x _ y z w u
   exact mem_bot.mpr (Yx r (unexp r x) (unexp r y) (unexp r z) (unexp r w) (unexp r u))
def fixB (x y:L):L:=
 (-6:ℤ)•⁅x,y⁆+(48:ℤ)•⁅⁅x,y⁆,x⁆+(24:ℤ)•⁅⁅x,y⁆,y⁆-
   (288:ℤ)•⁅⁅⁅x,y⁆,x⁆,x⁆-(216:ℤ)•⁅⁅⁅x,y⁆,x⁆,y⁆
def defect (x y:L):L:=
 (72:ℤ)•(⁅⁅⁅x,y⁆,y⁆,y⁆-⁅⁅⁅x,y⁆,x⁆,x⁆)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma Yz (x y:L):
   (⁅exp r x,exp r y⁆^(-6:ℤ)*⁅exp r y,⁅exp r x,exp r y⁆⁆*
     ⁅exp r x,⁅exp r x,exp r y⁆⁆⁻¹)^r=exp r (fixB x y):=by
 rw[←commutatorElement_inv ⁅exp r x,exp r y⁆ (exp r y),commutatorElement_inv (exp r x) ⁅_,_⁆,
   Yv,Yv,Yv,Ys,Yu,Yw r,Yw r]
 rw[Yr,Yr,Yu]
 · congr 1
   rw[←h.roots (fixB x y),sc' (12:ℤ) r]
   apply ca' (r•·)
   simp only[fixB,cb,cross r x y]
   abel
 all_goals
   simp only[cb,lie_neg,lie_sub,lad,lzs,adl,sub_lie,neg_lie,zsl,
     lie_self,zero_lie,lie_zero,five r,rightLie,sz0,a0',za',s0',ngz]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma YA (x y:L):bch (fixB x y) (bch x y)=x+y+defect x y:=by
 rw[bch]
 simp only[lie_sub,Ym r,adl,sub_lie,zsl,neg_lie,five r,
   zero_lie,sz0,a0',s0']
 simp only[bch,fixB,defect,lie_neg,lie_sub,lad,lzs,adl,sub_lie,neg_lie,zsl,
   lie_self,zero_lie,lie_zero,five r,rightLie,sz0,a0',za',s0',ngz,cross r x y]
 abel
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma YB (x y:L):pre r (exp r x) (exp r y)=exp r (x+y+defect x y):=by
 rw[pre,Yz r,←YA r];rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma YC (x y:L):plus r (exp r x) (exp r y)=exp r (x+y):=by
 rw[plus,Ys,Ys,YB,YB,Ys,Yr,Yu]
 · have e:defect (-x) (-y)=defect x y:=by simp only[defect,neg_lie,lie_neg,neg_neg]
   rw[e,show x+y+defect x y+-(-x+-y+defect x y)=(2:ℤ)•(x+y) by abel,
     ←ms0,show 6*r*2=12*r by ring,ms0,h.roots]
 · have t (a b c:L):⁅defect a b,c⁆=0:=by
     simp only[defect,zsl,sub_lie,five r,s0',sz0]
   rw[lie_neg,adl,t,lad,skew _ (defect _ _),t,show-x+-y=-(x+y) by abel,
     lie_neg,lie_self];abel
end Laz
namespace Laz
open Subgroup
variable {G J:Type*} [Group G] [Group J] (r:ℤ)
lemma BS.YD {r:ℤ} (hr:BS r G) (f:G→*J) (hf:Surjective f):BS r J:=by
 intro x
 obtain⟨y,rfl⟩:=hf x
 rw[←map_zpow,←map_zpow,hr]
lemma YE (H:Subgroup G) {x y:G} (hx:x∈H) (hy:y∈H):plus r x y∈H:=by
 rw[←show H.subtype ⟨x,hx⟩=x from rfl,←show H.subtype ⟨y,hy⟩=y from rfl,←Ya]
 exact Subtype.property _
variable [h:Yh r G]
def Log (_r:ℤ) (G:Type*):=G
def log:G≃ Log r G:=Equiv.refl _
def back:Log r G≃ G:=(log r).symm
instance:AddCommGroup (Log r G) where
 add:=plus (G:=G) r
 zero:=(1:G)
 neg:=Inv.inv (α:=G)
 add_assoc:=Yj (G:=G)
 add_comm:=Yi (G:=G)
 zero_add x:=(BY h.roots (Commute.one_left (back r x))).trans (om1 _)
 add_zero x:=(BY h.roots (Commute.one_right (back r x))).trans (mo1 _)
 neg_add_cancel x:=(BY h.roots (Commute.refl (back r x)).inv_left).trans (inv_mul_cancel _)
 nsmul n x:=back r x^n
 nsmul_zero x:=p0' (back r x)
 nsmul_succ n x:=(psc (back r x) n).trans (BY h.roots ((Commute.refl _).pow_left n)).symm
 zsmul n x:=back r x^n
 zsmul_zero' x:=zpow_zero (back r x)
 zsmul_succ' n x:=by
   change back r x^((n.succ:ℕ):ℤ)=plus r (back r x^(n:ℤ)) (back r x)
   rw[zpow_natCast,zpow_natCast,psc,BY h.roots ((Commute.refl _).pow_left _)]
 zsmul_neg' n x:=by
   change back r x^Int.negSucc n=(back r x^((n.succ:ℕ):ℤ))⁻¹
   rw[zpow_natCast,zpow_negSucc]
lemma log_pow (x:G) (n:ℕ):log r (x^n)=n•log r x:=rfl
def layer (i:ℕ):AddSubgroup (Log r G) where
 carrier:={x | back r x∈lg G i}
 zero_mem':=(lg G i).one_mem
 add_mem':=fun a b=>YE r (lg G i) a b
 neg_mem':=fun a=>(lg G i).inv_mem a
def linear (f:G→*G):AddMonoid.End (Log r G) where
 toFun x:=log r (f (back r x))
 map_add' x y:=ca' (log r) (Ya f r (back r x) (back r y))
 map_zero':=ca' (log r) (map_one f)
def delta (x:G):AddMonoid.End (Log r G):=linear r (MulAut.conj x).toMonoidHom-1
open scoped commutatorElement in
lemma YF (x:G) (i:ℕ) (y:Log r G) (hy:y∈layer r i):
   delta r x y∈layer r (i+1):=by
 let N:=lg G (i+1)
 let q:=QuotientGroup.mk' N
 have e:q ⁅x,back r y⁆=1:=by
   apply (qeo _).mpr
   change ⁅_,_⁆∈⁅lg G i,⊤⁆
   rw[commutator_comm]
   exact commutator_mem_commutator (mem_top x) hy
 change plus r (MulAut.conj x (back r y)) (back r y)⁻¹∈N
 apply (qeo _).mp
 change q _=1
 have hr:=h.roots.YD q (QuotientGroup.mk'_surjective _)
 rw[Ya,conj_eq_commutatorElement_mul,mM',e,om1,map_inv,
   BY hr (Commute.refl _).inv_right,mul_inv_cancel]
def ops:NonUnitalSubring (AddMonoid.End (Log r G)) where
 carrier:={f | ∀i:ℕ,∀x∈layer r i,f x∈layer r (i+1)}
 zero_mem':=fun _ _ _=>AddSubgroup.zero_mem _
 add_mem':=fun a b i x hx=>AddSubgroup.add_mem _ (a i x hx) (b i x hx)
 neg_mem':=fun a i x hx=>AddSubgroup.neg_mem _ (a i x hx)
 mul_mem':=fun a b i x hx=>a i _ (Subgroup.lowerCentralSeries_antitone (⊤:Subgroup G) (Nat.le_succ i) (b i x hx))
abbrev Op (r:ℤ) (G:Type*) [Group G] [Yh r G]:=↥(ops (G:=G) r)
def dif (x:G):Op r G:=⟨delta r x,YF r x⟩
lemma op4 (a b c d:Op r G):a*(b*(c*d))=0:=by
 apply se'
 apply AddMonoidHom.ext
 intro v
 have t:=a.property 3 _ (b.property 2 _ (c.property 1 _ (d.property 0 v (mem_top (back r v)))))
 change back r (a.val (b.val (c.val (d.val v))))∈lg G 4 at t
 rw[h.four,mem_bot] at t
 exact t
lemma op12 (a:Op r G):(12:ℤ)•(r•a)=a:=by
 apply se'
 apply AddMonoidHom.ext
 intro v
 exact h.roots (back r (a.val v))
end Laz
namespace Laz
variable {G:Type*} [Group G] (r:ℤ) [h:Yh r G]
instance:LieRing (Op r G) where
 add_lie _ _ _:=by simp only[Ring.lie_def,add_mul,mul_add];abel
 lie_add _ _ _:=by simp only[Ring.lie_def,add_mul,mul_add];abel
 lie_self:=by simp only[Ring.lie_def,ss',implies_true]
 leibniz_lie _ _ _:=by simp only[Ring.lie_def,sub_mul,mul_sub,ma'];abel
instance:Yk r (Op r G) where
 roots:=op12 r
 five a b c d e:=by
   simp only[Ring.lie_def,sub_mul,mul_sub,ma',op4 r,mu0,zm0,s0']
def polynomial (a:Op r G):Op r G:=
 (12:ℤ)•a+(72:ℤ)•(a*a)+(288:ℤ)•(a*(a*a))
def inversePoly (a:Op r G):Op r G:=
 r•(r•((12:ℤ)•a-(6:ℤ)•(a*a)+(4:ℤ)•(a*(a*a))))
lemma YG (a:Op r G):inversePoly r (polynomial r a)=a:=by
 have t (x:Op r G):r•((12:ℤ)•x)=x:=by rw[sc',op12]
 unfold inversePoly
 conv_rhs=>rw[←t a,←t ((12:ℤ)•a)]
 apply ca' (r•·)
 apply ca' (r•·)
 simp only[polynomial,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,ma',op4 r,mu0,sz0,a0']
 abel
set_option maxHeartbeats 1200000 in
lemma YH (a b:Op r G):polynomial r (bch a b)=
   polynomial r a+polynomial r b+polynomial r a*polynomial r b:=by
 have t:⁅⁅⁅a,b⁆,a⁆,b⁆=0:=by
   simp only[Ring.lie_def,sub_mul,mul_sub,ma',op4 r,s0']
 let l:=a+b
 let q:=(6:ℤ)•⁅a,b⁆
 let c:=(12:ℤ)•⁅⁅a,b⁆,b-a⁆
 have e:bch a b=l+q+c:=by rw[bch,t,sz0,s0']
 have f:bch a b*bch a b=l*l+l*q+q*l:=by
   rw[e]
   simp only[l,q,c,Ring.lie_def,sub_mul,mul_sub,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
     ma',op4 r,mu0,sz0,s0',a0',za']
   abel
 have g:bch a b*(bch a b*bch a b)=l*(l*l):=by
   rw[f,e]
   simp only[l,q,c,Ring.lie_def,sub_mul,mul_sub,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
     ma',op4 r,mu0,sz0,s0',a0',za']
 unfold polynomial
 rw[g,f,e]
 simp only[l,q,c,Ring.lie_def,sub_mul,mul_sub,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
   ma',op4 r,mu0,sz0,s0',a0',za']
 abel
lemma YI (x y:G):dif r (x*y)=dif r x+dif r y+dif r x*dif r y:=by
 apply se'
 have e:linear r (MulAut.conj (x*y)).toMonoidHom=
     linear r (MulAut.conj x).toMonoidHom*linear r (MulAut.conj y).toMonoidHom:=by
   ext v
   change log r (MulAut.conj (x*y) (back r v))=
     log r (MulAut.conj x (MulAut.conj y (back r v)))
   rw[mM'];rfl
 change delta r (x*y)=delta r x+delta r y+delta r x*delta r y
 unfold delta
 rw[e,sub_mul,mul_sub,mo1,om1];abel
variable [Finite G]
instance:Finite (Log r G):=Finite.of_equiv G (log r)
lemma YJ (a:Op r G):polynomial r (inversePoly r a)=a:=by
 have hi:Injective (polynomial r (G:=G)):=
   Function.LeftInverse.injective (g:=inversePoly r) (YG r)
 haveI:Finite (AddMonoid.End (Log r G)):=
   foi (fun f:AddMonoid.End (Log r G)=>(f:Log r G→ Log r G))
     (fun _ _ e=>AddMonoidHom.ext (cf' e))
 obtain⟨b,rfl⟩:=Finite.surjective_of_injective hi a
 rw[YG]
def ad (x:G):Op r G:=inversePoly r (dif r x)
def Ad:G→*Exp r (Op r G):=MonoidHom.mk' (fun x=>exp r (ad r x))<| by
 intro x y
 change exp r (ad r (x*y))=exp r (bch (ad r x) (ad r y))
 apply ca' (exp r)
 apply Function.LeftInverse.injective (g:=inversePoly r) (YG r)
 unfold ad
 rw[YH,YJ,YJ,YJ,YI]
lemma YK (x:G):(ad r x).val (log r x)=0:=by
 have d:(dif r x).val (log r x)=0:=by
   change log r (x*x*x⁻¹)-log r x=0
   rw[mul_inv_cancel_right,ss']
 let a:=(dif r x).val
 change r•(r•((12:ℤ)•a (log r x)-(6:ℤ)•a (a (log r x))+
   (4:ℤ)•a (a (a (log r x)))))=0
 simp only[a,d,m0',sz0,s0',a0']
end Laz
namespace Laz
variable {L:Type*} [LieRing L] (r:ℤ) [h:Yk r L]
def de (x y:L):=ex x y-y
include h in
set_option maxHeartbeats 900000 in
lemma recover (x y:L):
   r•(r•((12:ℤ)•de x y-(6:ℤ)•de x (de x y)+
     (4:ℤ)•de x (de x (de x y))))=⁅x,y⁆:=by
 have e (a b:L):de a b=
     (12:ℤ)•⁅a,b⁆-(72:ℤ)•⁅⁅a,b⁆,a⁆+(288:ℤ)•⁅⁅⁅a,b⁆,a⁆,a⁆:=by
   unfold de ex;abel
 have t (v:L):r•((12:ℤ)•v)=v:=by rw[sc',h.roots]
 conv_rhs=>rw[←t ⁅x,y⁆,←t ((12:ℤ)•⁅x,y⁆)]
 apply ca' (r•·)
 apply ca' (r•·)
 have k (a:L):de x a=
     -(12:ℤ)•⁅a,x⁆+(72:ℤ)•⁅⁅a,x⁆,x⁆-(288:ℤ)•⁅⁅⁅a,x⁆,x⁆,x⁆:=by
   rw[e,skew x a,neg_lie,neg_lie];abel
 simp only[e x y,k,adl,sub_lie,zsl,five r,zero_lie,sz0,s0',a0']
 abel
end Laz
namespace Laz
variable {G:Type*} [Group G] {L:Type*} [LieRing L] (r:ℤ)
   [h:Yh r G] [k:Yk r L]
lemma YL (x y:L):MulAut.conj (exp r x) (exp r y)=exp r (ex x y):=
 ca' (exp r) (Yo r x y)
def induced (f:G→*Exp r L):Log r G→+L where
 toFun x:=unexp r (f (back r x))
 map_zero':=by change unexp r (f 1)=0;rw[map_one];rfl
 map_add' x y:=by
   let a:=unexp r (f (back r x))
   let b:=unexp r (f (back r y))
   change unexp r (f (plus r (back r x) (back r y)))=a+b
   rw[Ya]
   exact ca' (unexp r) (YC r a b)
include k in
lemma YM (F:Log r G→+L)
   (he:∀x:G,∀y:Log r G,F ((dif r x).val y)=de (F (log r x)) (F y))
   (x:G) (y:Log r G):F ((ad r x).val y)=⁅F (log r x),F y⁆:=by
 let a:=(dif r x).val
 change F (r•(r•((12:ℤ)•a y-(6:ℤ)•a (a y)+(4:ℤ)•a (a (a y)))))=_
 simp only[a,mz',mA',mS',he]
 exact recover r _ _
lemma YN (f:G→*Exp r L) (x:G) (y:Log r G):
   induced r f ((ad r x).val y)=⁅induced r f (log r x),induced r f y⁆:=by
 apply YM r
 intro g v
 let a:=unexp r (f g)
 let b:=unexp r (f (back r v))
 change induced r f (log r (g*back r v*g⁻¹)-v)=ex a b-b
 rw[mS']
 change unexp r (f (g*back r v*g⁻¹))-b=ex a b-b
 rw[mM' f,mM' f,map_inv f]
 exact ca' (fun w=>unexp r w-b) (YL r a b)
variable [Finite G]
def bracket (x y:Log r G):Log r G:=(ad r (back r x)).val y
instance:LieRing (Log r G) where
 bracket:=bracket r
 add_lie x y z:=ca' (fun a:Op r G=>a.val z) (mA' (induced r (Ad r (G:=G))) x y)
 lie_add x y z:=mA' ((ad r (back r x)).val) y z
 lie_self x:=YK r (back r x)
 leibniz_lie x y z:=by
   have e:=YN r (Ad r (G:=G)) (back r x) y
   have j:=ca' (fun a:Op r G=>a.val z) e
   change bracket r (bracket r x y) z=
     bracket r x (bracket r y z)-bracket r y (bracket r x z) at j
   exact (eq_sub_iff_add_eq.mp j).symm
instance log_prepared:Yk r (Log r G) where
 roots x:=h.roots (back r x)
 five x y z w v:=by
   rw[skew _ v,skew _ w,skew _ z,lie_neg,lie_neg,lie_neg,neg_neg]
   have m:=ca' (fun a:Op r G=>a.val y)
     (op4 r (ad r (back r v)) (ad r (back r w)) (ad r (back r z)) (ad r (back r x)))
   change ⁅v,⁅w,⁅z,⁅x,y⁆⁆⁆⁆=0 at m
   simp only[m,ngz]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma YO (x y:G):log r (MulAut.conj x y)=ex (log r x) (log r y):=by
 have e:polynomial r (ad r x)=dif r x:=YJ r _
 have t:=ca' (fun a:Op r G=>a.val (log r y)) e
 let a:=log r x
 let b:=log r y
 change (12:ℤ)•⁅a,b⁆+(72:ℤ)•⁅a,⁅a,b⁆⁆+(288:ℤ)•⁅a,⁅a,⁅a,b⁆⁆⁆=
   log r (MulAut.conj x y)-b at t
 change _=ex a b
 rw[←eq_sub_iff_add_eq.mp t,ex,skew a ⁅a,b⁆,lie_neg,skew a ⁅⁅a,b⁆,a⁆];abel
end Laz
namespace Laz
open Subgroup
open scoped commutatorElement
variable {G J:Type*} [Group G] [Group J] {r:ℤ}
lemma YP (hr:BS r G) (K:Subgroup G) {a b:G}
   (ha:a∈normalizer (K:Set G)) (hb:b∈normalizer (K:Set G)) (hc:⁅a,b⁆∈K):
   plus r a b*(a*b)⁻¹∈K:=by
 let T:=normalizer (K:Set G)
 let x:T:=⟨a,ha⟩
 let y:T:=⟨b,hb⟩
 let N:=K.subgroupOf T
 let f:=QuotientGroup.mk' N
 have hr':BS r T:=fun v=>se' (hr v.val)
 have ht:=hr'.YD f (QuotientGroup.mk'_surjective N)
 have e:Commute (f x) (f y):=by
   rw[←commutatorElement_eq_one_iff_commute,←map_commutatorElement]
   exact (qeo _).mpr hc
 have p:plus r x y*(x*y)⁻¹∈N:=by
   apply (qeo _).mp
   change f _=1
   rw[mM',Ya,BY ht e,map_inv,mM' f,mul_inv_cancel]
 change T.subtype (plus r x y*(x*y)⁻¹)∈K at p
 rw[mM' T.subtype,Ya] at p
 exact p
variable [h:Yh r G]
include h
lemma YQ (S:Set G) (ho:1∈S)
   (hi:∀a∈S,a⁻¹∈S) (hp:∀a∈S,∀b∈S,plus r a b∈S)
   (hc:∀a∈S,∀b∈S,a*b*a⁻¹∈S):∀a∈S,∀b∈S,a*b∈S:=by
 let P (i:ℕ):=∀a∈S,a∈lg G i→∀b∈S,a*b∈S
 have down (i:ℕ) (ih:P (i+1)):P i:=by
   let N:=lg G (i+1)
   let K:Subgroup G:={
     carrier:=S ∩ (N:Set G)
     one_mem':=⟨ho,N.one_mem⟩
     inv_mem':=fun a=>⟨hi _ a.1,N.inv_mem a.2⟩
     mul_mem':=fun a b=>⟨ih _ a.1 a.2 _ b.1,N.mul_mem a.2 b.2⟩ }
   have cn (a:G) (ha:a∈S) (b:G) (hb:b∈K):a*b*a⁻¹∈K:=
     ⟨hc a ha b hb.1,Subgroup.Normal.conj_mem (inferInstance:N.Normal) b hb.2 a⟩
   have norm (a:G) (ha:a∈S):a∈normalizer (K:Set G):=by
     apply mem_normalizer_iff.mpr
     intro b
     refine⟨cn _ ha _,fun he=>?_⟩
     simpa only[inv_inv,inv_mul_cancel_left,
       ma',inv_mul_cancel,mo1] using cn _ (hi a ha) _ he
   intro a ha hN b hb
   let d:=plus r (b*a*b⁻¹) a⁻¹
   have hd:d∈K:=by
     refine⟨hp _ (hc _ hb _ ha) _ (hi _ ha),?_⟩
     let f:=QuotientGroup.mk' N
     have hf:=h.roots.YD f (QuotientGroup.mk'_surjective N)
     have e:f (b*a*b⁻¹)=f a:=by
       rw[←mul_inv_eq_one,←map_inv,←mM']
       apply (qeo _).mpr
       change ⁅b,a⁆∈⁅lg G i,⊤⁆
       rw[commutator_comm];exact commutator_mem_commutator (mem_top b) hN
     apply (qeo _).mp
     change f (plus _ _ _)=1
     rw[Ya,e,map_inv,BY hf (Commute.refl _).inv_right,mul_inv_cancel]
   have ed:plus r d a=b*a*b⁻¹:=by
     unfold d
     rw[Yj,BY h.roots (Commute.refl _).inv_left,inv_mul_cancel,
       BY h.roots (Commute.one_right _),mo1]
   have ck:⁅d,a⁆∈K:=by
     rw[commutatorElement_def,ma',ma',←ma' a]
     exact K.mul_mem hd (cn a ha _ (K.inv_mem hd))
   have cb:=(K.mul_mem (YP h.roots K (le_normalizer hd) (norm a ha) ck) hd)
   rw[ed,mul_inv_rev,ma',inv_mul_cancel_right] at cb
   have c:⁅a,b⁆∈K:=by rw[←commutatorElement_inv];exact K.inv_mem cb
   have g:=K.inv_mem (YP h.roots K (norm a ha) (norm b hb) c)
   have w:=ih _ g.1 g.2 _ (hp _ ha _ hb)
   rwa[mul_inv_rev,inv_inv,inv_mul_cancel_right] at w
 have e:P 4:=by
   intro a _ ha b hb
   rw[h.four,mem_bot] at ha
   rwa[ha,om1]
 exact fun a ha=>down 0 (down 1 (down 2 (down 3 e))) a ha (mem_top a)
lemma YR [k:Yh r J] (f:G→ J) (ho:f 1=1)
   (hi:∀a,f a⁻¹=(f a)⁻¹) (hp:∀a b,f (plus r a b)=plus r (f a) (f b))
   (hc:∀a b,f (MulAut.conj a b)=MulAut.conj (f a) (f b)):
   ∀a b,f (a*b)=f a*f b:=by
 letI:Yh r (G×J):={
   roots:=fun p=>pe' (h.roots p.1) (k.roots p.2)
   four:=by
     have hg:=h.four
     have hj:=k.four
     unfold lg at*
     rw[top_lowerCentralSeries_prod,hg,hj,bot_prod_bot] }
 let S:Set (G×J):={p | f p.1=p.2}
 have m:∀a∈S,∀b∈S,a*b∈S:=by
   apply YQ (r:=r) S ho
   · intro a ha
     exact (hi a.1).trans (ca' Inv.inv ha)
   · intro a ha b hb
     change f ((MonoidHom.fst G J) (plus r a b))=(MonoidHom.snd G J) (plus r a b)
     rw[Ya,Ya,hp]
     exact congrArg₂ (plus r) ha hb
   · intro a ha b hb
     exact (hc a.1 b.1).trans (congrArg₂ (fun x y:J=>MulAut.conj x y) ha hb)
 exact fun a b=>m (a,f a) rfl (b,f b) rfl
end Laz
namespace Laz
variable {G L:Type*} [Group G] [LieRing L] {r:ℤ} {p n:ℕ}
lemma cop12 (hp:p.Prime) (h5:5≤ p):Nat.Coprime 12 (p^n):=by
 apply Nat.Coprime.pow_right
 rw[Nat.coprime_comm,hp.coprime_iff_not_dvd,show 12=2*2*3 from rfl,hp.dvd_mul,hp.dvd_mul]
 have b:¬ p∣2:=fun e=>by have:=Nat.le_of_dvd (by decide) e;omega
 have c:¬ p∣3:=fun e=>by have:=Nat.le_of_dvd (by decide) e;omega
 tauto
lemma gcd12 (hp:p.Prime) (h5:5≤ p):
   Nat.gcdA 12 (p^n)*(12:ℤ)=1-(p^n:ℕ)*Nat.gcdB 12 (p^n):=by
 have e:=Nat.gcd_eq_gcd_ab 12 (p^n)
 rw[(cop12 hp h5).gcd_eq_one] at e
 norm_num only[Nat.cast_one,Nat.cast_ofNat] at e
 rw[mc'];exact eq_sub_iff_add_eq.mpr e.symm
lemma Yh.YS (hp:p.Prime) (h5:5≤ p) (hc:nC G∣p^n) (hg:lg G 4=⊥):
   Yh (Nat.gcdA 12 (p^n)) G:=by
 refine⟨fun x=>?_,hg⟩
 have e:x^(p^n)=1:=by
   obtain⟨a,ha⟩:=hc
   rw[ha,pow_mul,pow_card_eq_one',one_pow]
 rw[←zpow_mul,gcd12 hp h5,zpow_sub,zpow_mul,zpow_natCast,e,one_zpow,inv_one,mo1,zpow_one]
lemma Yh.of_card (hp:p.Prime) (h5:5≤ p) (hc:nC G=p^n) (hg:lg G 4=⊥):
   Yh (Nat.gcdA 12 (p^n)) G:=Yh.YS hp h5 hc.dvd hg
lemma Yk.YS (hp:p.Prime) (h5:5≤ p) (hc:nC L∣p^n)
   (hg:∀x y z w v:L,⁅⁅⁅⁅x,y⁆,z⁆,w⁆,v⁆=0):Yk (Nat.gcdA 12 (p^n)) L:=by
 refine⟨fun x=>?_,hg⟩
 have e:(p^n:ℕ)•x=0:=by
   obtain⟨a,ha⟩:=hc
   rw[ha,mc',ms0,card_nsmul_eq_zero',sz0]
 rw[sc',←ms0,gcd12 hp h5,sub_smul,mc' ((p^n:ℕ):ℤ),ms0,
   nzs,e,sz0,s0',os1]
lemma Yk.of_card (hp:p.Prime) (h5:5≤ p) (hc:nC L=p^n)
   (hg:∀x y z w v:L,⁅⁅⁅⁅x,y⁆,z⁆,w⁆,v⁆=0):Yk (Nat.gcdA 12 (p^n)) L:=
 Yk.YS hp h5 hc.dvd hg
structure YT (r:ℤ) (e:G≃ L):Prop where
 ready:Yh r G
 prepared:Yk r L
 mul:∀x y,e (x*y)=bch (e x) (e y)
theorem YU (r:ℤ) (L:Type*) [LieRing L] [Yk r L]:
   YT r (unexp r (L:=L)):=⟨Yy r,inferInstance,fun _ _=>rfl⟩
theorem YV (r:ℤ) (G:Type*) [Group G] [Finite G] [h:Yh r G]:
   YT r (log r (G:=G)):=by
 refine⟨h,inferInstance,fun x y=>?_⟩
 letI:=Yy r (L:=Log r G)
 let f:=fun x:G=>exp r (log r x)
 have s:∀a b,f (a*b)=f a*f b:=by
   refine YR (G:=G) (J:=Exp r (Log r G)) (r:=r) f rfl (fun _=>rfl) ?_ ?_
   · exact fun a b=>(YC r (log r a) (log r b)).symm
   · intro a b
     unfold f
     rw[YL,YO]
 exact ca' (unexp r) (s x y)
namespace YT
variable {e:G≃ L} (h:YT r e)
include h
lemma five (x y z w v:L):⁅⁅⁅⁅x,y⁆,z⁆,w⁆,v⁆=0:=h.prepared.five x y z w v
lemma YW (x y:G):e (plus r x y)=e x+e y:=by
 letI:=h.prepared
 let f:G→*Exp r L:=MonoidHom.mk' (fun x=>exp r (e x))
   (fun x y=>ca' (exp r) (h.mul x y))
 exact ca' (unexp r) ((Ya f r x y).trans (YC r (e x) (e y)))
lemma conj (x y:G):e (MulAut.conj x y)=ex (e x) (e y):=by
 letI:=h.prepared
 let f:G→*Exp r L:=MonoidHom.mk' (fun x=>exp r (e x))
   (fun x y=>ca' (exp r) (h.mul x y))
 have t:f (MulAut.conj x y)=MulAut.conj (f x) (f y):=by
   simp only[MulAut.conj_apply,mM',map_inv]
 exact ca' (unexp r) (t.trans (YL r (e x) (e y)))
lemma one:e 1=0:=by
 have t:=h.YW 1 1
 rw[BY h.ready.roots (Commute.one_left _),om1] at t
 exact (add_left_cancel ((a0' (e 1)).trans t)).symm
lemma inv (x:G):e x⁻¹=-e x:=by
 have t:=h.YW x⁻¹ x
 rw[BY h.ready.roots (Commute.refl _).inv_left,inv_mul_cancel,h.one] at t
 exact eq_neg_of_add_eq_zero_left t.symm
lemma pow (x:G) (n:ℕ):e (x^n)=n•e x:=by
 induction n with
 | zero=>rw[p0',h.one,zs0]
 | succ n ih=>rw[psc,←BY h.ready.roots ((Commute.refl x).pow_left n),h.YW,ih,succ_nsmul]
lemma zpow (x:G) (n:ℤ):e (x^n)=n•e x:=by
 cases n with
 | ofNat n=>simpa using h.pow x n
 | negSucc n=>rw[zpow_negSucc,h.inv,h.pow,negSucc_zsmul]
lemma comm (x y:G):Commute x y↔⁅e x,e y⁆=0:=by
 have e1:Commute x y↔ex (e x) (e y)=e y:=by
   rw[←h.conj,e.injective.eq_iff,MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
   rfl
 rw[e1]
 constructor
 · intro he
   letI:=h.prepared
   rw[←recover r (e x) (e y)]
   have hx:de (e x) (e y)=0:=sez.mpr he
   have hy:de (e x) 0=0:=by simp[de,ex]
   rw[hx,hy,hy];simp
 · intro he
   simp only[ex,he,zero_lie,sz0,a0',s0']
end YT
end Laz
namespace Laz.YT
variable {G L R Q:Type*} [Group G] [LieRing L] [Group R] [LieRing Q] {r:ℤ}
   {e:G≃ L} (h:YT r e) {d:R≃ Q}
def grp (h:YT r e) (K:LieSubalgebra ℤ L):Subgroup G where
 carrier:={x | e x∈K}
 one_mem':=by change e 1∈K;rw[h.one];exact K.zero_mem
 mul_mem':=fun {x y} hx hy=>by
   change e x∈K at hx
   change e y∈K at hy
   change e (x*y)∈K
   rw[h.mul,bch]
   exact K.sub_mem (K.add_mem (K.add_mem (K.add_mem hx hy) (K.smul_mem _ (K.lie_mem hx hy)))
     (K.smul_mem _ (K.lie_mem (K.lie_mem hx hy) (K.sub_mem hy hx))))
     (K.smul_mem _ (K.lie_mem (K.lie_mem (K.lie_mem hx hy) hx) hy))
 inv_mem':=fun {x} hx=>by change e x⁻¹∈K;rw[h.inv];exact K.neg_mem hx
lemma YX (K:LieSubalgebra ℤ L) (x:G):x∈h.grp K↔e x∈K:=Iff.rfl
def sub (h:YT r e) (H:Subgroup G):LieSubalgebra ℤ L:=by
 let S:Submodule ℤ L:={
   carrier:={x | e.symm x∈H}
   zero_mem':=by change e.symm 0∈H;rw[←h.one,e.symm_apply_apply];exact H.one_mem
   add_mem':=fun {x y} hx hy=>by
     change e.symm (x+y)∈H
     have t:=h.YW (e.symm x) (e.symm y)
     rw[e.apply_symm_apply,e.apply_symm_apply] at t
     rw[←t,e.symm_apply_apply]
     exact YE r H hx hy
   smul_mem':=fun z {x} hx=>by
     change e.symm (z•x)∈H
     have t:=h.zpow (e.symm x) z
     rw[e.apply_symm_apply] at t
     rw[←t,e.symm_apply_apply]
     exact H.zpow_mem hx z }
 refine { toSubmodule:=S,lie_mem':=?_ }
 intro x y hx hy
 have m (a b:L) (ha:a∈S) (hb:b∈S):de a b∈S:=by
   apply S.sub_mem _ hb
   change e.symm (ex a b)∈H
   have t:=h.conj (e.symm a) (e.symm b)
   rw[e.apply_symm_apply,e.apply_symm_apply] at t
   rw[←t,e.symm_apply_apply]
   exact H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)
 letI:=h.prepared
 rw[←recover r x y]
 have z:=m x y hx hy
 have w:=m x _ hx z
 exact S.smul_mem _ (S.smul_mem _ (S.add_mem (S.sub_mem (S.smul_mem _ z)
   (S.smul_mem _ w)) (S.smul_mem _ (m x _ hx w))))
lemma YY (H:Subgroup G) (x:G):e x∈h.sub H↔x∈H:=by
 change e.symm (e x)∈H↔_
 rw[e.symm_apply_apply]
include h in
lemma YZ (k:YT r d) (f:G→ R):
   let F:=d∘ f∘ e.symm
   (∀x y,f (x*y)=f x*f y)↔
   ((∀x y,F (x+y)=F x+F y)∧∀x y,F ⁅x,y⁆=⁅F x,F y⁆):=by
 intro F
 have w (x:G):F (e x)=d (f x):=by simp only[F,Function.comp_apply,e.symm_apply_apply]
 constructor
 · intro hf
   let g:=MonoidHom.mk' f hf
   have a (x y:L):F (x+y)=F x+F y:=by
     obtain⟨u,rfl⟩:=e.surjective x
     obtain⟨v,rfl⟩:=e.surjective y
     rw[←h.YW,w,w,w,←k.YW]
     exact ca' d (Ya g r u v)
   refine⟨a,?_⟩
   let A:L→+Q:=AddMonoidHom.mk' F a
   have t (x y:L):A (de x y)=de (A x) (A y):=by
     rw[de,de,mS']
     obtain⟨u,rfl⟩:=e.surjective x
     obtain⟨v,rfl⟩:=e.surjective y
     change F (ex (e u) (e v))-_=ex (F (e u)) (F (e v))-_
     rw[←h.conj,w,w,w,←k.conj]
     have c:g (MulAut.conj u v)=MulAut.conj (g u) (g v):=by simp only[MulAut.conj_apply,mM',map_inv]
     exact ca' (fun s=>d s-A (e v)) c
   intro x y
   letI:=h.prepared
   letI:=k.prepared
   change A ⁅x,y⁆=⁅A x,A y⁆
   rw[←recover r x y]
   simp only[mz',mA',mS',t]
   exact recover r _ _
 · rintro⟨a,b⟩ x y
   let A:L→+Q:=AddMonoidHom.mk' F a
   have t (x y:L):A ⁅x,y⁆=⁅A x,A y⁆:=b x y
   apply d.injective
   rw[k.mul,←w,←w,←w,h.mul]
   change A (bch (e x) (e y))=bch (A (e x)) (A (e y))
   simp only[bch,mz',mA',mS',t]
end Laz.YT
section
open Laz
def bridgeOf (p:ℕ) [hp:PP p] (h5:5≤ p):Be p where
 pair:=YT (Nat.gcdA 12 (p^6))
 log G _ _ hc hg:=by
   letI:=Yh.YS hp.out h5 hc hg
   exact⟨Log (Nat.gcdA 12 (p^6)) G,inferInstance,log _ ,YV _ G⟩
 exp L _ _ hc hl:=by
   letI:=Yk.YS hp.out h5 hc hl
   exact⟨Exp (Nat.gcdA 12 (p^6)) L,inferInstance,unexp _,YU _ L⟩
 five h:=h.five
 pow h:=h.pow
 comm h:=h.comm
 sub h H:=⟨h.sub H,h.YY H⟩
 grp h K:=⟨h.grp K,fun x=>(h.YX K x).symm⟩
 hom h k:=h.YZ k
end
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {A:Type} [AddCommGroup A]
lemma Ha {n m:ℕ} (hc:nC A∣p^m) {x:A} (he:(p^n:ℕ)•x≠0):
   p^(n+1)≤ addOrderOf x:=by
 obtain⟨k,_,h⟩:=(Nat.dvd_prime_pow hp.out).mp
   (dvd_trans (adz'.mpr card_nsmul_eq_zero':addOrderOf x∣nC A) hc)
 rw[h]
 apply npw hp.out.pos
 by_contra! e
 exact he (adz'.mp (h▸pow_dvd_pow p (Nat.le_of_lt_succ e)))
lemma cycles {d:ℕ} {x:A} (hx:d≤ addOrderOf x) {i j:Fin d} (he:i.val•x=j.val•x):
   i=j:=Fin.ext (nsmul_injOn_Iio_addOrderOf (x:=x)
     (lt_of_lt_of_le i.isLt hx) (lt_of_lt_of_le j.isLt hx) he)
lemma Hb (hf:Five L) {a:L} (h:a≠0):∃z:L,z≠0∧∀w:L,⁅z,w⁆=0:=by
 by_contra! hn
 obtain⟨x,hx⟩:=hn _ h
 obtain⟨y,hy⟩:=hn _ hx
 obtain⟨z,hz⟩:=hn _ hy
 obtain⟨w,hw⟩:=hn _ hz
 exact hw (hf a x y z w)
lemma Hc [Finite L] {n:ℕ} (hf:Five L) (hc:nC L∣p^(2*(n+1))) (x y:L):
   (p^n:ℕ)•⁅x,y⁆=0:=by
 by_contra he
 have hm:=Ha hc he
 let I:=Fin (p^(n+1))
 let f:=fun a:I×I=>a.1.val•x+a.2.val•y
 have proj (a:I×I):⁅f a,y⁆=a.1.val•⁅x,y⁆∧⁅x,f a⁆=a.2.val•⁅x,y⁆:=by
   simp only[f,adl,lad,nsmul_lie,lie_nsmul,lie_self,sz0,za',a0',and_self]
 have inj:Injective f:=by
   intro a b h
   have t:=proj a
   rw[h,(proj b).1,(proj b).2] at t
   exact pe' (cycles hm t.1.symm) (cycles hm t.2.symm)
 have hc':nC (I×I)=nC L:=by
   refine lanti (ncin f inj) ?_
   rw[ncp,Nat.card_fin,←pad,←two_mul]
   exact Nat.le_of_dvd (ppo hp.out.pos _) hc
 have hs:=((nbi f).mpr ⟨inj,hc'⟩).2
 obtain⟨z,hz,hc⟩:=Hb hf (a:=⁅x,y⁆) (fun e=>he (by rw[e,sz0]))
 obtain⟨a,rfl⟩:=hs z
 let o:I:=⟨0,ppo hp.out.pos _⟩
 have t:⁅x,f a⁆=0:=by rw[←lie_skew,hc x,ngz]
 have e:a=(o,o):=by
   refine pe' (cycles hm ?_) (cycles hm ?_)
   · rw[←(proj a).1,hc];exact (zs0 ℕ _).symm
   · rw[←(proj a).2,t];exact (zs0 ℕ _).symm
 exact hz (by rw[e];simp[f,o])
lemma Hd [Finite L] (h:Bf p L) (x y:L):⁅(p^2:ℕ)•x,y⁆=0:=by
 rw[nsmul_lie]
 exact Hc (n:=2) h.five h.card x y
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {A:Type} [AddCommGroup A]
lemma separate [Finite A] {k:ℕ} (hk:k≠0) (he:∀a:A,k•a=0) {z:A} (hz:z≠0):
   ∃H:AddSubgroup A,H.index≤ k∧z∉H:=by
 letI:NeZero k:=⟨hk⟩
 obtain⟨f,hf⟩:=CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
   (Multiplicative A) ℂ (a:=Multiplicative.ofAdd z) hz
 have le:f.range≤ rootsOfUnity k ℂ:=by
   rintro _ ⟨a,rfl⟩
   rw[mem_rootsOfUnity,←map_pow,show a^k=1 from he a.toAdd,map_one]
 exact⟨Subgroup.toAddSubgroup f.ker,(Subgroup.index_toAddSubgroup (H:=f.ker)).trans_le<| (Subgroup.index_ker f).trans_le<|
                                        (Subgroup.card_le_of_le le).trans (card_rootsOfUnity ℂ _),hf⟩
def He (x:A) (H:AddSubgroup A):Prop:=
 (∀a:A,∃i:ℤ,∃b∈H,a=i•x+b)∧
 (∀i:ℤ,i•x∈H→ i•x=0)
lemma Hf {n:ℕ} {x:A} (he:(p^n:ℕ)•x≠0) (hz:(p^(n+1):ℕ)•x=0):
   addOrderOf x=p^(n+1):=by
 obtain⟨k,hk,h⟩:=(Nat.dvd_prime_pow hp.out).mp (adz'.mpr hz)
 rw[h]
 by_cases t:k≤ n
 · exact (he (adz'.mp (h▸pow_dvd_pow p t))).elim
 · rw[show k=n+1 by omega]
lemma Hg [Finite A] {n:ℕ} {x:A} (hz:(p^(n+1):ℕ)•x=0) (H:AddSubgroup A)
   (hn:(p^n:ℕ)•x∉H) (hi:H.index≤ p^(n+1)):
   H.index=p^(n+1)∧He x H:=by
 let q:=QuotientAddGroup.mk' H
 have hu:(p^n:ℕ)•q x≠0:=by rw[←mn'];exact fun h=>hn ((qez _).mp h)
 have hq:addOrderOf (q x)=p^(n+1):=Hf hu (by rw[←mn',hz,m0'])
 have hi':H.index=p^(n+1):=by
   refine lanti hi ?_
   have t:H.index≠0:=index_ne_zero_of_finite
   rw[←hq]
   exact Nat.le_of_dvd (Nat.pos_of_ne_zero t)
     (adz'.mpr (by
       rw[←mn'];exact (qez _).mpr (H.nsmul_index_mem x)))
 refine⟨hi',?_,?_⟩
 · have ht:zmultiples (q x)=⊤:=by
     apply eq_top_of_card_eq
     rw[Nat.card_zmultiples,hq,←hi',AddSubgroup.index_eq_card]
   intro a
   obtain⟨i,hi⟩:=(show q a∈zmultiples (q x) from ht▸mem_top _)
   change i•q x=q a at hi
   refine⟨i,a-i•x,?_,by abel⟩
   apply (qez _).mp
   change q _=0
   rw[mS',mz',hi,ss']
 · intro i h
   have t:i•q x=0:=by rw[←mz'];exact (qez _).mpr h
   rw[←addOrderOf_dvd_iff_zsmul_eq_zero,hq] at t
   obtain⟨j,rfl⟩:=t
   rw[mc',ms0,nzs,hz,sz0]
lemma split [Finite A] {n:ℕ} (he:∀a:A,(p^(n+1):ℕ)•a=0) {x:A} (hx:(p^n:ℕ)•x≠0):
   ∃H:AddSubgroup A,H.index=p^(n+1)∧He x H:=by
 obtain⟨H,hi,hn⟩:=separate (pow_ne_zero _ hp.out.ne_zero) he hx
 exact⟨H,Hg (he x) H hn hi⟩
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {A:Type} [AddCommGroup A]
lemma Hh [Finite L] (h:Bf p L) {n:ℕ} {H:LieSubalgebra ℤ L}
   (hi:lindex H< p^(n+1)):lindex H∣p^n:=by
 have e:=(dvd_of_mul_right_eq _ (Bh H)).trans h.card
 obtain⟨m,_,hm⟩:=(Nat.dvd_prime_pow hp.out).mp e
 rw[hm] at hi ⊢
 exact pow_dvd_pow _ (le_of_not_gt fun hn=>hi.not_ge (npw hp.out.pos hn))
lemma Hi (h:Bf p L) (x:L) (n:ℕ):(p^n:ℕ)•x∈linvis L (p^n):=by
 have:=h.finite
 apply Bg.mpr
 intro H hi
 have e:=Hh h (hi.trans_lt (npt hp.out.one_lt (Nat.lt_succ_self n)))
 rw[BI] at e
 obtain⟨m,hm⟩:=e
 rw[hm,mc',ms0]
 exact H.nsmul_mem (H.toSubmodule.toAddSubgroup.nsmul_index_mem x) m
lemma cheaper (h:Bf p L) {n i:ℕ} (hi:i< p^(n+1)):linvis L (p^n)≤ linvis L i:=by
 have:=h.finite
 intro x hx
 exact Bg.mpr fun H hH=>Bg.mp hx H
   (Nat.le_of_dvd (ppo hp.out.pos _) (Hh h (hH.trans_lt hi)))
lemma positive (h:Bf p L) {M:AddSubgroup L} {x:L} (hx:x∈M) (hn:x≠0):
   1≤ lrk p M:=by
 have:=h.finite
 have e:1< nC M:=by
   haveI:Nontrivial M:=⟨⟨⟨x,hx⟩,0,fun he=>hn (ca' Subtype.val he)⟩⟩
   letI:=Fintype.ofFinite M
   rw[ncf]
   exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
 obtain⟨m,_,hm⟩:=(Nat.dvd_prime_pow hp.out).mp (M.card_dvd_of_le (le_top:M≤⊤) |>.trans
   (by rw[card_top];exact h.card))
 rw[lrk,hm,nlp hp.out.one_lt]
 by_contra! hh
 simp[hm,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)] at e
lemma Hj (h:Bf p L) {M:AddSubgroup L} {x y:L}
   (hx:x∈M) (hn:x≠0) (hy:y∈M) (ho:y∉zmultiples x):2≤ lrk p M:=by
 have:=h.finite
 have hc:nC (zmultiples x)< nC M:=by
   by_contra! he
   exact ho ((eq_of_le_of_card_ge (zmultiples_le.mpr hx) he).symm▸hy)
 have b:=positive h (mem_zmultiples x) hn
 obtain⟨m,_,hm⟩:=(Nat.dvd_prime_pow hp.out).mp (M.card_dvd_of_le (le_top:M≤⊤) |>.trans
   (by rw[card_top];exact h.card))
 rw[lrk,hm,nlp hp.out.one_lt]
 rw[hm] at hc
 have hh:p^1≤ nC (zmultiples x):=
   (Nat.le_log_iff_pow_le hp.out.one_lt (Nat.card_pos.ne')).mp b
 exact le_of_not_gt fun hg=>hc.not_ge ((npw hp.out.pos (show m≤1 by omega)).trans hh)
variable [b:Be p]
include b
lemma Hk (h:Bf p L) {n:ℕ} {z:L}
   (hz:z∈lLayer p L n) (hn:z≠0):p^(n+1)≤ ldeg p L:=by
 apply le_trans _ (Bu h (p^(n+1)))
 unfold lpart
 calc
   _=∑ _i∈Finset.range (p^(n+1)),1:=by simp
   _≤_:=fsl fun i hi=>positive h (M:=linvis L i⊓lsoc p L)
     ⟨cheaper h (Finset.mem_range.mp hi) hz.1,hz.2⟩ hn
lemma Hl (h:Bf p L) {n a:ℕ} (ha:a≤ n) {z x y:L}
   (hz:z∈lLayer p L n) (hn:z≠0)
   (hx:x∈lLayer p L a) (hne:x≠0) (hy:y∈lLayer p L a) (ho:y∉zmultiples x):
   p^(n+1)+p^(a+1)≤ ldeg p L:=by
 apply le_trans _ (Bu h (p^(n+1)))
 unfold lpart
 let s:=Finset.range (p^(n+1))
 let t:=Finset.range (p^(a+1))
 have ht:t ⊆ s:=Finset.range_mono (npw hp.out.pos (Nat.succ_le_succ ha))
 calc
   _=∑ i∈s,(1+if i∈t then 1 else 0):=by
     rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ht]
     simp[s,t]
   _≤_:=by
     apply fsl
     intro i hi
     split
     · next hu=>
       have l:=inf_le_inf_left (lsoc p L) (cheaper h (Finset.mem_range.mp hu))
       rw[inf_comm,inf_comm (lsoc p L)] at l
       exact Hj h (l hx) hne (l hy) ho
     · exact positive h ⟨cheaper h (Finset.mem_range.mp hi) hz.1,hz.2⟩ hn
lemma Hm (h:Bf p L) (M:LieSubalgebra ℤ L)
   (hd:∀z∈lsoc p L,z∈M→ z=0):ldeg p L≤ lindex M:=by
 simpa using lupper h (fun _:Unit=>M) (fun z hz ht=>hd z hz (ht ()))
lemma Hn (h:Bf p L) (M N:LieSubalgebra ℤ L)
   (hd:∀z∈lsoc p L,z∈M→ z∈N→ z=0):ldeg p L≤ lindex M+lindex N:=by
 simpa[Fintype.sum_bool] using lupper h (fun i:Bool=>if i then M else N)
   (fun z hz ht=>hd z hz (ht true) (ht false))
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
structure Ho (p:ℕ) (f:L→ₗ⁅ℤ⁆ Q):Prop where
 root:Bc p L
 surj:Surjective f
 card:nC Q∣p^5
 fr:∀x,f x=0→ x∈lFr p L
 lt:ldeg p L< ldeg p Q
 high:p^3≤ ldeg p L
variable {f:L→ₗ⁅ℤ⁆ Q} (w:Ho p f)
include w
lemma Ho.small:Bf p Q:=w.root.small.image f w.surj
lemma Ho.nontrivial:∃x:L,f x=0∧x≠0:=by
 have:=w.small.finite
 by_contra! hn
 have hi:Injective f:=by
   intro a b h
   exact sez.mp (hn (a-b) (by rw[mS',h,ss']))
 have t:=ncin f hi
 rw[w.root.1] at t
 exact (npt hp.out.one_lt (by decide:5<6)).not_ge
   (t.trans (Nat.le_of_dvd (ppo hp.out.pos _) w.card))
lemma Ho.centralKernel:∃x∈lLayer p L 1,f x=0∧x≠0:=by
 obtain⟨x,hx,hn⟩:=w.nontrivial
 have t (a:L) (ha:f a=0) (b:L):f ⁅a,b⁆=0:=by rw[f.map_lie,ha,zero_lie]
 have z:∃z:L,f z=0∧z≠0∧∀a:L,⁅z,a⁆=0:=by
   by_contra! he
   obtain⟨a,ha⟩:=he _ hx hn
   obtain⟨b,hb⟩:=he _ (t _ hx _) ha
   obtain⟨c,hc⟩:=he _ (t _ (t _ hx _) _) hb
   obtain⟨d,hd⟩:=he _ (t _ (t _ (t _ hx _) _) _) hc
   exact hd (w.root.2.1 x a b c d)
 obtain⟨z,hz,hne,hc⟩:=z
 by_contra he
 have aux (a:L) (ha:f a=0) (hb:∀b:L,⁅a,b⁆=0)
     (n:ℕ) (hz:(p^n:ℕ)•a=0):a=0:=by
   induction n generalizing a with
   | zero=>simpa using hz
   | succ n ih=>
     have hu:=ih (p•a) (by rw[mn',ha,sz0])
       (fun b=>by rw[nsmul_lie,hb,sz0]) (by rwa[←ms0,←psc])
     exact by_contra fun h=>he ⟨a,⟨by rw[p1'];exact w.fr a ha,hb,hu⟩,ha,h⟩
 exact hne (aux _ hz hc 6 (by rw[←w.root.1,card_nsmul_eq_zero']))
omit w in
lemma Hp (h:Bf p Q) (he:∃x:Q,(p^2:ℕ)•x≠0):
   ∃(n:ℕ) (x:Q),2≤ n∧(p^n:ℕ)•x≠0∧∀a:Q,(p^(n+1):ℕ)•a=0:=by
 classical
 have h6:∃k:ℕ,∀x:Q,(p^k:ℕ)•x=0:=by
   refine⟨6,fun x=>?_⟩
   obtain⟨i,hi⟩:=h.card
   rw[hi,mc',ms0,card_nsmul_eq_zero',sz0]
 have ht:=Nat.find_spec h6
 obtain⟨z,hz⟩:=he
 have hb:2< Nat.find h6:=by
   by_contra! hle
   obtain⟨j,hj⟩:=pow_dvd_pow p hle
   exact hz (by rw[hj,mc',ms0,ht,sz0])
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show Nat.find h6≠0 by omega)
 have h':=Nat.find_min h6 (show n< Nat.find h6 by omega)
 push Not at h'
 obtain⟨x,hx⟩:=h'
 exact⟨n,x,by omega,hx,by rw[hn] at ht;exact ht⟩
variable [b:Be p]
include b
lemma Ho.expensive {n:ℕ} (h2:2≤ n) (x:Q) (hx:(p^n:ℕ)•x≠0):
   p^(n+1)+p^2< ldeg p Q:=by
 have h:=w.root.small
 have:=h.finite
 by_contra! he
 obtain⟨y,rfl⟩:=w.surj x
 have hsp:=npw hp.out.pos (show 2≤ n+1 by omega)
 have ht:ldeg p L< p^(n+1+1):=calc
   _<_:=w.lt.trans_le he
   _≤ p^(n+1)+p^(n+1):=Nat.add_le_add_left hsp _
   _≤_:=by rw[←mul_two,psc p (n+1)];exact nml _ hp.out.two_le
 let z:=(p^n:ℕ)•y
 have hm:f z≠0:=by unfold z;rw[mn'];exact hx
 have hn:z≠0:=fun he=>hm (by rw[he,m0'])
 have hz:z∈lsoc p L:=by
   refine⟨fun a=>?_,?_⟩
   · obtain⟨j,hj⟩:=pow_dvd_pow p h2
     rw[show z=j•(p^2•y) by rw[←ms0,mc',←hj],nsmul_lie,Hd h,sz0]
   · unfold z
     rw[←ms0,←pow_succ',By h ht]
 obtain⟨a,ha,hk,hne⟩:=w.centralKernel
 have ho:z∉zmultiples a:=by
   rintro⟨i,hi⟩
   change i•a=z at hi
   exact hm (by rw[←hi,mz',hk,sz0])
 have h1:z∈linvis L (p^1):=by
   apply cheaper h (n:=n) (npt hp.out.one_lt (by omega))
   exact Hi h y n
 exact (w.lt.trans_le he).not_ge (Hl h (a:=1) (n:=n) (by omega)
   ⟨Hi h y n,hz⟩ hn ha hne ⟨h1,hz⟩ ho)
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
def cyc (x:Q):LieSubalgebra ℤ Q:=asSub (zmultiples x) (by
 rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
 change ⁅i•x,j•x⁆∈_
 rw[zsl,lzs,lie_self,sz0,sz0]
 exact zero_mem _)
lemma Hq (x:Q):nC (cyc x)=addOrderOf x:=Nat.card_zmultiples x
lemma Hr (H:AddSubgroup Q) {x:Q} (hx:x∈H) [Finite Q]:
   addOrderOf x≤ nC H:=by
 rw[←Nat.card_zmultiples]
 exact card_le_of_le (zmultiples_le.mpr hx)
lemma Hs {x y:Q} (h:⁅x,y⁆≠0):y∉zmultiples x:=by
 rintro⟨i,hi⟩
 change i•x=y at hi
 exact h (by rw[←hi,lzs,lie_self,sz0])
lemma Ht [Finite Q] (h:Bf p Q) {H:AddSubgroup Q} (hc:nC H≤ p^2)
   {x y:Q} (hx:x∈H) (hy:y∈H) (he:⁅x,y⁆≠0):
   nC H=p^2∧addOrderOf x=p:=by
 have hne:x≠0:=fun e=>he (by rw[e,zero_lie])
 have hr:=Hj h hx hne hy (Hs he)
 have ho:=(Nat.le_log_iff_pow_le hp.out.one_lt (Nat.card_pos.ne')).mp hr
 have ec:=lanti hc ho
 refine⟨ec,?_⟩
 have hd:=H.addOrderOf_dvd_natCard hx
 rw[ec] at hd
 obtain⟨m,hm,hm'⟩:=(Nat.dvd_prime_pow hp.out).mp hd
 have hb:m≠0:=by
   intro e
   have u:=addOrderOf_nsmul_eq_zero x
   rw[hm',e,p0',os1] at u
   exact hne u
 have ha:m≠2:=by
   intro em
   have t:H=zmultiples x:=(eq_of_le_of_card_ge (zmultiples_le.mpr hx) (by
     rw[ec,Nat.card_zmultiples,hm',em])).symm
   exact Hs he (t▸hy)
 rw[hm',show m=1 by omega,p1']
variable [b:Be p]
include b
lemma Hu [Finite Q] (h:Bf p Q) {x y:Q} (he:⁅x,y⁆≠0) (hx:addOrderOf x=p):
   ldeg p Q≤ lindex (cyc x):=by
 apply Hm h
 intro z hz hm
 by_contra hne
 have ho:addOrderOf z=p:=by
   simpa using Hf (p:=p) (n:=0) (x:=z) (by simpa using hne) (by simpa using hz.2)
 have t:=eq_of_le_of_card_ge (zmultiples_le.mpr (show z∈zmultiples x from hm)) (by
   rw[Nat.card_zmultiples,Nat.card_zmultiples,ho,hx])
 obtain⟨i,hi⟩:=(show x∈zmultiples z from t.symm▸mem_zmultiples _)
 change i•z=x at hi
 exact he (by rw[←hi,zsl,hz.1,sz0])
variable {f:L→ₗ⁅ℤ⁆ Q} (w:Ho p f)
include w
lemma Ho.noncomm {n:ℕ} (hn:2≤ n) {x:Q} (hx:(p^n:ℕ)•x≠0)
   (he:(p^(n+1):ℕ)•x=0) {H:AddSubgroup Q} (hi:H.index=p^(n+1)) (hs:He x H):
   ∃a∈H,∃b∈H,⁅a,b⁆≠0:=by
 have:=w.small.finite
 by_contra! hab
 let K:=asSub H (fun a ha b hb=>(hab a ha b hb).symm▸H.zero_mem)
 have h1:lindex K=p^(n+1):=by rw[BI];exact hi
 have h2:lindex (cyc x)≤ p^2:=by
   apply le_of_mul_le_mul_right _ (show 0< nC (cyc x) from Nat.card_pos)
   rw[Bh,Hq,Hf hx he,←pad]
   exact (Nat.le_of_dvd (ppo hp.out.pos _) w.card).trans (npw hp.out.pos (by omega))
 apply (w.expensive hn x hx).not_ge
 refine (Hn w.small K (cyc x) ?_).trans (Nat.add_le_add h1.le h2)
 rintro z _ hz hz'
 obtain⟨i,hi⟩:=(show z∈zmultiples x from hz')
 change i•x=z at hi
 exact hi▸hs.2 i (hi.symm▸(show z∈H from hz))
lemma Ho.big {n:ℕ} (hn:2≤ n) {x:Q} (hx:(p^n:ℕ)•x≠0)
   (he:∀a:Q,(p^(n+1):ℕ)•a=0):
   n=2∧nC Q=p^5∧ldeg p Q≤ p^4:=by
 have:=w.small.finite
 obtain⟨H,hi,hs⟩:=split he hx
 obtain⟨a,ha,c,hc,hne⟩:=w.noncomm hn hx (he x) hi hs
 have ht:=H.index_mul_card
 rw[hi] at ht
 have hl:=Nat.le_of_dvd (ppo hp.out.pos _) w.card
 have hu:nC H≤ p^2:=by
   apply le_of_mul_le_mul_left _ (ppo hp.out.pos (n+1))
   rw[ht,←pad]
   exact hl.trans (npw hp.out.pos (by omega))
 obtain⟨hh,ho⟩:=Ht w.small hu ha hc hne
 rw[hh,←pad] at ht
 have en:n=2:=by
   by_contra h
   exact (npt hp.out.one_lt (show 5< n+1+2 by omega)).not_ge (ht.trans_le hl)
 subst n
 refine⟨rfl,ht.symm,(Hu w.small hne ho).trans ?_⟩
 apply le_of_mul_le_mul_right _ (show 0< nC (cyc a) from Nat.card_pos)
 rw[Bh,Hq,ho,←psc];exact hl
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
lemma He.unique {x:Q} {K:AddSubgroup Q} (hs:He x K)
   {u v:Q} (hu:u∈K) (hv:v∈K)
   {i:ℤ} (e:u=i•x+v):u=v:=by
 have t:i•x∈K:=by rw[←add_sub_cancel_right (i•x) v,←e];exact K.sub_mem hu hv
 rw[e,hs.2 i t,za']
lemma Hv [Finite L] (h:Bf p L) (hs:Surjective f)
   (X:L) (hx:(p^2:ℕ)•f X≠0)
   {H:AddSubgroup L} (ht:nC H=p^3) (hm:He X H)
   {K:AddSubgroup Q} (hk:He (f X) K)
   {u v:Q} (hu:u∈K) (hv:v∈K) (hnu:p•u=0) (hnv:p•v=0)
   (hne:⁅u,v⁆≠0):
   (∀a∈H,(p^2:ℕ)•a=0)∧∃y∈H,∃t∈H,f ⁅y,t⁆≠0:=by
 have sur (a:Q):∃i:ℤ,∃y∈H,a=i•f X+f y:=by
   obtain⟨b,rfl⟩:=hs a
   obtain⟨i,y,hy,rfl⟩:=hm.1 b
   exact⟨i,y,hy,by rw[mA',mz']⟩
 obtain⟨i,y,hy,ey⟩:=sur u
 obtain⟨j,t,ht',et⟩:=sur v
 have e0 (a:L) (ha:a∈H):(p^2:ℕ)•a=0:=by
   by_contra hn
   have he:H=zmultiples a:=(eq_of_le_of_card_ge (zmultiples_le.mpr ha) (by
     rw[ht,Nat.card_zmultiples];exact Ha h.card hn)).symm
   obtain⟨b,eb⟩:=(show y∈zmultiples a from he▸hy)
   obtain⟨c,ec⟩:=(show t∈zmultiples a from he▸ht')
   change b•a=y at eb
   change c•a=t at ec
   obtain⟨d,w,hw,ew⟩:=hk.1 (f a)
   have eu:u=b•w:=hk.unique hu (K.zsmul_mem hw b) (i:=i+b*d) (by
     rw[ey,←eb,mz',ew,sa',as',ms0,add_assoc])
   have ev:v=c•w:=hk.unique hv (K.zsmul_mem hw c) (i:=j+c*d) (by
     rw[et,←ec,mz',ew,sa',as',ms0,add_assoc])
   exact hne (by rw[eu,ev,zsl,lzs,lie_self,sz0,sz0])
 have divp (a:Q) (b:L) (hb:b∈H) (hc:p•a=0)
     (k:ℤ) (e:a=k•f X+f b):(p:ℤ)∣k:=by
   have he:(p^2:ℕ)•a=0:=by rw[sq,ms0,hc,sz0]
   rw[e,sa',←mn',e0 b hb,m0',a0',sc'] at he
   rw[←addOrderOf_dvd_iff_zsmul_eq_zero] at he
   have hd:addOrderOf ((p^2:ℕ)•f X)∣nC Q:=adz'.mpr card_nsmul_eq_zero'
   have hcQ:=(h.image f hs).card
   obtain⟨n,_,hn⟩:=(Nat.dvd_prime_pow hp.out).mp (hd.trans hcQ)
   have hb:n≠0:=by
     intro h0
     have eq:=addOrderOf_nsmul_eq_zero ((p^2:ℕ)•f X)
     rw[hn,h0,p0',os1] at eq
     exact hx eq
   exact dvd_trans (Int.natCast_dvd_natCast.mpr (hn▸dvd_pow_self p hb)) he
 obtain⟨i',rfl⟩:=divp u y hy hnu i ey
 obtain⟨j',rfl⟩:=divp v t ht' hnv j et
 refine⟨e0,y,hy,t,ht',?_⟩
 have e1:⁅u,v⁆=⁅f y,v⁆:=by
   rw[ey,adl,zsl,mc' (p:ℤ),ms0,nzs,←lie_nsmul,hnv,lie_zero,sz0,za']
 have e2:p•⁅f y,f X⁆=0:=by
   have t:=ca' (fun w=>⁅w,f X⁆) hnu
   simp only[ey,nsmul_lie,adl,zsl,lie_self,sz0,za',zero_lie] at t
   exact t
 rw[e1,et,lad,lzs,mc' (p:ℤ) j',ms0,nzs,e2,sz0,za'] at hne
 rwa[f.map_lie]
variable [b:Be p] (w:Ho p f)
include w b
lemma Ho.lift (X:L) (hx:(p^2:ℕ)•f X≠0) (he:∀a:Q,(p^3:ℕ)•a=0):
   (∀x:L,(p^3:ℕ)•x=0)∧∃H:LieSubalgebra ℤ L,nC H=p^3∧
     He X H.toSubmodule.toAddSubgroup∧(∀a∈H,(p^2:ℕ)•a=0)∧
     ∃y∈H,∃t∈H,f ⁅y,t⁆≠0:=by
 have h:=w.root.small
 have:=h.finite
 have:=w.small.finite
 obtain⟨-,hc,hq⟩:=w.big le_rfl hx he
 have hl:ldeg p L< p^4:=w.lt.trans_le hq
 have hex:=By h (a:=3) hl
 have hn:(p^2:ℕ)•X≠0:=fun e=>hx (by rw[←mn',e,m0'])
 have hh:(p^2:ℕ)•X∉linvis L (p^3):=by
   intro hm
   have ht:(p^2:ℕ)•X∈lsoc p L:=⟨Hd h X,by rw[←ms0,←pow_succ',hex]⟩
   exact hl.not_ge (Hk h (n:=3) ⟨hm,ht⟩ hn)
 rw[Bg] at hh
 push Not at hh
 obtain⟨H,hi,hh⟩:=hh
 rw[BI] at hi
 obtain⟨hidx,hm⟩:=Hg (n:=2) (hex X) H.toSubmodule.toAddSubgroup hh hi
 have hcard:nC H=p^3:=by
   apply Nat.eq_of_mul_eq_mul_left (ppo hp.out.pos 3)
   conv_lhs=>rw[←hidx]
   exact (H.toSubmodule.toAddSubgroup.index_mul_card.trans w.root.1).trans (pad p 3 3)
 obtain⟨K,ik,hk⟩:=split he hx
 obtain⟨u,hu,v,hv,hne⟩:=w.noncomm le_rfl hx (he _) ik hk
 have ck:nC K≤ p^2:=by
   apply le_of_mul_le_mul_left _ (show 0< K.index from Nat.pos_of_ne_zero index_ne_zero_of_finite)
   rw[K.index_mul_card,hc,ik,←pad]
 have hu':=(Ht w.small ck hu hv hne).2
 have hv':=(Ht w.small ck hv hu (by rw[←lie_skew];exact nnz.mpr hne)).2
 refine⟨hex,H,hcard,hm,?_⟩
 exact Hv h w.surj X hx hcard hm hk hu hv
   (by rw[←hu',addOrderOf_nsmul_eq_zero]) (by rw[←hv',addOrderOf_nsmul_eq_zero]) hne
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
lemma killed {z:L} (hn:z≠0) (hpw:p•z=0):addOrderOf z=p:=by
 simpa using Hf (p:=p) (n:=0) (x:=z) (by simpa using hn) (by simpa using hpw)
lemma Hw {z:L} (hn:z≠0) (hpw:p•z=0) {i:ℤ} (e:i•z=0):(p:ℤ)∣i:=
 (killed hn hpw)▸addOrderOf_dvd_iff_zsmul_eq_zero.mpr e
lemma kill {z:L} (hpw:p•z=0) {i:ℤ} (e:(p:ℤ)∣i):i•z=0:=by
 obtain⟨j,rfl⟩:=e
 rw[mc',ms0,nzs,hpw,sz0]
lemma ht3 {X:L} (hx:(p^2:ℕ)•X≠0) (he:(p^3:ℕ)•X=0)
   {i:ℤ} (h:p•(i•X)=0):((p:ℤ)^2)∣i:=by
 apply Int.dvd_of_mul_dvd_mul_left (a:=p) (Int.natCast_ne_zero.mpr hp.out.ne_zero)
 rw[←pow_succ',←ipw,←Hf hx he,addOrderOf_dvd_iff_zsmul_eq_zero,ms0,nzs,h]
lemma Hx [Finite L] {u v:L} (hu:p•u=0) (hv:v≠0) (hm:v∈zmultiples u):
   zmultiples v=zmultiples u:=by
 have h:u≠0:=by rintro rfl;exact hv (by simpa using hm)
 have hv':p•v=0:=by
   obtain⟨i,hi⟩:=hm
   change i•u=v at hi
   rw[←hi,sc',hu,sz0]
 exact eq_of_le_of_card_ge (zmultiples_le.mpr hm) (by
   rw[Nat.card_zmultiples,Nat.card_zmultiples,killed h hu,killed hv hv'])
lemma Hy (h:Five L) (a z:L) (i:ℤ) (he:⁅z,a⁆=i•z)
   (hn:z≠0) (hpw:p•z=0):(p:ℤ)∣i:=by
 have t:=h z a a a a
 simp only[he,zsl,←ms0] at t
 have hh:=Hw hn hpw t
 have e:(p:ℤ)∣i^4:=by convert hh using 1;ring
 exact (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow e
lemma Hz [Finite L] (h:Five L) (H:LieSubalgebra ℤ L) (hc:nC H=p^3)
   {x y:L} (hx:x∈H) (hy:y∈H):p•⁅x,y⁆=0:=by
 have hh:Five H:=fun a b c d e=>se' (h a b c d e)
 have t:=Hc (n:=1) (p:=p) hh (hc▸pow_dvd_pow p (by decide:3≤2*(1+1)))
   ⟨x,hx⟩ ⟨y,hy⟩
 rw[p1'] at t
 exact ca' Subtype.val t
lemma HA [Finite L] (h:Five L) (H:LieSubalgebra ℤ L) (hc:nC H=p^3)
   {T Y B:L} (ht:T∈H) (hy:Y∈H) (hb:B∈H)
   (hne:⁅T,Y⁆≠0) (hcB:∀a:L,⁅B,a⁆=0) (hB:B≠0) (hpB:p•B=0):
   ∀v∈H,∃i j k:Fin p,v=(i.val:ℤ)•T+(j.val:ℤ)•Y+(k.val:ℤ)•B:=by
 let I:=Fin p×Fin p×Fin p
 let f:I→ H:=fun a=>⟨a.1.val•T+a.2.1.val•Y+a.2.2.val•B,
   H.add_mem (H.add_mem (H.nsmul_mem ht _) (H.nsmul_mem hy _)) (H.nsmul_mem hb _)⟩
 have l (a:I):⁅(f a).val,Y⁆=a.1.val•⁅T,Y⁆:=by
   simp only[f,adl,nsmul_lie,lie_self,hcB,sz0,a0']
 have r (a:I):⁅T,(f a).val⁆=a.2.1.val•⁅T,Y⁆:=by
   simp only[f,lad,lie_nsmul,lie_self,show ⁅T,B⁆=0 by rw[←lie_skew,hcB,ngz],
     sz0,za',a0']
 have hi:Injective f:=by
   intro a b he
   have e:=l a
   have d:=r a
   rw[he,l] at e
   rw[he,r] at d
   have hm:=(killed hne (Hz h H hc ht hy)).ge
   have ha:=cycles hm e.symm
   have hb:=cycles hm d.symm
   have t:=ca' Subtype.val he
   dsimp only[f] at t
   rw[ha,hb] at t
   exact pe' ha (pe' hb (cycles (killed hB hpB).ge (add_left_cancel t)))
 have hs:=((nbi f).mpr ⟨hi,by
   simp only[I,ncp,Nat.card_fin,hc];ring⟩).2
 intro v hv
 obtain⟨a,ha⟩:=hs ⟨v,hv⟩
 exact⟨a.1,a.2.1,a.2.2,by
   simp only[nzs];exact ca' Subtype.val ha.symm⟩
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
structure HC (p:ℕ) (X:L) (H:LieSubalgebra ℤ L) (B:L):Prop where
 small:Bf p L
 card:nC L=p^6
 hcard:nC H=p^3
 split:He X H.toSubmodule.toAddSubgroup
 top:(p^2:ℕ)•X≠0
 e:(p^3:ℕ)•X=0
 hB:B∈H
 b:B≠0
 pb:p•B=0
 cent:∀a:L,⁅B,a⁆=0
 nc:∃T∈H,∃Y∈H,⁅T,Y⁆≠0
lemma Ho.core [Be p] {f:L→ₗ⁅ℤ⁆ Q} (w:Ho p f)
   (he:∃a:Q,(p^2:ℕ)•a≠0):
   ∃(X:L) (H:LieSubalgebra ℤ L) (B:L),HC p X H B:=by
 obtain⟨n,x,hn,hx,hq⟩:=Hp w.small he
 have en:=(w.big hn hx hq).1
 subst n
 obtain⟨X,rfl⟩:=w.surj x
 obtain⟨hL,H,hcard,hs,_,T,hT,Y,hY,hnc⟩:=w.lift X hx hq
 obtain⟨z,hz,hk,hne⟩:=w.centralKernel
 obtain⟨i,B,hb,hi⟩:=hs.1 z
 have ht:(p^2:ℕ)•X≠0:=fun h=>hx (by rw[←mn',h,m0'])
 have h:p•(i•X)+p•B=0:=by rw[←sa',←hi];exact hz.2.2
 have hu:p•(i•X)=0:=by
   rw[←nzs,←ms0]
   apply hs.2
   rw[ms0,nzs,eq_neg_of_add_eq_zero_left h]
   exact H.neg_mem (H.nsmul_mem hb p)
 have hb0:B≠0:=by
   intro h0
   rw[hi,h0,a0',mz'] at hk
   rw[←addOrderOf_dvd_iff_zsmul_eq_zero,Hf hx (hq _),←Hf ht (hL _),
     addOrderOf_dvd_iff_zsmul_eq_zero] at hk
   exact hne (by rw[hi,h0,hk,a0'])
 refine⟨X,H,B,w.root.small,w.root.1,hcard,hs,ht,hL _,hb,hb0,?_,?_,T,hT,Y,hY,?_⟩
 · rwa[hu,za'] at h
 · intro a
   have:=w.root.small.finite
   obtain⟨j,rfl⟩:=ht3 ht (hL _) hu
   have hc:=hz.2.1 a
   rwa[hi,mc' ((p:ℤ)^2),ms0,←ipw,nzs,adl,zsl,
     Hd w.root.small,sz0,za'] at hc
 · exact fun h=>hnc (by rw[h,m0'])
namespace HC
variable [Finite L] {X B T Y:L} {H:LieSubalgebra ℤ L} (h:HC p X H B)
include h
lemma span (ht:T∈H) (hy:Y∈H) (hne:⁅T,Y⁆≠0):
   ∀a∈H,∃i j k:Fin p,a=(i.val:ℤ)•T+(j.val:ℤ)•Y+(k.val:ℤ)•B:=
 HA h.small.five H h.hcard ht hy h.hB hne h.cent h.b h.pb
lemma derived (ht:T∈H) (hy:Y∈H) (hne:⁅T,Y⁆≠0):zmultiples ⁅T,Y⁆=zmultiples B:=by
 have hpw:=Hz h.small.five H h.hcard ht hy
 obtain⟨i,j,k,he⟩:=h.span ht hy hne _ (H.lie_mem ht hy)
 have hi:=Hy h.small.five Y ⁅T,Y⁆ (i.val:ℤ) (by
   conv_lhs=>rw[he]
   rw[adl,adl,zsl,zsl,zsl,h.cent,lie_self,
     sz0,sz0,a0',a0']) hne hpw
 have hj:=Hy h.small.five T ⁅T,Y⁆ (-(j.val:ℤ)) (by
   conv_lhs=>rw[he]
   rw[adl,adl,zsl,zsl,zsl,h.cent,lie_self,
     sz0,sz0,za',a0',←lie_skew,smul_neg,neg_smul]) hne hpw
 apply Hx h.pb hne
 have z (a:Fin p) (ha:(p:ℤ)∣(a.val:ℤ)):(a.val:ℤ)=0:=by
   rw[Int.natCast_dvd_natCast] at ha
   exact_mod_cast (Nat.eq_zero_of_dvd_of_lt ha a.isLt)
 rw[he,z i hi,z j (dvd_neg.mp hj),zs0,zs0,za',za']
 exact⟨(k.val:ℤ),rfl⟩
lemma rad {a:L} (ha:a∈H) (hc:∀y∈H,⁅a,y⁆=0):a∈zmultiples B:=by
 obtain⟨T,ht,Y,hy,hne⟩:=h.nc
 have hq:=Hz h.small.five H h.hcard ht hy
 obtain⟨i,j,k,he⟩:=h.span ht hy hne a ha
 have f:=hc Y hy
 have g:=hc T ht
 simp only[he,adl,zsl,h.cent,lie_self,sz0,za',a0'] at f g
 rw[←lie_skew,smul_neg,neg_eq_zero] at g
 have z (a:Fin p) (ha:(a.val:ℤ)•⁅T,Y⁆=0):(a.val:ℤ)=0:=by
   have hd:=Int.natCast_dvd_natCast.mp (Hw hne hq ha)
   exact_mod_cast (Nat.eq_zero_of_dvd_of_lt hd a.isLt)
 rw[he,z i f,z j g,zs0,zs0,za',za']
 exact⟨(k.val:ℤ),rfl⟩
lemma powers {a:L} (ha:a∈H):p•a∈zmultiples B:=
 h.rad (H.nsmul_mem ha p) fun _ hb=>(nsmul_lie _ _ p).trans (Hz h.small.five H h.hcard ha hb)
lemma acts {a:L} (ha:a∈H) (x:L):p•⁅a,x⁆=0:=by
 obtain⟨i,hi⟩:=h.powers ha
 change i•B=p•a at hi
 rw[←nsmul_lie,←hi,zsl,h.cent,sz0]
end HC
end High
namespace High.HC
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] [Finite L]
 {X B T Y:L} {H:LieSubalgebra ℤ L} (h:HC p X H B)
include h
lemma zcent (a:L):⁅(p^2:ℕ)•X,a⁆=0:=Hd h.small X a
lemma torsion {a:L} (ha:p•a=0):
   ∃(j:ℤ) (b:L),b∈H∧p•b=0∧a=j•((p^2:ℕ)•X)+b:=by
 obtain⟨i,b,hb,rfl⟩:=h.split.1 a
 rw[sa'] at ha
 have ht:p•(i•X)=0:=by
   rw[←nzs,←ms0]
   apply h.split.2
   rw[ms0,nzs,eq_neg_of_add_eq_zero_left ha]
   exact H.neg_mem (H.nsmul_mem hb p)
 rw[ht,za'] at ha
 obtain⟨j,rfl⟩:=ht3 h.top h.e ht
 exact⟨j,b,hb,ha,by rw[mc' ((p:ℤ)^2),ms0,←ipw,nzs]⟩
lemma HB {a:L} (ha:a∈H) (hc:∀y∈H,⁅a,y⁆=0) (x:L):⁅a,x⁆=0:=by
 obtain⟨i,hi⟩:=h.rad ha hc
 change i•B=a at hi
 rw[←hi,zsl,h.cent,sz0]
lemma cpower {a:L} (ha:a∈H):p•⁅X,a⁆=0:=by
 rw[←lie_skew,smul_neg,h.acts ha,ngz]
lemma HD (ht:T∈H) (hy:Y∈H) (x:L):⁅⁅T,Y⁆,x⁆=0:=by
 by_cases hn:⁅T,Y⁆=0
 · rw[hn,zero_lie]
 have hm:=(h.derived ht hy hn).le (mem_zmultiples _)
 obtain⟨i,hi⟩:=hm
 change i•B=⁅T,Y⁆ at hi
 rw[←hi,zsl,h.cent,sz0]
lemma HE:∃Y∈H,p•Y=0∧∃T∈H,⁅T,Y⁆≠0:=by
 obtain⟨T,ht,Y,hy,hne⟩:=h.nc
 by_cases hn:p•T=0
 · exact⟨T,ht,hn,Y,hy,by rw[←lie_skew];exact nnz.mpr hne⟩
 obtain⟨k,hk⟩:=(Hx h.pb hn (h.powers ht)).ge (h.powers hy)
 change k•(p•T)=p•Y at hk
 refine⟨Y-k•T,H.sub_mem hy (H.smul_mem k ht),?_,T,ht,?_⟩
 · rw[smul_sub,sc',hk,ss']
 · rwa[lie_sub,lzs,lie_self,sz0,s0']
lemma axis:∃Y∈H,p•Y=0∧(∀a:L,⁅⁅X,Y⁆,a⁆=0)∧∃T∈H,⁅T,Y⁆≠0:=by
 by_contra! hno
 have step (a:L) (ha:a∈H) (hpw:p•a=0) (hn:∃t∈H,⁅t,a⁆≠0):
     ∃b∈H,p•b=0∧(∃t∈H,⁅t,b⁆≠0)∧⁅X,b⁆=⁅X,⁅X,a⁆⁆:=by
   obtain⟨i,b,hb,hp,e⟩:=h.torsion (h.cpower ha)
   have hc (u:L):⁅⁅X,a⁆,u⁆=⁅b,u⁆:=by rw[e,adl,zsl,h.zcent,sz0,za']
   refine⟨b,hb,hp,?_,by rw[←lie_skew X b,←lie_skew X ⁅X,a⁆,hc]⟩
   by_contra! he
   obtain⟨t,ht,hne⟩:=hn
   exact hne (hno a ha hpw (fun u=>(hc u).trans (h.HB hb
     (fun z hz=>by rw[←lie_skew,he z hz,ngz]) u)) t ht)
 obtain⟨a,ha,pa,na⟩:=h.HE
 obtain⟨b,hb,pb,nb,eb⟩:=step a ha pa na
 obtain⟨c,hc,pc,nc,ec⟩:=step b hb pb nb
 obtain⟨t,ht,hne⟩:=nc
 apply hne (hno c hc pc _ t ht)
 intro u
 rw[ec,eb,←lie_skew X ⁅X,⁅X,a⁆⁆,←lie_skew X ⁅X,a⁆,←lie_skew X a]
 simp only[neg_lie,h.small.five a X X X u,ngz]
end High.HC
namespace High
open AddSubgroup
structure HF (p:ℕ) {L:Type} [LieRing L] (X T Y:L) (s A C F:ℤ):Prop where
 card:nC L=p^6
 top:(p^2:ℕ)•X≠0
 px:(p^3:ℕ)•X=0
 pt:p•T=s•⁅T,Y⁆
 py:p•Y=0
 nw:⁅T,Y⁆≠0
 sep:(p^2:ℕ)•X∉zmultiples ⁅T,Y⁆
 cw:∀a:L,⁅⁅T,Y⁆,a⁆=0
 cz:∀a:L,⁅p•X,a⁆=0
 act:⁅X,T⁆=A•Y+C•((p^2:ℕ)•X)
 endact:⁅X,Y⁆=F•((p^2:ℕ)•X)
end High
namespace High.HC
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] [Finite L]
 {X B T Y:L} {H:LieSubalgebra ℤ L} (h:HC p X H B)
include h
lemma cx (x:L):⁅p•X,x⁆=0:=by
 obtain⟨i,b,hb,rfl⟩:=h.split.1 x
 rw[nsmul_lie,lad,lzs,lie_self,sz0,za',h.cpower hb]
lemma affine (ht:T∈H) (hy:Y∈H) (hne:⁅T,Y⁆≠0)
   (a:L) (ha:p•a=0) (he:⁅a,Y⁆=0):
   ∃i j k:ℤ,a=i•Y+j•((p^2:ℕ)•X)+k•⁅T,Y⁆:=by
 obtain⟨j,b,hb,_,rfl⟩:=h.torsion ha
 obtain⟨d,i,k,ek⟩:=h.span ht hy hne b hb
 rw[ek] at he
 simp only[adl,zsl,h.zcent,h.cent,lie_self,sz0,za',a0'] at he
 have hd:=Int.natCast_dvd_natCast.mp (Hw hne (Hz h.small.five H h.hcard ht hy) he)
 have hzero:=Nat.eq_zero_of_dvd_of_lt hd d.isLt
 obtain⟨l,hl⟩:=(h.derived ht hy hne).ge (mem_zmultiples _)
 change l•⁅T,Y⁆=B at hl
 exact⟨i.val,j,k.val*l,by rw[ek,hzero,Nat.cast_zero,zs0,za',ms0,hl];abel⟩
lemma raw:∃(x t y:L) (s A C F:ℤ),HF p x t y s A C F:=by
 obtain⟨Y,hy,py,cy,T,ht,hne⟩:=h.axis
 have hw:=h.derived ht hy hne
 obtain⟨s,hs⟩:=hw.ge (h.powers ht)
 change s•⁅T,Y⁆=p•T at hs
 have hxy:⁅⁅X,T⁆,Y⁆=0:=by
   rw[←sub_eq_iff_eq_add.mpr (leibniz_lie X T Y),←lie_skew X ⁅T,Y⁆,h.HD ht hy,
     ←lie_skew T ⁅X,Y⁆,cy,ngz,s0']
 obtain⟨A,C,j,hj⟩:=h.affine ht hy hne _ (h.cpower ht) hxy
 obtain⟨i,F,k,hk⟩:=h.affine ht hy hne _ (h.cpower hy) (cy Y)
 have iz:i•Y=0:=by
   have e:=cy T
   rw[hk,adl,adl,zsl,zsl,zsl,h.zcent,h.HD ht hy,
     ←lie_skew Y T,smul_neg,sz0,sz0,a0',a0',neg_eq_zero] at e
   exact kill py (Hw hne (Hz h.small.five H h.hcard ht hy) e)
 rw[iz,za'] at hk
 let x:=X+j•Y-k•T
 have e2:(p^2:ℕ)•x=(p^2:ℕ)•X:=by
   have hw0:=Hz h.small.five H h.hcard ht hy
   have ut:(p^2:ℕ)•T=0:=by rw[sq,ms0,←hs,sc',hw0,sz0]
   have uy:(p^2:ℕ)•Y=0:=by rw[sq,ms0,py,sz0]
   unfold x
   rw[smul_sub,sa',sc' _ j,sc' _ k,ut,uy,sz0,sz0,a0',s0']
 refine⟨x,T,Y,s,A,C,F,h.card,?_,?_,hs.symm,py,hne,?_,h.HD ht hy,?_,?_,?_⟩
 · rw[e2];exact h.top
 · rw[show 3=2+1 by rfl,pow_succ',ms0,e2,←ms0,←pow_succ'];exact h.e
 · rw[e2]
   intro hm
   apply h.top
   rw[←nzs]
   apply h.split.2
   rw[nzs]
   exact (zmultiples_le.mpr (show ⁅T,Y⁆∈H.toSubmodule.toAddSubgroup from H.lie_mem ht hy)) hm
 · intro a
   unfold x
   rw[smul_sub,sa',sub_lie,adl,h.cx,sc' _ j,sc' _ k,py,←hs,
     sz0,zero_lie,zsl,zsl,h.HD ht hy,sz0,sz0,s0',a0']
 · rw[e2]
   unfold x
   rw[sub_lie,adl,zsl,zsl,hj,lie_self,←lie_skew Y T,smul_neg,sz0];abel
 · rw[e2]
   unfold x
   rw[sub_lie,adl,zsl,zsl,hk,lie_self,sz0];abel
end High.HC
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
lemma HG {a b:ℤ} {z:L} (hz:p•z=0) (h:(a:Fp p)=(b:Fp p)):
   a•z=b•z:=by
 have hd:=(ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) p).mp (by rw[Int.cast_sub,h,ss'])
 obtain⟨k,hk⟩:=hd
 rw[←sez,←sub_smul,hk,mc',ms0,nzs,hz,sz0]
lemma HH {a:ℤ} {z:L} (hz:p•z=0) (hn:z≠0)
   (h:(a:Fp p)≠0):a•z≠0:=by
 let b:ℤ:=((a:Fp p)⁻¹).val
 have hb:b•(a•z)=z:=by
   rw[←ms0,HG (b:=1) hz,os1]
   simp[b,h]
 exact fun he=>hn (by rw[←hb,he,sz0])
namespace HF
variable {X T Y:L} {s A C F:ℤ} (h:HF p X T Y s A C F)
include h
lemma pz:p•((p^2:ℕ)•X)=0:=by rw[←ms0,←pow_succ'];exact h.px
lemma pw:p•⁅T,Y⁆=0:=by rw[←lie_nsmul,h.py,lie_zero]
lemma zc (v:L):⁅(p^2:ℕ)•X,v⁆=0:=by rw[sq,ms0,nsmul_lie,h.cz,sz0]
lemma yc:⁅Y,T⁆=-⁅T,Y⁆:=by rw[lie_skew]
set_option maxHeartbeats 700000 in
lemma changeBasis {s' A' C' F' u d t b g:ℤ}
   (hu:(u:Fp p)≠0) (hd:(d:Fp p)≠0) (hb:(b:Fp p)≠0)
   (hs:((s'*b:ℤ):Fp p)=(s:Fp p))
   (ha:((A'*b:ℤ):Fp p)=((u*d*A:ℤ):Fp p))
   (hc:((C'*u+A'*g:ℤ):Fp p)=((u*d*C+u*t*F:ℤ):Fp p))
   (hf:(F':Fp p)=((b*F:ℤ):Fp p)):
   HF p (u•X) (d•T+t•Y) (b•Y+g•((p^2:ℕ)•X)) s' A' C' F':=by
 let z:=(p^2:ℕ)•X
 have e (x:L):⁅x,z⁆=0:=by rw[←lie_skew,h.zc,ngz]
 have ew:⁅d•T+t•Y,b•Y+g•z⁆=(d*b)•⁅T,Y⁆:=by
   rw[lad,lzs,lzs,e,sz0,a0',adl,zsl,zsl,lie_self,
     sz0,a0',sc',ms0]
 have ez:(p^2:ℕ)•(u•X)=u•z:=sc' _ _ _
 refine⟨h.card,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw[ez];exact HH h.pz h.top hu
 · rw[sc',h.px,sz0]
 · rw[ew,sa',sc' p d,sc' p t,h.pt,h.py,sz0,a0',
     ←HG h.pw hs]
   module
 · rw[sa',sc' p b,sc' p g,h.py,h.pz,sz0,sz0,a0']
 · rw[ew];exact HH h.pw h.nw (by rw[Int.cast_mul];exact mn0 hd hb)
 · rw[ew,ez]
   rintro⟨i,hi⟩
   let a:ℤ:=((u:Fp p)⁻¹).val
   have hv:a•(u•z)=z:=by
     rw[←ms0,HG (b:=1) h.pz,os1]
     simp[a,hu]
   apply h.sep
   refine⟨a*(i*(d*b)),?_⟩
   change i•(d*b)•⁅T,Y⁆=u•z at hi
   change (a*(i*(d*b)))•⁅T,Y⁆=z
   rw[ms0,ms0 i,hi,hv]
 · intro v;rw[ew,zsl,h.cw,sz0]
 · intro v;rw[sc' p u,zsl,h.cz,sz0]
 · rw[ez,zsl,lad,lzs,lzs,h.act,h.endact]
   have ha':=HG h.py ha
   have hc':=HG h.pz hc
   calc
     _=(u*d*A)•Y+(u*d*C+u*t*F)•z:=by unfold z;module
     _=_:=by rw[←ha',←hc'];module
 · rw[ez,zsl,lad,lzs,lzs,h.endact,e,sz0,a0',sc' F' u,HG h.pz hf]
   module
end HF
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
abbrev Idx (p:ℕ):=(Bool×Bool)⊕ Option (Bool×Fp p)
lemma HI:nC (Idx p)=2*p+5:=by
 rw[ncf]
 simp[Idx,Fintype.card_option,ZMod.card]
 <;>omega
def bit (x:Bool):ℤ:=if x then 1 else 0
def s:Idx p→ℤ
 | .inl _=>0
 | .inr _=>1
def A:Idx p→ℤ
 | .inl (a,_) | .inr (some (a,_))=>bit a
 | .inr none=>0
def C:Idx p→ℤ
 | .inr none=>1
 | _=>0
def F:Idx p→ℤ
 | .inl (_,f)=>bit f
 | .inr (some (_,f))=>f.val
 | .inr none=>0
def Normal (p:ℕ) (L:Type) [LieRing L]:=
 ∃(i:Idx p) (x t y:L),HF p x t y (s i) (A i) (C i) (F i)
namespace HF
variable {X T Y:L} {a c f σ:ℤ} (h:HF p X T Y σ a c f)
include h
lemma reducing (i:Idx p) (u d t b g:Fp p)
   (hu:u≠0) (hd:d≠0) (hb:b≠0)
   (hs:(s i:Fp p)*b=σ) (ha:(A i:Fp p)*b=u*d*a)
   (hc:(C i:Fp p)*u+(A i:Fp p)*g=u*d*c+u*t*f)
   (hf:(F i:Fp p)=b*f):Normal p L:=by
 refine⟨i,_,_,_,h.changeBasis (u:=u.val) (d:=d.val) (t:=t.val) (b:=b.val) (g:=g.val)
   ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
 all_goals simp only[Int.cast_mul,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
 all_goals assumption
lemma s1 (hs:(σ:Fp p)≠0):Normal p L:=by
 by_cases ha:(a:Fp p)=0
 · by_cases hf:(f:Fp p)=0
   · by_cases hc:(c:Fp p)=0
     · apply h.reducing (.inr (some (false,0))) 1 1 0 σ 0
       all_goals simp[s,A,C,F,bit,hs,ha,hf,hc]
     · apply h.reducing (.inr none) 1 (c:Fp p)⁻¹ 0 σ 0
       all_goals simp[s,A,C,F,hs,ha,hf,hc]
   · apply h.reducing (.inr (some (false,σ*f))) 1 1 (-c/f) σ 0
     all_goals simp[s,A,C,F,bit,hs,ha,hf]
 · apply h.reducing (.inr (some (true,σ*f))) (σ/a) 1 0 σ ((σ/a:Fp p)*c)
   all_goals simp[s,A,C,F,bit,hs,ha,div_ne_zero]
lemma swap (hs:(σ:Fp p)=0) (ha:(a:Fp p)=0):HF p X Y T 0 0 f c:=by
 refine⟨h.card,h.top,h.px,?_,?_,?_,?_,?_,h.cz,?_,?_⟩
 · rw[h.py,zs0]
 · rw[h.pt,HG (b:=0) h.pw (by simpa using hs),zs0]
 · rw[h.yc];exact nnz.mpr h.nw
 · rw[h.yc,zmultiples_neg];exact h.sep
 · intro z;rw[h.yc,neg_lie,h.cw,ngz]
 · rw[h.endact,zs0,za']
 · rw[h.act,HG (b:=0) h.py (by simpa using ha),zs0,za']
lemma s0f (hs:(σ:Fp p)=0) (hf:(f:Fp p)≠0):Normal p L:=by
 by_cases ha:(a:Fp p)=0
 · apply h.reducing (.inl (false,true)) 1 1 (-c/f) (f:Fp p)⁻¹ 0
   all_goals simp[s,A,C,F,bit,hs,ha,hf]
 · let u:Fp p:=(f:Fp p)⁻¹/a
   apply h.reducing (.inl (true,true)) u 1 0 (f:Fp p)⁻¹ (u*c)
   all_goals simp[s,A,C,F,bit,hs,ha,hf,u,div_ne_zero]
lemma normalize:Normal p L:=by
 by_cases hs:(σ:Fp p)=0
 · by_cases hf:(f:Fp p)=0
   · by_cases ha:(a:Fp p)=0
     · by_cases hc:(c:Fp p)=0
       · apply h.reducing (.inl (false,false)) 1 1 0 1 0
         all_goals simp[s,A,C,F,bit,hs,ha,hf,hc]
       · exact (h.swap hs ha).s0f (by simp) hc
     · apply h.reducing (.inl (true,false)) (a:Fp p)⁻¹ 1 0 1 ((a:Fp p)⁻¹*c)
       all_goals simp[s,A,C,F,bit,hs,ha,hf]
   · exact h.s0f hs hf
 · exact h.s1 hs
end HF
end High
namespace High
namespace Model
abbrev V:=ℤ×ℤ×ℤ×ℤ
def rel (p:ℕ) (σ:ℤ):V→+V:=AddMonoidHom.mk'
 (fun a=>((p:ℤ)^3*a.1,p*a.2.1,p*a.2.2.1,p*a.2.2.2-σ*a.2.1)) (by
   rintro⟨a,b,c,d⟩ ⟨e,f,g,h⟩
   simp only[Prod.mk_add_mk,Prod.mk.injEq]
   refine⟨by ring,by ring,by ring,by ring⟩)
def M {p:ℕ} (i:Idx p):=V ⧸ (rel p (s i)).range
variable {p:ℕ} (i:Idx p)
instance:AddCommGroup (M i):=inferInstanceAs (AddCommGroup (V ⧸ (rel p (s i)).range))
def q:V→+M i:=QuotientAddGroup.mk' _
def mk (a b c d:ℤ):=q i (a,b,c,d)
lemma cover (x:M i):∃a b c d:ℤ,x=mk i a b c d:=by
 obtain⟨⟨a,b,c,d⟩,h⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range x
 exact⟨a,b,c,d,h.symm⟩
lemma add (a b c d x y z w:ℤ):mk i a b c d+mk i x y z w=mk i (a+x) (b+y) (c+z) (d+w):=
 (mA' (q i) _ _).symm
lemma sub (a b c d x y z w:ℤ):mk i a b c d-mk i x y z w=mk i (a-x) (b-y) (c-z) (d-w):=
 (mS' (q i) _ _).symm
lemma scale (n a b c d:ℤ):n•mk i a b c d=mk i (n*a) (n*b) (n*c) (n*d):=by
 unfold mk
 rw[←mz']
 simp only[Prod.smul_mk,zsmul_eq_mul,Int.cast_id]
lemma zero:mk i 0 0 0 0=0:=m0' (q i)
lemma kernel (a b c d:ℤ):mk i a b c d=0↔
   ∃e f g h:ℤ,a=(p:ℤ)^3*e∧b=p*f∧c=p*g∧d=p*h-s i*f:=by
 change (↑((a,b,c,d):V):V ⧸ (rel p (s i)).range)=0↔_
 rw[qez]
 constructor
 · rintro⟨⟨e,f,g,h⟩,he⟩
   exact⟨e,f,g,h,Prod.mk.inj he.symm |>.1,(Prod.mk.inj (Prod.mk.inj he.symm).2).1,
     Prod.mk.inj (Prod.mk.inj (Prod.mk.inj he.symm).2).2⟩
 · rintro⟨e,f,g,h,rfl,rfl,rfl,rfl⟩;exact⟨(e,f,g,h),rfl⟩
variable [hp:PP p]
def digits (v:Fin (p^3)×Fin p×Fin p×Fin p):M i:=mk i v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val
lemma HJ {n:ℕ} {x y:Fin n} (d:(n:ℤ)∣(x.val:ℤ)-y.val):x=y:=by
 have t:=Int.modEq_iff_dvd.mpr d
 change (y.val:ℤ) % n=(x.val:ℤ) % n at t
 rw[Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at t
 exact Fin.ext (by omega)
lemma bij:Bijective (digits i):=by
 constructor
 · rintro⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ he
   change mk i a.val b.val c.val d.val=mk i a'.val b'.val c'.val d'.val at he
   rw[←sez,sub,kernel] at he
   obtain⟨x,y,z,t,hx,hy,hz,ht⟩:=he
   have hb:=HJ (x:=b) (y:=b') ⟨y,hy⟩
   have hp':(p:ℤ)≠0:=Int.natCast_ne_zero.mpr hp.out.ne_zero
   rw[hb,ss',eq_comm,me0,or_iff_right hp'] at hy
   rw[hy,mu0,s0'] at ht
   exact pe' (HJ ⟨x,by rw[ipw];exact hx⟩)
     (pe' hb (pe' (HJ ⟨z,hz⟩) (HJ ⟨t,ht⟩)))
 · intro v
   obtain⟨a,b,c,d,rfl⟩:=cover i v
   have red (n:ℕ) [NeZero n] (x:ℤ):∃k:Fin n,x-k.val=(n:ℤ)*(x/n):=by
     have hn:=Int.natCast_pos.mpr (NeZero.pos n)
     have l:=Int.emod_nonneg x hn.ne'
     have u:=Int.emod_lt_of_pos x hn
     refine⟨⟨(x%n).toNat,by omega⟩,?_⟩
     dsimp only
     have:=Int.emod_add_mul_ediv x n
     omega
   obtain⟨a',ha⟩:=red (p^3) a
   obtain⟨b',hb⟩:=red p b
   obtain⟨c',hc⟩:=red p c
   obtain⟨d',hd⟩:=red p (d+s i*(b/p))
   refine⟨(a',b',c',d'),?_⟩
   change mk i a'.val b'.val c'.val d'.val=_
   rw[eq_comm,←sez,sub,kernel]
   rw[ipw] at ha
   exact⟨_,_,_,(d+s i*(b/p))/p,ha,hb,hc,by linear_combination hd⟩
instance:Finite (M i):=Finite.of_surjective _ (bij i).2
lemma card:nC (M i)=p^6:=by
 rw[←ncr (Equiv.ofBijective _ (bij i))]
 simp only[ncp,Nat.card_fin]
 ring
end Model
end High
namespace High.Model
variable {p:ℕ} (i:Idx p)
def X:=mk i 1 0 0 0
def T:=mk i 0 1 0 0
def Y:=mk i 0 0 1 0
def W:=mk i 0 0 0 1
def Z:=mk i ((p:ℤ)^2) 0 0 0
def U:=A i•Y i+C i•Z i
def D:=F i•Z i
lemma expand (a b c d:ℤ):mk i a b c d=a•X i+b•T i+c•Y i+d•W i:=by
 simp only[X,T,Y,W,scale,add,mo1,mu0,a0',za']
lemma zx:((p:ℤ)^2)•X i=Z i:=by simp only[X,Z,scale,mo1,mu0]
lemma px:((p:ℤ)^3)•X i=0:=by
 rw[X,scale,kernel]
 exact⟨1,0,0,0,by simp⟩
lemma pt:(p:ℤ)•T i=s i•W i:=by
 rw[T,W,scale,scale,←sez,sub,kernel]
 exact⟨0,1,0,0,by simp⟩
lemma py:(p:ℤ)•Y i=0:=by
 rw[Y,scale,kernel]
 exact⟨0,0,1,0,by simp⟩
lemma pw:(p:ℤ)•W i=0:=by
 rw[W,scale,kernel]
 exact⟨0,0,0,1,by simp⟩
lemma pz:(p:ℤ)•Z i=0:=by rw[←zx,←ms0,←pow_succ',px]
lemma pu:(p:ℤ)•U i=0:=by rw[U,sa',sc' _ (A i),sc' _ (C i),py,pz];simp
lemma pd:(p:ℤ)•D i=0:=by rw[D,sc',pz,sz0]
def B (a b:V):M i:=
 (a.1*b.2.1-b.1*a.2.1)•U i+(a.1*b.2.2.1-b.1*a.2.2.1)•D i+
   (a.2.1*b.2.2.1-b.2.1*a.2.2.1)•W i
lemma flip (a b:V):B i a b=-B i b a:=by unfold B;module
def bil:V→+V→+M i:=AddMonoidHom.mk' (fun a=>
 AddMonoidHom.mk' (B i a) (by
   intro b c
   simp only[B,Prod.fst_add,Prod.snd_add]
   module)) (by
     intro a b
     ext c
     change B i (a+b) c=B i a c+B i b c
     simp only[B,Prod.fst_add,Prod.snd_add];module)
lemma vanish {a:V} (ha:a∈(rel p (s i)).range) (b:V):B i a b=0:=by
 obtain⟨⟨x,y,z,w⟩,rfl⟩:=ha
 change B i ((p:ℤ)^3*x,p*y,p*z,p*w-s i*y) b=0
 calc
   _=((p:ℤ)^2*x*b.2.1-b.1*y)•((p:ℤ)•U i)+
       ((p:ℤ)^2*x*b.2.2.1-b.1*z)•((p:ℤ)•D i)+
       (y*b.2.2.1-b.2.1*z)•((p:ℤ)•W i):=by unfold B;module
   _=_:=by rw[pu,pd,pw];simp
def bracket:M i→+M i→+M i:=
 let f:V→+M i→+M i:=AddMonoidHom.mk' (fun a=>
   QuotientAddGroup.lift (rel p (s i)).range (bil i a) (by
     intro b hb
     change B i a b=0
     rw[flip,vanish i hb,ngz])) (by
       intro a b
       apply AddMonoidHom.ext
       intro x
       obtain⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range x
       exact DFunLike.congr_fun (mA' (bil i) a b) v)
 QuotientAddGroup.lift (rel p (s i)).range f (by
   intro a ha
   apply AddMonoidHom.ext
   intro x
   obtain⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range x
   exact vanish i ha v)
lemma bmk (a b c d e f g h:ℤ):
   bracket i (mk i a b c d) (mk i e f g h)=
     (a*f-e*b)•U i+(a*g-e*c)•D i+(b*g-f*c)•W i:=rfl
lemma bW (v:M i):bracket i v (W i)=0:=by
 obtain⟨a,b,c,d,rfl⟩:=cover i v
 rw[W,bmk];simp
lemma bZ (v:M i):bracket i v (Z i)=0:=by
 obtain⟨a,b,c,d,rfl⟩:=cover i v
 rw[Z,bmk]
 calc
   _=(-(p:ℤ)*b)•((p:ℤ)•U i)+(-(p:ℤ)*c)•((p:ℤ)•D i):=by module
   _=_:=by rw[pu,pd];simp
lemma triple (x y z:V):bracket i (q i x) (bracket i (q i y) (q i z))=
   (y.1*z.2.1-z.1*y.2.1)•(A i•(x.1•D i+x.2.1•W i)):=by
 change bracket i (q i x) (B i y z)=_
 have d:bracket i (q i x) (Y i)=x.1•D i+x.2.1•W i:=by
   change B i x (0,0,1,0)=_
   simp[B]
 rw[B,mA',mA',mz',mz',mz',bW,D,mz',bZ,U,mA',
   mz',mz',bZ,d]
 simp[D]
lemma skew (x y:M i):bracket i x y=-bracket i y x:=by
 obtain⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range x
 obtain⟨b,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range y
 exact flip i a b
instance:LieRing (M i) where
 bracket x y:=bracket i x y
 add_lie x y z:=DFunLike.congr_fun (mA' (bracket i) x y) z
 lie_add x y z:=mA' (bracket i x) y z
 lie_self x:=by
   obtain⟨a,b,c,d,rfl⟩:=cover i x
   change bracket i _ _=_
   rw[bmk];simp
 leibniz_lie x y z:=by
   obtain⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range x
   obtain⟨b,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range y
   obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (rel p (s i)).range z
   change bracket i (q i a) (bracket i (q i b) (q i c))=
     bracket i (bracket i (q i a) (q i b)) (q i c)+bracket i (q i b) (bracket i (q i a) (q i c))
   rw[skew i (bracket _ _ _),triple,triple,triple]
   module
end High.Model
namespace High.Model
open AddSubgroup
variable {p:ℕ} (i:Idx p)
lemma lie (a b c d e f g h:ℤ):
   ⁅mk i a b c d,mk i e f g h⁆=
   (a*f-e*b)•U i+(a*g-e*c)•D i+(b*g-f*c)•W i:=rfl
lemma ty:⁅T i,Y i⁆=W i:=by rw[T,Y,lie];simp
lemma cw (x:M i):⁅W i,x⁆=0:=by rw[←lie_skew];exact neg_eq_zero.mpr (bW i x)
lemma cz (x:M i):⁅Z i,x⁆=0:=by rw[←lie_skew];exact neg_eq_zero.mpr (bZ i x)
lemma ct (x:M i):⁅(p:ℤ)•X i,x⁆=0:=by
 obtain⟨a,b,c,d,rfl⟩:=cover i x
 rw[zsl,X,lie,sa',sa',sc' (p:ℤ),pu,sc' (p:ℤ),pd,sc' (p:ℤ),pw]
 simp
lemma nil (x y z v w:M i):⁅⁅⁅⁅x,y⁆,z⁆,v⁆,w⁆=0:=by
 obtain⟨a,b,c,d,rfl⟩:=cover i x
 obtain⟨e,f,g,h,rfl⟩:=cover i y
 obtain⟨j,k,l,m,rfl⟩:=cover i z
 simp only[lie,U,D,Y,adl,zsl,cw,cz,sz0,zero_lie,a0',
   mu0,zm0,s0',ss',zs0,za']
variable [hp:PP p]
lemma zsep:Z i∉zmultiples (W i):=by
 rintro⟨a,ha⟩
 change a•W i=Z i at ha
 rw[W,scale,eq_comm,Z,←sez,sub,kernel] at ha
 obtain⟨b,c,d,e,hb,-⟩:=ha
 have h:p^3∣p^2:=by
   apply Int.natCast_dvd_natCast.mp
   rw[ipw,ipw]
   exact⟨b,by simpa using hb⟩
 exact (npt hp.out.one_lt (by decide:2<3)).not_ge
   (Nat.le_of_dvd (ppo hp.out.pos _) h)
lemma nw:W i≠0:=by
 intro e
 rw[W,kernel] at e
 obtain⟨a,b,c,d,_,hb,_,hd⟩:=e
 have h:=Int.natCast_ne_zero.mpr hp.out.ne_zero
 rw[eq_comm,me0,or_iff_right h] at hb
 rw[hb,mu0,s0'] at hd
 have t:p∣1:=Int.natCast_dvd_natCast.mp ⟨d,by simpa using hd⟩
 exact hp.out.not_dvd_one t
lemma frame:HF p (X i) (T i) (Y i) (s i) (A i) (C i) (F i):=by
 have ht:Z i≠0:=fun e=>zsep i (e.symm▸zero_mem _)
 constructor
 · exact card i
 · rwa[←nzs,ipw,zx]
 · rw[←nzs,ipw,px]
 · rw[←nzs,pt,ty]
 · rw[←nzs,py]
 · rw[ty];exact nw i
 · rw[ty,←nzs,ipw,zx];exact zsep i
 · rw[ty];exact cw i
 · rw[←nzs];exact ct i
 · rw[←nzs,ipw,zx,X,T,lie];simp[U]
 · rw[←nzs,ipw,zx,X,Y,lie];simp[D]
end High.Model
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {x t y:L}
namespace HF
variable {σ a c f:ℤ} (h:HF p x t y σ a c f)
include h
lemma p2t:(p^2:ℕ)•t=0:=by rw[sq,ms0,h.pt,sc',h.pw,sz0]
lemma p2y:(p^2:ℕ)•y=0:=by rw[sq,ms0,h.py,sz0]
lemma p2w:(p^2:ℕ)•⁅t,y⁆=0:=by rw[sq,ms0,h.pw,sz0]
lemma zzero {i j:ℤ} (he:i•((p^2:ℕ)•x)+j•⁅t,y⁆=0):
   (p:ℤ)∣i∧(p:ℤ)∣j:=by
 have u:(p:ℤ)∣i:=by
   by_contra hn
   have hi:=mt (ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp hn
   let b:ℤ:=((i:Fp p)⁻¹).val
   have hb:b•i•((p^2:ℕ)•x)=(p^2:ℕ)•x:=by
     rw[←ms0,HG (b:=1) h.pz,os1]
     simp[b,hi]
   apply h.sep
   rw[←hb,eq_neg_of_add_eq_zero_left he,smul_neg,←ms0]
   exact (zmultiples _).neg_mem ⟨b*j,rfl⟩
 rw[kill h.pz u,za'] at he
 exact⟨u,Hw h.nw h.pw he⟩
lemma test {i j k l:ℤ} (e:i•x+j•t+k•y+l•⁅t,y⁆=0):
   ∃u v w r:ℤ,i=(p:ℤ)^3*u∧j=p*v∧k=p*w∧l=p*r-σ*v:=by
 have g:=ca' (fun v:L=>(p^2:ℕ)•v) e
 simp only[sa',sc' (p^2:ℕ) i,sc' (p^2:ℕ) j,sc' (p^2:ℕ) k,
   sc' (p^2:ℕ) l,h.p2t,h.p2y,h.p2w,sz0,a0'] at g
 have d:=Hw h.top h.pz g
 have ht:=ca' (fun v:L=>⁅v,t⁆) e
 have hy:=ca' (fun v:L=>⁅v,y⁆) e
 have pa:p•⁅x,t⁆=0:=by rw[←nsmul_lie,h.cz]
 have pb:p•⁅x,y⁆=0:=by rw[←nsmul_lie,h.cz]
 simp only[adl,zsl,h.cw,lie_self,h.yc,kill pa d,kill pb d,smul_neg,neg_eq_zero,
   zero_lie,sz0,za',a0'] at ht hy
 obtain⟨v,rfl⟩:=Hw h.nw h.pw hy
 obtain⟨w,rfl⟩:=Hw h.nw h.pw ht
 rw[mc' (p:ℤ) v,mc' (p:ℤ) w,ms0,ms0 (w:ℤ),nzs,nzs,
   h.py,h.pt,sz0,a0',←ms0,add_assoc,←as'] at e
 have hu:=ht3 h.top h.px (i:=i) (by
   rw[eq_neg_of_add_eq_zero_left e,smul_neg,sc',h.pw,sz0,ngz])
 obtain⟨u,rfl⟩:=hu
 rw[mc' ((p:ℤ)^2),ms0,←ipw,nzs] at e
 obtain⟨⟨d,hd⟩,⟨b,hb⟩⟩:=h.zzero e
 exact⟨d,v,w,b,by rw[hd];ring,rfl,rfl,by linear_combination hb⟩
lemma eval (i j k l m n o q:ℤ):
   ⁅i•x+j•t+k•y+l•⁅t,y⁆,m•x+n•t+o•y+q•⁅t,y⁆⁆=
     (i*n-m*j)•(a•y+c•((p^2:ℕ)•x))+(i*o-m*k)•(f•((p^2:ℕ)•x))+
       (j*o-n*k)•⁅t,y⁆:=by
 have z (v:L):⁅v,⁅t,y⁆⁆=0:=by rw[←lie_skew,h.cw,ngz]
 simp only[adl,lad,zsl,lzs,h.cw,z,lie_self,h.yc,
   show ⁅t,x⁆=-⁅x,t⁆ by rw[lie_skew],show ⁅y,x⁆=-⁅x,y⁆ by rw[lie_skew],h.act,h.endact,sz0]
 module
end HF
end High
namespace High.Model
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
 {x t y:L} (i:Idx p) (h:HF p x t y (s i) (A i) (C i) (F i))
def image (h:HF p x t y (s i) (A i) (C i) (F i)):M i→+L:=by
 let f:V→+L:=AddMonoidHom.mk' (fun v=>
   v.1•x+v.2.1•t+v.2.2.1•y+v.2.2.2•⁅t,y⁆) (by
     intro a b;simp only[Prod.fst_add,Prod.snd_add,as'];abel)
 refine QuotientAddGroup.lift (rel p (s i)).range f ?_
 rintro _ ⟨⟨a,b,c,d⟩,rfl⟩
 change ((p:ℤ)^3*a)•x+((p:ℤ)*b)•t+((p:ℤ)*c)•y+
   ((p:ℤ)*d-s i*b)•⁅t,y⁆=0
 rw[mc' _ a,mc' _ b,mc' _ c,mc' _ d,mc' (s i) b,
   sub_smul,ms0,ms0 b,ms0 c,ms0 d,ms0 b,←ipw]
 simp only[nzs,h.px,h.pt,h.py,h.pw,sz0];abel
lemma HK (a b c d:ℤ):image i h (mk i a b c d)=a•x+b•t+c•y+d•⁅t,y⁆:=rfl
def morph (h:HF p x t y (s i) (A i) (C i) (F i)):M i→ₗ⁅ℤ⁆ L:=
 ⟨(image i h).toIntLinearMap,fun {a b}=>by
   change image i h ⁅a,b⁆=⁅image i h a,image i h b⁆
   obtain⟨v,w,u,j,rfl⟩:=cover i a
   obtain⟨v',w',u',j',rfl⟩:=cover i b
   rw[lie,HK,HK,h.eval]
   simp only[U,D,W,Z,Y,mA',mz',HK,zs0,os1,za',a0',
     ←ipw,nzs]⟩
def equiv (h:HF p x t y (s i) (A i) (C i) (F i)):M i≃ₗ⁅ℤ⁆ L:=by
 have:=Nat.finite_of_card_ne_zero (α:=L) (by rw[h.card];exact pow_ne_zero _ hp.out.ne_zero)
 refine LieEquiv.ofBijective (morph i h) ((nbi _).mpr
   ⟨?_,(card i).trans h.card.symm⟩)
 intro a b e
 rw[←sez]
 rw[←sez,←mS'] at e
 change image i h (a-b)=0 at e
 obtain⟨v,w,u,j,eq⟩:=cover i (a-b)
 rw[eq,HK] at e
 rw[eq,kernel]
 exact h.test e
end High.Model
namespace High
variable {p:ℕ} [hp:PP p]
lemma HL (i i':Idx p) (a e f h j:Fp p)
   (ha:a≠0) (hd:e*j-h*f≠0)
   (s1:e*s i=(e*j-h*f)*s i') (s2:h*s i=0)
   (a1:a*e*A i=j*A i') (a2:a*h*A i=0) (a3:h*A i'=0)
   (ac:A i'=0→ e*C i+f*F i=C i')
   (ff:h*C i+j*F i=F i'):i=i':=by
 have dimp:(e≠0∨h≠0)∧(f≠0∨j≠0):=by
   constructor<;>by_contra! hh<;>simp[hh.1,hh.2] at hd
 have sg:(s i:Fp p)=0↔(s i':Fp p)=0:=by
   constructor
   · intro l;rw[l,mu0,eq_comm] at s1
     exact (me0.mp s1).resolve_left hd
   · intro l;rw[l,mu0] at s1
     by_contra hx
     exact dimp.1.elim (fun he=>mn0 he hx s1) (fun hh=>mn0 hh hx s2)
 have ag:(A i':Fp p)=0→(A i:Fp p)=0:=by
   intro l
   rw[l,mu0] at a1
   by_contra hn
   exact dimp.1.elim (fun he=>mn0 (mn0 ha he) hn a1)
     (fun hh=>mn0 (mn0 ha hh) hn a2)
 have ae:(A i':Fp p)=0↔(A i:Fp p)=0:=by
   refine⟨ag,fun l=>?_⟩
   by_contra hn
   rw[l,mu0,eq_comm] at a1
   have hj:=(me0.mp a1).resolve_right hn
   have hh:=(me0.mp a3).resolve_right hn
   exact hd (by rw[hj,hh,mu0,zm0,s0'])
 have unit (hs:(s i:Fp p)=1) (hs':(s i':Fp p)=1):
     h=0∧e≠0∧j=1:=by
   rw[hs,mo1] at s2
   rw[hs,hs',mo1,mo1,s2,zm0,s0'] at s1
   have he:=dimp.1.resolve_right (not_not.mpr s2)
   exact⟨s2,he,mul_left_cancel₀ he (s1.symm.trans (mo1 e).symm)⟩
 have fz (hc:(C i:Fp p)=0) (hc':(C i':Fp p)=0)
     (hf:(F i':Fp p)=0):(F i:Fp p)=0:=by
   rw[hc,mu0,za',hf] at ff
   by_contra hn
   have hj:=(me0.mp ff).resolve_right hn
   rw[hj,zm0] at a1
   have hA:(A i:Fp p)=0:=by
     by_contra hne
     exact dimp.1.elim (fun he=>mn0 (mn0 ha he) hne a1)
       (fun hh=>mn0 (mn0 ha hh) hne a2)
   have a0:=ae.mpr hA
   have t:=ac (by
     cases i' with
     | inl a=>cases a with
       | mk a b=>cases a<;>simp[A,bit] at a0 ⊢
     | inr o=>cases o with
       | none=>rfl
       | some a=>cases a with
         | mk a b=>cases a<;>simp[A,bit] at a0 ⊢)
   rw[hc,hc',mu0,za'] at t
   exact (dimp.2.resolve_right (not_not.mpr hj)) ((me0.mp t).resolve_right hn)
 rcases i with⟨a,b⟩|(_|⟨a,b⟩)<;>rcases i' with⟨c,d⟩|(_|⟨c,d⟩)<;>
   simp only[s,Int.cast_zero,Int.cast_one] at sg<;>try simp at sg
 · cases a<;>cases c<;>cases b<;>cases d<;>
     simp[A,C,F,bit] at ae ff fz ⊢
 · rfl
 · obtain⟨rfl,he,rfl⟩:=unit (by simp[s]) (by simp[s])
   cases c<;>simp[A,C,F,bit,he] at ae ff ac ⊢
 · obtain⟨rfl,he,rfl⟩:=unit (by simp[s]) (by simp[s])
   cases a<;>simp[A,C,F,bit,he] at ae ff ac ⊢
   simp[ff] at ac
 · obtain⟨rfl,he,rfl⟩:=unit (by simp[s]) (by simp[s])
   cases a<;>cases c<;>simp[A,C,F,bit] at ae ff ⊢<;>exact ff
end High
namespace High.Model
open AddSubgroup
variable {p:ℕ} [hp:PP p] (i:Idx p)
lemma pSquare (a b c d:ℤ):(p^2:ℕ)•mk i a b c d=a•Z i:=by
 rw[expand,sa',sa',sa',sc' (p^2:ℕ) a,sc' (p^2:ℕ) b,
   sc' (p^2:ℕ) c,sc' (p^2:ℕ) d,(frame i).p2t,(frame i).p2y]
 have e:(p^2:ℕ)•W i=0:=by rw[sq,ms0,show p•W i=0 by rw[←nzs,pw],sz0]
 rw[e,sz0,sz0,sz0,a0',a0',a0',←nzs,ipw,zx]
lemma z0 {a:ℤ} (e:a•Z i=0):(a:Fp p)=0:=by
 rw[ZMod.intCast_zmod_eq_zero_iff_dvd]
 exact Hw (z:=Z i) (by rw[←zx,←ipw,nzs];exact (frame i).top)
   (by rw[←nzs,pz]) e
lemma powerEq {a b c d l:ℤ} (ha:(a:Fp p)=0)
   (e:p•mk i a b c d=l•W i):(b:Fp p)*s i=l:=by
 have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
 obtain⟨t,rfl⟩:=h
 rw[expand,←nzs,sa',sa',sa',sc' _ d,sc' _ c,
   sc' _ b,pw,py,pt,sz0,sz0,a0',a0'] at e
 have g:(p:ℤ)•((p:ℤ)*t)•X i=t•Z i:=by rw[←zx];module
 rw[g,←ms0,←sez,add_sub_assoc,←sub_smul] at e
 have q:=(frame i).zzero (i:=t) (j:=b*s i-l) (by
   rw[←nzs,ipw,zx,ty];exact e)
 have m:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q.2
 rwa[Int.cast_sub,Int.cast_mul,sez] at m
lemma coeff (a b c d t e f g u h j k l n:ℤ)
   (ha:(a:Fp p)≠0) (ht:(t:Fp p)=0)
   (he:⁅mk i a b c d,mk i t e f g⁆=l•mk i u h j k+n•(a•Z i)):
   (a:Fp p)*e*A i=j*l∧(h:Fp p)*l=0∧
     (l=0→(e:Fp p)*C i+f*F i=n):=by
 rw[lie,U,D,Y,Z,W] at he
 simp only[scale,add,mu0,mo1,za',a0'] at he
 rw[←sez,sub,kernel] at he
 obtain⟨α,β,γ,δ,ex,et,ey,ew⟩:=he
 have cast (x y:ℤ) (h:x=p*y):(x:Fp p)=0:=by rw[h];simp
 have h1:=cast _ _ ey
 have h2:=cast _ _ et
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_zero,ht,zm0,s0',sez] at h1 h2
 refine⟨by rw[mc' (j:Fp p)];exact h1,by rw[mc'];exact h2.symm,?_⟩
 rintro rfl
 have eq:(a*e-t*b)*C i+(a*f-t*c)*F i-n*a=(p:ℤ)*α:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.out.ne_zero))
   linear_combination ex
 have h3:=cast _ _ eq
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,ht,zm0,s0',sez] at h3
 apply mul_left_cancel₀ ha
 linear_combination h3
lemma rigid {i':Idx p} {x t y:M i} (r:HF p x t y (s i') (A i') (C i') (F i')):
   i=i':=by
 obtain⟨a,b,c,d,rfl⟩:=cover i x
 obtain⟨u,e,f,g,rfl⟩:=cover i t
 obtain⟨v,h,j,k,rfl⟩:=cover i y
 have ha:(a:Fp p)≠0:=by
   intro he
   apply r.top
   rw[pSquare,HG (b:=0) (p:=p) (by rw[←nzs,pz]) (by simpa using he),zs0]
 have hu:=z0 i (a:=u) (by rw[←pSquare i u e f g];exact r.p2t)
 have hv:=z0 i (a:=v) (by rw[←pSquare i v h j k];exact r.p2y)
 have hw:⁅mk i u e f g,mk i v h j k⁆=(e*j-h*f)•W i:=by
   rw[lie,HG (b:=0) (z:=U i) (p:=p) (by rw[←nzs,pu]) (by simp[hu,hv]),
     HG (b:=0) (z:=D i) (p:=p) (by rw[←nzs,pd]) (by simp[hu,hv]),
     zs0,zs0,za',za']
 have hd:(e:Fp p)*j-h*f≠0:=by
   intro ht
   apply r.nw
   rw[hw,HG (b:=0) (p:=p) (by rw[←nzs,pw]) (by simpa using ht),zs0]
 have s1:=r.pt
 rw[hw,←ms0,mc'] at s1
 have s2:=r.py
 have m:=coeff i a b c d u e f g v h j k (A i') (C i') ha hu (by rw[r.act,pSquare])
 have n:=coeff i a b c d v h j k v h j k 0 (F i') ha hv (by rw[r.endact,pSquare,zs0,za'])
 exact HL i i' a e f h j ha hd (by simpa using powerEq i hu s1)
   (by simpa using powerEq i (b:=h) (c:=j) (d:=k) (l:=0) hv (by rw[s2,zs0]))
   m.1 (by simpa using n.1) m.2.1 m.2.2 (n.2.2 rfl)
lemma unique {i':Idx p} (e:M i'≃ₗ⁅ℤ⁆ M i):i=i':=by
 have r:=frame i'
 apply rigid i (i':=i') (x:=e (X i')) (t:=e (T i')) (y:=e (Y i'))
 constructor
 · exact card i
 · rw[←mn']
   exact fun h=>r.top (e.injective (h.trans (m0' e).symm))
 · rw[←mn',r.px,m0']
 · rw[←mn',r.pt,mz',e.map_lie]
 · rw[←mn',r.py,m0']
 · rw[←e.map_lie]
   exact fun h=>r.nw (e.injective (h.trans (m0' e).symm))
 · rintro⟨k,hk⟩
   change k•⁅e (T i'),e (Y i')⁆=_ at hk
   rw[←e.map_lie,←mz',←mn'] at hk
   exact r.sep ⟨k,e.injective hk⟩
 · intro a
   obtain⟨b,rfl⟩:=(show Surjective (fun x=>e x) from e.surjective) a
   rw[←e.map_lie,←e.map_lie,r.cw,m0']
 · intro a
   obtain⟨b,rfl⟩:=(show Surjective (fun x=>e x) from e.surjective) a
   rw[←mn',←e.map_lie,r.cz,m0']
 · rw[←e.map_lie,r.act,mA',mz',mz',mn']
 · rw[←e.map_lie,r.endact,mz',mn']
end High.Model
namespace High.Model
open AddSubgroup
variable {p:ℕ} [hp:PP p] (i:Idx p)
lemma small:Bf p (M i):=⟨(card i).dvd,nil i⟩
def left:LieSubalgebra ℤ (M i) where
 carrier:={v | ∃b c d:ℤ,v=mk i 0 b c d}
 zero_mem':=⟨0,0,0,(zero i).symm⟩
 add_mem':=by
   rintro _ _ ⟨b,c,d,rfl⟩ ⟨e,f,g,rfl⟩
   exact⟨b+e,c+f,d+g,by rw[add,za']⟩
 smul_mem':=by
   rintro n _ ⟨b,c,d,rfl⟩
   exact⟨n*b,n*c,n*d,by rw[scale,mu0]⟩
 lie_mem':=by
   rintro _ _ ⟨b,c,d,rfl⟩ ⟨e,f,g,rfl⟩
   refine⟨0,0,b*f-e*c,?_⟩
   rw[lie,W,scale];simp
def right:LieSubalgebra ℤ (M i) where
 carrier:={v | ∃a c:ℤ,v=mk i a 0 c 0}
 zero_mem':=⟨0,0,(zero i).symm⟩
 add_mem':=by
   rintro _ _ ⟨a,c,rfl⟩ ⟨b,d,rfl⟩
   refine⟨a+b,c+d,?_⟩
   rw[add,za']
 smul_mem':=by
   rintro n _ ⟨a,c,rfl⟩
   refine⟨n*a,n*c,?_⟩
   rw[scale,mu0]
 lie_mem':=by
   rintro _ _ ⟨a,c,rfl⟩ ⟨b,d,rfl⟩
   refine⟨(a*d-b*c)*(F i*((p:ℤ)^2)),0,?_⟩
   rw[lie,D,Z,scale,scale];simp
lemma upper [Be p]:ldeg p (M i)≤ p^3+p^2:=by
 let z:Fin p:=⟨0,hp.out.pos⟩
 let z3:Fin (p^3):=⟨0,ppo hp.out.pos _⟩
 let l:Fin p×Fin p×Fin p→ left i:=
   fun a=>⟨digits i (z3,a),a.1.val,a.2.1.val,a.2.2.val,by simp[digits,z3]⟩
 let r:Fin (p^3)×Fin p→ right i:=
   fun a=>⟨digits i (a.1,z,a.2,z),a.1.val,a.2.val,by simp[digits,z]⟩
 have ll:=ncin l (by
   intro x y e;exact (Prod.mk.inj ((bij i).1 (ca' Subtype.val e))).2)
 have rr:=ncin r (by
   rintro⟨a,b⟩ ⟨c,d⟩ e
   have h:=(bij i).1 (ca' Subtype.val e)
   exact pe' (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1)
 simp only[ncp,Nat.card_fin] at ll rr
 refine (Hn (small i) (left i) (right i) ?_).trans (Nat.add_le_add ?_ ?_)
 · rintro v hv ⟨b,c,d,hl⟩ ⟨a,k,hr⟩
   rw[hr,←sez,sub,kernel] at hl
   obtain⟨t,_,_,_,ht,_⟩:=hl
   rw[s0'] at ht
   have he:v=k•Y i:=by
     rw[hr,expand,ht,mc',ms0,px,sz0,zs0,za',za',zs0,a0']
   have hm:=hv.1 (T i)
   rw[he,zsl,←lie_skew,ty,smul_neg,neg_eq_zero] at hm
   rw[he]
   exact kill (frame i).py (Hw (nw i) (by rw[←nzs,pw]) hm)
 · apply le_of_mul_le_mul_right _ (Nat.card_pos (α:=left i))
   rw[Bh,card]
   exact (show p^6=p^3*(p*(p*p)) by ring).trans_le (nml _ ll)
 · apply le_of_mul_le_mul_right _ (Nat.card_pos (α:=right i))
   rw[Bh,card]
   exact (show p^6=p^2*(p^3*p) by ring).trans_le (nml _ rr)
def central:LieIdeal ℤ (M i) where
 carrier:=(zmultiples (W i-Z i):Set (M i))
 zero_mem':=zero_mem _
 add_mem':=fun a b=>AddSubgroup.add_mem _ a b
 smul_mem':=fun n _ h=>AddSubgroup.zsmul_mem _ h n
 lie_mem:=by
   rintro a b ⟨k,hk⟩
   change k•(W i-Z i)=b at hk
   rw[←hk,lzs,lie_sub,←lie_skew a (W i),←lie_skew a (Z i),cw,cz,ss',sz0]
   exact zero_mem _
def down:M i→ₗ⁅ℤ⁆ M i ⧸ central i:=⟨(central i).toSubmodule.mkQ,fun {_ _}=>rfl⟩
lemma sur:Surjective (down i):=Submodule.mkQ_surjective _
lemma HM (v:M i):down i v=0↔v∈zmultiples (W i-Z i):=
 Submodule.Quotient.mk_eq_zero (central i).toSubmodule
lemma survives:down i (Z i)≠0:=by
 intro he
 obtain⟨n,hn⟩:=(HM i _).mp he
 change n•(W i-Z i)=Z i at hn
 rw[smul_sub,sub_eq_iff_eq_add] at hn
 have e:(1+n)•Z i+(-n)•W i=0:=by
   rw[as',os1,neg_smul,hn,add_neg_cancel]
 rw[←zx,←ipw,nzs,←ty] at e
 obtain⟨a,b⟩:=(frame i).zzero e
 have t:=dvd_add a b
 rw[add_assoc,add_neg_cancel,a0'] at t
 exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using t))
end High.Model
namespace High.Model
open AddSubgroup
variable {p:ℕ} [hp:PP p] (i:Idx p)
lemma missed (K:LieSubalgebra ℤ (M i)) (hi:lindex K≤ p^3) (hz:Z i∉K):W i∈K:=by
 have h:=frame i
 have n:(p^2:ℕ)•X i∉K:=by rwa[←nzs,ipw,zx]
 rw[BI] at hi
 obtain⟨_,hs⟩:=Hg h.px K.toSubmodule.toAddSubgroup n hi
 have reduce (u:M i) (hu:(p^2:ℕ)•u=0):∃w∈K,∀a:M i,⁅u,a⁆=⁅w,a⁆:=by
   obtain⟨j,w,hw,rfl⟩:=hs.1 u
   rw[sa',sc' _ j] at hu
   have hj:j•((p^2:ℕ)•X i)=0:=by
     rw[←nzs,←ms0]
     apply hs.2
     rw[ms0,nzs,eq_neg_of_add_eq_zero_left hu]
     exact K.neg_mem (K.nsmul_mem hw _)
   obtain⟨b,rfl⟩:=Hw h.top h.pz hj
   exact⟨w,hw,fun a=>by
     rw[adl,mc',ms0,nzs,zsl,h.cz,sz0,za']⟩
 obtain⟨t,ht,et⟩:=reduce _ h.p2t
 obtain⟨y,hy,ey⟩:=reduce _ h.p2y
 rw[←ty,et,←lie_skew,ey]
 exact K.neg_mem (K.lie_mem hy ht)
lemma big [Be p]:p^4≤ ldeg p (M i ⧸ central i):=by
 have h:=(small i).image (down i) (sur i)
 have:=h.finite
 apply Hk h (n:=3) _ (survives i)
 refine⟨Bg.mpr ?_,?_,?_⟩
 · intro H hi
   by_contra he
   let K:=H.comap (down i)
   have hk:lindex K≤ p^3:=by
     rw[BI] at hi ⊢
     exact (H.toSubmodule.toAddSubgroup.index_comap_of_surjective
       (f:=(down i).toLinearMap.toAddMonoidHom) (sur i)).trans_le hi
   have e:=missed i K hk he
   have en:W i-Z i∈K:=by
     change down i _∈H
     rw[(HM i _).mpr (mem_zmultiples _)]
     exact H.zero_mem
   exact he (show Z i∈K from by simpa using K.sub_mem e en)
 · intro a
   obtain⟨x,rfl⟩:=sur i a
   rw[←(down i).map_lie,cz,m0']
 · rw[←mn',←nzs,pz,m0']
variable [Be p]
lemma sound (h5:5≤ p):Bc p (M i):=by
 refine⟨card i,nil i,_,_,down i,sur i,(upper i).trans_lt (lt_of_lt_of_le ?_ (big i))⟩
 have h1:p^2≤ p^3:=npw hp.out.pos (by decide)
 calc
   _≤ p^3+p^3:=Nat.add_le_add_left h1 _
   _< p^4:=by
     rw[←mul_two,psc p 3]
     exact Nat.mul_lt_mul_of_pos_left (by omega) (ppo hp.out.pos _)
lemma high:p^3≤ ldeg p (M i):=
 le_of_not_gt (fun e=>(frame i).top (By (small i) (a:=2) e _))
end High.Model
namespace High
variable {p:ℕ} [hp:PP p] [b:Be p]
 {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
include b
lemma HN (w:Ho p f) (he:∃a:Q,(p^2:ℕ)•a≠0):
   ∃i:Idx p,Nonempty (Model.M i≃ₗ⁅ℤ⁆ L):=by
 have:=w.root.small.finite
 obtain⟨X,H,B,h⟩:=w.core he
 obtain⟨x,t,y,s,A,C,F,r⟩:=h.raw
 obtain⟨i,a,c,d,hf⟩:=r.normalize
 exact⟨i,⟨Model.equiv i hf⟩⟩
namespace Model
lemma strict (i:Idx p):p^3< ldeg p (M i):=by
 let h:=frame i
 have hs:Z i∈lsoc p (M i):=⟨cz i,by rw[←nzs,pz]⟩
 have hz:Z i∈lLayer p (M i) 2:=
   ⟨by rw[←zx,←ipw,nzs];exact Hi (small i) _ _,hs⟩
 have ht:W i∈lLayer p (M i) 1:=⟨by rw[p1',←ty];exact BM (small i) _ _,
   cw i,by rw[←nzs,pw]⟩
 have hb:Z i∈lLayer p (M i) 1:=
   ⟨cheaper (small i) (n:=2) (npt hp.out.one_lt (by decide:1<3)) hz.1,hs⟩
 have hn:Z i≠0:=fun e=>zsep i (e.symm▸AddSubgroup.zero_mem _)
 exact (Nat.lt_add_of_pos_right (ppo hp.out.pos (1+1))).trans_le
   (Hl (small i) (by decide:1≤2) hz hn ht (nw i) hb (zsep i))
end Model
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
lemma rel {A B:AddSubgroup L} (h:A≤ B):nC A*A.relIndex B=nC B:=by
 simpa only[relIndex_bot_left] using relIndex_mul_relIndex _ _ _ (bot_le:(⊥:AddSubgroup L)≤ A) h
lemma mapcard {Q:Type} [AddCommGroup Q] (f:L→+Q) (A:AddSubgroup L):
   nC (A⊓f.ker:AddSubgroup L)*nC (A.map f)=nC A:=by
 rw[←relIndex_ker,←inf_relIndex_left,rel inf_le_left]
lemma outside {A B:AddSubgroup L} [Finite L] (h:nC A< nC B):∃x∈B,x∉A:=by
 by_contra! he
 exact h.not_ge (card_le_of_le (show B≤ A from fun x hx=>he x hx))
lemma HO {A:AddSubgroup L} {x:L} (hx:x∉A) (hpw:p•x∈A)
   {i:ℤ} (he:i•x∈A):(p:ℤ)∣i:=by
 let q:=QuotientAddGroup.mk' A
 have hn:q x≠0:=fun h=>hx ((qez _).mp h)
 have hz:p•q x=0:=by rw[←mn'];exact (qez _).mpr hpw
 have h:addOrderOf (q x)=p:=by
   simpa using Hf (p:=p) (n:=0) (x:=q x) (by simpa using hn) (by simpa using hz)
 rw[←h,addOrderOf_dvd_iff_zsmul_eq_zero,←mz']
 exact (qez _).mpr he
lemma HP {A:AddSubgroup L} {x:L} (hx:x∉A) (hpw:p•x∈A):
   nC (A⊔zmultiples x:AddSubgroup L)=nC A*p:=by
 let q:=QuotientAddGroup.mk' A
 have hn:q x≠0:=fun h=>hx ((qez _).mp h)
 have hz:p•q x=0:=by rw[←mn'];exact (qez _).mpr hpw
 have h:addOrderOf (q x)=p:=by
   simpa using Hf (p:=p) (n:=0) (x:=q x) (by simpa using hn) (by simpa using hz)
 have eq:A.relIndex (zmultiples x)=p:=by
   have he:=relIndex_ker (zmultiples x) q
   rw[AddMonoidHom.map_zmultiples,Nat.card_zmultiples,h,show q.ker=A from QuotientAddGroup.ker_mk' A] at he
   exact he
 rw[←rel (show A≤ A⊔zmultiples x from le_sup_left),relIndex_sup_left,eq]
lemma peel {A B:AddSubgroup L} (hab:A≤ B) {x:L} (hx:x∉B) (hpw:p•x∈A)
   {y:L} (hy:y∈B) (h:y∈A⊔zmultiples x):y∈A:=by
 obtain⟨a,ha,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp h
 obtain⟨j,rfl⟩:=HO hx (hab hpw) ((B.add_mem_cancel_left (hab ha)).mp hy:i•x∈B)
 apply A.add_mem ha
 change ((p:ℤ)*j)•x∈_
 rw[mc',ms0,nzs]
 exact A.zsmul_mem hpw _
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
abbrev pm (p:ℕ) (L:Type) [LieRing L]:L→+L:=nsmulAddMonoidHom p
lemma HQ (f:L→+L):nC f.ker*nC f.range=nC L:=by
 rw[←index_ker,card_mul_index]
lemma HR [Finite L] (he:∀a:L,(p^2:ℕ)•a=0):
   nC (pm p L).range^2≤ nC L:=by
 have h:(pm p L).range≤(pm p L).ker:=by
   rintro _ ⟨x,rfl⟩
   change p•p•x=0
   rw[←ms0,←sq,he]
 rw[sq,←HQ (pm p L)]
 exact nmr _ (card_le_of_le h)
lemma HS [Finite L] (h:Bf p L) (he:∀a:L,(p^2:ℕ)•a=0)
   (hn:∃x y:L,p•⁅x,y⁆≠0):
   nC L=p^6∧(pm p L).ker=(pm p L).range∧nC (pm p L).ker=p^3∧
   ∃z∈lsoc p L,z≠0∧(∃a b:L,z=p•⁅a,b⁆)∧
   (∀a∈lsoc p L,a∈zmultiples z):=by
 obtain⟨x,y,hz,hc⟩:∃x y:L,p•⁅x,y⁆≠0∧∀a:L,⁅p•⁅x,y⁆,a⁆=0:=by
   obtain⟨x,y,hxy⟩:=hn
   by_contra! bad
   obtain⟨a,ha⟩:=bad x y hxy
   rw[nsmul_lie] at ha
   obtain⟨b,hb⟩:=bad _ _ ha
   rw[nsmul_lie] at hb
   obtain⟨c,hh⟩:=bad _ _ hb
   exact hh (by rw[nsmul_lie,h.five,sz0])
 let z:=p•⁅x,y⁆
 let P:=(pm p L).range
 let A:=zmultiples z
 let B:=A⊔zmultiples (p•x)
 let C:=B⊔zmultiples (p•y)
 have pp (a:L):p•p•a=0:=by rw[←ms0,←sq,he]
 have az (a:L) (ha:a∈A) (t:L):⁅a,t⁆=0:=by
   obtain⟨i,rfl⟩:=ha
   change ⁅i•z,t⁆=0
   rw[zsl,hc,sz0]
 have bx (a:L) (ha:a∈B):⁅a,x⁆=0:=by
   obtain⟨c,hc,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp ha
   change ⁅c+i•p•x,x⁆=0
   rw[adl,az _ hc,zsl,nsmul_lie,lie_self,sz0,sz0,a0']
 have nx:p•x∉A:=fun t=>hz (by rw[←nsmul_lie,az _ t])
 have ny:p•y∉B:=fun t=>hz (by rw[←lie_nsmul,←lie_skew,bx _ t,ngz])
 have ca:nC A=p:=(Nat.card_zmultiples _).trans (killed hz (pp _))
 have cb:nC B=p^2:=(HP nx (by rw[pp];exact A.zero_mem)).trans (by rw[ca,sq])
 have cc:nC C=p^3:=(HP ny (by rw[pp];exact B.zero_mem)).trans (by rw[cb,←psc])
 have mem (a:L):p•a∈P:=⟨a,rfl⟩
 have cl:C≤ P:=sup_le (sup_le (zmultiples_le.mpr (mem _)) (zmultiples_le.mpr (mem _))) (zmultiples_le.mpr (mem _))
 have lo:=card_le_of_le cl
 rw[cc] at lo
 have hi:=(HR he).trans (Nat.le_of_dvd (ppo hp.out.pos _) h.card)
 have cp:nC P=p^3:=lanti (by
   apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) (Nat.zero_le _)
   rw[←pow_mul];exact hi) lo
 have ul:=HR he
 rw[cp,←pow_mul] at ul
 have eq:=lanti (Nat.le_of_dvd (ppo hp.out.pos _) h.card) ul
 have ck:nC (pm p L).ker=p^3:=by
   apply Nat.eq_of_mul_eq_mul_right (ppo hp.out.pos 3)
   conv_lhs=>rw[←cp]
   rw[HQ,eq,←pad]
 have ke:(pm p L).ker=P:=by
   symm
   apply eq_of_le_of_card_ge _ (by rw[cp,ck])
   rintro _ ⟨a,rfl⟩
   exact pp a
 refine⟨eq,ke,ck,z,⟨hc,pp _⟩,hz,⟨x,y,rfl⟩,?_⟩
 intro a ha
 have ac:a∈C:=by rw[eq_of_le_of_card_ge cl (by rw[cc,cp]),←ke];exact ha.2
 obtain⟨d,hd,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp ac
 have t:=ha.1 x
 change ⁅d+i•p•y,x⁆=0 at t
 rw[adl,bx _ hd,za',zsl,nsmul_lie,←lie_skew,smul_neg,smul_neg,neg_eq_zero] at t
 change d+i•p•y∈_
 rw[kill (pp y) (Hw hz (pp _) t),a0']
 have hd':d∈lsoc p L:=by
   change d+i•p•y∈lsoc p L at ha
   rwa[kill (pp y) (Hw hz (pp _) t),a0'] at ha
 obtain⟨d,hd0,_,⟨j,rfl⟩,rfl⟩:=mem_sup.mp hd
 have u:=hd'.1 y
 change ⁅d+j•p•x,y⁆=0 at u
 rw[adl,az _ hd0,za',zsl,nsmul_lie] at u
 change d+j•p•x∈_
 rw[kill (pp x) (Hw hz (pp _) u),a0'];exact hd0
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] [Finite L]
lemma hyper {S:AddSubgroup L} (he:∀x∈S,p•x=0) {z:L} (hz:z∈S) (hn:z≠0):
   ∃A:AddSubgroup L,A≤ S∧z∉A∧nC S=nC A*p:=by
 obtain⟨K,hi,hk⟩:=BJ (p:=p) (A:=S) (fun x=>se' (he _ x.property))
   (z:=⟨z,hz⟩) (fun h=>hn (ca' Subtype.val h))
 have hs:=Hg (p:=p) (n:=0) (x:=(⟨z,hz⟩:S))
   (by rw[p1'];exact se' (he _ hz)) K (by simpa using hk) (by simpa)
 refine⟨K.map S.subtype,map_subtype_le K,?_,?_⟩
 · rintro⟨x,hx,h⟩
   exact hk ((show x=⟨z,hz⟩ from se' h)▸hx)
 · rw[card_map_of_injective (show Injective S.subtype from Subtype.val_injective),
     ←p1' p,←hs.1,card_mul_index]
lemma HT {S E A B:AddSubgroup L} (ha:A≤ S) (ca:nC S≤ nC A*p)
   (f:L→+L) (hf:∀x∈E,f x∈S) (hc:nC B*p< nC E):
   ∃x∈E,x∉B∧f x∈A:=by
 let R:=E.map f
 let K:=E⊓A.comap f
 have hr:R≤ S:=by rintro _ ⟨x,hx,rfl⟩;exact hf _ hx
 have h1:A.relIndex S≤ p:=by
   apply le_of_mul_le_mul_left _ (Nat.card_pos (α:=A))
   rwa[rel ha]
 have h2:K.relIndex E≤ p:=by
   unfold K
   rw[inf_relIndex_left,relIndex_comap]
   exact (relIndex_le_of_le_right hr (show A.relIndex S≠0 from index_ne_zero_of_finite)).trans h1
 obtain⟨x,hx,hb⟩:=outside (A:=B) (B:=K) (by
   by_contra! he
   exact hc.not_ge ((rel (show K≤ E from inf_le_left)).symm.trans_le (Nat.mul_le_mul he h2)))
 exact⟨x,hx.1,hb,hx.2⟩
lemma HU (h:Five L) {S E:AddSubgroup L} (he:∀x∈E,∀y:L,⁅x,y⁆∈E)
   (hc:nC S< nC E):∃x∈E,x∉S∧∀y:L,⁅x,y⁆∈S:=by
 obtain⟨x,hx,hxs⟩:=outside hc
 by_contra! bad
 obtain⟨a,ha⟩:=bad x hx hxs
 obtain⟨b,hb⟩:=bad _ (he _ hx _) ha
 obtain⟨c,hc⟩:=bad _ (he _ (he _ hx _) _) hb
 obtain⟨d,hd⟩:=bad _ (he _ (he _ (he _ hx _) _) _) hc
 exact hd (by rw[h];exact S.zero_mem)
lemma HV {A:AddSubgroup L} (ha:A≤ lsoc p L) (x:L):
   ∀a∈A⊔zmultiples x,∀b∈A⊔zmultiples x,⁅a,b⁆∈A:=by
 intro a h b k
 obtain⟨u,hu,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp h
 obtain⟨v,hv,_,⟨j,rfl⟩,rfl⟩:=mem_sup.mp k
 change ⁅u+i•x,v+j•x⁆∈_
 rw[adl,(ha hu).1,za',lad,←lie_skew,(ha hv).1,ngz,zsl,lzs,
   lie_self,sz0,sz0,a0']
 exact A.zero_mem
lemma plane (h:Five L) {A E:AddSubgroup L} (ha:A≤ lsoc p L)
   (ca:nC (lsoc p L)≤ nC A*p) (he:∀x∈E,∀y:L,⁅x,y⁆∈E)
   (hpw:∀x∈E,p•x∈A) (hc:nC (lsoc p L)*p*p< nC E):
   ∃H:LieSubalgebra ℤ L,nC H=nC A*p*p∧
     ∀z∈lsoc p L,z∈H→ z∈A:=by
 let S:=lsoc p L
 have h1:nC S< nC E:=lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ hp.out.pos).trans
   (Nat.le_mul_of_pos_right _ hp.out.pos)) hc
 obtain⟨x,hx,hxs,hc'⟩:=HU h he h1
 let B:=S⊔zmultiples x
 let g:L→+L:=⟨⟨fun a=>⁅x,a⁆,lie_zero x⟩,lad x⟩
 obtain⟨y,hy,hyb,hxy⟩:=HT ha ca (E:=E) (B:=B) g (fun a _=>hc' a)
   (by unfold B;rw[HP hxs (ha (hpw _ hx))];exact hc)
 let C:=A⊔zmultiples x
 let D:=C⊔zmultiples y
 have cb:C≤ B:=sup_le_sup_right ha _
 have hd:∀a∈D,∀b∈D,⁅a,b⁆∈D:=by
   have u (a:L) (hu:a∈C):⁅a,y⁆∈A:=by
     obtain⟨v,hv,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp hu
     change ⁅v+i•x,y⁆∈A
     rw[adl,(ha hv).1,za',zsl]
     exact A.zsmul_mem hxy _
   intro a h b k
   obtain⟨s,hs,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp h
   obtain⟨t,ht,_,⟨j,rfl⟩,rfl⟩:=mem_sup.mp k
   change ⁅s+i•y,t+j•y⁆∈_
   rw[adl,lad,lad,lzs,zsl,←lie_skew y t,zsl,lzs,
     lie_self,sz0,sz0,a0']
   exact (show A≤ D from le_sup_left.trans le_sup_left) (A.add_mem
     (A.add_mem (HV ha x _ hs _ ht) (A.zsmul_mem (u _ hs) _)) (A.zsmul_mem (A.neg_mem (u _ ht)) _))
 refine⟨asSub D hd,?_,fun z hz hm=>peel ha hxs (hpw _ hx) hz
   (peel cb hyb ((show A≤ C from le_sup_left) (hpw _ hy)) ((show S≤ B from le_sup_left) hz) hm)⟩
 change nC D=_
 unfold D
 rw[HP (show y∉C from fun h=>hyb (cb h)) ((show A≤ C from le_sup_left) (hpw _ hy))]
 unfold C
 rw[HP
   (show x∉A from fun h=>hxs (ha h)) (hpw _ hx)]
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] [Finite L]
lemma HW {n:ℕ} {H:LieSubalgebra ℤ L} (h:nC L≤ n*nC H):lindex H≤ n:=
 le_of_mul_le_mul_right ((Bh H).trans_le h) Nat.card_pos
lemma HX {A:AddSubgroup L} (ha:A≤ lsoc p L) {x:L} (hx:x∉lsoc p L) (ht:p•x∈A):
   ∃H:LieSubalgebra ℤ L,nC H=nC A*p∧∀z∈lsoc p L,z∈H→ z∈A:=
 ⟨asSub (A⊔zmultiples x) (fun a h b k=>(show A≤ A⊔zmultiples x from le_sup_left) (HV ha x a h b k)),
   HP (fun e=>hx (ha e)) ht,fun _ hz=>peel ha hx ht hz⟩
lemma HY (h:∀x:L,p•x∈lsoc p L) {n:ℕ} (hn:p^2≤ n)
   (hc:nC L≤ n*nC (lsoc p L)):
     linvis L n⊓lsoc p L=⊥:=by
 apply le_bot_iff.mp
 intro z hz
 change z=0
 by_contra he
 obtain⟨A,ha,hz',ca⟩:=hyper (fun a (b:a∈lsoc p L)=>b.2) hz.2 he
 by_cases e:nC (lsoc p L)*p< nC L
 · obtain⟨x,_,hx,ht⟩:=HT ha ca.le (E:=⊤) (B:=lsoc p L) (pm p L)
     (fun x _=>h x) (by rwa[card_top])
   obtain⟨H,c,d⟩:=HX ha hx ht
   exact hz' (d z hz.2 (Bg.mp hz.1 H (HW (by rw[c,←ca];exact hc))))
 · let H:=asSub A (fun a ht b _=>by rw[(ha ht).1];exact A.zero_mem)
   have hi:lindex H≤ n:=HW (by
     change _≤ n*nC A
     apply (le_of_not_gt e).trans
     rw[ca,ma',←sq,mc']
     exact nmr _ hn)
   exact hz' (Bg.mp hz.1 H hi)
lemma HZ {A B:AddSubgroup L} (h:A≤ B) (p:ℕ):lrk p A≤ lrk p B:=
 Nat.log_mono_right (card_le_of_le h)
lemma Wa {A:AddSubgroup L} {n:ℕ} (h:nC A≤ p^n):lrk p A≤ n:=
 (Nat.log_mono_right h).trans_eq (nlp hp.out.one_lt _)
variable [br:Be p]
include br
lemma Wb (h:Bf p L) {k:ℕ} (hk:lrk p (lsoc p L)≤ k) {j:ℕ}
   (hj:lLayer p L j=⊥):ldeg p L≤ p^j*k:=by
 rw[Bv h hj]
 unfold lpart
 exact (fsl (g:=fun _=>k) fun _ _=>(HZ inf_le_right p).trans hk).trans_eq
   (by simp)
lemma single (h:Bf p L) (hc:nC L≤ p^5) (hs:nC (lsoc p L)≤ p)
   (hpw:∀x:L,p•x∈lsoc p L):ldeg p L≤ p^3:=by
 let S:=lsoc p L
 let E:=(pm p L).ker
 have ht:=HQ (pm p L)
 have cr:nC (pm p L).range≤ p:=(card_le_of_le (show (pm p L).range≤ S by
   rintro _ ⟨x,rfl⟩;exact hpw x)).trans hs
 have ce:nC L≤ nC E*p:=ht.symm.trans_le (nml _ cr)
 have ep (x:L) (hx:x∈E):p•x∈(⊥:AddSubgroup L):=hx
 by_cases h1:p^3< nC E
 · obtain⟨H,c,d⟩:=plane h.five (A:=⊥) bot_le (by simpa) (fun x hx y=>by
     change p•⁅x,y⁆=0
     rw[←nsmul_lie,show p•x=0 from hx,zero_lie]) ep
     ((nmr _ (nmr p hs)).trans_lt (by rwa[←sq,←psc]))
   exact (Hm h H d).trans (HW (by rw[c,card_bot,om1,←sq,←pad];exact hc))
 by_cases h2:nC S< nC E
 · obtain⟨x,hx,hxs⟩:=outside h2
   obtain⟨H,c,d⟩:=HX (A:=⊥) bot_le hxs (ep _ hx)
   exact (Hm h H d).trans (HW (by rw[c,card_bot,om1];exact ce.trans (nmr _ (le_of_not_gt h1))))
 have hlo:nC L≤ p^3:=ce.trans ((nmr _ ((le_of_not_gt h2).trans hs)).trans
   (by rw[←sq];exact npw hp.out.pos (by decide)))
 exact (Hm h ⊥ (fun _ _ hm=>hm)).trans (HW (hlo.trans (Nat.le_mul_of_pos_right _ Nat.card_pos)))
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
structure Thin (p:ℕ) (Q:Type) [LieRing Q]:Prop where
 small:Bf p Q
 card:nC Q=p^5
 soc:nC (lsoc p Q)=p^2
 pow:∀x:Q,p•x∈lsoc p Q
 top:lLayer p Q 3=⊥
 low:p^3< ldeg p Q
variable [b:Be p]
include b
lemma Ho.thin {f:L→ₗ⁅ℤ⁆ Q} (w:Ho p f) (h5:5≤ p)
   (he:∀x:Q,(p^2:ℕ)•x=0):Thin p Q:=by
 have h:=w.small
 have:=h.finite
 have cq:=Nat.le_of_dvd (ppo hp.out.pos _) w.card
 have pw (x:Q):p•x∈lsoc p Q:=by
   refine⟨fun y=>?_,by rw[←ms0,←sq,he]⟩
   rw[nsmul_lie]
   by_contra hn
   exact (npt hp.out.one_lt (by decide:5<6)).not_ge
     ((HS h he ⟨x,y,hn⟩).1.symm.trans_le cq)
 have lo:=w.high.trans_lt w.lt
 have hs:p< nC (lsoc p Q):=lt_of_not_ge fun hh=>lo.not_ge (single h cq hh pw)
 have hi:p^2*nC (lsoc p Q)< nC Q:=by
   by_contra! e
   have c:=(card_le_of_le (show lsoc p Q≤⊤ from le_top)).trans (card_top.trans_le cq)
   exact lo.not_ge ((Wb h (Wa c) (j:=2) (HY pw le_rfl e)).trans
     (by rw[psc p 2];exact nml _ h5))
 obtain⟨s,_,cs⟩:=(Nat.dvd_prime_pow hp.out).mp ((lsoc p Q).card_dvd_of_le le_top |>.trans
   (by rw[card_top];exact w.card))
 obtain⟨n,hn,cn⟩:=(Nat.dvd_prime_pow hp.out).mp w.card
 have e:1< s:=by apply (npl hp.out.one_lt).mp;rwa[p1',←cs]
 rw[cs,cn,←pad] at hi
 have e':=(npl hp.out.one_lt).mp hi
 rw[show n=5 by omega] at cn
 rw[show s=2 by omega] at cs
 exact⟨h,cn,cs,pw,HY pw (npw hp.out.pos (by decide))
   (by rw[cn,cs,←pad]),lo⟩
variable (q:Thin p Q)
include q
lemma Thin.upper:ldeg p Q≤ p^3*2:=by
 have:=q.small.finite
 exact Wb q.small (Wa q.soc.le) q.top
lemma Thin.four:ldeg p Q≤ p^4:=q.upper.trans (by rw[psc p 3];exact nml _ hp.out.two_le)
lemma Thin.line (he:lLayer p Q 2≠lsoc p Q):ldeg p Q≤ p^3+p^2:=by
 have:=q.small.finite
 have hr:lrk p (lLayer p Q 2)≤1:=by
   have e:lLayer p Q 2≤ lsoc p Q:=inf_le_right
   obtain⟨n,hn,hc⟩:=(Nat.dvd_prime_pow hp.out).mp ((card_dvd_of_le e).trans q.soc.dvd)
   have lt:n<2:=lt_of_le_of_ne hn fun en=>he (eq_of_le_of_card_ge e (by rw[hc,en,q.soc]))
   exact (Wa hc.le).trans (by omega)
 rw[Bv q.small q.top,Bx q.small 2]
 have hb:lpart p Q (p^2)≤ p^2*2:=
   (fsl (g:=fun _=>2) (s:=Finset.range (p^2))
     fun _ _=>(HZ inf_le_right p).trans (Wa q.soc.le)).trans_eq (by simp)
 have h:=npw hp.out.pos (by decide:2≤3)
 exact (Nat.add_le_add hb (nml (p^3-p^2) hr)).trans (by omega)
lemma Thin.power (h5:5≤ p):∃x:Q,p•x≠0:=by
 have:=q.small.finite
 by_contra! he
 apply q.low.not_ge
 apply le_of_lt
 rw[lcube q.small h5 ((Wa q.soc.le).trans (by decide))]
 apply le_bot_iff.mp
 intro z hz
 change z=0
 by_contra hn
 obtain⟨A,ha,hz',ca⟩:=hyper (fun a (b:a∈lsoc p Q)=>b.2) hz.2 hn
 obtain⟨H,ch,d⟩:=plane q.small.five ha ca.le (E:=⊤) (fun _ _ _=>mem_top _)
   (fun x _=>by rw[he];exact A.zero_mem)
   (by rw[card_top,q.card,q.soc,←psc,←psc];exact npt hp.out.one_lt (by decide))
 exact hz' (d z hz.2 (Bg.mp hz.1 H (HW (by rw[q.card,ch,←ca,q.soc,←psc,←pad]))))
lemma Thin.full (h5:5≤ p) (he:lLayer p Q 2=lsoc p Q):(pm p Q).range=lsoc p Q:=by
 have:=q.small.finite
 let A:=(pm p Q).range
 have ha:A≤ lsoc p Q:=by rintro _ ⟨x,rfl⟩;exact q.pow x
 obtain⟨x,hx⟩:=q.power h5
 have ca:p≤ nC A:=(killed hx (q.pow x).2).symm.trans_le (Hr A ⟨x,rfl⟩)
 have h2:nC (lsoc p Q)≤ nC A*p:=by rw[q.soc,sq];exact nmr _ ca
 obtain⟨H,ch,d⟩:=plane q.small.five ha h2 (E:=⊤) (fun _ _ _=>mem_top _) (fun x _=>⟨x,rfl⟩)
   (by rw[card_top,q.card,q.soc,←psc,←psc];exact npt hp.out.one_lt (by decide))
 refine lanti ha fun z hz=>d z hz (Bg.mp ((show z∈lLayer p Q 2 by rwa[he]).1) H (HW ?_))
 rw[q.card,ch]
 exact (show p^5=p^2*(p*p*p) by ring).trans_le
   (nml _ (nmr _ (nmr _ ca)))
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
structure Tiny (p:ℕ) (f:L→ₗ⁅ℤ⁆ Q):Prop extends Ho p f where
 toThin:Thin p Q
abbrev kerf (f:L→ₗ⁅ℤ⁆ Q):=(f:L→+Q).ker
variable (w:Tiny p f)
include w
lemma Tiny.ck:nC (kerf f)=p:=by
 apply Nat.eq_of_mul_eq_mul_right (ppo hp.out.pos 5)
 have hr:(f:L→+Q).range=⊤:=AddMonoidHom.range_eq_top.mpr w.surj
 have hi:(kerf f).index=p^5:=(index_ker _).trans (by rw[hr,card_top,w.toThin.card])
 conv_lhs=>rw[←hi]
 rw[card_mul_index,w.root.1,←pow_succ']
lemma Tiny.lineker {z:L} (hz:f z=0) (hn:z≠0):kerf f=zmultiples z:=by
 have:=w.root.small.finite
 symm
 apply eq_of_le_of_card_ge (zmultiples_le.mpr hz)
 rw[w.ck,Nat.card_zmultiples]
 exact (killed hn (by rw[←w.ck];exact adz'.mp ((kerf f).addOrderOf_dvd_natCard hz))).ge
lemma Tiny.kerSoc:kerf f≤ lsoc p L:=by
 obtain⟨z,hz,hf,hn⟩:=w.toHo.centralKernel
 rw[w.lineker hf hn]
 exact zmultiples_le.mpr hz.2
variable [b:Be p]
include b
lemma Tiny.miss {z:L} (hz:z∈lsoc p L) (hn:z≠0):
   ∃H:LieSubalgebra ℤ L,p^3≤ nC H∧z∉H:=by
 have:=w.root.small.finite
 have he:z∉linvis L (p^3):=fun hh=>
   (w.lt.trans_le w.toThin.four).not_ge (Hk w.root.small (n:=3) ⟨hh,hz⟩ hn)
 rw[Bg] at he
 push Not at he
 obtain⟨H,hi,hz⟩:=he
 refine⟨H,le_of_mul_le_mul_left ?_ (ppo hp.out.pos 3),hz⟩
 rw[←pad,show 3+3=6 by rfl,←w.root.1,←Bh H]
 exact nmr _ hi
lemma Tiny.flat (he:∀x:L,(p^2:ℕ)•x=0) (x y:L):p•⁅x,y⁆=0:=by
 have:=w.root.small.finite
 by_contra hn
 obtain⟨-,e,c,z,hz,hne,⟨a,d,hz'⟩,rad⟩:=HS w.root.small he ⟨x,y,hn⟩
 have ker (u v:L):f (p•⁅u,v⁆)=0:=by
   rw[mn',f.map_lie,←nsmul_lie,(w.toThin.pow _).1]
 have hf:f z=0:=hz'▸ker a d
 obtain⟨H,ch,ho⟩:=w.miss hz hne
 let B:=H.toSubmodule.toAddSubgroup
 let P:=pm p L
 let C:=B⊓P.ker
 have cm:nC (B.map P)≤ nC C:=card_le_of_le (by
   rintro _ ⟨u,hu,rfl⟩
   exact⟨B.nsmul_mem hu p,by change p•p•u=0;rw[←ms0,←sq,he]⟩)
 have cl:p^2≤ nC C:=by
   obtain⟨n,_,en⟩:=(Nat.dvd_prime_pow hp.out).mp ((card_dvd_of_le (show C≤ P.ker from inf_le_right)).trans c.dvd)
   rw[en]
   apply npw hp.out.pos
   by_contra! hlt
   have hg:nC C≤ p:=by
     rw[en];exact (npw hp.out.pos (show n≤1 by omega)).trans_eq (p1' _)
   exact (npt hp.out.one_lt (by decide:2<3)).not_ge (ch.trans
     ((mapcard P B).symm.trans_le (by rw[sq];exact Nat.mul_le_mul hg (cm.trans hg))))
 have h1:P.range=C⊔zmultiples z:=by
   rw[←show P.ker=P.range from e]
   symm
   apply eq_of_le_of_card_ge (sup_le inf_le_right (zmultiples_le.mpr hz.2))
   rw[c,HP (show z∉C from fun h=>ho h.1) (by rw[hz.2];exact C.zero_mem),psc p 2]
   exact nmr _ cl
 have hz0 (u:L) (hu:u∈B) (h:f u=0):u=0:=by
   by_contra he
   apply ho
   apply (show kerf f≤ B from by rw[w.lineker h he];exact zmultiples_le.mpr hu)
   exact hf
 have cent (u:L) (hu:u∈B) (v:L):⁅p•u,v⁆=0:=by
   have hv:p•v∈C⊔zmultiples z:=by rw[←h1];exact⟨v,rfl⟩
   obtain⟨t,ht,_,⟨i,rfl⟩,hv⟩:=mem_sup.mp hv
   change t+i•z=_ at hv
   rw[nsmul_lie,←lie_nsmul,←hv,lad,lzs,←lie_skew u z,hz.1,ngz,sz0,a0']
   apply hz0 _ (H.lie_mem hu ht.1)
   rw[show ⁅u,t⁆=p•⁅u,v⁆ by rw[←lie_nsmul,←hv,lad,lzs,←lie_skew u z,hz.1,ngz,sz0,a0']]
   exact ker u v
 have le:B≤ P.ker:=by
   intro u hu
   apply hz0 _ (B.nsmul_mem hu p)
   apply (show zmultiples z≤ kerf f from zmultiples_le.mpr hf)
   exact rad _ ⟨cent u hu,by rw[←ms0,←sq,he]⟩
 exact ho ((eq_of_le_of_card_ge le (c.trans_le ch)).ge hz.2)
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] [b:Be p] {L Q:Type} [LieRing L] [LieRing Q]
 {f:L→ₗ⁅ℤ⁆ Q} (w:Tiny p f)
include w b
lemma Tiny.hard (h5:5≤ p):∃z∈lLayer p L 2,z≠0:=by
 by_contra! h
 exact w.high.not_gt ((lcube w.root.small h5 (BH w.root)).mpr
   (le_bot_iff.mp fun z hz=>h z hz))
lemma Tiny.only (h5:5≤ p) (he:lLayer p Q 2≠lsoc p Q)
   {a:L} (ha:a∈lLayer p L 1):f a=0:=by
 obtain⟨z,hz,hn⟩:=w.hard h5
 obtain⟨x,hx,hf,hu⟩:=w.toHo.centralKernel
 by_contra h
 have ho:a∉zmultiples x:=by
   rintro⟨i,rfl⟩
   exact h (by change f (i•x)=0;rw[mz',hf,sz0])
 exact (w.lt.trans_le (w.toThin.line he)).not_ge (Hl w.root.small (by decide:1≤2) hz hn hx hu ha ho)
lemma Tiny.hardQ (h5:5≤ p):∃z∈lLayer p Q 2,z≠0:=by
 have:=w.toThin.small.finite
 by_contra! h
 exact w.toThin.low.le.not_gt ((lcube w.toThin.small h5 ((Wa w.toThin.soc.le).trans (by decide))).mpr
   (le_bot_iff.mp fun z hz=>h z hz))
lemma Tiny.noElem (h5:5≤ p) (A:AddSubgroup Q) (ca:nC A=p^4)
   (ab:∀x∈A,∀y∈A,⁅x,y⁆=0) (he:∀x∈A,p•x=0):False:=by
 have:=w.toThin.small.finite
 obtain⟨z,hz,hn⟩:=w.hardQ h5
 have hza:z∈A:=Bg.mp hz.1 (asSub A (fun x hx y hy=>(ab _ hx _ hy).symm▸A.zero_mem))
   (HW (by change _≤_*nC A;rw[ca,w.toThin.card,←pad];exact npw hp.out.pos (by decide)))
 obtain⟨B,hb,hz',cb⟩:=hyper he hza hn
 exact hz' (Bg.mp hz.1 (asSub B (fun x hx y hy=>(ab _ (hb hx) _ (hb hy)).symm▸B.zero_mem))
   (HW (by change _≤_*nC B;rw[w.toThin.card,psc p 4,←ca,cb,sq];exact le_of_eq (by ring))))
lemma Tiny.forceFull (h5:5≤ p) (he:∀x:L,(p^2:ℕ)•x=0):lLayer p Q 2=lsoc p Q:=by
 by_contra hn
 obtain⟨x,hx⟩:=w.toThin.power h5
 obtain⟨a,rfl⟩:=w.surj x
 rw[←mn'] at hx
 exact hx (w.only h5 hn ⟨by rw[p1'];exact BL w.root.small a,fun y=>by rw[nsmul_lie,w.flat he],
   by rw[←ms0,←sq,he]⟩)
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
structure Comp (p:ℕ) (f:L→ₗ⁅ℤ⁆ Q) (X:L) (H:LieSubalgebra ℤ L):Prop extends Tiny p f where
 nx:(p^2:ℕ)•X≠0
 ez:f ((p^2:ℕ)•X)=0
 px:(p^3:ℕ)•X=0
 hc:nC H=p^3
 hs:He X H.toSubmodule.toAddSubgroup
lemma Tiny.compl [Be p] (w:Tiny p f) {X:L} (nx:(p^2:ℕ)•X≠0):
   ∃H:LieSubalgebra ℤ L,Comp p f X H:=by
 have:=w.root.small.finite
 have ez:f ((p^2:ℕ)•X)=0:=by rw[mn',sq,ms0,(w.toThin.pow _).2]
 have px:(p^3:ℕ)•X=0:=by rw[pow_succ',ms0];exact (w.kerSoc ez).2
 obtain⟨H,ch,ho⟩:=w.miss (w.kerSoc ez) nx
 have hi:lindex H≤ p^3:=HW (by rw[w.root.1,show p^6=p^3*p^3 by rw[←pad]];exact nml _ ch)
 rw[BI] at hi
 obtain⟨idx,sp⟩:=Hg (n:=2) px _ ho hi
 refine⟨H,w,nx,ez,px,?_,sp⟩
 apply Nat.eq_of_mul_eq_mul_left (ppo hp.out.pos 3)
 conv_lhs=>rw[←idx]
 exact (H.toSubmodule.toAddSubgroup.index_mul_card.trans w.root.1).trans (pad p 3 3)
namespace Comp
variable {X:L} {H:LieSubalgebra ℤ L} (c:Comp p f X H)
include c
lemma kzero {u:L} (hu:u∈H) (he:f u=0):u=0:=by
 have h:u∈kerf f:=he
 rw[c.toTiny.lineker c.ez c.nx] at h
 obtain⟨i,rfl⟩:=h
 change i•(p^2:ℕ)•X=0
 change i•(p^2:ℕ)•X∈H at hu
 rw[←nzs,←ms0] at hu ⊢
 exact c.hs.2 _ hu
lemma hp2 {a:L} (ha:a∈H):(p^2:ℕ)•a=0:=
 c.kzero (H.nsmul_mem ha _) (by rw[mn',sq,ms0,(c.toThin.pow _).2])
lemma img:nC (H.map f)=p^3∧p•f X∉H.map f:=by
 constructor
 · let B:=H.toSubmodule.toAddSubgroup
   have e:B⊓kerf f=⊥:=le_bot_iff.mp fun _ h=>c.kzero h.1 h.2
   have t:=mapcard (f:L→+Q) B
   rw[e,card_bot,om1] at t
   exact t.trans c.hc
 · rintro⟨y,hy,h⟩
   change f y=p•f X at h
   have ht:p•y=0:=c.kzero (H.nsmul_mem hy _) (by rw[mn',h,(c.toThin.pow _).2])
   have he:p•X-y∈kerf f:=by change f _=0;rw[mS',mn',h,ss']
   rw[c.toTiny.lineker c.ez c.nx] at he
   obtain⟨i,hi⟩:=he
   change i•(p^2:ℕ)•X=p•X-y at hi
   have hz:=(c.toTiny.kerSoc c.ez).2
   have e:=ca' (fun t=>p•t) hi
   rw[sc' p i,hz,sz0,smul_sub,ht,s0',←ms0,←sq] at e
   exact c.nx e.symm
variable [b:Be p]
include b
lemma line:lLayer p Q 2≠lsoc p Q:=by
 have:=c.toThin.small.finite
 intro he
 have t:p•f X∈lLayer p Q 2:=he▸c.toThin.pow _
 exact c.img.2 (Bg.mp t.1 _ (HW (by rw[c.img.1,c.toThin.card,←pad])))
lemma nonabelian (h5:5≤ p) (he:∀a∈H,p•a=0):
   ∃a∈H,∃b∈H,⁅a,b⁆≠0:=by
 by_contra! ha
 let A:=(H.map f).toSubmodule.toAddSubgroup
 let z:=p•f X
 have hz:=c.toThin.pow (f X)
 let D:=A⊔zmultiples z
 have ca:nC A=p^3:=c.img.1
 have cd:nC D=p^4:=(HP (A:=A) c.img.2
   (by rw[hz.2];exact A.zero_mem)).trans (by rw[ca,←psc])
 apply c.toTiny.noElem h5 D cd
 · intro a h b k
   obtain⟨_,⟨x,hx,rfl⟩,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp h
   obtain⟨_,⟨y,hy,rfl⟩,_,⟨j,rfl⟩,rfl⟩:=mem_sup.mp k
   change ⁅f x+i•z,f y+j•z⁆=0
   rw[adl,zsl,hz.1,sz0,a0',lad,lzs,←lie_skew (f x) z,hz.1,ngz,
     sz0,a0',←f.map_lie,ha _ hx _ hy,m0']
 · intro a h
   obtain⟨_,⟨x,hx,rfl⟩,_,⟨i,rfl⟩,rfl⟩:=mem_sup.mp h
   change p•(f x+i•z)=0
   rw[sa',←mn',he _ hx,m0',sc',hz.2,sz0,a0']
end Comp
end High
namespace High.Comp
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
 {X:L} {H:LieSubalgebra ℤ L} (c:Comp p f X H)
include c
lemma tors {u:L} (h:p•u=0):∃v∈H,p•v=0∧∃j:ℤ,u=j•(p^2:ℕ)•X+v:=by
 obtain⟨i,v,hv,rfl⟩:=c.hs.1 u
 rw[sa'] at h
 have t:p•(i•X)=0:=by
   rw[←nzs,←ms0]
   apply c.hs.2
   rw[ms0,nzs,eq_neg_of_add_eq_zero_left h]
   exact H.neg_mem (H.nsmul_mem hv p)
 rw[t,za'] at h
 obtain⟨j,rfl⟩:=ht3 c.nx c.px t
 exact⟨v,hv,h,j,by rw[mc' ((p:ℤ)^2),ms0,←ipw,nzs]⟩
lemma force [Be p] (h5:5≤ p):∃T∈H,p•⁅X,T⁆≠0:=by
 have:=c.root.small.finite
 by_contra! hn
 have h (a:L) (ha:a∈H) (u:L):p•⁅a,u⁆=0:=by
   obtain⟨i,d,hd,rfl⟩:=c.hs.1 u
   rw[lad,lzs,←lie_skew a X,sa',sc' p i,smul_neg,hn _ ha,ngz,sz0,
     Hz c.root.small.five H c.hc ha hd,za']
 have he (a:L) (ha:a∈H):p•a=0:=c.kzero (H.nsmul_mem ha _)
   (c.toTiny.only h5 c.line ⟨by rw[p1'];exact BL c.root.small _,
     fun u=>by rw[nsmul_lie,h _ ha],by rw[←ms0,←sq,c.hp2 ha]⟩)
 let D:=AddSubgroup.closure {z:L | ∃a∈H,∃b∈H,⁅a,b⁆=z}
 have dh:D≤ H.toSubmodule.toAddSubgroup:=by
   apply (AddSubgroup.closure_le _).mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   exact H.lie_mem ha hb
 have dw:D≤ lFr p L:=by
   apply (AddSubgroup.closure_le _).mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   exact BM c.root.small a b
 have dd (u:L) (hu:u∈D) (y:L):⁅u,y⁆∈D:=by
   let g:L→+L:=⟨⟨fun a=>⁅a,y⁆,zero_lie y⟩,fun _ _=>adl _ _ _⟩
   suffices D≤ D.comap g from this hu
   apply (AddSubgroup.closure_le _).mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   change ⁅⁅a,b⁆,y⁆∈D
   obtain⟨s,hs,-,i,es⟩:=c.tors (h a ha y)
   obtain⟨t,ht,-,j,et⟩:=c.tors (h b hb y)
   rw[←sub_eq_iff_eq_add.mpr (leibniz_lie a b y),es,et,lad,lad,lzs,lzs,
     ←lie_skew a ((p^2:ℕ)•X),←lie_skew b ((p^2:ℕ)•X),Hd c.root.small,
     Hd c.root.small,ngz,sz0,sz0,za',za']
   exact D.sub_mem (AddSubgroup.subset_closure ⟨a,ha,t,ht,rfl⟩) (AddSubgroup.subset_closure ⟨b,hb,s,hs,rfl⟩)
 obtain⟨a,ha,b,hb,hnc⟩:=c.nonabelian h5 he
 have h1:nC (⊥:AddSubgroup L)< nC D:=by
   by_contra! hi
   have e:=eq_of_le_of_card_ge bot_le hi
   exact hnc (show ⁅a,b⁆∈(⊥:AddSubgroup L) from e.symm▸(show ⁅a,b⁆∈D from
     AddSubgroup.subset_closure ⟨a,ha,b,hb,rfl⟩))
 obtain⟨z,hz,hn,hc⟩:=HU c.root.small.five dd h1
 exact hn (c.kzero (dh hz) (c.toTiny.only h5 c.line ⟨by rw[p1'];exact dw hz,hc,he _ (dh hz)⟩))
end High.Comp
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
structure Flat (p:ℕ) (L:Type) [LieRing L]:Prop where
 pow:∀x:L,p•x∈lsoc p L
 br:∀x y:L,p•⁅x,y⁆=0
abbrev K (p:ℕ) (L:Type) [LieRing L]:=(pm p L).ker
abbrev Char (p:ℕ) (L:Type) [LieRing L]:=K p L→+Fp p
namespace Flat
variable (h:Flat p L)
def P (h:Flat p L) (u:Char p L):L→+Fp p:=
 u.comp ((pm p L).codRestrict (K p L) (fun x=>(h.pow x).2))
def B (h:Flat p L) (u:Char p L) (x y:L):=u ⟨⁅x,y⁆,h.br x y⟩
def q (h:Flat p L) (u v:Char p L) (x y z:L):=
 h.P u x*h.B v y z+h.P u y*h.B v z x+h.P u z*h.B v x y
lemma badd (u:Char p L) (x y z:L):h.B u (x+y) z=h.B u x z+h.B u y z:=by
 unfold B
 rw[←mA']
 exact ca' u (se' (adl x y z))
lemma bopp (u:Char p L) (x y:L):h.B u x y=-h.B u y x:=by
 unfold B
 rw[←mN']
 exact ca' u (se' (by exact (neg_eq_iff_eq_neg.mp (lie_skew y x))))
lemma qcy (u v:Char p L) (x y z:L):h.q u v x y z=h.q u v y z x:=by unfold q;ring
lemma qsw (u v:Char p L) (x y z:L):h.q u v x y z=-h.q u v y x z:=by
 unfold q
 rw[h.bopp v y z,h.bopp v z x,h.bopp v x y]
 ring
lemma qsame (u v:Char p L) (x y:L):h.q u v x x y=0:=by
 have e:h.B v x x=0:=by unfold B;rw[show (⟨⁅x,x⁆,h.br x x⟩:K p L)=0 from se' (lie_self x),m0']
 unfold q
 rw[e,h.bopp v x y]
 ring
lemma qmap (u v:Char p L) (y z:L):∃g:L→+Fp p,(∀x,g x=h.q u v x y z)∧lsoc p L≤ g.ker:=by
 have a (x t:L):h.q u v (x+t) y z=h.q u v x y z+h.q u v t y z:=by
   unfold q
   rw[mA',h.badd,h.bopp v z (x+t),h.badd,h.bopp v z x,h.bopp v z t]
   ring
 have b (x:L) (hx:x∈lsoc p L):h.q u v x y z=0:=by
   have t:h.P u x=0:=by
     change u ⟨p•x,_⟩=0
     exact (ca' u (show (⟨p•x,(h.pow x).2⟩:K p L)=0 from se' hx.2)).trans (m0' u)
   have s (a:L):h.B v x a=0:=by
     unfold B
     rw[show (⟨⁅x,a⁆,h.br x a⟩:K p L)=0 from se' (hx.1 a),m0']
   unfold q
   rw[t,h.bopp v z x,s,s]
   ring
 exact⟨⟨⟨fun x=>h.q u v x y z,b 0 (zero_mem _)⟩,a⟩,fun _=>rfl,fun x hx=>b x hx⟩
lemma qspan [Finite L] (cs:nC (lsoc p L)=p^3) (cl:nC L=p^6):
   ∃x y z:L,∀u v:Char p L,h.q u v x y z=0→∀a b c,h.q u v a b c=0:=by
 let S:=lsoc p L
 have ext (A:AddSubgroup L) (n:ℕ) (hn:n<6) (ca:nC A=p^n) (ha:S≤ A):
     ∃x:L,nC (A⊔zmultiples x:AddSubgroup L)=p^(n+1):=by
   obtain⟨x,_,hx⟩:=outside (A:=A) (B:=⊤) (by rw[ca,card_top,cl];exact npt hp.out.one_lt hn)
   exact⟨x,by rw[HP hx (ha (h.pow _)),ca,←psc]⟩
 obtain⟨x,cx⟩:=ext S 3 (by decide) cs le_rfl
 obtain⟨y,cy⟩:=ext _ 4 (by decide) cx le_sup_left
 obtain⟨z,cz⟩:=ext _ 5 (by decide) cy (le_sup_left.trans le_sup_left)
 have t:=eq_top_of_card_eq _ (cz.trans cl.symm)
 refine⟨x,y,z,?_⟩
 intro u v he
 have span (b c:L) (a:L) (hx:h.q u v x b c=0) (hy:h.q u v y b c=0)
     (hz:h.q u v z b c=0):h.q u v a b c=0:=by
   obtain⟨g,hg,hs⟩:=h.qmap u v b c
   have h0:(⊤:AddSubgroup L)≤ g.ker:=t▸(show S⊔zmultiples x⊔zmultiples y⊔zmultiples z≤ g.ker from
     sup_le (sup_le (sup_le hs (zmultiples_le.mpr ((hg x).trans hx))) (zmultiples_le.mpr ((hg y).trans hy)))
     (zmultiples_le.mpr ((hg z).trans hz)))
   rw[←hg];exact h0 (mem_top _)
 have pair (x y z:L) (sp:∀a b c,h.q u v x b c=0→ h.q u v y b c=0→
     h.q u v z b c=0→ h.q u v a b c=0) (e:h.q u v x y z=0) (a:L):
     h.q u v a x y=0:=sp a x y (h.qsame _ _ _ _) (by rw[h.qsw,h.qcy,h.qsame,ngz]) (by rwa[h.qcy])
 have p1:=pair x y z (fun a b c=>span b c a) he
 have p2:=pair y z x (fun a b c i j k=>span b c a k i j) (by rwa[←h.qcy u v x y z] )
 have p3:=pair z x y (fun a b c i j k=>span b c a j k i) (by rw[h.qcy];exact he)
 intro a b c
 apply span
 all_goals rw[h.qcy];apply span
 all_goals
   first | rw[h.qcy,h.qcy,h.qsame] | rw[h.qcy,p1] | rw[h.qcy,p2] | rw[h.qcy,p3]
         | rw[h.qsw,p1,ngz] | rw[h.qsw,p2,ngz] | rw[h.qsw,p3,ngz]
end Flat
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
lemma Wc {V:Type} [AddCommGroup V] [Module (Fp p) V] (z:V) {A:AddSubgroup V} (hz:z∉A):
   ∃u:V→+Fp p,u z≠0∧∀a∈A,u a=0:=by
 let B:=AddSubgroup.toZModSubmodule p A
 obtain⟨f,hf,he⟩:=Submodule.exists_dual_map_eq_bot_of_notMem (show z∉B from hz) inferInstance
 exact⟨f.toAddMonoidHom,hf,fun y hy=>(Submodule.mem_bot (R:=Fp p)).mp
   (he▸(show f y∈B.map f from⟨y,hy,rfl⟩))⟩
lemma Wd (z:K p L) {A:AddSubgroup L} (hz:z.val∉A):
   ∃u:Char p L,u z≠0∧∀a:K p L,a.val∈A→ u a=0:=by
 let m:Module (Fp p) (K p L):=AddCommGroup.zmodModule (fun a=>se' a.property)
 exact Wc (p:=p) z (A:=A.comap (K p L).subtype) hz
def van (u:Char p L):AddSubgroup L:=u.ker.map (K p L).subtype
lemma vanish {u:Char p L} {z:K p L}:z.val∈van u↔u z=0:=
 ⟨fun⟨_,ha,e⟩=>(show _=z from se' e)▸ha,fun hz=>⟨z,hz,rfl⟩⟩
namespace Flat
variable (h:Flat p L)
def Test (h:Flat p L) (u:Char p L):Prop:=
 ∃A:LieSubalgebra ℤ L,lindex A=p∧(∀x∈A,h.P u x=0)∧
   ∀x∈A,∀y∈A,h.B u x y=0
lemma hyper [Finite L] (u:Char p L) (x:L) (hx:h.P u x≠0):(h.P u).ker.index=p:=by
 rw[index_ker]
 have e:addOrderOf (h.P u x)=p:=by
   have hz:p•h.P u x=0:=by rw[nsmul_eq_mul,ZMod.natCast_self,zm0]
   simpa using Hf (p:=p) (n:=0) (x:=h.P u x) (by simpa using hx) (by simpa using hz)
 exact lanti ((card_le_of_le (show (h.P u).range≤⊤ from le_top)).trans_eq
   (card_top.trans (ncz _))) (e.symm.trans_le (Nat.le_of_dvd Nat.card_pos
     ((h.P u).range.addOrderOf_dvd_natCard (show h.P u x∈_ from⟨x,rfl⟩))))
lemma of_q [Finite L] (u:Char p L) (x:L) (hx:h.P u x≠0)
   (hz:∀a b c,h.q u u a b c=0):h.Test u:=by
 let A:=asSub (h.P u).ker (fun a _ b _=>by
   change u (⟨p•⁅a,b⁆,(h.pow _).2⟩:K p L)=0
   rw[show (⟨p•⁅a,b⁆,(h.pow _).2⟩:K p L)=0 from se' (h.br a b),m0'])
 refine⟨A,(BI A).trans (h.hyper u x hx),fun _ ha=>ha,fun a ha b hb=>?_⟩
 have t:=hz x a b
 unfold q at t
 rw[show h.P u a=0 from ha,show h.P u b=0 from hb,zm0,zm0,a0',a0'] at t
 exact (me0.mp t).resolve_left hx
lemma bsub (u:Char p L) (x y z:L) (i j:ℤ):
   h.B u (i•x-j•y) z=(i:Fp p)*h.B u x z-(j:Fp p)*h.B u y z:=by
 unfold B
 rw[←zsmul_eq_mul,←zsmul_eq_mul,←mz',←mz',←mS']
 exact ca' u (se' (by change ⁅i•x-j•y,z⁆=i•⁅x,z⁆-j•⁅y,z⁆;rw[sub_lie,zsl,zsl]))
lemma to_q [Finite L] {u:Char p L} (t:h.Test u) (x y z:L):h.q u u x y z=0:=by
 obtain⟨A,hi,ha,hb⟩:=t
 have aux (x y z:L) (hx:h.P u x≠0):h.q u u x y z=0:=by
   have eq:A.toSubmodule.toAddSubgroup=(h.P u).ker:=by
     apply eq_of_le_of_card_ge (fun a h=>ha a h)
     apply le_of_mul_le_mul_left _ hp.out.pos
     change p*nC (h.P u).ker≤ p*nC A
     exact le_of_eq (by simpa only[h.hyper u x hx,hi] using
       ((h.P u).ker.index_mul_card.trans (Bh A).symm))
   let i (a:L):=((h.P u a).val:ℤ)
   have ei (a:L):(i a:Fp p)=h.P u a:=by simp[i]
   have mem (a:L):i x•a-i a•x∈A:=by
     change _∈A.toSubmodule.toAddSubgroup
     rw[eq,AddMonoidHom.mem_ker,mS',mz',mz',zsmul_eq_mul,zsmul_eq_mul,ei,ei,mc',ss']
   have hz:=hb _ (mem y) _ (mem z)
   have e:h.B u x x=0:=by unfold B;rw[show (⟨⁅x,x⁆,h.br x x⟩:K p L)=0 from se' (lie_self x),m0']
   rw[h.bsub,h.bopp u y,h.bopp u x,h.bsub,h.bsub,e,h.bopp u z y,ei,ei,ei] at hz
   apply (me0.mp (show h.P u x*h.q u u x y z=0 from ?_)).resolve_left hx
   unfold q
   linear_combination hz
 by_cases hx:h.P u x=0
 · by_cases hy:h.P u y=0
   · by_cases hz:h.P u z=0
     · simp[q,hx,hy,hz]
     · rw[←h.qcy];exact aux _ _ _ hz
   · rw[h.qcy];exact aux _ _ _ hy
 · exact aux _ _ _ hx
end Flat
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] [b:Be p] {L Q:Type} [LieRing L] [LieRing Q]
lemma We [Finite L] (A:LieSubalgebra ℤ L) (B:AddSubgroup L)
   (ha:∀x∈A,p•x∈B) (hb:∀x∈A,∀y∈A,⁅x,y⁆∈B)
   {z:L} (hz:z∈linvis L (p^2)) (hi:lindex A=p):z∈B:=by
 have hz':=Bg.mp hz A (hi.trans_le (nsp (by decide) _))
 have h:(⟨z,hz'⟩:A)∈lFr p A:=by
   apply Bg.mpr
   intro T ht
   have e:lindex (T.map A.incl)≤ p^2:=by
     rw[BO,hi,sq];exact nmr _ ht
   obtain⟨y,hy,he⟩:=Bg.mp hz _ e
   exact (show y=(⟨z,hz'⟩:A) from se' he)▸hy
 exact BK (L:=A) (A:=B.comap (A.incl:A→+L)) (p:=p)
   (fun x=>ha x x.property) (fun x y=>hb x x.property y y.property) h
namespace Flat
variable (h:Flat p L)
include b
lemma Wf (s:Bf p L) (z:K p L) (hfr:z.val∈lFr p L)
   (hn:z.val∉linvis L (p^2)):∃u:Char p L,u z≠0∧h.Test u:=by
 have:=s.finite
 rw[BR s hfr] at hn
 push Not at hn
 obtain⟨A,hi,hz,hn⟩:=hn
 let B:=(lFr p A).map A.toSubmodule.toAddSubgroup.subtype
 have ho:z.val∉B:=by
   rintro⟨a,ha,e⟩
   exact hn ((show a=(⟨z.val,hz⟩:A) from se' e)▸ha)
 obtain⟨u,hu,he⟩:=Wd z ho
 exact⟨u,hu,A,hi,fun x hx=>he _ ⟨_,BL (s.subalgebra A) ⟨x,hx⟩,rfl⟩,
   fun x hx y hy=>he _ ⟨_,BM (s.subalgebra A) ⟨x,hx⟩ ⟨y,hy⟩,rfl⟩⟩
lemma Wg [Finite L] {u:Char p L} (t:h.Test u) {z:K p L}
   (hz:z.val∈linvis L (p^2)):u z=0:=by
 obtain⟨A,hi,hp,hb⟩:=t
 exact vanish.mp (We A _ (fun x hx=>vanish.mpr (hp x hx:u ⟨p•x,(h.pow _).2⟩=0))
   (fun x hx y hy=>vanish.mpr (hb x hx y hy:u ⟨⁅x,y⁆,h.br _ _⟩=0)) hz hi)
end Flat
variable {f:L→ₗ⁅ℤ⁆ Q} (w:Tiny p f)
include w
lemma Tiny.project (h:Flat p L) (all:lLayer p Q 2=lsoc p Q) {u:Char p L} (t:h.Test u)
   (hk:kerf f≤ van u) {z:K p L} (hz:f z∈lsoc p Q):u z=0:=by
 have:=w.toThin.small.finite
 have:=w.root.small.finite
 obtain⟨A,hi,ha,hb⟩:=t
 have hidx:lindex (A.map f)=p:=by
   have he:kerf f≤ A.toSubmodule.toAddSubgroup:=fun x hx=>
     Bg.mp (w.fr _ hx) _ hi.le
   rw[BI] at hi ⊢
   change (A.toSubmodule.toAddSubgroup.map (f:L→+Q)).index=p
   rw[index_map,sup_eq_left.mpr he,AddMonoidHom.range_eq_top.mpr w.surj,index_top,mo1,hi]
 have hd:f z∈linvis Q (p^2):=(show f z∈lLayer p Q 2 by rwa[all]).1
 have e:f z∈(van u).map (f:L→+Q):=by
   apply We (A.map f) _ _ _ hd hidx
   · rintro _ ⟨a,ha',rfl⟩
     exact⟨p•a,vanish.mpr (ha a ha':u ⟨p•a,(h.pow _).2⟩=0),mn' f _ _⟩
   · rintro _ ⟨a,ha',rfl⟩ _ ⟨d,hd',rfl⟩
     exact⟨⁅a,d⁆,vanish.mpr (hb a ha' d hd':u ⟨⁅a,d⁆,h.br _ _⟩=0),f.map_lie _ _⟩
 change z.val∈((van u).map (f:L→+Q)).comap (f:L→+Q) at e
 rw[comap_map_eq,sup_eq_left.mpr hk] at e
 exact vanish.mp e
end High
namespace High.Flat
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] (h:Flat p L)
lemma expand (u v w:Char p L) (x y z:L) (a b:Fp p):
   h.q (w+a•u+b•v) (w+a•u+b•v) x y z=
   h.q w w x y z+b*(h.q w v x y z+h.q v w x y z)+b^2*h.q v v x y z+
   a*(h.q w u x y z+h.q u w x y z+b*(h.q u v x y z+h.q v u x y z))+a^2*h.q u u x y z:=by
 simp only[q,P,B,AddMonoidHom.comp_apply,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,sm']
 ring
lemma cone (h5:5≤ p) (x y z:L) (u v w:Char p L) (d e:K p L)
   (hu:h.q u u x y z=0) (hv:h.q v v x y z=0)
   (hdu:u d=0) (hdv:v d=0) (hdw:w d≠0) (heu:u e=0) (hev:v e≠0)
   (hd:∃a:Fp p,h.q (a•u+v) (a•u+v) x y z≠0):
   ∃r s:Char p L,h.q r r x y z=0∧h.q s s x y z=0∧
     r d≠0∧r d=s d∧r e≠s e:=by
 let k:=h.q u v x y z+h.q v u x y z
 have hk:k≠0:=by
   intro h0
   obtain⟨a,ha⟩:=hd
   apply ha
   have e:=h.expand u v 0 x y z a 1
   rw[za',os1,hu,hv,show h.q u v x y z+h.q v u x y z=0 from h0] at e
   simpa[q,P,B] using e
 let t:=h.q w u x y z+h.q u w x y z
 let l:=h.q w v x y z+h.q v w x y z
 let i:=(1-t)/k
 let j:=(1+1-t)/k
 have nij:i≠j:=by
   intro e
   have ee:=ca' (·*k) e
   dsimp only[i,j] at ee
   rw[dmc _ hk,dmc _ hk,sub_left_inj] at ee
   exact on0 (α:=Fp p) (by linear_combination-ee)
 have aux (b:Fp p) (hb:t+b*k≠0):
     ∃r:Char p L,h.q r r x y z=0∧r d=w d∧r e=w e+b*v e:=by
   let a:=-(h.q w w x y z+b*l)/(t+b*k)
   refine⟨w+a•u+b•v,?_,?_,?_⟩
   · rw[h.expand,hu,hv,mu0,mu0,a0',a0']
     change h.q w w x y z+b*l+(-(h.q w w x y z+b*l)/(t+b*k))*(t+b*k)=0
     rw[dmc _ hb,add_neg_cancel]
   · simp[hdu,hdv]
   · simp[heu]
 obtain⟨r,hr,rd,re⟩:=aux i (by unfold i;rw[dmc _ hk,acm,sub_add_cancel];exact on0)
 obtain⟨s,hs,sd,se⟩:=aux j (by
   unfold j;rw[dmc _ hk,acm,sub_add_cancel]
   rw[one_add_one_eq_two,←Nat.cast_ofNat]
   exact fun h=>(Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by omega:2< p)) ((ZMod.natCast_eq_zero_iff _ _).mp h))
 refine⟨r,s,hr,hs,by rwa[rd],rd.trans sd.symm,fun he=>nij ?_⟩
 rw[re,se,add_right_inj] at he
 exact mul_right_cancel₀ hev he
end High.Flat
namespace High.Tiny
open AddSubgroup
variable {p:ℕ} [hp:PP p] [b:Be p] {L Q:Type} [LieRing L] [LieRing Q]
 {f:L→ₗ⁅ℤ⁆ Q} (w:Tiny p f) (h5:5≤ p) (h:Flat p L)
include w h5 h b
lemma full:lLayer p Q 2=lsoc p Q:=
 w.forceFull h5 (fun x=>by rw[sq,ms0];exact (h.pow x).2)
lemma Wh {z:L} (hz:f z∈lsoc p Q):∃a:L,z-p•a∈kerf f:=by
 rw[←w.toThin.full h5 (w.full h5 h)] at hz
 obtain⟨t,ht⟩:=hz
 obtain⟨a,rfl⟩:=w.surj t
 exact⟨a,by change f _=0;rw[mS',mn',sez];exact ht.symm⟩
omit h5 h b in
lemma Wi {z:L} (hz:z∈lsoc p L):f z∈lsoc p Q:=by
 refine⟨fun x=>?_,by rw[←mn',hz.2,m0']⟩
 obtain⟨y,rfl⟩:=w.surj x
 rw[←f.map_lie,hz.1,m0']
lemma Wj {z:L} (hz:z∈lsoc p L):z∈lFr p L:=by
 obtain⟨a,ha⟩:=w.Wh h5 h (w.Wi hz)
 exact (sub_add_cancel z (p•a))▸(lFr p L).add_mem (w.fr _ ha) (BL w.root.small a)
lemma Wk:nC (lsoc p L)=p^3:=by
 have eq:(lsoc p L).map (f:L→+Q)=lsoc p Q:=by
   refine lanti ?_ ?_
   · rintro _ ⟨z,hz,rfl⟩;exact w.Wi hz
   · intro x hx
     obtain⟨z,rfl⟩:=w.surj x
     obtain⟨a,ha⟩:=w.Wh h5 h hx
     exact⟨z,by simpa using (lsoc p L).add_mem (w.kerSoc ha) (h.pow a),rfl⟩
 have t:=mapcard (f:L→+Q) (lsoc p L)
 rw[eq,inf_eq_right.mpr w.kerSoc,w.ck,w.toThin.soc,←pow_succ'] at t
 exact t.symm
lemma diff {u:Char p L} (hu:∀x,h.P u x=0) (hk:kerf f≤ van u)
   {z:K p L} (hz:z.val∈lsoc p L):u z=0:=by
 obtain⟨a,ha⟩:=w.Wh h5 h (w.Wi hz)
 apply vanish.mp
 have hv:p•a∈van u:=vanish.mpr (hu a:u ⟨p•a,(h.pow a).2⟩=0)
 simpa using (van u).add_mem (hk ha) hv
lemma const {u v:Char p L} (hu:∀x,h.P u x=0) (hv:∀x,h.P v x=0)
   {d:K p L} (hd:d.val∈lsoc p L) (hne:u d≠0) (he:u d=v d)
   {e:K p L} (hs:e.val∈lsoc p L):u e=v e:=by
 obtain⟨a,ha⟩:=w.Wh h5 h (w.Wi hd)
 let t:K p L:=⟨p•a,(h.pow a).2⟩
 have ht:u t=0:=hu a
 have ht':v t=0:=hv a
 have hd0:d.val-p•a≠0:=fun h0=>hne ((ca' u (show d=t from se'
   (sez.mp h0))).trans ht)
 have hk:kerf f≤ van (u-v):=by
   rw[w.lineker ha hd0]
   apply zmultiples_le.mpr
   apply (vanish (z:=d-t)).mpr
   rw[AddMonoidHom.sub_apply,mS',mS',ht,ht',he,ss']
 exact sez.mp (w.diff h5 h (u:=u-v)
   (fun x=>by change h.P u x-h.P v x=0;rw[hu,hv,ss']) hk hs)
lemma detect (d:K p L) (hd:d.val∈lLayer p L 2) (hn:d≠0):
   ∃e:K p L,e.val∈lsoc p L∧∃u v:Char p L,
     h.Test u∧h.Test v∧u e=0∧v e≠0∧∃a:K p L,a.val∈lsoc p L∧u a≠0:=by
 have:=w.root.small.finite
 let S:=lsoc p L
 have aux (A:AddSubgroup L) (ha:A≤ S) (ca:p^2≤ nC A):
     ∃x:K p L,x.val∈A∧∃u:Char p L,u x≠0∧h.Test u:=by
   have hne:d.val≠0:=fun e=>hn (se' e)
   obtain⟨x,hx,ho⟩:=outside (A:=zmultiples d.val) (B:=A) (by
     rw[Nat.card_zmultiples,killed hne hd.2.2];exact lt_of_lt_of_le
       (by simpa using npt hp.out.one_lt (by decide:1<2)) ca)
   refine⟨⟨x,(ha hx).2⟩,hx,h.Wf w.root.small _ (w.Wj h5 h (ha hx)) ?_⟩
   intro he
   have t:=Hl w.root.small le_rfl hd hne hd hne ⟨he,ha hx⟩ ho
   rw[←mul_two] at t
   exact (w.lt.trans_le w.toThin.upper).not_ge t
 obtain⟨x,hx,u,hu,tu⟩:=aux S le_rfl (by unfold S;rw[w.Wk h5 h];exact npw hp.out.pos (by decide))
 let g:S→+Fp p:=u.comp (S.subtype.codRestrict (K p L) (fun a=>(show a.val∈lsoc p L from a.property).2))
 have cg:nC g.ker*nC g.range=p^3:=by
   rw[←index_ker,card_mul_index];exact w.Wk h5 h
 have le:nC g.range≤ p:=(card_le_of_le le_top).trans_eq (card_top.trans (ncz _))
 have lo:p^2≤ nC (g.ker.map S.subtype):=by
   rw[card_map_of_injective (show Injective S.subtype from Subtype.val_injective)]
   apply le_of_mul_le_mul_right _ hp.out.pos
   rw[←psc,←cg];exact nml _ le
 obtain⟨e,he,v,hv,tv⟩:=aux _ (map_subtype_le _) lo
 refine⟨e,map_subtype_le _ he,u,v,tu,tv,?_,hv,x,hx,hu⟩
 obtain⟨a,ha,ea⟩:=he
 exact (ca' u (show e=⟨a.val,(show a.val∈lsoc p L from a.property).2⟩ from se' ea.symm)).trans ha
end High.Tiny
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] [b:Be p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
include b
lemma Tiny.noFlat (w:Tiny p f) (h5:5≤ p) (h:Flat p L):False:=by
 have:=w.root.small.finite
 obtain⟨x,y,z,span⟩:=h.qspan (w.Wk h5 h) w.root.1
 obtain⟨d0,hd0,hn0⟩:=w.hard h5
 let d:K p L:=⟨d0,hd0.2.2⟩
 have hd:d.val∈lLayer p L 2:=hd0
 obtain⟨e,he,u,v,tu,tv,heu,hev,a,ha,hau⟩:=w.detect h5 h d hd (fun hh=>hn0 (ca' Subtype.val hh))
 obtain⟨r,hr,-⟩:=Wd d (A:=⊥) hn0
 obtain⟨n,hns,hnf,hn⟩:=w.toHo.centralKernel
 let m:K p L:=⟨n,hns.2.2⟩
 have um:u m≠0:=by
   intro h0
   have le:kerf f≤ van u:=by rw[w.lineker hnf hn];exact zmultiples_le.mpr (vanish.mpr h0)
   exact hau (w.project h (w.full h5 h) tu le (w.Wi ha))
 have bad:∃k:Fp p,h.q (k•u+v) (k•u+v) x y z≠0:=by
   let k:=-v m/u m
   refine⟨k,?_⟩
   intro hq
   let g:=k•u+v
   have hg:g e≠0:=by simp[g,heu,hev]
   have h0:g m=0:=by simp[g,k,sm',dmc _ um]
   · have le:kerf f≤ van g:=by rw[w.lineker hnf hn];exact zmultiples_le.mpr (vanish.mpr h0)
     by_cases t:∀x,h.P g x=0
     · exact hg (w.diff h5 h t le he)
     · push Not at t
       obtain⟨x,hx⟩:=t
       exact hg (w.project h (w.full h5 h) (h.of_q _ _ hx (span _ _ hq)) le (w.Wi he))
 obtain⟨s,t,hs,ht,hsd,hde,hne⟩:=h.cone h5 x y z u v r d e (h.to_q tu _ _ _) (h.to_q tv _ _ _)
   (h.Wg tu hd.1) (h.Wg tv hd.1) hr heu hev bad
 have pw (g:Char p L) (hq:h.q g g x y z=0) (hg:g d≠0) (a:L):h.P g a=0:=by
   by_contra hn'
   exact hg (h.Wg (h.of_q _ a hn' (span _ _ hq)) hd.1)
 exact hne (w.const h5 h (pw _ hs hsd) (pw _ ht (hde▸hsd)) hd.2 hsd hde he)
end High
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
 {X T Y:L} {H:LieSubalgebra ℤ L}
structure Wl (p:ℕ) (f:L→ₗ⁅ℤ⁆ Q) (X T Y:L) (H:LieSubalgebra ℤ L):Prop extends Comp p f X H where
 ht:T∈H
 hy:Y∈H
 py:p•Y=0
 ny:Y∉zmultiples T
 norm:p•⁅X,T⁆=(p^2:ℕ)•X
lemma Comp.triad [Be p] (c:Comp p f X H) (h5:5≤ p):∃T Y,Wl p f X T Y H:=by
 have:=c.root.small.finite
 obtain⟨t,ht,hn⟩:=c.force h5
 have e:f (p•⁅X,t⁆)=0:=by rw[mn',f.map_lie,←nsmul_lie,(c.toThin.pow _).1]
 obtain⟨i,hi⟩:=(c.toTiny.lineker e hn).le (show (p^2:ℕ)•X∈kerf f from c.ez)
 change i•p•⁅X,t⁆=_ at hi
 let T:=i•t
 have ht':T∈H:=H.smul_mem _ ht
 have ht0:p•⁅X,T⁆=(p^2:ℕ)•X:=by unfold T;rw[lzs,sc',hi]
 have hn':p•T≠0:=fun h=>c.nx (by rw[←ht0,←lie_nsmul,h,lie_zero])
 have ct:nC (zmultiples T)=p^2:=by
   rw[Nat.card_zmultiples];exact Hf (n:=1) (by simpa) (c.hp2 ht')
 obtain⟨B,ib,sp⟩:=split (p:=p) (n:=1) (A:=H) (x:=⟨T,ht'⟩)
   (fun a=>se' (c.hp2 a.property)) (by rw[p1'];exact fun h=>hn' (ca' Subtype.val h))
 have cb:nC B=p:=by
   apply Nat.eq_of_mul_eq_mul_left (ppo hp.out.pos 2)
   conv_lhs=>rw[←ib]
   rw[index_mul_card,c.hc,←psc]
 obtain⟨y,hy,hne⟩:=outside (B:=B) (A:=⊥) (by rw[card_bot,cb];exact hp.out.one_lt)
 refine⟨T,y,c,ht',y.property,?_,?_,ht0⟩
 · exact ca' Subtype.val (show p•y=0 from adz'.mp
     ((B.addOrderOf_dvd_natCard hy).trans cb.dvd))
 · rintro⟨j,hj⟩
   have hj':j•(⟨T,ht'⟩:H)=y:=se' hj
   exact hne (hj'▸sp.2 j (by rwa[hj']))
lemma Wm (h:Five L) {a x u:L} {k:ℤ} {D:AddSubgroup L} (hx:x∉D) (px:p•x=0) (du:u∈D) (da:⁅a,u⁆∈D)
   (e:⁅a,x⁆=u+k•x) (hu:⁅a,⁅a,u⁆⁆=0):k•x=0:=by
 let y:=⁅a,x⁆
 let z:=⁅a,y⁆
 have ey:z=⁅a,u⁆+k•y:=by unfold z y;conv_lhs=>rw[e,lad,lzs]
 have py:p•y=0:=by unfold y;rw[←lie_nsmul,px,lie_zero]
 have aux (v:L) (hn:v≠0) (hpv:p•v=0) (he:⁅a,v⁆=k•v):k•x=0:=by
   apply kill px
   exact (Int.dvd_neg.mp (Hy h a v (-k) (by rw[neg_smul,←lie_skew v a,he]) hn hpv))
 by_cases hk:(p:ℤ)∣k
 · exact kill px hk
 have h1:y∉D:=fun hv=>hk (HO hx (by rw[px];exact D.zero_mem)
   ((D.add_mem_cancel_left du).mp (e▸(show ⁅a,x⁆∈D from hv))))
 have hz:z≠0:=fun h0=>hk (HO h1 (by rw[py];exact D.zero_mem)
   ((D.add_mem_cancel_left da).mp (by rw[←ey,h0];exact D.zero_mem)))
 exact aux z hz (by unfold z;rw[←lie_nsmul,py,lie_zero])
     (by conv_lhs=>rw[ey,lad,hu,za',lzs])
end High
namespace High.Wl
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
 {X T Y:L} {H:LieSubalgebra ℤ L} (t:Wl p f X T Y H)
include t
lemma nt:p•T≠0:=fun h=>t.nx (by rw[←t.norm,←lie_nsmul,h,lie_zero])
lemma pt:p•p•T=0:=by rw[←ms0,←sq,t.hp2 t.ht]
lemma pz:p•(p^2:ℕ)•X=0:=(t.kerSoc t.ez).2
lemma cz (x:L):⁅x,(p^2:ℕ)•X⁆=0:=by rw[←lie_skew,(t.kerSoc t.ez).1,ngz]
lemma coords {a:L} (ha:p•a=0):
   ∃i j k:ℤ,a=i•(p^2:ℕ)•X+j•p•T+k•Y:=by
 have:=t.root.small.finite
 obtain⟨b,hb,pb,i,rfl⟩:=t.tors ha
 have ct:nC (zmultiples T)=p^2:=by
   rw[Nat.card_zmultiples];exact Hf (n:=1) (by rw[p1'];exact t.nt) (t.hp2 t.ht)
 have he:zmultiples T⊔zmultiples Y=H.toSubmodule.toAddSubgroup:=
   eq_of_le_of_card_ge (sup_le (zmultiples_le.mpr t.ht) (zmultiples_le.mpr t.hy)) (by
     rw[HP t.ny (by rw[t.py];exact zero_mem _),ct,←psc];exact t.hc.le)
 have hm:b∈zmultiples T⊔zmultiples Y:=he.ge hb
 obtain⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩:=mem_sup.mp hm
 change p•(j•T+k•Y)=0 at pb
 rw[sa',sc' p j,sc' p k,t.py,sz0,a0'] at pb
 obtain⟨l,rfl⟩:=Hw t.nt t.pt pb
 exact⟨i,l,k,by change _+(((p:ℤ)*l)•T+k•Y)=_;rw[mc',ms0,nzs,add_assoc]⟩
lemma outsideD:Y∉zmultiples ((p^2:ℕ)•X)⊔zmultiples (p•T):=by
 intro hm
 obtain⟨_,⟨i,hi⟩,_,⟨j,hj⟩,he⟩:=mem_sup.mp hm
 rw[←hi,←hj] at he
 change i•(p^2:ℕ)•X+j•p•T=Y at he
 have e:i•(p^2:ℕ)•X=0:=t.kzero
   (by rw[eq_sub_of_add_eq he];exact H.sub_mem t.hy (H.smul_mem _ (H.nsmul_mem t.ht _)))
   (by rw[mz',t.ez,sz0])
 rw[e,za'] at he
 exact t.ny (he▸(zmultiples T).zsmul_mem ((zmultiples T).nsmul_mem (mem_zmultiples _) p) j)
lemma act (a:L) (ha:⁅a,p•T⁆∈zmultiples ((p^2:ℕ)•X)):
   ∃i j:ℤ,⁅a,Y⁆=i•(p^2:ℕ)•X+j•p•T:=by
 obtain⟨i,j,k,e⟩:=t.coords (show p•⁅a,Y⁆=0 by rw[←lie_nsmul,t.py,lie_zero])
 obtain⟨l,hl⟩:=ha
 change l•(p^2:ℕ)•X=_ at hl
 have h0:k•Y=0:=by
   refine Wm t.root.small.five t.outsideD t.py ?_ ?_ e ?_
   · exact mem_sup.mpr ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
   · rw[lad,lzs,t.cz,sz0,za',lzs,←hl]
     exact mem_sup.mpr ⟨_,⟨j*l,ms0 _ _ _⟩,0,zero_mem _,a0' _⟩
   · rw[lad,lzs,t.cz,sz0,za',lzs,←hl,lzs,lzs,t.cz,sz0,sz0]
 exact⟨i,j,by rwa[h0,a0'] at e⟩
lemma brackets:⁅T,Y⁆=0∧∃d e:ℤ,⁅X,Y⁆=d•(p^2:ℕ)•X+e•p•T:=by
 obtain⟨d,e,hxy⟩:=t.act X (by rw[lie_nsmul,t.norm];exact mem_zmultiples _)
 refine⟨?_,d,e,hxy⟩
 obtain⟨l,k,hty⟩:=t.act T (by rw[lie_nsmul,lie_self,sz0];exact zero_mem _)
 have h0:l•(p^2:ℕ)•X=0:=t.kzero
   (by rw[eq_sub_of_add_eq hty.symm];exact H.sub_mem (H.lie_mem t.ht t.hy) (H.smul_mem _ (H.nsmul_mem t.ht _)))
   (by rw[mz',t.ez,sz0])
 rw[h0,za'] at hty
 obtain⟨i,j,c,hxt⟩:=t.coords (show p•(⁅X,T⁆-p•X)=0 by rw[smul_sub,t.norm,←ms0,←sq,ss'])
 have a:⁅⁅X,T⁆,Y⁆=0:=by
   rw[sub_eq_iff_eq_add.mp hxt]
   simp only[adl,zsl,←lie_skew Y ((p^2:ℕ)•X),t.cz,nsmul_lie,←lie_nsmul,
     t.py,lie_zero,lie_self,sz0,a0',za',ngz]
   rw[sq,ms0,t.py,sz0,lie_zero,sz0]
 have b:⁅T,⁅X,Y⁆⁆=0:=by rw[hxy,lad,lzs,t.cz,lzs,lie_nsmul,lie_self,sz0,sz0,sz0,a0']
 have eq:=leibniz_lie X T Y
 rw[a,b,a0',hty,lzs,lie_nsmul,t.norm] at eq
 rw[hty,kill t.pt (Hw t.nx t.pz eq)]
end High.Wl
namespace High
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q] {f:L→ₗ⁅ℤ⁆ Q}
 {X T Y:L} {H:LieSubalgebra ℤ L}
structure Wn (p:ℕ) {L:Type} [LieRing L] (X T Y:L) (c e:ℤ):Prop where
 card:nC L=p^6
 top:(p^2:ℕ)•X≠0
 px:(p^3:ℕ)•X=0
 pt:p•p•T=0
 py:p•Y=0
 xt:⁅X,T⁆=p•X+c•Y
 xy:⁅X,Y⁆=e•p•T
 ty:⁅T,Y⁆=0
 unit:(e:Fp p)≠0
namespace Wl
variable (t:Wl p f X T Y H)
include t
lemma unit {d e:ℤ} (hxy:⁅X,Y⁆=d•(p^2:ℕ)•X+e•p•T):(e:Fp p)≠0:=by
 have:=t.toThin.small.finite
 have:=t.root.small.finite
 intro he
 rw[kill t.pt ((ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he),a0'] at hxy
 let B:=(H.map f).toSubmodule.toAddSubgroup
 let A:=lsoc p Q⊓B
 have hy:f Y∈A:=by
   refine⟨⟨?_,by rw[←mn',t.py,m0']⟩,⟨Y,t.hy,rfl⟩⟩
   intro x
   obtain⟨u,rfl⟩:=t.surj x
   obtain⟨i,v,hv,rfl⟩:=t.hs.1 u
   have vspan:zmultiples T⊔zmultiples Y=H.toSubmodule.toAddSubgroup:=by
     apply eq_of_le_of_card_ge (sup_le (zmultiples_le.mpr t.ht) (zmultiples_le.mpr t.hy))
     rw[HP t.ny (by rw[t.py];exact zero_mem _),Nat.card_zmultiples,
       Hf (p:=p) (n:=1) (x:=T) (by rw[p1'];exact t.nt) (t.hp2 t.ht),←psc]
     exact t.hc.le
   obtain⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩:=mem_sup.mp (vspan.ge hv)
   change ⁅f Y,f (i•X+(j•T+k•Y))⁆=0
   rw[←f.map_lie,←lie_skew,adl,adl,zsl,zsl,zsl,lie_self,
     t.brackets.1,hxy,sz0,sz0,a0',a0',mN',mz',mz',t.ez,sz0,sz0,ngz]
 have ht:p•f T∈A:=⟨t.toThin.pow (f T) ,(H.map f).nsmul_mem ⟨T,t.ht,rfl⟩ _⟩
 have hn:p•f T≠0:=fun e=>t.nt (t.kzero (H.nsmul_mem t.ht _) (by rw[mn',e]))
 have ho:f Y∉zmultiples (p•f T):=by
   rintro⟨i,hi⟩
   change i•p•f T=f Y at hi
   have eq:Y-i•p•T=0:=t.kzero (H.sub_mem t.hy (H.smul_mem _ (H.nsmul_mem t.ht _)))
     (by rw[mS',mz',mn',hi,ss'])
   exact t.ny ((sez.mp eq).symm▸(zmultiples T).zsmul_mem ((zmultiples T).nsmul_mem (mem_zmultiples _) p) i)
 have cr:=Hj t.toThin.small ht hn hy ho
 have eq:A=lsoc p Q:=eq_of_le_of_card_ge inf_le_left (by
   rw[t.toThin.soc];exact (Nat.le_log_iff_pow_le hp.out.one_lt Nat.card_pos.ne').mp cr)
 exact t.img.2 ((eq.ge (t.toThin.pow (f X))).2)
lemma short:∃(x a y:L) (c e:ℤ),Wn p x a y c e:=by
 obtain⟨hty,d,e,hxy⟩:=t.brackets
 have he:=t.unit hxy
 obtain⟨j,b,c,hxt⟩:=t.coords (show p•(⁅X,T⁆-p•X)=0 by rw[smul_sub,t.norm,←ms0,←sq,ss'])
 let B:=b+c*d
 let x:=X+B•T
 let a:=T-j•p•T
 let y:=Y-d•p•T
 have pa:p•a=p•T:=by unfold a;rw[smul_sub,sc' p j,t.pt,sz0,s0']
 have px:(p^2:ℕ)•x=(p^2:ℕ)•X:=by
   unfold x;rw[sa',sc' (p^2:ℕ) B,t.hp2 t.ht,sz0,a0']
 refine⟨x,a,y,c,e,t.root.1,by rw[px];exact t.nx,by rw[pow_succ',ms0,px,t.pz],
   by rw[pa,t.pt],by unfold y;rw[smul_sub,t.py,sc' p d,t.pt,sz0,s0'],?_,?_,?_,he⟩
 · unfold x a y B
   rw[adl,lie_sub,lzs,lie_nsmul,t.norm,zsl,lie_sub,lzs,lie_nsmul,lie_self,
     sz0,sz0,s0',sz0,a0',sub_eq_iff_eq_add.mp hxt]
   module
 · rw[pa]
   unfold x y
   rw[adl,lie_sub,lzs,lie_nsmul,t.norm,zsl,lie_sub,lzs,lie_nsmul,lie_self,
     hty,sz0,sz0,s0',sz0,a0',hxy]
   abel
 · unfold a y
   simp only[sub_lie,lie_sub,zsl,lzs,nsmul_lie,lie_nsmul,lie_self,hty,sz0,s0']
end Wl
end High
namespace High.Wn
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {X T Y:L} {c e:ℤ}
 (h:Wn p X T Y c e)
include h
lemma pz:p•(p^2:ℕ)•X=0:=by rw[←ms0,←pow_succ',h.px]
lemma pxt:p•⁅X,T⁆=(p^2:ℕ)•X:=by
 rw[h.xt,sa',sc' p c,h.py,sz0,a0',←ms0,←sq]
lemma pxy:p•⁅X,Y⁆=0:=by rw[←lie_nsmul,h.py,lie_zero]
lemma nt:p•T≠0:=fun he=>h.top (by rw[←h.pxt,←lie_nsmul,he,lie_zero])
lemma yt:⁅Y,T⁆=0:=by rw[←lie_skew,h.ty,ngz]
lemma yx:⁅Y,X⁆=-(e•p•T):=by rw[←lie_skew,h.xy]
lemma tx:⁅T,X⁆=-(p•X+c•Y):=by rw[←lie_skew,h.xt]
lemma eval (a b d i j k:ℤ):
   ⁅a•X+b•T+d•Y,i•X+j•T+k•Y⁆=
   (a*j-i*b)•(p•X+c•Y)+(a*k-i*d)•e•p•T:=by
 simp only[adl,lad,zsl,lzs,h.yt,h.ty,h.yx,h.tx,h.xt,h.xy,lie_self,sz0]
 module
lemma central {a b d:ℤ} (hc:∀x:L,⁅x,a•X+b•T+d•Y⁆=0):
   (p:ℤ)^2∣a∧(p:ℤ)^2∣b∧(p:ℤ)∣d:=by
 have ht:=hc T
 rw[lad,lad,lzs,lzs,lzs,lie_self,h.ty,sz0,sz0,
   a0',a0',←lie_skew T X,smul_neg,neg_eq_zero] at ht
 have ho:addOrderOf ⁅X,T⁆=p^2:=
   Hf (n:=1) (by rw[p1',h.pxt];exact h.top)
     (by rw[sq,ms0,h.pxt,h.pz])
 rw[←addOrderOf_dvd_iff_zsmul_eq_zero,ho,ipw] at ht
 have hx:=hc X
 rw[lad,lad,lzs,lzs,lzs,lie_self,sz0,za'] at hx
 have hh:=ca' (fun z=>p•z) hx
 simp only[sa',sc' p b,sc' p d,h.pxt,h.pxy,sz0,a0'] at hh
 obtain⟨j,rfl⟩:=Hw h.top h.pz hh
 rw[mc' (p:ℤ),ms0,nzs,h.pxt,h.xy] at hx
 have hd:=ca' (fun z=>⁅X,z⁆) hx
 simp only[lad,lzs,lie_nsmul,lie_self,sz0,h.pxt,za',lie_zero] at hd
 rw[←ms0] at hd
 have dd:=((Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp (Hw h.top h.pz hd)).resolve_right
   (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h.unit)
 rw[←ms0 d,kill h.pt (dvd_mul_of_dvd_left dd _),a0'] at hx
 exact⟨ht,by rw[sq];exact mul_dvd_mul_left _ (Hw h.top h.pz hx),dd⟩
lemma test {a b d:ℤ} (hz:a•X+b•T+d•Y=0):
   (p:ℤ)^3∣a∧(p:ℤ)^2∣b∧(p:ℤ)∣d:=by
 obtain⟨-,hb,hd⟩:=h.central (a:=a) (b:=b) (d:=d) (by intro x;rw[hz,lie_zero])
 have bt:b•T=0:=by
   obtain⟨j,hj⟩:=hb
   rw[hj,mc',ms0,sq,ms0,nzs,nzs,h.pt,sz0]
 rw[bt,kill h.py hd,a0',a0',←addOrderOf_dvd_iff_zsmul_eq_zero,
   Hf h.top h.px,ipw] at hz
 exact⟨hz,hb,hd⟩
end High.Wn
namespace High.Mini
abbrev V:=ℤ×ℤ×ℤ
def red (p:ℕ):V→+ZMod (p^3)×ZMod (p^2)×Fp p:=AddMonoidHom.mk'
 (fun v=>(v.1,v.2.1,v.2.2)) (by intro a b;simp)
def M (p:ℕ) (_c _e:ℤ):=V ⧸ (red p).ker
variable (p:ℕ) (c e:ℤ)
instance:AddCommGroup (M p c e):=inferInstanceAs (AddCommGroup (V ⧸ (red p).ker))
def q:V→+M p c e:=QuotientAddGroup.mk' _
def mk (x y z:ℤ):=q p c e (x,y,z)
def X:=mk p c e 1 0 0
def T:=mk p c e 0 1 0
def Y:=mk p c e 0 0 1
def U:=(p:ℤ)•X p c e+c•Y p c e
def D:=e•(p:ℤ)•T p c e
lemma ker (a b d:ℤ):(a,b,d)∈(red p).ker↔(p:ℤ)^3∣a∧(p:ℤ)^2∣b∧(p:ℤ)∣d:=by
 change ((a:ZMod (p^3)),(b:ZMod (p^2)),(d:Fp p))=(0,0,0)↔_
 rw[Prod.mk.injEq,Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,
   ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,ipw,ipw]
lemma kernel (a b d:ℤ):mk p c e a b d=0↔(p:ℤ)^3∣a∧(p:ℤ)^2∣b∧(p:ℤ)∣d:=
 (qez _).trans (ker p a b d)
lemma cover (v:M p c e):∃a b d:ℤ,v=mk p c e a b d:=by
 obtain⟨⟨a,b,d⟩,hv⟩:=QuotientAddGroup.mk'_surjective (red p).ker v
 exact⟨a,b,d,hv.symm⟩
lemma scale (i a b d:ℤ):i•mk p c e a b d=mk p c e (i*a) (i*b) (i*d):=by
 unfold mk;rw[←mz'];simp[zsmul_eq_mul]
lemma add (a b d x y z:ℤ):mk p c e a b d+mk p c e x y z=mk p c e (a+x) (b+y) (d+z):=
 (mA' (q p c e) _ _).symm
lemma expand (a b d:ℤ):mk p c e a b d=a•X p c e+b•T p c e+d•Y p c e:=by
 simp only[X,T,Y,scale,add,mo1,mu0,a0',za']
lemma px:((p:ℤ)^3)•X p c e=0:=by rw[X,scale,kernel];simp
lemma pt:((p:ℤ)^2)•T p c e=0:=by rw[T,scale,kernel];simp
lemma py:(p:ℤ)•Y p c e=0:=by rw[Y,scale,kernel];simp
lemma pu:((p:ℤ)^2)•U p c e=0:=by
 rw[U,sa',←ms0,←psc,px,sc' _ c,sq,ms0,py,sz0,sz0,a0']
lemma pd:(p:ℤ)•D p c e=0:=by rw[D,sc' (p:ℤ) e,←ms0 (p:ℤ),←sq,pt,sz0]
lemma card [hp:PP p]:nC (M p c e)=p^6:=by
 have sur:Surjective (red p):=by
   rintro⟨x,y,z⟩
   exact⟨(x.val,y.val,z.val),by change ((↑(x.val:ℤ):ZMod (p^3)),(↑(y.val:ℤ):ZMod (p^2)),(↑(z.val:ℤ):Fp p))=_;simp⟩
 change nC (V ⧸ (red p).ker)=_
 rw[←AddSubgroup.index_eq_card,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur,
   AddSubgroup.card_top,ncp,ncp,ncz,ncz,ncz]
 ring
instance [hp:PP p]:Finite (M p c e):=Nat.finite_of_card_ne_zero
 (by rw[card];exact pow_ne_zero _ hp.out.ne_zero)
end High.Mini
namespace High.Mini
variable (p:ℕ) (c e:ℤ)
def B (a b:V):M p c e:=
 (a.1*b.2.1-b.1*a.2.1)•U p c e+(a.1*b.2.2-b.1*a.2.2)•D p c e
lemma flip (a b:V):B p c e a b=-B p c e b a:=by unfold B;module
def bil:V→+V→+M p c e:=AddMonoidHom.mk' (fun a=>
 AddMonoidHom.mk' (B p c e a) (by
   intro b d
   simp only[B,Prod.fst_add,Prod.snd_add]
   module)) (by
     intro a b
     ext d
     change B p c e (a+b) d=B p c e a d+B p c e b d
     simp only[B,Prod.fst_add,Prod.snd_add];module)
lemma vanish {a:V} (ha:a∈(red p).ker) (b:V):B p c e a b=0:=by
 obtain⟨x,y,z⟩:=a
 obtain⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩:=(ker p x y z).mp ha
 calc
   _=((p:ℤ)*u*b.2.1-b.1*v)•(((p:ℤ)^2)•U p c e)+
       ((p:ℤ)^2*u*b.2.2-b.1*w)•((p:ℤ)•D p c e):=by unfold B;module
   _=_:=by rw[pu,pd];simp
def bracket:M p c e→+M p c e→+M p c e:=
 let f:V→+M p c e→+M p c e:=AddMonoidHom.mk' (fun a=>
   QuotientAddGroup.lift (red p).ker (bil p c e a) (by
     intro b hb
     change B p c e a b=0
     rw[flip,vanish p c e hb,ngz])) (by
       intro a b
       apply AddMonoidHom.ext
       intro x
       obtain⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker x
       exact DFunLike.congr_fun (mA' (bil p c e) a b) v)
 QuotientAddGroup.lift (red p).ker f (by
   intro a ha
   apply AddMonoidHom.ext
   intro x
   obtain⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker x
   exact vanish p c e ha v)
lemma triple (x y z:V):bracket p c e (q p c e x) (bracket p c e (q p c e y) (q p c e z))=
   (y.1*z.2.1-z.1*y.2.1)•((p:ℤ)•((-x.2.1)•U p c e)+c•(x.1•D p c e))+
   (y.1*z.2.2-z.1*y.2.2)•(e•(p:ℤ)•(x.1•U p c e)):=by
 change bracket p c e (q p c e x) (B p c e y z)=_
 have a:bracket p c e (q p c e x) (X p c e)=(-x.2.1)•U p c e+(-x.2.2)•D p c e:=by
   change B p c e x (1,0,0)=_;simp[B]
 have b:bracket p c e (q p c e x) (T p c e)=x.1•U p c e:=by
   change B p c e x (0,1,0)=_;simp[B]
 have d:bracket p c e (q p c e x) (Y p c e)=x.1•D p c e:=by
   change B p c e x (0,0,1)=_;simp[B]
 rw[B,mA',mz',mz',U,D,mA',mz',mz',mz',mz',a,b,d]
 rw[sa' (p:ℤ),sc' (p:ℤ) (-x.2.2),pd,sz0,a0']
 rfl
lemma skew (x y:M p c e):bracket p c e x y=-bracket p c e y x:=by
 obtain⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker x
 obtain⟨b,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker y
 exact flip p c e a b
instance:LieRing (M p c e) where
 bracket x y:=bracket p c e x y
 add_lie x y z:=DFunLike.congr_fun (mA' (bracket p c e) x y) z
 lie_add x y z:=mA' (bracket p c e x) y z
 lie_self x:=by
   obtain⟨a,b,d,rfl⟩:=cover p c e x
   change B p c e (a,b,d) (a,b,d)=_
   simp[B]
 leibniz_lie x y z:=by
   obtain⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker x
   obtain⟨b,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker y
   obtain⟨d,rfl⟩:=QuotientAddGroup.mk'_surjective (red p).ker z
   change bracket p c e (q p c e a) (bracket p c e (q p c e b) (q p c e d))=
     bracket p c e (bracket p c e (q p c e a) (q p c e b)) (q p c e d)+
     bracket p c e (q p c e b) (bracket p c e (q p c e a) (q p c e d))
   rw[skew p c e (bracket _ _ _ _ _),triple,triple,triple]
   module
end High.Mini
namespace High.Mini
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {x t y:L} {c e:ℤ}
 (h:Wn p x t y c e)
def image (h:Wn p x t y c e):M p c e→+L:=by
 let f:V→+L:=AddMonoidHom.mk' (fun v=>
   v.1•x+v.2.1•t+v.2.2•y) (by
     intro a b;simp only[Prod.fst_add,Prod.snd_add,as'];abel)
 refine QuotientAddGroup.lift (red p).ker f ?_
 rintro⟨a,b,d⟩ hv
 obtain⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩:=(ker p a b d).mp hv
 change ((p:ℤ)^3*i)•x+((p:ℤ)^2*j)•t+((p:ℤ)*k)•y=0
 rw[mc' _ i,mc' _ j,mc' _ k,ms0,ms0 j,ms0 k,←ipw]
 simp only[sq,ms0 (p:ℤ),nzs,h.px,h.pt,h.py,sz0,a0']
lemma HK (a b d:ℤ):image h (mk p c e a b d)=a•x+b•t+d•y:=rfl
lemma lie (p:ℕ) (c e a b d i j k:ℤ):
   ⁅mk p c e a b d,mk p c e i j k⁆=(a*j-i*b)•U p c e+(a*k-i*d)•D p c e:=rfl
def morph (h:Wn p x t y c e):M p c e→ₗ⁅ℤ⁆ L:=
 ⟨(image h).toIntLinearMap,fun {a b}=>by
   change image h ⁅a,b⁆=⁅image h a,image h b⁆
   obtain⟨v,w,u,rfl⟩:=cover p c e a
   obtain⟨v',w',u',rfl⟩:=cover p c e b
   rw[lie,HK,HK,h.eval]
   simp only[U,D,X,T,Y,mA',mz',HK,zs0,os1,za',a0',nzs,mn']⟩
def equiv (h:Wn p x t y c e):M p c e≃ₗ⁅ℤ⁆ L:=by
 have:=Nat.finite_of_card_ne_zero (α:=L) (by rw[h.card];exact pow_ne_zero _ hp.out.ne_zero)
 refine LieEquiv.ofBijective (morph h) ((nbi _).mpr
   ⟨?_,(card p c e).trans h.card.symm⟩)
 intro a b he
 rw[←sez]
 rw[←sez,←mS'] at he
 change image h (a-b)=0 at he
 obtain⟨v,w,u,eq⟩:=cover p c e (a-b)
 rw[eq,HK] at he
 rw[eq,kernel]
 exact h.test he
lemma frame (p:ℕ) [hp:PP p] (c e:ℤ) (he:(e:Fp p)≠0):
   Wn p (X p c e) (T p c e) (Y p c e) c e:=by
 refine⟨card p c e,?_,?_,?_,?_,?_,?_,?_,he⟩
 · rw[←nzs,ipw,X,scale,ne_eq,kernel,mo1]
   intro ht
   exact (Nat.not_dvd_of_pos_of_lt (ppo hp.out.pos 2) (npt hp.out.one_lt
     (by decide:2<3))) (Int.natCast_dvd_natCast.mp (by rw[ipw,ipw];exact ht.1))
 · rw[←nzs,ipw,px]
 · rw[←ms0,←sq,←nzs,ipw,pt]
 · rw[←nzs,py]
 · rw[X,T,lie];simp[U,X]
 · rw[X,Y,lie];simp[D]
 · rw[T,Y,lie];simp
end High.Mini
namespace High
variable {p:ℕ} [hp:PP p]
abbrev BT:=Option Bool
def cc:BT→ℤ
 | none=>0
 | some _=>1
def ee (n:Fp p):BT→ℤ
 | some true=>n.val
 | _=>1
lemma nsq (h5:5≤ p):∃n:Fp p,¬IsSquare n:=
 FiniteField.exists_nonsquare (by rw[ZMod.ringChar_zmod_n];omega)
lemma nunit {n:Fp p} (hn:¬IsSquare n):n≠0:=
 fun h=>hn (h.symm▸IsSquare.zero)
lemma eunit {n:Fp p} (hn:¬IsSquare n) (i:BT):(ee n i:Fp p)≠0:=by
 rcases i with _|(_|_)<;>simp[ee,nunit hn]
lemma Wo (h5:5≤ p) {n:Fp p} (hn:¬IsSquare n) (a:Fp p) (ha:a≠0):
   ∃(i:Bool) (u:Fp p),u≠0∧u*u*a=(ee n (some i):Fp p):=by
 have ch:ringChar (Fp p)≠2:=by rw[ZMod.ringChar_zmod_n];omega
 by_cases hh:IsSquare a
 · obtain⟨v,rfl⟩:=hh
   have hv:v≠0:=fun e=>ha (by rw[e,zm0])
   exact⟨false,v⁻¹,inz hv,by simp[ee];field_simp⟩
 have hs:IsSquare (n/a):=by
   rw[FiniteField.isSquare_iff ch (div_ne_zero (nunit hn) ha),div_pow,
     (FiniteField.pow_dichotomy ch (nunit hn)).resolve_left (mt (FiniteField.isSquare_iff ch (nunit hn)).mpr hn),
     (FiniteField.pow_dichotomy ch ha).resolve_left (mt (FiniteField.isSquare_iff ch ha).mpr hh)]
   simp
 obtain⟨u,hu⟩:=hs
 have h0:u≠0:=fun e=>(div_ne_zero (nunit hn) ha) (by rw[hu,e,zm0])
 exact⟨true,u,h0,by rw[←hu,dmc _ ha];simp[ee]⟩
lemma Wp {n:Fp p} (hn:¬IsSquare n) (i j:BT) {u:Fp p} (hu:u≠0)
   (he:(cc j:Fp p)*ee n j=u*u*((cc i:Fp p)*ee n i)):i=j:=by
 have hn':=nunit hn
 rcases i with _|(_|_)<;>rcases j with _|(_|_)<;>simp[cc,ee,hn',hu] at he ⊢
 · exact hn ⟨u,he⟩
 · exact hn ⟨u⁻¹,by field_simp;linear_combination-he⟩
end High
namespace High.Wn
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {X T Y:L} {c e:ℤ}
 (h:Wn p X T Y c e)
include h
lemma new (u v:ℤ) {a d:ℤ} (hu:(u:Fp p)≠0)
   (h1:(u:Fp p)*c=a*v) (h2:(u:Fp p)*v*e=d) (hd:(d:Fp p)≠0):
   Wn p (u•X) T (v•Y) a d:=by
 refine⟨h.card,by rw[sc'];exact HH h.pz h.top hu,
   by rw[sc',h.px,sz0],h.pt,by rw[sc',h.py,sz0],?_,?_,
   by rw[lzs,h.ty,sz0],hd⟩
 · rw[zsl,h.xt,sa',sc' p u,←ms0 u c,←ms0 a v,HG (b:=a*v) h.py
     (by rw[Int.cast_mul,Int.cast_mul];exact h1)]
 · rw[zsl,lzs,h.xy,←ms0,←ms0]
   exact HG h.pt (by rw[Int.cast_mul,Int.cast_mul];exact h2)
lemma normalize (h5:5≤ p) {n:Fp p} (hn:¬IsSquare n):
   ∃(i:BT) (x t y:L),Wn p x t y (cc i) (ee n i):=by
 by_cases hc:(c:Fp p)=0
 · exact⟨none,_,_,_,h.new 1 ((e:Fp p)⁻¹).val (by simp)
     (by simp[cc,hc]) (by simp[ee,h.unit]) (eunit hn none)⟩
 obtain⟨i,u,hu,he⟩:=Wo h5 hn _ (mn0 hc h.unit)
 refine⟨some i,_,_,_,h.new u.val (u.val*c) (by simpa) ?_ ?_ (eunit hn _)⟩
 · simp[cc]
 · simp only[Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
   rw[←he];ring
end High.Wn
namespace High.Wn
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] {X T Y:L} {c e:ℤ}
 (h:Wn p X T Y c e)
include h
lemma span (x:L):∃a b d:ℤ,x=a•X+b•T+d•Y:=by
 obtain⟨v,rfl⟩:=(Mini.equiv h).surjective x
 obtain⟨a,b,d,rfl⟩:=Mini.cover p c e v
 exact⟨a,b,d,rfl⟩
lemma cz (x:L):⁅x,(p^2:ℕ)•X⁆=0:=by
 obtain⟨a,b,d,rfl⟩:=h.span x
 have hb:(p^2:ℕ)•⁅X,T⁆=0:=by rw[sq,ms0,h.pxt,h.pz]
 have hd:(p^2:ℕ)•⁅X,Y⁆=0:=by rw[sq,ms0,h.pxy,sz0]
 rw[←lie_skew,nsmul_lie,lad,lad,lzs,lzs,lzs,lie_self,sz0,za',sa',
   sc' _ b,sc' _ d,hb,hd,sz0,sz0,a0',ngz]
lemma act (a b d i j:ℤ):
   ⁅a•X+b•T+d•Y,i•(p•X+c•Y)+j•p•T⁆=
   (j*a-i*b)•(p^2:ℕ)•X+(i*c*a*e)•p•T:=by
 have u:⁅a•X+b•T+d•Y,p•X⁆=(-b)•(p^2:ℕ)•X:=by
   rw[←lie_skew,nsmul_lie,lad,lad,lzs,lzs,lzs,lie_self,sz0,za',sa',
     sc' _ b,sc' _ d,h.pxt,h.pxy,sz0,a0',neg_smul]
 have v:⁅a•X+b•T+d•Y,p•T⁆=a•(p^2:ℕ)•X:=by
   rw[lie_nsmul,adl,adl,zsl,zsl,zsl,h.yt,lie_self,sz0,
     sz0,a0',a0',sc',h.pxt]
 have w:⁅a•X+b•T+d•Y,Y⁆=a•e•p•T:=by
   rw[adl,adl,zsl,zsl,zsl,h.ty,lie_self,h.xy,sz0,sz0,a0',a0']
 rw[lad,lzs,lzs,lad,lzs,u,v,w]
 module
lemma act' (a b d i j:ℤ):
   ⁅a•X+b•T+d•Y,i•(p^2:ℕ)•X+j•p•T⁆=
   (j*a)•(p^2:ℕ)•X:=by
 rw[lad,lzs,h.cz,sz0,za',lzs,lie_nsmul,adl,adl,zsl,
   zsl,zsl,h.yt,lie_self,sz0,sz0,a0',a0',sc' p a,h.pxt,ms0]
lemma five:Five L:=by
 intro x y z w v
 obtain⟨a,b,d,rfl⟩:=h.span x
 obtain⟨i,j,k,rfl⟩:=h.span y
 obtain⟨l,m,n,rfl⟩:=h.span z
 obtain⟨r,s,t,rfl⟩:=h.span w
 rw[h.eval,←ms0 (a*k-i*d),←lie_skew _ (l•X+m•T+n•Y),h.act,neg_lie,
   ←lie_skew _ (r•X+s•T+t•Y),h.act',neg_neg,←lie_skew _ v,lzs,h.cz,sz0,ngz]
lemma cube (a b d:ℤ) (y:L):
   let x:=a•X+b•T+d•Y
   ⁅x,⁅x,⁅x,y⁆⁆⁆=(a*a*(c*e))•p•⁅x,y⁆:=by
 obtain⟨i,j,k,rfl⟩:=h.span y
 dsimp only
 rw[h.eval,←ms0 (a*k-i*d),h.act,h.act',sa',sc' p (a*j-i*b),
   sc' p ((a*k-i*d)*e),h.pt,sz0,a0',sa',sc' p c,h.py,sz0,a0']
 rw[←ms0 p,←sq]
 module
lemma invariant {x t y:L} {r s:ℤ} (g:Wn p x t y r s):
   ∃u:Fp p,u≠0∧(r:Fp p)*s=u*u*((c:Fp p)*e):=by
 obtain⟨a,b,d,hx⟩:=h.span x
 have ca:(a:Fp p)≠0:=by
   intro ha
   have pt:(p^2:ℕ)•T=0:=by rw[sq,ms0,h.pt]
   have py:(p^2:ℕ)•Y=0:=by rw[sq,ms0,h.py,sz0]
   exact g.top (by rw[hx,sa',sa',sc' _ a,sc' _ b,sc' _ d,pt,py,
                       kill h.pz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha),sz0,sz0,a0',a0'])
 refine⟨a,ca,?_⟩
 have c1:=h.cube a b d t
 dsimp only at c1
 rw[←hx] at c1
 have c2:⁅x,⁅x,⁅x,t⁆⁆⁆=(r*s)•(p^2:ℕ)•x:=by
   rw[g.xt,lad,lie_nsmul,lie_self,sz0,za',lzs,g.xy,lzs,lzs,
     lie_nsmul,g.pxt,ms0]
 rw[c2,g.pxt,←sez,←sub_smul] at c1
 have eq:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Hw g.top g.pz c1)
 push_cast at eq
 exact sez.mp eq
end High.Wn
namespace High.Wn
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] [Finite L] {X T Y:L} {c e:ℤ}
 (h:Wn p X T Y c e)
include h
lemma small:Bf p L:=⟨h.card.dvd,h.five⟩
lemma Wq [Be p]:ldeg p L=p^3:=by
 have lo:p^3≤ ldeg p L:=le_of_not_gt fun e=>h.top (By h.small (a:=2) e _)
 let A:=zmultiples T⊔zmultiples Y
 have hny:Y∉zmultiples T:=by
   rintro⟨i,hi⟩
   change i•T=Y at hi
   have hd:=(h.test (a:=0) (b:=i) (d:=-1) (by rw[hi];simp)).2.2
   exact hp.out.ne_one (by simpa using (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
     (show (p:ℤ)∣(↑(1:ℕ):ℤ) by simpa using hd))))
 have ca:nC A=p^3:=by
   unfold A
   rw[HP hny (by rw[h.py];exact zero_mem _),Nat.card_zmultiples,
     Hf (p:=p) (n:=1) (x:=T) (by rw[p1'];exact h.nt) (by rw[sq,ms0,h.pt]),←psc]
 have hab:∀a∈A,∀b∈A,⁅a,b⁆∈A:=by
   intro a ha b hb
   obtain⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩:=mem_sup.mp ha
   obtain⟨_,⟨k,rfl⟩,_,⟨l,rfl⟩,rfl⟩:=mem_sup.mp hb
   change ⁅i•T+j•Y,k•T+l•Y⁆∈A
   simp only[adl,lad,zsl,lzs,h.ty,h.yt,lie_self,sz0,a0']
   exact A.zero_mem
 refine lanti ((Hm h.small (asSub A hab) ?_).trans
   (HW (by change _≤_*nC A;rw[ca,h.card,←pad]))) lo
 intro z hz hm
 obtain⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩:=mem_sup.mp (show z∈A from hm)
 change i•T+j•Y=0
 obtain⟨-,⟨a,rfl⟩,hd⟩:=h.central (a:=0) (b:=i) (d:=j) (fun x=>by
   rw[zs0,za',←lie_skew,hz.1,ngz])
 rw[kill h.py hd,a0',mc',ms0,sq,ms0,nzs,nzs,h.pt,sz0]
def ideal (h:Wn p X T Y c e):LieIdeal ℤ L where
 carrier:=(zmultiples ((p^2:ℕ)•X):Set L)
 zero_mem':=zero_mem _
 add_mem':=fun a b=>AddSubgroup.add_mem _ a b
 smul_mem':=fun n _ h=>AddSubgroup.zsmul_mem _ h n
 lie_mem:=by
   rintro a _ ⟨i,rfl⟩
   change ⁅a,i•(p^2:ℕ)•X⁆∈_
   rw[lzs,h.cz,sz0]
   exact zero_mem _
lemma hidden (H:LieSubalgebra ℤ L) (hi:lindex H≤ p^2) (hz:(p^2:ℕ)•X∈H):p•T∈H:=by
 by_contra hn
 rw[BI] at hi
 obtain⟨-,hs⟩:=Hg (p:=p) (n:=1) (x:=T) (by rw[sq,ms0,h.pt]) _
   (by rw[p1'];exact hn) hi
 obtain⟨i,u,hu,hx⟩:=hs.1 X
 obtain⟨j,v,hv,hy⟩:=hs.1 Y
 have q:=h.py
 rw[hy,sa',sc' p j] at q
 have hj:j•p•T=0:=by
   rw[←nzs,←ms0];apply hs.2
   rw[ms0,nzs,eq_neg_of_add_eq_zero_left q]
   exact H.neg_mem (H.nsmul_mem hv p)
 obtain⟨d,rfl⟩:=Hw h.nt h.pt hj
 have hm:e•p•T∈H:=by
   have ht:⁅T,v⁆=0:=by have t:=h.ty;rwa[hy,lad,lzs,lie_self,sz0,za'] at t
   have hh:⁅X,v⁆∈H:=by rw[hx,adl,zsl,ht,sz0,za'];exact H.lie_mem hu hv
   rw[←h.xy,hy,lad,lzs,mc',ms0,nzs,h.pxt]
   exact H.add_mem (H.smul_mem _ hz) hh
 let l:ℤ:=((e:Fp p)⁻¹).val
 have e':l•e•p•T=p•T:=by
   rw[←ms0,HG (b:=1) h.pt,os1]
   simp[l,h.unit]
 exact hn (e'▸H.smul_mem l hm)
end High.Wn
namespace High.Wn
open AddSubgroup
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L] [Finite L] {X T Y:L} {c e:ℤ}
 (h:Wn p X T Y c e)
include h
lemma sound [Be p]:Bc p L:=by
 let Q:=L ⧸ h.ideal
 let f:L→ₗ⁅ℤ⁆ Q:=⟨h.ideal.toSubmodule.mkQ,fun {_ _}=>rfl⟩
 have sur:Surjective f:=Submodule.mkQ_surjective _
 have ker (u:L):f u=0↔u∈zmultiples ((p^2:ℕ)•X):=
   Submodule.Quotient.mk_eq_zero h.ideal.toSubmodule
 have sm:=h.small.image f sur
 have:=sm.finite
 have hz:f ((p^2:ℕ)•X)=0:=(ker _).mpr (mem_zmultiples _)
 have nt:f (p•T)≠0:=by
   intro he
   obtain⟨i,hi⟩:=(ker _).mp he
   change i•(p^2:ℕ)•X=p•T at hi
   exact h.top (by rw[←h.pxt,←lie_nsmul,←hi,lzs,h.cz,sz0])
 have sep:f (p•X)∉zmultiples (f (p•T)):=by
   rintro⟨i,hi⟩
   have he:f (p•X-i•p•T)=0:=by
     change i•f (p•T)=f (p•X) at hi
     rw[mS',mz',hi,ss']
   obtain⟨j,hj⟩:=(ker _).mp he
   change j•(p^2:ℕ)•X=_ at hj
   have a:=ca' (fun v=>⁅T,v⁆) hj
   simp only[lzs,h.cz,sz0,lie_sub,lie_nsmul,lie_self,s0'] at a
   rw[←lie_skew T X,smul_neg,h.pxt,eq_comm,neg_eq_zero] at a
   exact h.top a
 have soc (a:L):f (p•a)∈lsoc p Q:=by
   have p2:(p^2:ℕ)•a∈zmultiples ((p^2:ℕ)•X):=by
     obtain⟨i,j,k,rfl⟩:=h.span a
     have t:(p^2:ℕ)•T=0:=by rw[sq,ms0,h.pt]
     have y:(p^2:ℕ)•Y=0:=by rw[sq,ms0,h.py,sz0]
     rw[sa',sa',sc' _ i,sc' _ j,sc' _ k,t,y,sz0,sz0,a0',a0']
     exact⟨i,rfl⟩
   refine⟨?_,by rw[←mn',←ms0,←sq];exact (ker _).mpr p2⟩
   intro u
   obtain⟨v,rfl⟩:=sur u
   obtain⟨i,j,k,rfl⟩:=h.span a
   obtain⟨r,s,t,rfl⟩:=h.span v
   rw[←f.map_lie,nsmul_lie,h.eval,sa',sc' p (i*s-r*j),sc' p (i*t-r*k),
     sc' p e,h.pt,sz0,sz0,a0',←h.xt,h.pxt,mz',hz,sz0]
 have layer (a:L):f (p•a)∈lLayer p Q 1:=
   ⟨by rw[mn',p1'];exact BL sm _,soc a⟩
 have ht:f (p•T)∈lLayer p Q 2:=by
   refine⟨Bg.mpr ?_,soc T⟩
   intro H hi
   let A:=H.comap f
   have ha:lindex A≤ p^2:=by
     rw[BI] at hi ⊢
     exact (H.toSubmodule.toAddSubgroup.index_comap_of_surjective (f:=(f:L→+Q)) sur).trans_le hi
   exact h.hidden A ha (by change f _∈H;rw[hz];exact H.zero_mem)
 refine⟨h.card,h.five,Q,_,f,sur,?_⟩
 rw[h.Wq]
 exact (Nat.lt_add_of_pos_right (ppo hp.out.pos _)).trans_le
   (Hl sm (by decide:1≤2) ht nt (layer T) nt (layer X) sep)
end High.Wn
namespace High
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
 {X T Y:L} {c e:ℤ} {n:Fp p}
lemma Wn.move (h:Wn p X T Y c e) (f:L≃ₗ⁅ℤ⁆ Q):
   Wn p (f X) (f T) (f Y) c e:=by
 refine⟨(ncr (Equiv.ofBijective f f.bijective)).symm.trans h.card,?_,?_,?_,?_,?_,?_,?_,h.unit⟩
 · rw[←mn'];exact fun he=>h.top (f.injective (by rwa[m0']))
 · rw[←mn',h.px,m0']
 · rw[←mn',←mn',h.pt,m0']
 · rw[←mn',h.py,m0']
 · rw[←f.map_lie,h.xt,mA',mn',mz']
 · rw[←f.map_lie,h.xy,mz',mn']
 · rw[←f.map_lie,h.ty,m0']
abbrev smallM (n:Fp p) (i:BT):=Mini.M p (cc i) (ee n i)
lemma uniqueS (hn:¬IsSquare n) {i j:BT} (f:smallM n i≃ₗ⁅ℤ⁆ smallM n j):i=j:=by
 obtain⟨u,hu,he⟩:=(Mini.frame p (cc i) _ (eunit hn i)).invariant
   ((Mini.frame p (cc j) _ (eunit hn j)).move f.symm)
 exact Wp hn i j hu he
lemma Wr [Be p] {f:L→ₗ⁅ℤ⁆ Q} (h5:5≤ p) (hn:¬IsSquare n) (w:Ho p f)
   (he:∀x:Q,(p^2:ℕ)•x=0):∃i:BT,Nonempty (smallM n i≃ₗ⁅ℤ⁆ L):=by
 have t:Tiny p f:=⟨w,w.thin h5 he⟩
 by_cases hw:∀x:L,(p^2:ℕ)•x=0
 · exact (t.noFlat h5 ⟨fun x=>⟨fun y=>by rw[nsmul_lie,t.flat hw],by rw[←ms0,←sq,hw]⟩,t.flat hw⟩).elim
 push Not at hw
 obtain⟨X,hx⟩:=hw
 obtain⟨H,hc⟩:=t.compl hx
 obtain⟨T,Y,ht⟩:=hc.triad h5
 obtain⟨x,a,y,c,e,h⟩:=ht.short
 obtain⟨i,u,v,w,h'⟩:=h.normalize h5 hn
 exact⟨i,⟨Mini.equiv h'⟩⟩
end High
section
open High
namespace High
variable {p:ℕ} [hp:PP p] [b:Be p]
def item (n:Fp p):Idx p⊕ BT→ Type
 | .inl i=>Model.M i
 | .inr j=>smallM n j
instance (n:Fp p) (i:Idx p⊕ BT):LieRing (item n i):=by
 cases i<;>unfold item<;>infer_instance
include b
lemma apart {n:Fp p} (hn:¬IsSquare n) (i:Idx p) (j:BT) (e:Model.M i≃ₗ⁅ℤ⁆ smallM n j):
   False:=by
 have h:=Mini.frame p (cc j) _ (eunit hn j)
 exact (Model.strict i).ne ((BA (Model.small i) h.small e).trans h.Wq).symm
lemma catalogue {n:Fp p} (hn:¬IsSquare n) (h5:5≤ p):
   ∃C:Bd p true,nC C.I=2*p+8:=by
 refine⟨{ I:=Idx p⊕ BT,obj:=item n,sound:=?_,part:=?_,inj:=?_,all:=?_ },?_⟩
 · rintro (i|i)
   · exact Model.sound i h5
   · exact (Mini.frame p (cc i) _ (eunit hn i)).sound
 · rintro (i|i)
   · exact iff_of_true (Model.high i) rfl
   · exact iff_of_true (Mini.frame p (cc i) _ (eunit hn i)).Wq.ge rfl
 · rintro (i|i) (j|j) ⟨e⟩
   · exact ca' Sum.inl (Model.unique j e).symm
   · exact (apart hn i j e).elim
   · exact (apart hn j i e.symm).elim
   · exact ca' Sum.inr (uniqueS hn (i:=i) (j:=j) e)
 · intro L l fin h hl
   obtain⟨Q,lq,f,hs,⟨a,ha,eq⟩,_,hf,hlt⟩:=BF h5 h
   have w:Ho p f:=⟨h,hs,eq▸pow_dvd_pow p ha,hf,hlt,hl.mpr rfl⟩
   by_cases he:∃x:Q,(p^2:ℕ)•x≠0
   · obtain⟨i,hi⟩:=HN w he
     exact⟨.inl i,hi⟩
   · push Not at he
     obtain⟨i,hi⟩:=Wr h5 hn w he
     exact⟨.inr i,hi⟩
 · change nC (Idx p⊕ BT)=_
   rw[Nat.card_sum,HI,show nC BT=3 by rw[ncf];decide]
end High
theorem high_count (p:ℕ) [PP p] [Be p] (h5:5≤ p):
   ∃C:Bd p true,nC C.I=2*p+8:=by
 obtain⟨n,hn⟩:=nsq h5
 exact catalogue hn h5
end
section
variable {p:ℕ} [hp:PP p] [b:Be p]
include b
theorem enumerate (h5:5≤ p) (C:∀t:Bool,Bd p t):
   (exceptionalClasses (p^6)).encard=
     ((nC (C false).I+nC (C true).I:ℕ):ℕ∞):=by
 classical
 let I:=Σ t,(C t).I
 let L:I→ Type:=fun i=>(C i.1).obj i.2
 let:∀i,LieRing (L i):=fun i=>(C i.1).lie i.2
 have hs:∀i:I,Bc p (L i):=fun i=>(C i.1).sound i.2
 choose A g fin e pair pg using fun i:I=>realize (hs i).small
 have ho (i:I):nC (A i)=p^6:=(ncr (e i)).trans (hs i).1
 have hi:∀i j:I,Nonempty (A i≃*A j)→ i=j:=by
   intro i j hg
   have hl:=(Bt (pair i) (pair j)).mp hg
   obtain⟨f⟩:=hl
   have hd:=BA (hs i).small (hs j).small f
   have h1:p^3≤ ldeg p (L i)↔i.1=true:=(C i.1).part i.2
   have h2:p^3≤ ldeg p (L j)↔j.1=true:=(C j.1).part j.2
   have he:i.1=j.1:=by
     rw[hd,h2] at h1
     exact Bool.eq_iff_iff.mpr h1.symm
   obtain⟨s,u⟩:=i
   obtain⟨t,v⟩:=j
   change s=t at he
   subst t
   exact ca' (fun w=>(⟨s,w⟩:I)) ((C s).inj u v ⟨f⟩)
 have ha:∀(B:Type) [Group B] [Finite B],nC B=p^6→ JD B→
     ∃i,Nonempty (A i≃*B):=by
   intro B gB finB hB he
   have h4:=UV (IsPGroup.of_card hB) h5 hB he
   obtain⟨M,m,d,hd⟩:=b.log B (dvd_of_eq hB) h4
   have:=d.finite_iff.mp finB
   obtain⟨Q,q,f,hf,_,_,_,hlt⟩:=BE hd h5 hB he
   have hr:Bc p M:=
     ⟨(ncr d).symm.trans hB,b.five hd,Q,q,f,hf,hlt⟩
   let t:=decide (p^3≤ ldeg p M)
   obtain⟨i,hl⟩:=(C t).all M hr (by simp[t])
   exact⟨⟨t,i⟩,(Bt (pair ⟨t,i⟩) hd).mpr hl⟩
 rw[JM A ho (fun i=>BB (pair i) (hs i)) hi ha]
 congr 1
 unfold I
 rw[Nat.card_sigma,Fintype.sum_bool,acm]
theorem combined (h5:5≤ p)
   (cheap:∃C:Bd p false,nC C.I=(7*p+91)/2)
   (high:∃C:Bd p true,nC C.I=2*p+8):
   (exceptionalClasses (p^6)).encard=(((11*p+107)/2:ℕ):ℕ∞):=by
 obtain⟨C,hc⟩:=cheap
 obtain⟨D,hd⟩:=high
 have h:=enumerate (p:=p) h5 (Bool.rec C D)
 change (exceptionalClasses (p^6)).encard=((nC C.I+nC D.I:ℕ):ℕ∞) at h
 rw[h,hc,hd]
 congr 1
 omega
end
namespace Coord
variable {p:ℕ} [hp:PP p]
variable {V:Type} [AddCommGroup V] [Module (Fp p) V] [Finite V]
lemma kill (p:ℕ) [PP p] {M:Type} [AddCommGroup M] [Module (Fp p) M]
   (x:M):p•x=0:=by
 rw[←Nat.cast_smul_eq_nsmul (Fp p),ZMod.natCast_self,zs0]
def step (a b:Fp p):ℕ:=(a.val+b.val)/p
lemma Ws (a b:Fp p):(a+b).val+p*step a b=a.val+b.val:=by
 rw[ZMod.val_add]
 exact Nat.mod_add_div _ _
lemma Wt (a b:Fp p):((step a b:ℕ):Fp p).val=step a b:=by
 rw[ZMod.val_natCast,Nat.mod_eq_of_lt]
 have hu:=Ws a b
 have ha:=a.val_lt
 have hb:=b.val_lt
 by_contra! hn
 have:=nml p (hp.out.two_le.trans hn)
 omega
lemma Wu (a b c:Fp p):step a b+step (a+b) c=step b c+step a (b+c):=by
 apply Nat.eq_of_mul_eq_mul_left hp.out.pos
 rw[mul_add,mul_add]
 have h:=Ws (a+b) c
 rw[add_assoc] at h
 have:=Ws a b
 have h1:=Ws b c
 have h2:=Ws a (b+c)
 omega
lemma Wv (n:ℕ) (x:Fp p):
   n*x.val/p+step (n•x) x=(n+1)*x.val/p:=by
 have h:∀m:ℕ,(m•x).val+p*(m*x.val/p)=m*x.val:=by
   intro m
   rw[show m•x=((m*x.val:ℕ):Fp p) by simp[nsmul_eq_mul],ZMod.val_natCast]
   exact Nat.mod_add_div _ _
 apply Nat.eq_of_mul_eq_mul_left hp.out.pos
 rw[mul_add]
 have h1:=h n
 have h2:=h (n+1)
 rw[succ_nsmul] at h2
 have h3:=Ws (n•x) x
 rw[Nat.succ_mul] at h2 ⊢
 omega
def carry (p:ℕ) [PP p] {V:Type} [AddCommGroup V] [Module (Fp p) V]
   [Finite V] (x y:V):V:=
 let e:=(Module.finBasis (Fp p) V).equivFun
 e.symm fun i=>(step (e x i) (e y i):Fp p)
def digit (p:ℕ) [PP p] {V:Type} [AddCommGroup V] [Module (Fp p) V]
   [Finite V] (n:ℕ) (x:V):V:=
 let e:=(Module.finBasis (Fp p) V).equivFun
 e.symm fun i=>((n*(e x i).val/p:ℕ):Fp p)
lemma Ww (x:V):carry p x 0=0:=by
 apply (Module.finBasis (Fp p) V).equivFun.injective
 ext i
 simp[carry,step,Nat.div_eq_of_lt (ZMod.val_lt _)]
lemma Wx (x y:V):carry p x y=carry p y x:=by
 apply (Module.finBasis (Fp p) V).equivFun.injective
 ext i
 simp[carry,step,acm]
lemma Wy (x y z:V):
   carry p x y+carry p (x+y) z=carry p y z+carry p x (y+z):=by
 apply (Module.finBasis (Fp p) V).equivFun.injective
 ext i
 simp only[carry,mA',LinearEquiv.apply_symm_apply,Pi.add_apply,←Nat.cast_add,Wu]
lemma Wz (x:V) (n:ℕ):
   digit p n x+carry p (n•x) x=digit p (n+1) x:=by
 apply (Module.finBasis (Fp p) V).equivFun.injective
 ext i
 simp only[carry,digit,mA',mn',LinearEquiv.apply_symm_apply,Pi.add_apply,Pi.smul_apply,
   ←Nat.cast_add,Wv]
lemma WA (x:V):digit p p x=x:=by
 apply (Module.finBasis (Fp p) V).equivFun.injective
 ext i
 simp[digit,Nat.mul_div_cancel_left _ hp.out.pos]
lemma WB (x:V):digit p 0 x=0:=by simp[digit]
def liftSum (p:ℕ) [PP p] {V M:Type} [AddCommGroup V] [Module (Fp p) V]
   [Finite V] [AddCommGroup M] (f:V→ M) (x:V):M:=
 let b:=Module.finBasis (Fp p) V
 ∑ i,(b.equivFun x i).val•f (b i)
variable {M:Type} [AddCommGroup M]
lemma WC (f:V→ M):liftSum p f 0=0:=by simp[liftSum]
lemma WD (f:V→ M) (x y:V):
   liftSum p f x+liftSum p f y=liftSum p f (x+y)+p•liftSum p f (carry p x y):=by
 simp only[liftSum,carry,mA',Pi.add_apply,LinearEquiv.apply_symm_apply,Wt,
   Finset.smul_sum,←Finset.sum_add_distrib,←ms0,←as',Ws]
lemma WE (f:V→+M) (x:V):liftSum p f x=f x:=by
 unfold liftSum
 let b:=Module.finBasis (Fp p) V
 simpa only[map_sum,←Nat.cast_smul_eq_nsmul (Fp p),ZMod.natCast_zmod_val,
   ←mn'] using ca' f (b.sum_equivFun x)
end Coord
namespace Coord
section
variable (p:ℕ) [hp:PP p]
 (V W:Type) [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
structure WF where
 P:V→ₗ[Fp p] W
 K:V→ₗ[Fp p] V→ₗ[Fp p] W
 A:V→ₗ[Fp p] W→ₗ[Fp p] W
 alt:∀x,K x x=0
 acts:∀x y,A x (P y)=0
 commute:∀x y z,A x (A y z)=A y (A x z)
 jac:∀x y z,A x (K y z)=-A z (K x y)+A y (K x z)
 nil:∀x y z w,A x (A y (A z w))=0
variable {p V W}
namespace WF
variable (D:WF p V W)
def Full:Prop:=
 ∀U:AddSubgroup W,(∀x,D.P x∈U)→(∀x y,D.K x y∈U)→
   (∀x w,D.A x w∈U)→ U=⊤
structure Ring (_D:WF p V W) where
 x:V
 w:W
lemma Ring.ext {D:WF p V W} {a b:D.Ring} (hx:a.x=b.x) (hw:a.w=b.w):a=b:=by
 cases a
 cases b
 simp_all
def equiv:D.Ring≃ V×W where
 toFun u:=(u.x,u.w)
 invFun b:=⟨b.1,b.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
variable [Finite V]
instance [Finite W]:Finite D.Ring:=D.equiv.finite_iff.mpr inferInstance
omit [Finite V] in
lemma card [Finite W]:nC D.Ring=nC V*nC W:=
 (ncr D.equiv).trans (ncp _ _)
private def add (a b:D.Ring):D.Ring:=
 ⟨a.x+b.x,a.w+b.w+D.P (carry p a.x b.x)⟩
instance:Zero D.Ring:=⟨⟨0,0⟩⟩
instance:Add D.Ring:=⟨D.add⟩
instance:Neg D.Ring:=⟨fun a=>⟨-a.x,-a.w-D.P (carry p (-a.x) a.x)⟩⟩
instance:AddCommGroup D.Ring where
 add_assoc a b c:=by
   apply Ring.ext
   · exact add_assoc _ _ _
   · change a.w+b.w+D.P (carry p a.x b.x)+c.w+D.P (carry p (a.x+b.x) c.x)=
       a.w+(b.w+c.w+D.P (carry p b.x c.x))+D.P (carry p a.x (b.x+c.x))
     have h:=ca' D.P (Wy (p:=p) a.x b.x c.x)
     rw[mA',mA'] at h
     calc
       _=a.w+b.w+c.w+(D.P (carry p a.x b.x)+D.P (carry p (a.x+b.x) c.x)):=by abel
       _=_:=by rw[h];abel
 zero_add a:=by
   apply Ring.ext
   · exact za' _
   · change 0+a.w+D.P (carry p 0 a.x)=a.w
     rw[Wx,Ww,m0',a0',za']
 add_zero a:=by
   apply Ring.ext
   · exact a0' _
   · change a.w+0+D.P (carry p a.x 0)=a.w
     rw[Ww,m0',a0',a0']
 add_comm a b:=by
   apply Ring.ext
   · exact acm _ _
   · change a.w+b.w+D.P (carry p a.x b.x)=b.w+a.w+D.P (carry p b.x a.x)
     rw[Wx,acm a.w]
 neg_add_cancel a:=by
   apply Ring.ext
   · exact neg_add_cancel _
   · change-a.w-D.P (carry p (-a.x) a.x)+a.w+D.P (carry p (-a.x) a.x)=0
     abel
 nsmul:=nsmulRec
 zsmul:=zsmulRec
def inc:W→+D.Ring where
 toFun w:=⟨0,w⟩
 map_zero':=rfl
 map_add' x y:=by
   change (⟨0,x+y⟩:D.Ring)=⟨0+0,x+y+D.P (carry p 0 0)⟩
   simp[Ww]
def pr:D.Ring→+V where
 toFun x:=x.x
 map_zero':=rfl
 map_add' _ _:=rfl
lemma inj:Injective D.inc:=fun _ _ h=>ca' Ring.w h
lemma nsmul (a:D.Ring) (n:ℕ):
   n•a=(⟨n•a.x,n•a.w+D.P (digit p n a.x)⟩:D.Ring):=by
 induction n with
 | zero=>
   rw[WB,m0',zs0,zs0,zs0,a0']
   rfl
 | succ n ih=>
   rw[succ_nsmul,ih,succ_nsmul,succ_nsmul,←Wz,mA']
   apply Ring.ext
   · rfl
   · change n•a.w+D.P (digit p n a.x)+a.w+D.P (carry p (n•a.x) a.x)=_
     simp only
     abel
lemma power (a:D.Ring):p•a=D.inc (D.P a.x):=by
 rw[nsmul,kill p a.x,kill p a.w,WA,za']
 rfl
def bracket (a b:D.Ring):W:=D.K a.x b.x+D.A a.x b.w-D.A b.x a.w
@[simp] lemma WG (a b:D.Ring):(a+b).x=a.x+b.x:=rfl
@[simp] lemma WH (a b:D.Ring):
   (a+b).w=a.w+b.w+D.P (carry p a.x b.x):=rfl
@[simp] lemma WI (w:W):(D.inc w).x=0:=rfl
@[simp] lemma WJ (w:W):(D.inc w).w=w:=rfl
instance:LieRing D.Ring where
 bracket a b:=D.inc (D.bracket a b)
 add_lie a b c:=by
   rw[←mA']
   apply ca' D.inc
   simp[bracket,D.acts]
   abel
 lie_add a b c:=by
   rw[←mA']
   apply ca' D.inc
   simp[bracket,D.acts]
   abel
 lie_self a:=by simp[bracket,D.alt]
 leibniz_lie a b c:=by
   rw[←mA']
   apply ca' D.inc
   simp only[bracket,WI,WJ]
   simp only[mA',mS',m0',lzp,zero_sub,za',s0']
   rw[D.jac a.x b.x c.x]
   simp only[D.commute]
   abel
lemma WK (a b:D.Ring):⁅a,b⁆=D.inc (D.bracket a b):=rfl
lemma five:Five D.Ring:=by
 intro a b c d e
 simp only[WK,bracket,WI,WJ]
 simp[D.nil]
def lift (x:V):D.Ring:=⟨x,0⟩
lemma WL (x:V):p•D.lift x=D.inc (D.P x):=D.power _
lemma WM (x y:V):⁅D.lift x,D.lift y⁆=D.inc (D.K x y):=by
 rw[WK];simp[bracket,lift]
lemma WN (x:V) (w:W):⁅D.lift x,D.inc w⁆=D.inc (D.A x w):=by
 rw[WK]
 simp only[bracket,lift,WI,WJ]
 simp
end WF
end
end Coord
namespace Coord
section
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
 {V W T:Type} [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup T] [Module (Fp p) T]
def bi (f:V→ T→ W) (h₁:∀x y z,f (x+y) z=f x z+f y z)
   (h₂:∀x y z,f x (y+z)=f x y+f x z):V→ₗ[Fp p] T→ₗ[Fp p] W:=
 (AddMonoidHom.mk' (fun x=>(AddMonoidHom.mk' (f x) (h₂ x)).toZModLinearMap p)
   (fun x y=>lex' (h₁ x y))).toZModLinearMap p
structure HF (p:ℕ) (V W L:Type) [AddCommGroup V] [AddCommGroup W] [LieRing L] where
 q:L→+V
 i:W→+L
 surj:Surjective q
 inj:Injective i
 exactness:∀a,q a=0↔a∈i.range
 pwr:∀a,p•a∈i.range
 br:∀a c:L,⁅a,c⁆∈i.range
 ab:∀w z,⁅i w,i z⁆=0
 nil:∀(a b c:L) (w:W),⁅a,⁅b,⁅c,i w⁆⁆⁆=0
namespace HF
variable (F:HF p V W L) [Finite V]
omit hp [Module (Fp p) V] [Module (Fp p) W] [Finite V] in
lemma qi (w:W):F.q (F.i w)=0:=(F.exactness _).mpr ⟨_,rfl⟩
def repr (a:L) (h:a∈F.i.range):W:=Classical.choose h
omit hp [Module (Fp p) V] [Module (Fp p) W] [Finite V] in
lemma WO (a:L) (h:a∈F.i.range):F.i (F.repr a h)=a:=Classical.choose_spec h
def s (x:V):L:=liftSum p (Function.surjInv F.surj) x
omit [Module (Fp p) W] in
lemma qs (x:V):F.q (F.s x)=x:=by
 have h (a:V):F.q (Function.surjInv F.surj a)=a:=Function.surjInv_eq _ _
 simp only[s,liftSum,map_sum,mn',h,←Nat.cast_smul_eq_nsmul (Fp p),
   ZMod.natCast_zmod_val,Module.Basis.sum_equivFun]
omit [Module (Fp p) W] in
lemma WP:F.s 0=0:=WC _
omit [Module (Fp p) W] in
lemma WQ (x y:V):F.s x+F.s y=F.s (x+y)+p•F.s (carry p x y):=WD _ _ _
omit [Module (Fp p) V] [Finite V] in
lemma killed {x:L} (h:x∈F.i.range):p•x=0:=by
 obtain⟨w,rfl⟩:=h
 rw[←mn',kill p w,m0']
lemma WR (x y:V) (z:L):⁅F.s (x+y),z⁆=⁅F.s x,z⁆+⁅F.s y,z⁆:=by
 rw[←adl,F.WQ,adl,nsmul_lie,F.killed (F.br _ _),a0']
lemma WS (x:L) (y z:V):⁅x,F.s (y+z)⁆=⁅x,F.s y⁆+⁅x,F.s z⁆:=by
 rw[←lad,F.WQ,lad,lie_nsmul,F.killed (F.br _ _),a0']
def power:V→ₗ[Fp p] W:=
 (AddMonoidHom.mk' (fun x=>F.repr _ (F.pwr (F.s x))) (fun x y=>by
   apply F.inj
   rw[mA',F.WO,F.WO,F.WO,←sa',F.WQ,sa',F.killed (F.pwr _),a0'])
   ).toZModLinearMap p
def comm:V→ₗ[Fp p] V→ₗ[Fp p] W:=
 bi (fun x y=>F.repr _ (F.br (F.s x) (F.s y)))
   (fun x y z=>by apply F.inj;rw[mA',F.WO,F.WO,F.WO,F.WR])
   (fun x y z=>by apply F.inj;rw[mA',F.WO,F.WO,F.WO,F.WS])
def action:V→ₗ[Fp p] W→ₗ[Fp p] W:=
 bi (fun x w=>F.repr _ (F.br (F.s x) (F.i w)))
   (fun x y z=>by apply F.inj;rw[mA',F.WO,F.WO,F.WO,F.WR])
   (fun x y z=>by apply F.inj;simp only[mA',F.WO,lad])
lemma WT (x:V):F.i (F.power x)=p•F.s x:=F.WO _ _
lemma WU (x y:V):F.i (F.comm x y)=⁅F.s x,F.s y⁆:=F.WO _ _
lemma WV (x:V) (w:W):F.i (F.action x w)=⁅F.s x,F.i w⁆:=F.WO _ _
def data:WF p V W where
 P:=F.power
 K:=F.comm
 A:=F.action
 alt x:=F.inj (by rw[F.WU,lie_self,m0'])
 acts x y:=F.inj (by rw[F.WV,F.WT,lie_nsmul,F.killed (F.br _ _),m0'])
 commute x y w:=by
   apply F.inj
   simp only[F.WV]
   rw[leibniz_lie,←F.WU,F.ab,za']
 jac x y z:=by
   apply F.inj
   simp only[F.WV,F.WU,mA',mN']
   rw[leibniz_lie,lie_skew]
 nil x y z w:=by
   apply F.inj
   simp only[F.WV,F.nil,m0']
lemma i_P (x:V):F.i (F.data.P x)=p•F.s x:=F.WT x
lemma i_K (x y:V):F.i (F.data.K x y)=⁅F.s x,F.s y⁆:=F.WU x y
lemma i_A (x:V) (w:W):F.i (F.data.A x w)=⁅F.s x,F.i w⁆:=F.WV x w
end HF
end
end Coord
namespace Coord
section
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
 {V W:Type} [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W]
namespace HF
variable (F:HF p V W L)
lemma expand (x y:V) (u w:W):
   ⁅F.s x+F.i u,F.s y+F.i w⁆=
   F.i (F.data.K x y+F.data.A x w-F.data.A y u):=by
 rw[adl,lad,lad,F.ab,mS',mA',F.i_K,F.i_A,F.i_A,a0',sub_eq_add_neg,lie_skew]
def eval:F.data.Ring→ₗ⁅ℤ⁆ L:=
 let f:F.data.Ring→+L:=AddMonoidHom.mk' (fun a=>F.s a.x+F.i a.w) (fun a c=>by
   rw[WF.WG,WF.WH,mA',mA',F.i_P]
   calc
     _=(F.s (a.x+c.x)+p•F.s (carry p a.x c.x))+(F.i a.w+F.i c.w):=by abel
     _=_:=by rw[←F.WQ];abel)
 ⟨f.toIntLinearMap,fun {a c}=>by
   change F.s (⁅a,c⁆:F.data.Ring).x+F.i (⁅a,c⁆:F.data.Ring).w=_
   rw[WF.WK,WF.WI,WF.WJ,F.WP,za']
   exact (F.expand a.x c.x a.w c.w).symm⟩
lemma WW (a:F.data.Ring):F.eval a=F.s a.x+F.i a.w:=rfl
lemma WX:Bijective F.eval:=by
 constructor
 · intro a b h
   rw[F.WW,F.WW] at h
   have he:=ca' F.q h
   simp only[mA',F.qi,F.qs,a0'] at he
   rw[he] at h
   exact WF.Ring.ext he (F.inj (add_left_cancel h))
 · intro x
   have ht:x-F.s (F.q x)∈F.i.range:=(F.exactness _).mp<| by rw[mS',F.qs,ss']
   obtain⟨w,hw⟩:=ht
   exact⟨⟨F.q x,w⟩,by change F.s (F.q x)+F.i w=x;rw[hw,add_sub_cancel]⟩
def iso:F.data.Ring≃ₗ⁅ℤ⁆ L:=LieEquiv.ofBijective F.eval F.WX
end HF
end
end Coord
namespace Coord
section
variable {p:ℕ} [hp:PP p] {L:Type} [LieRing L]
 {V W:Type} [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W]
lemma HF.full [Finite L] (F:HF p V W L) (hi:F.i.range≤ lFr p L):F.data.Full:=by
 intro T hP hK hA
 have hfr:lFr p L≤ T.map F.i:=by
   apply BK
   · intro y
     obtain⟨a,rfl⟩:=F.WX.surjective y
     rw[F.WW,sa',F.killed (show F.i a.w∈F.i.range from⟨_,rfl⟩),a0']
     exact⟨_,hP _,F.i_P _⟩
   · intro x y
     obtain⟨a,rfl⟩:=F.WX.surjective x
     obtain⟨c,rfl⟩:=F.WX.surjective y
     rw[F.WW,F.WW,F.expand]
     exact⟨_,T.sub_mem (T.add_mem (hK _ _) (hA _ _)) (hA _ _),rfl⟩
 refine top_unique fun w _=>?_
 obtain⟨z,hz,he⟩:=hfr (hi (show F.i w∈F.i.range from⟨_,rfl⟩))
 exact F.inj he▸hz
namespace WF
variable (D:WF p V W)
lemma WY (a:D.Ring):p•a∈D.inc.range:=⟨_,(D.power a).symm⟩
lemma WZ (a c:D.Ring):⁅a,c⁆∈D.inc.range:=⟨_,rfl⟩
lemma Na [b:Be p] (hs:Bf p D.Ring) (hf:D.Full):
   lFr p D.Ring=D.inc.range:=by
 have:=hs.finite
 refine lanti (BK D.WY D.WZ) ?_
 have hu:(lFr p D.Ring).comap D.inc=⊤:=by
   apply hf
   · intro x
     exact show D.inc (D.P x)∈lFr p D.Ring by rw[←D.WL];exact BL hs _
   · intro x y
     exact show D.inc (D.K x y)∈lFr p D.Ring by rw[←D.WM];exact BM hs _ _
   · intro x w
     exact show D.inc (D.A x w)∈lFr p D.Ring by rw[←D.WN];exact BM hs _ _
 rintro z ⟨w,rfl⟩
 exact show w∈(lFr p D.Ring).comap D.inc by rw[hu];trivial
end WF
end
end Coord
namespace Coord
variable {p:ℕ} [hp:PP p] [b:Be p] {L:Type} [LieRing L]
def Low (p:ℕ) (L:Type) [LieRing L]:=lLayer p L 2=⊥
def Thin (p:ℕ) (L:Type) [LieRing L]:Prop:=
 (∀z∈lFr p L,p•z=0)∧(∀x∈lFr p L,∀y∈lFr p L,⁅x,y⁆=0)
include b
lemma Nb (h:Bf p L) (hc:Low p L):
   (∀z∈lFr p L,p•z=0)∧(∀x∈lFr p L,∀y∈lFr p L,⁅x,y⁆=0):=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 have hg:Jr p G:=(Bp he _).mp hc
 have iff_fr (x:G):e x∈lFr p L↔x∈frattini G:=by
   rw[lFr,Bl he,JS pg]
 constructor
 · intro z hz
   obtain⟨x,rfl⟩:=e.surjective z
   rw[←b.pow he,Ua pg hg ((iff_fr x).mp hz),Bj he]
 · intro x hx y hy
   obtain⟨x,rfl⟩:=e.surjective x
   obtain⟨y,rfl⟩:=e.surjective y
   exact (b.comm he x y).mp (Ub pg hg ((iff_fr x).mp hx) ((iff_fr y).mp hy))
lemma Nc (h:Bf p L) (hc:Thin p L) {x:L} (hx:x∈lFr p L) (a c d:L):
   ⁅a,⁅c,⁅d,x⁆⁆⁆=0:=by
 have hn:⁅⁅⁅x,d⁆,c⁆,a⁆=0:=by
   rw[BN h] at hx
   induction hx using AddSubgroup.closure_induction with
   | mem z hz=>
     rcases hz with⟨w,rfl⟩ | ⟨y,w,rfl⟩
     · rw[nsmul_lie,hc.1 _ (BM h _ _),zero_lie,zero_lie]
     · exact h.five _ _ _ _ _
   | zero=>simp
   | add y z _ _ hy hz=>simp only[adl,hy,hz,za']
   | neg y _ hy=>simp only[neg_lie,hy,ngz]
 rw[←lie_skew d x,lie_neg,←lie_skew c,neg_neg,←lie_skew a,hn,ngz]
abbrev Vec (p d:ℕ):=Fin d→ Fp p
omit b in
lemma Nd {T:Type} [AddCommGroup T] [Finite T] [Module (Fp p) T]:
   ∃d:ℕ,Nonempty (T≃+Vec p d):=
 ⟨Module.finrank (Fp p) T,⟨(Module.finBasis (Fp p) T).equivFun.toAddEquiv⟩⟩
omit b in
lemma Ne {T:Type} [AddCommGroup T] [Finite T] (ht:∀x:T,p•x=0):
   ∃d:ℕ,Nonempty (T≃+Vec p d):=by
 let m:Module (Fp p) T:=AddCommGroup.zmodModule ht
 exact Nd (p:=p) (T:=T)
lemma Nf (h:Bf p L) (hc:Thin p L):
   ∃(d w:ℕ) (F:HF p (Vec p d) (Vec p w) L),F.i.range=lFr p L:=by
 have:=h.finite
 let A:=lFr p L
 let q:=QuotientAddGroup.mk' A
 have hq:Surjective q:=QuotientAddGroup.mk'_surjective A
 have hpq (y:L ⧸ A):p•y=0:=by
   obtain⟨x,rfl⟩:=hq y
   rw[←mn']
   exact (qez _).mpr (BL h _)
 have hpA (x:A):p•x=0:=se' (hc.1 x x.property)
 obtain⟨d,⟨u⟩⟩:=Ne hpq
 obtain⟨w,⟨v'⟩⟩:=Ne hpA
 let v:=v'.symm
 let i:=A.subtype.comp v.toAddMonoidHom
 have hi:i.range=A:=by
   ext x
   constructor
   · rintro⟨w,rfl⟩
     exact (v w).property
   · intro hx
     obtain⟨w,hw⟩:=v.surjective (⟨x,hx⟩:A)
     exact⟨w,ca' Subtype.val hw⟩
 refine⟨d,w,{
   q:=u.toAddMonoidHom.comp q
   i:=i
   surj:=u.surjective.comp hq
   inj:=Subtype.val_injective.comp v.injective
   exactness:=?_
   pwr:=?_
   br:=?_
   ab:=fun w z=>hc.2 _ (v w).property _ (v z).property
   nil:=fun a b c w=>Nc h hc (v w).property a b c },hi⟩
 · intro x
   change u (q x)=0↔x∈i.range
   rw[hi,←m0' u,u.injective.eq_iff]
   exact qez _
 · rw[hi];exact BL h
 · rw[hi];exact BM h
end Coord
namespace Coord
section
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup V'] [Module (Fp p) V'] [Finite V']
 [AddCommGroup W'] [Module (Fp p) W']
namespace WF
variable (D:WF p V W) (E:WF p V' W')
structure Ng where
 f:V→ₗ[Fp p] V'
 g:W→ₗ[Fp p] W'
 r:V→ₗ[Fp p] W'
 power:∀x,g (D.P x)=E.P (f x)
 action:∀x w,g (D.A x w)=E.A (f x) (g w)
 comm:∀x y,g (D.K x y)=E.K (f x) (f y)+E.A (f x) (r y)-E.A (f y) (r x)
def act (x:V):D.Ring→+W where
 toFun a:=D.A x a.w
 map_zero':=(D.A x).map_zero
 map_add' a c:=by rw[WH,mA',mA',D.acts,a0']
variable {D E}
namespace Ng
variable (u:Ng D E)
def t (x:V):E.Ring:=liftSum p (fun z=>(⟨u.f z,u.r z⟩:E.Ring)) x
lemma t_x (x:V):(u.t x).x=u.f x:=by
 change E.pr (u.t x)=_
 simp only[t,liftSum,map_sum,mn']
 exact WE u.f.toAddMonoidHom x
lemma Nh (x:V) (y:V'):E.A y (u.t x).w=E.A y (u.r x):=by
 change E.act y (u.t x)=_
 simp only[t,liftSum,map_sum,mn']
 exact WE ((E.A y).comp u.r).toAddMonoidHom x
lemma Ni (x y:V):
   u.t x+u.t y=u.t (x+y)+E.inc (u.g (D.P (carry p x y))):=by
 rw[u.power,←t_x,←E.power]
 exact WD _ x y
def eval (a:D.Ring):E.Ring:=u.t a.x+E.inc (u.g a.w)
lemma Nj (a:D.Ring):(u.eval a).x=u.f a.x:=by simp[eval,t_x]
lemma Nk (a:D.Ring):(u.eval a).w=(u.t a.x).w+u.g a.w:=by
 simp[eval,Ww]
lemma Nl (w:W):u.eval (D.inc w)=E.inc (u.g w):=by
 simp[eval,t,WC]
lemma Nm (a c:D.Ring):u.eval (a+c)=u.eval a+u.eval c:=by
 simp only[eval,WG,WH,mA']
 rw[add_add_add_comm (u.t _) (E.inc (u.g a.w)) (u.t _) (E.inc (u.g c.w)),u.Ni]
 abel
lemma Nn (a c:D.Ring):u.eval ⁅a,c⁆=⁅u.eval a,u.eval c⁆:=by
 rw[WK,WK,u.Nl]
 apply ca' E.inc
 simp only[bracket,Nj,Nk,mA',mS',u.comm,u.action,Nh]
 abel
def hom:D.Ring→ₗ⁅ℤ⁆ E.Ring:=
 ⟨(AddMonoidHom.mk' u.eval u.Nm).toIntLinearMap,fun {_ _}=>u.Nn _ _⟩
end Ng
end WF
end
end Coord
namespace Coord.WF.Ng
section
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup V'] [Module (Fp p) V'] [Finite V']
 [AddCommGroup W'] [Module (Fp p) W'] {D:WF p V W} {E:WF p V' W'}
 (u:Ng D E)
lemma injective (hf:Injective u.f) (hg:Injective u.g):
   Injective u.hom:=by
 intro a c h
 change u.eval a=u.eval c at h
 have hx:=ca' Ring.x h
 rw[Nj,Nj] at hx
 have hw:=ca' Ring.w h
 rw[Nk,Nk,hf hx] at hw
 exact Ring.ext (hf hx) (hg (add_left_cancel hw))
lemma surjective (hf:Surjective u.f) (hg:Surjective u.g):
   Surjective u.hom:=by
 rintro⟨y,z⟩
 obtain⟨x,rfl⟩:=hf y
 obtain⟨w,hw⟩:=hg (z-(u.t x).w)
 refine⟨⟨x,w⟩,?_⟩
 change u.eval ⟨x,w⟩=_
 apply Ring.ext
 · exact u.Nj _
 · rw[Nk]
   change (u.t x).w+u.g w=z
   rw[hw,add_sub_cancel]
def iso (hf:Bijective u.f) (hg:Bijective u.g):D.Ring≃ₗ⁅ℤ⁆ E.Ring:=
 LieEquiv.ofBijective u.hom ⟨u.injective hf.1 hg.1,u.surjective hf.2 hg.2⟩
end
end Coord.WF.Ng
namespace Coord.WF
section
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup V'] [Module (Fp p) V'] [Finite V']
 [AddCommGroup W'] [Module (Fp p) W']
 {D:WF p V W} {E:WF p V' W'}
lemma No (D:WF p V W) (x y:V):
   D.lift x+D.lift y=D.lift (x+y)+D.inc (D.P (carry p x y)):=by
 apply Ring.ext
 · simp[lift]
 · simp only[WH,WJ,WI,Ww]
   simp[lift]
lemma wr (D:WF p V W) (a:D.Ring):D.lift a.x+D.inc a.w=a:=by
 apply Ring.ext
 · simp[lift]
 · simp only[WH,WJ,WI,Ww]
   simp[lift]
lemma Np (E:WF p V' W') (a:E.Ring) (h:a.x=0):E.inc a.w=a:=
 Ring.ext h.symm rfl
lemma linearize (D:WF p V W) {T:Type} [AddCommGroup T] (f:D.Ring→+T)
   (h:∀z,f (D.inc (D.P z))=0) (x y:V):
   f (D.lift (x+y))=f (D.lift x)+f (D.lift y):=by
 rw[←mA',No,mA',h,a0']
lemma push (φ:D.Ring→ₗ⁅ℤ⁆ E.Ring) (h:∀w,(φ (D.inc w)).x=0):
   ∃u:Ng D E,(∀a,(φ a).x=u.f a.x)∧(∀w,φ (D.inc w)=E.inc (u.g w)):=by
 let F:=E.pr.comp φ.toLinearMap.toAddMonoidHom
 let f:=(AddMonoidHom.mk' (fun x=>F (D.lift x)) (D.linearize F (fun z=>h (D.P z)))).toZModLinearMap p
 have fx (x:V):(φ (D.lift x)).x=f x:=rfl
 have fa (a:D.Ring):(φ a).x=f a.x:=by
   calc
     _=(φ (D.lift a.x+D.inc a.w)).x:=by rw[D.wr]
     _=_:=by rw[mA',WG,h,a0',fx]
 let g₀:=fun w=>(φ (D.inc w)).w
 have gi (w:W):φ (D.inc w)=E.inc (g₀ w):=(E.Np _ (h w)).symm
 have gadd (w z:W):g₀ (w+z)=g₀ w+g₀ z:=by
   apply E.inj
   rw[←gi,mA',mA',gi,gi,mA']
 let g:=(AddMonoidHom.mk' g₀ gadd).toZModLinearMap p
 have gw (w:W):φ (D.inc w)=E.inc (g w):=gi _
 let τ:=fun v=>(φ (D.lift v)).w
 let r:=(AddMonoidHom.mk' (liftSum p τ) (fun x y=>by
   rw[WD,kill p,a0'])).toZModLinearMap p
 have hr (y:V') (v:V):E.A y (r v)=E.A y (φ (D.lift v)).w:=by
   let T:=(E.act y).comp φ.toLinearMap.toAddMonoidHom
   have hz (w:V):T (D.inc (D.P w))=0:=by
     change E.A y (φ (D.inc (D.P w))).w=_
     rw[gw,WJ]
     have hw:∀x,E.A y (g (D.P x))=0:=by
       intro x
       have he:g (D.P x)=E.P (f x):=E.inj (by
         rw[←gw,←WL,mn',power,fx])
       rw[he,E.acts]
     exact hw _
   have ht:=D.linearize T hz
   have hr':=WE (p:=p) (AddMonoidHom.mk' (fun z=>T (D.lift z)) ht) v
   change E.A y (liftSum p τ v)=_
   simp only[liftSum,map_sum,mn']
   exact hr'
 refine⟨⟨f,g,r,?_,?_,?_⟩,fa,gw⟩
 · intro x
   apply E.inj
   rw[←gw,←WL,mn',power,fx]
 · intro x w
   apply E.inj
   rw[←gw,←WN,φ.map_lie,gw,WK]
   simp only[bracket,WI,WJ,fx]
   simp
 · intro x y
   apply E.inj
   rw[←gw,←WM,φ.map_lie,WK,hr,hr]
   simp only[bracket,fx]
end
end Coord.WF
namespace Coord.WF
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup V'] [Module (Fp p) V'] [Finite V']
 [AddCommGroup W'] [Module (Fp p) W']
 {D:WF p V W} {E:WF p V' W'}
lemma Nq (hD:D.Full) (φ:D.Ring→ₗ⁅ℤ⁆ E.Ring):
   ∃u:Ng D E,(∀a,(φ a).x=u.f a.x)∧(∀w,φ (D.inc w)=E.inc (u.g w)):=by
 apply push φ
 let f:=(E.pr.comp φ.toLinearMap.toAddMonoidHom).comp D.inc
 have hk:f.ker=⊤:=by
   apply hD
   · intro x
     change (φ (D.inc (D.P x))).x=0
     rw[←D.WL,mn',E.power,E.WI]
   · intro x y
     change (φ (D.inc (D.K x y))).x=0
     rw[←D.WM,φ.map_lie,E.WK,E.WI]
   · intro x w
     change (φ (D.inc (D.A x w))).x=0
     rw[←D.WN,φ.map_lie,E.WK,E.WI]
 intro w
 exact show w∈f.ker by rw[hk];trivial
lemma Nr (hD:D.Full) (hE:E.Full) (φ:D.Ring≃ₗ⁅ℤ⁆ E.Ring):
   ∃u:Ng D E,Bijective u.f∧Bijective u.g:=by
 obtain⟨u,hf,hg⟩:=Nq hD φ.toLieHom
 obtain⟨v,hf',hg'⟩:=Nq hE φ.symm.toLieHom
 have hu (a:D.Ring):(φ a).x=u.f a.x:=hf a
 have hv (a:E.Ring):(φ.symm a).x=v.f a.x:=hf' a
 have hgu (w:W):φ (D.inc w)=E.inc (u.g w):=hg w
 have hgv (w:W'):φ.symm (E.inc w)=D.inc (v.g w):=hg' w
 refine⟨u,⟨?_,?_⟩,⟨?_,?_⟩⟩
 · have h:Function.LeftInverse v.f u.f:=by
     intro x
     change v.f (u.f (D.lift x).x)=_
     rw[←hu,←hv,φ.symm_apply_apply]
     rfl
   exact h.injective
 · intro x
   refine⟨v.f x,?_⟩
   change u.f (v.f (E.lift x).x)=_
   rw[←hv,←hu,φ.apply_symm_apply]
   rfl
 · intro a c h
   apply D.inj
   apply φ.injective
   rw[hg,hg,h]
 · intro z
   refine⟨v.g z,E.inj ?_⟩
   rw[←hgu,←hgv,φ.apply_symm_apply]
lemma Ns (hD:D.Full) (hE:E.Full):
   Nonempty (D.Ring≃ₗ⁅ℤ⁆ E.Ring)↔
     ∃u:Ng D E,Bijective u.f∧Bijective u.g:=
 ⟨fun⟨φ⟩=>Nr hD hE φ,fun⟨u,hf,hg⟩=>⟨u.iso hf hg⟩⟩
lemma Nt (hD:D.Full) (hE:E.Full) (φ:D.Ring≃ₗ⁅ℤ⁆ E.Ring):
   nC V=nC V'∧nC W=nC W':=by
 obtain⟨u,hf,hg⟩:=Nr hD hE φ
 exact⟨ncr (Equiv.ofBijective _ hf),ncr (Equiv.ofBijective _ hg)⟩
end Coord.WF
namespace Coord
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W]
omit [Finite V] in
lemma Nu {T:AddSubgroup V} {x:V} (h:x∉T):
   ∃f:Module.Dual (Fp p) V,f x≠0∧∀y∈T,f y=0:=by
 let A:=AddSubgroup.toZModSubmodule p T
 obtain⟨f,hf,he⟩:=Submodule.exists_dual_map_eq_bot_of_notMem
   (show x∉A from h) inferInstance
 exact⟨f,hf,fun y hy=>(Submodule.mem_bot (R:=Fp p)).mp
   (he▸(show f y∈A.map f from⟨y,hy,rfl⟩))⟩
namespace WF
section
variable (D:WF p V W)
def On (lam:Module.Dual (Fp p) W) (f:Module.Dual (Fp p) V):Prop:=
 (∀x,f x=0→ lam (D.P x)=0)∧
 (∀x y,f x=0→ f y=0→ lam (D.K x y)=0)∧
 (∀x w,f x=0→ lam (D.A x w)=0)
def Good (lam:Module.Dual (Fp p) W):Prop:=
 ∃f:Module.Dual (Fp p) V,f≠0∧D.On lam f
def Cuts:Prop:=∀w:W,(∀lam,D.Good lam→ lam w=0)→ w=0
def hyper (f:Module.Dual (Fp p) V):LieSubalgebra ℤ D.Ring:=
 asSub (f.toAddMonoidHom.comp D.pr).ker (fun x _ y _=>by
   change f (⁅x,y⁆:D.Ring).x=0
   rw[D.WK,WI,m0'])
lemma Nv {f:Module.Dual (Fp p) V} {x:D.Ring}:
   x∈D.hyper f↔f x.x=0:=Iff.rfl
def into (f:Module.Dual (Fp p) V):W→+D.hyper f:=
 D.inc.codRestrict (D.hyper f).toSubmodule.toAddSubgroup (fun w=>by
   change f (D.inc w).x=0
   rw[WI,m0'])
lemma Nw (f:Module.Dual (Fp p) V):Injective (D.into f):=
 fun _ _ h=>D.inj (ca' Subtype.val h)
variable [Finite W]
lemma Nx {f:Module.Dual (Fp p) V} (hf:f≠0):lindex (D.hyper f)=p:=by
 have hs:Surjective (f.toAddMonoidHom.comp D.pr):=
   (lsur.mpr hf).comp (show Surjective D.pr from
     fun x=>⟨D.lift x,rfl⟩)
 rw[BI]
 change (f.toAddMonoidHom.comp D.pr).ker.index=p
 rw[AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top,ncz]
lemma Ny (hF:D.inc.range≤ lFr p D.Ring) (H:LieSubalgebra ℤ D.Ring) (hi:lindex H=p):
   ∃f:Module.Dual (Fp p) V,f≠0∧H=D.hyper f:=by
 let T:=H.toSubmodule.toAddSubgroup.map D.pr
 have him (w:W):D.inc w∈H:=Bg.mp (hF (show D.inc w∈D.inc.range from⟨_,rfl⟩)) H hi.le
 have ht:T≠⊤:=by
   intro he
   have hall:H.toSubmodule.toAddSubgroup=⊤:=by
     refine top_unique fun a _=>?_
     obtain⟨c,hc,heq⟩:=(show a.x∈T by rw[he];trivial)
     change c.x=a.x at heq
     have hx:(a-c).x=0:=by
       change D.pr (a-c)=0
       rw[mS',sez]
       exact heq.symm
     have hy:a-c∈H:=by rw[←D.Np _ hx];exact him _
     simpa using H.toSubmodule.toAddSubgroup.add_mem hy hc
   rw[BI,hall,AddSubgroup.index_top] at hi
   exact hp.out.ne_one hi.symm
 obtain⟨x,_,hx⟩:=Set.not_subset.mp
   (show ¬ (Set.univ:Set V) ⊆ T from fun he=>ht (top_unique he))
 obtain⟨f,hfx,hf⟩:=Nu (p:=p) (T:=T) (x:=x) hx
 have hn:f≠0:=fun h=>hfx (h▸rfl)
 have hl:H≤ D.hyper f:=fun a ha=>(D.Nv).mpr (hf _ ⟨a,ha,rfl⟩)
 have hs:=Bh H
 have hs':=Bh (D.hyper f)
 rw[hi] at hs
 rw[D.Nx hn] at hs'
 have hc:=Nat.eq_of_mul_eq_mul_left hp.out.pos (hs'.trans hs.symm)
 refine⟨f,hn,?_⟩
 have hh:=AddSubgroup.eq_of_le_of_card_ge
   (show H.toSubmodule.toAddSubgroup≤(D.hyper f).toSubmodule.toAddSubgroup from hl) hc.le
 exact SetLike.ext fun x=>show x∈H.toSubmodule.toAddSubgroup↔
   x∈(D.hyper f).toSubmodule.toAddSubgroup by rw[hh]
end
end WF
end Coord
namespace Coord.WF
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [Finite W] [b:Be p]
 (D:WF p V W)
omit b in
lemma Nz {lam:Module.Dual (Fp p) W} {f:Module.Dual (Fp p) V} (ho:D.On lam f)
   (w:W) (hw:D.into f w∈lFr p (D.hyper f)):lam w=0:=by
 let T:=lam.toAddMonoidHom.ker.map (D.into f)
 have ht:lFr p (D.hyper f)≤ T:=by
   refine BK ?_ ?_
   · intro x
     exact⟨D.P x.val.x,ho.1 _ x.property,se' (D.power x.val).symm⟩
   · intro x y
     refine⟨D.bracket x.val y.val,?_,se' (D.WK x.val y.val).symm⟩
     change lam (D.bracket _ _)=0
     rw[bracket,mS',mA',ho.2.1 x.val.x y.val.x x.property y.property,ho.2.2 x.val.x _ x.property,
       ho.2.2 y.val.x _ y.property,a0',s0']
 obtain⟨u,hu,he⟩:=ht hw
 exact D.Nw f he▸(show lam u=0 from hu)
include b
omit [Finite W] in
lemma NA (h:Bf p D.Ring) (f:Module.Dual (Fp p) V)
   {w:W} (hw:D.into f w∉lFr p (D.hyper f)):
   ∃lam,D.On lam f∧lam w≠0:=by
 let T:=(lFr p (D.hyper f)).comap (D.into f)
 obtain⟨lam,hn,hl⟩:=Nu (p:=p) (T:=T) (x:=w) hw
 have hh:=h.subalgebra (D.hyper f)
 refine⟨lam,⟨?_,?_,?_⟩,hn⟩
 · intro x hx
   apply hl
   let y:D.hyper f:=⟨D.lift x,hx⟩
   have he:D.into f (D.P x)=p•y:=se' (D.WL x).symm
   change D.into f (D.P x)∈lFr p (D.hyper f)
   rw[he]
   exact BL hh _
 · intro x y hx hy
   apply hl
   let a:D.hyper f:=⟨D.lift x,hx⟩
   let c:D.hyper f:=⟨D.lift y,hy⟩
   have he:D.into f (D.K x y)=⁅a,c⁆:=se' (D.WM x y).symm
   change D.into f (D.K x y)∈lFr p (D.hyper f)
   rw[he]
   exact BM hh _ _
 · intro x z hx
   apply hl
   let a:D.hyper f:=⟨D.lift x,hx⟩
   have he:D.into f (D.A x z)=⁅a,D.into f z⁆:=se' (D.WN x z).symm
   change D.into f (D.A x z)∈lFr p (D.hyper f)
   rw[he]
   exact BM hh _ _
lemma detect (h:Bf p D.Ring) (hf:D.Full) (w:W):
   D.inc w∈linvis D.Ring (p^2)↔∀lam,D.Good lam→ lam w=0:=by
 have hs:D.inc w∈lFr p D.Ring:=by rw[D.Na h hf];exact⟨_,rfl⟩
 rw[BR h hs]
 constructor
 · rintro hh lam ⟨f,hn,ho⟩
   exact D.Nz ho w (hh (D.hyper f) (D.Nx hn) (D.into f w).property)
 · intro hh H hi hz
   obtain⟨f,hn,rfl⟩:=D.Ny (D.Na h hf).ge H hi
   by_contra ht
   obtain⟨lam,ho,he⟩:=D.NA h f (w:=w) ht
   exact he (hh lam ⟨f,hn,ho⟩)
lemma NB (h:Bf p D.Ring) (hf:D.Full):Low p D.Ring↔D.Cuts:=by
 rw[Low,lLayer,BQ h]
 constructor
 · intro ht w hw
   have he:=(D.detect h hf w).mpr hw
   rw[ht,AddSubgroup.mem_bot] at he
   exact D.inj (he.trans D.inc.map_zero.symm)
 · intro ht
   refine le_bot_iff.mp fun z hz=>?_
   have hu:z∈lFr p D.Ring:=Bg.mpr fun K hk=>
     Bg.mp hz K (hk.trans (nsp (by decide) p))
   rw[D.Na h hf] at hu
   obtain⟨w,rfl⟩:=hu
   rw[ht w ((D.detect h hf w).mp hz),m0']
   exact zero_mem _
end Coord.WF
namespace Coord
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
omit hp in
lemma NC [Finite L] {A B:AddSubgroup L} (h:A≤ B):lrk p A≤ lrk p B:=
 Nat.log_monotone (cadd h)
lemma ND [Finite L] {n:ℕ} (hc:nC L=p^n) (A:AddSubgroup L):
   lrk p A≤ n:=by
 have hu:=Nat.log_monotone (b:=p) (ncin (fun x:A=>x.val) Subtype.val_injective)
 rw[hc,nlp hp.out.one_lt] at hu
 exact hu
lemma NE (h:Bf p L) (A:AddSubgroup L):nC A=p^lrk p A:=by
 have hd:=(dvd_of_mul_right_eq _ A.card_mul_index).trans h.card
 obtain⟨n,-,hn⟩:=(Nat.dvd_prime_pow hp.out).mp hd
 rw[lrk,hn,nlp hp.out.one_lt]
variable [b:Be p]
include b
lemma NF (h:Bf p L) (hc:Low p L):
   ldeg p L=p*lrk p (lsoc p L)+(p^2-p)*lrk p (lLayer p L 1):=by
 rw[Bv h (i:=p^2) hc,Bx h 1,p1',Bw h]
lemma NG (h5:5≤ p) (h:Bf p L) (hc:Low p L) (hr:lrk p (lFr p L)≤4):
   ldeg p L< p^3:=by
 have:=h.finite
 obtain⟨n,hn,he⟩:=(Nat.dvd_prime_pow hp.out).mp h.card
 have hu:=(ND he (lsoc p L)).trans hn
 have hs:lrk p (lLayer p L 1)≤4:=by
   rw[lLayer,p1']
   exact (NC inf_le_left).trans hr
 rw[NF h hc]
 have hle:p≤ p^2:=nsp (by decide) p
 calc
   _≤ p*6+(p^2-p)*4:=Nat.add_le_add (nml _ hu) (nml _ hs)
   _=p^2*4+p*2:=by have:=Nat.sub_add_cancel hle;omega
   _< p^2*5:=by have:=nml p h5;nlinarith
   _≤ p^3:=by rw[psc p 2];exact nml _ h5
lemma NH (h:Bf p L) (hd:ldeg p L< p^3):Low p L:=by
 obtain⟨G,g,fin,e,he,pg⟩:=realize h
 rw[Bq he pg] at hd
 exact (Bp he _).mpr (Uf pg hd)
lemma NI (h5:5≤ p) (h:Bf p L) (hc:Low p L) (hQ:Bf p Q)
   (hq:Low p Q) (ho:∃n≤5,nC Q=p^n) (hd:ldeg p L< ldeg p Q):
   lrk p (lLayer p L 1)≤ lrk p (lLayer p Q 1):=by
 have:=h.finite
 have:=hQ.finite
 obtain⟨n,hn,he⟩:=ho
 have hu:=(ND he (lsoc p Q)).trans hn
 have hs:lrk p (lLayer p L 1)≤ lrk p (lsoc p L):=NC inf_le_right
 rw[NF h hc,NF hQ hq] at hd
 by_contra! ht
 have ht':=nml (p^2-p) ht
 have ha:=nml p hs
 have hb:=nml p (hu.trans h5)
 have h1:1≤ lrk p (lsoc p L):=by omega
 have h2:=nml p h1
 have hle:p≤ p^2:=nsp (by decide) p
 rw[Nat.mul_succ] at ht'
 rw[←sq] at hb
 omega
end Coord
namespace Coord
variable {p:ℕ} [hp:PP p] [b:Be p]
 {L Q:Type} [LieRing L] [LieRing Q]
include b
lemma NJ (h:Bf p L) (hq:Bf p Q) (φ:L→ₗ⁅ℤ⁆ Q)
   {x:L} (hx:x∈lFr p L):φ x∈lFr p Q:=by
 rw[BN h] at hx
 induction hx using AddSubgroup.closure_induction with
 | mem z hz=>
   rcases hz with⟨x,rfl⟩ | ⟨x,y,rfl⟩
   · rw[mn'];exact BL hq _
   · rw[φ.map_lie];exact BM hq _ _
 | zero=>rw[m0'];exact zero_mem _
 | add x y _ _ hx hy=>rw[mA'];exact AddSubgroup.add_mem _ hx hy
 | neg x _ hx=>rw[mN'];exact AddSubgroup.neg_mem _ hx
lemma NK (h:Bf p L) (φ:L→ₗ⁅ℤ⁆ Q) (hs:Surjective φ):
   (lFr p L).map φ.toLinearMap.toAddMonoidHom=lFr p Q:=by
 have hq:=h.image φ hs
 have:=hq.finite
 apply lanti
 · rintro _ ⟨x,hx,rfl⟩
   exact NJ h hq φ hx
 · apply BK
   · intro x
     obtain⟨x,rfl⟩:=hs x
     exact⟨_,BL h x,mn' φ _ _⟩
   · intro x y
     obtain⟨x,rfl⟩:=hs x
     obtain⟨y,rfl⟩:=hs y
     exact⟨_,BM h x y,φ.map_lie _ _⟩
lemma NL (h:Bf p L) (hc:Low p L) (φ:L→ₗ⁅ℤ⁆ Q)
   (hs:Surjective φ):
   (∀z∈lFr p Q,p•z=0)∧(∀x∈lFr p Q,∀y∈lFr p Q,⁅x,y⁆=0):=by
 rw[←NK h φ hs]
 obtain⟨h₁,h₂⟩:=Nb h hc
 constructor
 · rintro _ ⟨x,hx,rfl⟩
   change p•φ x=0
   rw[←mn',h₁ _ hx,m0']
 · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   change ⁅φ x,φ y⁆=0
   rw[←φ.map_lie,h₂ _ hx _ hy,m0']
end Coord
namespace Coord.WF
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup V'] [Module (Fp p) V'] [Finite V']
 [AddCommGroup W'] [Module (Fp p) W'] {D:WF p V W} {E:WF p V' W'}
omit [Finite V] [Finite V'] in
lemma Ng.NM (u:Ng D E) (hf:Bijective u.f)
   (hg:Surjective u.g) (lam:Module.Dual (Fp p) W')
   (h:D.Good (lam.comp u.g)):E.Good lam:=by
 obtain⟨x,hx,hp',hk,ha⟩:=h
 let f:=leb u.f hf
 let y:=x.comp f.symm.toLinearMap
 have hy (v:V):y (u.f v)=x v:=by
   change x (f.symm (f v))=_
   rw[f.symm_apply_apply]
 have hy':y≠0:=fun he=>hx (lex' fun v=>by rw[←hy,he];rfl)
 have ht (v:V) (w:W') (hv:x v=0):lam (E.A (u.f v) w)=0:=by
   obtain⟨w,rfl⟩:=hg w
   rw[←u.action]
   exact ha v w hv
 refine⟨y,hy',?_,?_,?_⟩
 · intro v hv
   obtain⟨v,rfl⟩:=hf.2 v
   rw[hy] at hv
   rw[←u.power]
   exact hp' v hv
 · intro v w hv hw
   obtain⟨v,rfl⟩:=hf.2 v
   obtain⟨w,rfl⟩:=hf.2 w
   rw[hy] at hv hw
   have hh:=hk v w hv hw
   rw[lcp,u.comm,mS',mA',ht _ _ hv,ht _ _ hw,a0',s0'] at hh
   exact hh
 · intro v w hv
   obtain⟨v,rfl⟩:=hf.2 v
   rw[hy] at hv
   exact ht _ _ hv
variable [Finite W] [Finite W'] [b:Be p]
include b
omit [Finite W] [Finite W'] in
lemma NN (h:Bf p D.Ring) (hd:D.Full) (he:E.Full)
   (φ:D.Ring→ₗ⁅ℤ⁆ E.Ring) (hs:Surjective φ)
   (ht:∀a,φ a=0→ a∈lFr p D.Ring):
   ∃u:Ng D E,Bijective u.f∧Surjective u.g:=by
 obtain⟨u,hf,hg⟩:=Nq hd φ
 have hq:=h.image φ hs
 have hg':Surjective u.g:=by
   intro z
   have hz:E.inc z∈lFr p E.Ring:=by rw[E.Na hq he];exact⟨_,rfl⟩
   rw[←NK h φ hs,D.Na h hd] at hz
   obtain⟨_,⟨w,rfl⟩,hw⟩:=hz
   exact⟨w,E.inj ((hg w).symm.trans hw)⟩
 refine⟨u,⟨?_,?_⟩,hg'⟩
 · apply (injective_iff_map_eq_zero u.f).mpr
   intro v hv
   let a:=D.lift v
   have hax:(φ a).x=0:=(hf a).trans hv
   obtain⟨w,hw⟩:=hg' (φ a).w
   have hm:=ht (a-D.inc w) (by rw[mS',hg,hw,E.Np _ hax,ss'])
   rw[D.Na h hd] at hm
   obtain⟨z,hz⟩:=hm
   have eq:=ca' D.pr hz
   rw[mS'] at eq
   change 0=v-0 at eq
   exact (eq.trans (s0' _)).symm
 · intro v
   obtain⟨a,ha⟩:=hs (E.lift v)
   exact⟨a.x,(hf a).symm.trans (ca' Ring.x ha)⟩
end Coord.WF
namespace Coord
variable {p:ℕ} [hp:PP p] [b:Be p]
 {L Q:Type} [LieRing L] [LieRing Q]
omit hp b in
lemma NO (h:Bf p L) (e:L≃ₗ⁅ℤ⁆ Q):Bf p Q:=
 h.image e.toLieHom e.surjective
include b
lemma NP (h:Bc p L) (e:L≃ₗ⁅ℤ⁆ Q):Bc p Q:=by
 have hq:=NO h.small e
 obtain⟨T,t,f,hs,hl⟩:=h.2.2
 exact⟨(ncr (Equiv.ofBijective e e.bijective)).symm.trans h.1,hq.five,T,t,
   f.comp e.symm.toLieHom,hs.comp e.symm.surjective,(BA h.small hq e).symm.trans_lt hl⟩
namespace WF
variable {V W:Type} [AddCommGroup V] [Module (Fp p) V] [Finite V]
 [AddCommGroup W] [Module (Fp p) W] [Finite W] {D:WF p V W}
lemma NQ (h5:5≤ p) (hr:Bc p D.Ring) (hc:D.Cuts) (hd:D.Full):
   ∃(d w:ℕ) (E:WF p (Vec p d) (Vec p w)) (u:Ng D E),
     Bijective u.f∧Surjective u.g∧E.Full∧
     (∃n≤5,nC E.Ring=p^n)∧Bf p E.Ring∧ldeg p D.Ring< ldeg p E.Ring:=by
 obtain⟨Q,q,φ,hs,ho,_,hk,hl⟩:=BF h5 hr
 have hq:=hr.small.image φ hs
 have:=hq.finite
 have hthin:=NL hr.small ((D.NB hr.small hd).mpr hc) φ hs
 obtain⟨d,w,F,hF⟩:=Nf hq hthin
 let E:=F.data
 let e:=F.iso.symm
 have he:=NO hq e
 have hf:=F.full hF.le
 let ψ:=e.toLieHom.comp φ
 have hψ:Surjective ψ:=e.surjective.comp hs
 have ht:∀a,ψ a=0→ a∈lFr p D.Ring:=fun a ha=>
   hk a (e.injective ((show e (φ a)=0 from ha).trans (m0' e).symm))
 obtain⟨u,hu,hg⟩:=NN hr.small hd hf ψ hψ ht
 obtain⟨n,hn,hco⟩:=ho
 exact⟨d,w,E,u,hu,hg,hf,⟨n,hn,(ncr (Equiv.ofBijective e e.bijective)).symm.trans hco⟩,
   he,hl.trans_eq (BA hq he e)⟩
end WF
end Coord
namespace Coord.WF
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup V'] [Module (Fp p) V']
 [AddCommGroup W'] [Module (Fp p) W'] {D:WF p V W} {E:WF p V' W'}
lemma Ng.full (u:Ng D E) (hd:D.Full) (hg:Surjective u.g):E.Full:=by
 intro U hP hK hA
 have ht:U.comap u.g.toAddMonoidHom=⊤:=by
   apply hd
   · intro x
     change u.g (D.P x)∈U
     rw[u.power]
     exact hP _
   · intro x y
     change u.g (D.K x y)∈U
     rw[u.comm]
     exact U.sub_mem (U.add_mem (hK _ _) (hA _ _)) (hA _ _)
   · intro x w
     change u.g (D.A x w)∈U
     rw[u.action]
     exact hA _ _
 refine top_unique fun z _=>?_
 obtain⟨w,rfl⟩:=hg z
 exact show w∈U.comap u.g.toAddMonoidHom by rw[ht];trivial
lemma Ng.cuts (u:Ng D E) (hf:Bijective u.f)
   (hg:Surjective u.g) (hall:∀lam,D.Good lam):E.Cuts:=by
 intro w hw
 by_contra h
 obtain⟨lam,hn,_⟩:=Nu (p:=p) (T:=⊥) (x:=w) h
 exact hn (hw lam (u.NM hf hg lam (hall _)))
lemma Ng.central (u:Ng D E) (hf:Surjective u.f)
   (hg:Surjective u.g) (h:D.A=0):E.A=0:=by
 ext x w
 obtain⟨x,rfl⟩:=hf x
 obtain⟨w,rfl⟩:=hg w
 rw[←u.action,h]
 simp
variable [Finite V] [Finite W] [b:Be p]
include b
omit [Finite W] in
lemma NR (h:Bf p D.Ring) (hd:D.Full):
   nC (lFr p D.Ring)=nC W:=by
 rw[D.Na h hd]
 exact ncr (AddMonoidHom.ofInjective D.inj).symm.toEquiv
omit [Finite W] in
lemma NS (h:Bf p D.Ring) (hd:D.Full) (ha:D.A=0):
   lLayer p D.Ring 1=lFr p D.Ring:=by
 rw[lLayer,p1',←show lFr p D.Ring=linvis D.Ring p from rfl]
 apply inf_eq_left.mpr
 rw[D.Na h hd]
 rintro _ ⟨w,rfl⟩
 refine⟨fun x=>?_,?_⟩
 · rw[WK]
   simp only[bracket,WI,WJ,ha]
   simp
 · rw[←mn',kill p,m0']
lemma NT (h5:5≤ p) (hr:Bc p D.Ring) (hc:D.Cuts) (hd:D.Full)
   (ha:D.A=0):∃lam,¬ D.Good lam:=by
 by_contra! hall
 obtain⟨d,w,E,u,hf,hg,he,ho,hs,hlt⟩:=NQ h5 hr hc hd
 have h1:=(D.NB hr.small hd).mpr hc
 have h2:=(E.NB hs he).mpr (u.cuts hf hg hall)
 have hgap:=NI h5 hr.small h1 hs h2 ho hlt
 rw[NS hr.small hd ha,NS hs he (u.central hf.2 hg ha)] at hgap
 have hle:=npw hp.out.pos hgap
 rw[←NE hr.small,←NE hs,NR hr.small hd,NR hs he] at hle
 obtain⟨n,hn,hq⟩:=ho
 have hlt':nC E.Ring< nC D.Ring:=by
   rw[hq,hr.1,npl hp.out.one_lt]
   omega
 rw[E.card,D.card,←ncr (Equiv.ofBijective u.f hf)] at hlt'
 exact hlt'.not_ge (nml _ hle)
end Coord.WF
namespace Coord.WF
section
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W]
def point (D:WF p V W) (lam:Module.Dual (Fp p) W):WF p V (Fp p) where
 P:=lam.comp D.P
 K:=bi (fun x y=>lam (D.K x y))
   (fun x y z=>by rw[mA',lap,mA'])
   (fun x y z=>by rw[mA',mA'])
 A:=0
 alt x:=by change lam (D.K x x)=0;rw[D.alt,m0']
 acts _ _:=rfl
 commute _ _ _:=rfl
 jac _ _ _:=by simp
 nil _ _ _ _:=rfl
variable {D:WF p V W} {lam:Module.Dual (Fp p) W}
def projection (h:∀x w,lam (D.A x w)=0):Ng D (D.point lam) where
 f:=LinearMap.id
 g:=lam
 r:=0
 power _:=rfl
 action:=h
 comm x y:=by
   change lam (D.K x y)=lam (D.K x y)+0-0
   rw[a0',s0']
lemma NU (h:∀x w,lam (D.A x w)=0) (hb:¬ D.Good lam):
   ¬ (D.point lam).Cuts:=by
 intro hc
 apply on0 (α:=Fp p)
 apply hc
 intro f hf
 by_contra hn
 have hinj:Injective f:=by
   intro a c he
   have hv:∀z,f z=z*f 1:=fun z=>by
     simpa using (f.map_smul z 1)
   rw[hv a,hv c] at he
   exact mul_right_cancel₀ hn he
 obtain⟨x,hx,hp,hk,-⟩:=hf
 apply hb
 refine⟨x,hx,?_,?_,fun a w _=>h _ _⟩
 · intro a ha
   exact hinj ((hp a ha).trans (m0' f).symm)
 · intro a c ha hc
   exact hinj ((hk a c ha hc).trans (m0' f).symm)
variable [Finite V] [Finite W] [b:Be p]
include b
lemma NV (h5:5≤ p) (ho:nC D.Ring=p^6) (hw:nC W≤ p^4)
   (hf:D.Full) (hc:D.Cuts) (h:∀x w,lam (D.A x w)=0) (hb:¬ D.Good lam):
   Bc p D.Ring∧ldeg p D.Ring< p^3:=by
 have hs:Bf p D.Ring:=⟨dvd_of_eq ho,D.five⟩
 have hr:lrk p (lFr p D.Ring)≤4:=by
   rw[lrk,NR hs hf]
   exact (Nat.log_monotone hw).trans_eq (nlp hp.out.one_lt _)
 have hlt:=NG h5 hs ((D.NB hs hf).mpr hc) hr
 have hn:lam≠0:=by
   intro he
   have hn:Nontrivial V:=by
     by_contra! ht
     have hv:nC V=1:=Nat.card_eq_one_iff_unique.mpr ⟨ht,inferInstance⟩
     rw[D.card,hv,om1] at ho
     exact (npt hp.out.one_lt (show 4<6 by decide)).not_ge (ho.symm.trans_le hw)
   obtain⟨v,hv⟩:=exists_ne (0:V)
   obtain⟨x,hx,-⟩:=Nu (p:=p) (T:=⊥) (x:=v) hv
   exact hb ⟨x,fun he=>hx (he▸rfl),by simp[On,he]⟩
 let u:=projection h
 have hg:Surjective u.g:=lsur.mpr hn
 have he:=u.full hf hg
 have hu:=u.surjective Function.surjective_id hg
 have hq:=hs.image u.hom hu
 have hge:p^3≤ ldeg p (D.point lam).Ring:=le_of_not_gt fun ht=>
   NU h hb (((D.point lam).NB hq he).mp (NH hq ht))
 exact⟨⟨ho,D.five,_,_,u.hom,hu,hlt.trans_le hge⟩,hlt⟩
end
end Coord.WF
namespace Coord
section
open Module
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
lemma vsize (p:ℕ) [PP p] (V:Type) [AddCommGroup V] [Module (Fp p) V]
   [Finite V]:nC V=p^finrank (Fp p) V:=by
 let:=Fintype.ofFinite V
 rw[ncf,Module.card_eq_pow_finrank (K:=Fp p),ZMod.card]
lemma vcard (p:ℕ) [PP p] (d:ℕ):nC (Vec p d)=p^d:=by
 rw[vsize p,Module.finrank_pi,Fintype.card_fin]
abbrev NW (p:ℕ) [PP p] (V:Type) [AddCommGroup V] [Module (Fp p) V]:=
 LinearMap.BilinForm (Fp p) V×Dual (Fp p) V
def plain (z:NW p V):Prop:=
 ∃f:Dual (Fp p) V,f≠0∧(∀x,f x=0→ z.2 x=0)∧
   ∀x y,f x=0→ f y=0→ z.1 x y=0
def admiss (S:Submodule (Fp p) (NW p V)) (w:ℕ):Prop:=
 finrank (Fp p) S=w∧
 (∀z∈S,∀x,z.1 x x=0)∧
 spn (Fp p) {z | z∈S∧plain z}=S∧
 ∃z∈S,¬ plain z
namespace WF
variable (D:WF p V W)
def forms:Dual (Fp p) W→ₗ[Fp p] NW p V:=
 { toFun:=fun lam=>((D.point lam).K,lam.comp D.P)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
abbrev space:=lr D.forms
@[simp] lemma NX (lam:Dual (Fp p) W) (x y:V):
   (D.forms lam).1 x y=lam (D.K x y):=rfl
@[simp] lemma NY (lam:Dual (Fp p) W) (x:V):
   (D.forms lam).2 x=lam (D.P x):=rfl
lemma NZ (ha:D.A=0) (lam:Dual (Fp p) W):
   D.Good lam↔plain (D.forms lam):=by
 constructor
 · rintro⟨x,hx,hP,hK,-⟩
   exact⟨x,hx,hP,hK⟩
 · rintro⟨x,hx,hP,hK⟩
   exact⟨x,hx,hP,hK,by simp[ha]⟩
lemma Ma (ha:D.A=0):D.Full↔Injective D.forms:=by
 constructor
 · intro hf f g he
   have ht:(f-g).toAddMonoidHom.ker=⊤:=by
     apply hf
     · intro x
       exact sez.mpr (ca' (fun z:NW p V=>z.2 x) he)
     · intro x y
       exact sez.mpr (ca' (fun z:NW p V=>z.1 x y) he)
     · simp[ha]
   ext w
   apply sez.mp
   exact show w∈(f-g).toAddMonoidHom.ker by rw[ht];trivial
 · intro hi U hP hK _
   refine top_unique fun w _=>?_
   by_contra hw
   obtain⟨lam,hn,hl⟩:=Nu (p:=p) hw
   have he:D.forms lam=0:=pe'
     (lex' fun x=>lex' fun y=>hl _ (hK x y))
     (lex' fun x=>hl _ (hP x))
   exact hn (by rw[hi (he.trans D.forms.map_zero.symm)];rfl)
variable [Finite W]
lemma Mb (hc:D.Cuts):
   spn (Fp p) {lam | D.Good lam}=⊤:=by
 apply Submodule.span_eq_top_of_ne_zero
 intro w hw
 by_contra! ht
 exact hw (hc w ht)
lemma Mc (ha:D.A=0) (hc:D.Cuts):
   spn (Fp p) {z | z∈D.space∧plain z}=D.space:=by
 have he:{z | z∈D.space∧plain z}=D.forms '' {lam | D.Good lam}:=by
   ext z
   constructor
   · rintro⟨⟨f,rfl⟩,hf⟩
     exact⟨f,(D.NZ ha f).mpr hf,rfl⟩
   · rintro⟨f,hf,rfl⟩
     exact⟨⟨f,rfl⟩,(D.NZ ha f).mp hf⟩
 rw[he,←Submodule.map_span,D.Mb hc,Submodule.map_top]
omit [Finite W] in
lemma Md (ha:D.A=0) (hf:D.Full):
   finrank (Fp p) D.space=finrank (Fp p) W:=by
 rw[space,LinearMap.finrank_range_of_inj ((D.Ma ha).mp hf),Subspace.dual_finrank_eq]
end WF
end
end Coord
namespace Coord
section
open Module
variable {p:ℕ} [hp:PP p] {V:Type}
 [AddCommGroup V] [Module (Fp p) V]
abbrev Me (p:ℕ) [PP p] (V:Type) [AddCommGroup V] [Module (Fp p) V]:=
 Submodule (Fp p) (NW p V)
def alternating (S:Me p V):Prop:=∀z∈S,∀x,z.1 x x=0
variable {S:Me p V}
def evalP (S:Me p V):V→ₗ[Fp p] Dual (Fp p) S:=
 { toFun:=fun x=>
     { toFun:=fun z=>z.val.2 x
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl }
   map_add':=fun x y=>lex' fun z=>mA' z.val.2 x y
   map_smul':=fun a x=>lex' fun z=>ms' z.val.2 a x }
def evalK (S:Me p V):V→ₗ[Fp p] V→ₗ[Fp p] Dual (Fp p) S:=
 { toFun:=fun x=>
     { toFun:=fun y=>
         { toFun:=fun z=>z.val.1 x y
           map_add':=fun _ _=>rfl
           map_smul':=fun _ _=>rfl }
       map_add':=fun y t=>lex' fun z=>mA' (z.val.1 x) y t
       map_smul':=fun a y=>lex' fun z=>ms' (z.val.1 x) a y }
   map_add':=fun x y=>lex' fun t=>lex' fun z=>
     LinearMap.congr_fun (mA' z.val.1 x y) t
   map_smul':=fun a x=>lex' fun t=>lex' fun z=>
     LinearMap.congr_fun (ms' z.val.1 a x) t }
def systemPacket (ha:alternating S):WF p V (Dual (Fp p) S) where
 P:=evalP S
 K:=evalK S
 A:=0
 alt x:=lex' fun z=>ha _ z.property x
 acts _ _:=rfl
 commute _ _ _:=rfl
 jac _ _ _:=by simp
 nil _ _ _ _:=rfl
instance finiteForms [Finite V]:Finite (NW p V):=by
 let:Finite (Dual (Fp p) V):=foi
   (fun f:Dual (Fp p) V=>(f:V→ Fp p)) (fun _ _ h=>lex' (cf' h))
 let:Finite (LinearMap.BilinForm (Fp p) V):=foi
   (fun f:LinearMap.BilinForm (Fp p) V=>(f:V→ Dual (Fp p) V))
     (fun _ _ h=>lex' (cf' h))
 unfold NW
 infer_instance
variable [Finite V]
instance finiteSys (S:Me p V):Finite S:=
 foi (fun x:S=>(x.val:NW p V)) Subtype.val_injective
instance finiteCov (S:Me p V):Finite (Dual (Fp p) S):=
 foi (fun f:Dual (Fp p) S=>(f:S→ Fp p))
   (fun _ _ h=>lex' (cf' h))
local instance addSys (S:Me p V):AddCommGroup S:=Module.addCommMonoidToAddCommGroup (Fp p)
set_option synthInstance.maxSize 512 in
local instance reflexSys (S:Me p V):IsReflexive (Fp p) S:=by
 have:Finite S:=finiteSys S
 exact (show ∀(T:Type) [AddCommGroup T] [Module (Fp p) T] [Finite T],
   IsReflexive (Fp p) T from fun T _ _ _=>inferInstance) S
lemma Mf (ha:alternating S) (z:S):
   (systemPacket ha).forms (evalEquiv (Fp p) S z)=z.val:=by
 exact pe' (lex' fun x=>lex' fun y=>rfl) (lex' fun x=>rfl)
lemma Mg (ha:alternating S):(systemPacket ha).Full:=by
 apply ((systemPacket ha).Ma rfl).mpr
 intro f g h
 obtain⟨a,rfl⟩:=(evalEquiv (Fp p) S).surjective f
 obtain⟨b,rfl⟩:=(evalEquiv (Fp p) S).surjective g
 rw[Mf,Mf] at h
 exact ca' _ (se' h)
lemma Mh (ha:alternating S):(systemPacket ha).space=S:=by
 ext z
 constructor
 · rintro⟨f,rfl⟩
   obtain⟨a,rfl⟩:=(evalEquiv (Fp p) S).surjective f
   rw[Mf]
   exact a.property
 · intro hz
   exact⟨_,Mf ha ⟨z,hz⟩⟩
lemma Mi {w:ℕ} (hs:admiss S w):(systemPacket hs.2.1).Cuts:=by
 intro f hf
 ext z
 let U:=(lk f).map S.subtype
 have hu:S≤ U:=by
   rw[←hs.2.2.1]
   refine ssl.mpr ?_
   rintro x ⟨hx,hp'⟩
   let a:S:=⟨x,hx⟩
   refine⟨a,?_,rfl⟩
   change f a=0
   apply hf (evalEquiv (Fp p) S a)
   erw [WF.NZ _ rfl,Mf hs.2.1 a]
   exact hp'
 obtain⟨y,hy,he⟩:=hu z.property
 have:y=z:=se' he
 exact this▸(show f y=0 from hy)
end
end Coord
namespace Coord
section
open Module
variable {p:ℕ} [hp:PP p] {V W T:Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W] [AddCommGroup T] [Module (Fp p) T]
def pull (e:V≃ₗ[Fp p] V):NW p V→ₗ[Fp p] NW p V:=
 { toFun:=fun z=>(z.1.compl₁₂ e.toLinearMap e.toLinearMap,z.2.comp e.toLinearMap)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
@[simp] lemma Mj (e:V≃ₗ[Fp p] V) (z:NW p V) (x y:V):
   (pull e z).1 x y=z.1 (e x) (e y):=rfl
@[simp] lemma Mk (e:V≃ₗ[Fp p] V) (z:NW p V) (x:V):
   (pull e z).2 x=z.2 (e x):=rfl
@[simp] lemma Ml (e:V≃ₗ[Fp p] V) (z:NW p V):
   pull e.symm (pull e z)=z:=by
 ext<;>simp
lemma Mm (e:V≃ₗ[Fp p] V):Injective (pull e):=
 Function.LeftInverse.injective (g:=pull e.symm) (Ml e)
def related (S R:Me p V):Prop:=
 ∃e:V≃ₗ[Fp p] V,∀z,z∈S↔pull e.symm z∈R
namespace WF
variable {D:WF p V W} {E:WF p V T}
lemma Mn (hd:D.Full) (he:E.Full) (ha:D.A=0) (hb:E.A=0)
   (h:related D.space E.space):
   ∃(e:V≃ₗ[Fp p] V) (g:Dual (Fp p) T≃ₗ[Fp p] Dual (Fp p) W),
     ∀lam,D.forms (g lam)=pull e (E.forms lam):=by
 obtain⟨e,hh⟩:=h
 let f:=(pull e).comp E.forms
 have hf:Injective f:=(Mm e).comp ((E.Ma hb).mp he)
 have heq:lr f=D.space:=by
   ext z
   rw[hh]
   constructor
   · rintro⟨lam,rfl⟩
     change pull e.symm (pull e (E.forms lam))∈E.space
     rw[Ml]
     exact⟨lam,rfl⟩
   · rintro⟨lam,hl⟩
     refine⟨lam,?_⟩
     change pull e (E.forms lam)=_
     rw[hl]
     exact Ml e.symm z
 let i:=LinearEquiv.ofInjective f hf
 let j:=LinearEquiv.ofInjective D.forms ((D.Ma ha).mp hd)
 let k:=LinearEquiv.ofEq _ _ heq
 refine⟨e,(i.trans k).trans j.symm,fun lam=>?_⟩
 exact ca' Subtype.val (j.apply_symm_apply (k (i lam)))
variable [Finite V] [Finite W] [Finite T]
lemma Mo (hd:D.Full) (he:E.Full) (ha:D.A=0) (hb:E.A=0):
   Nonempty (D.Ring≃ₗ⁅ℤ⁆ E.Ring)↔related D.space E.space:=by
 rw[Ns hd he]
 constructor
 · rintro⟨u,hf,hg⟩
   let e:=leb u.f hf
   let g:=leb u.g hg
   have hh (lam:Dual (Fp p) T):pull e.symm (D.forms (g.dualMap lam))=E.forms lam:=by
     apply pe'
     · apply lex'
       intro x
       apply lex'
       intro y
       obtain⟨x,rfl⟩:=e.surjective x
       obtain⟨y,rfl⟩:=e.surjective y
       rw[Mj,e.symm_apply_apply,e.symm_apply_apply]
       change lam (u.g (D.K x y))=lam (E.K (u.f x) (u.f y))
       rw[u.comm,hb]
       simp
     · apply lex'
       intro x
       obtain⟨x,rfl⟩:=e.surjective x
       rw[Mk,e.symm_apply_apply]
       exact ca' lam (u.power x)
   refine⟨e,fun z=>⟨?_,?_⟩⟩
   · rintro⟨lam,rfl⟩
     obtain⟨f,rfl⟩:=g.dualMap.surjective lam
     exact⟨f,(hh f).symm⟩
   · rintro⟨lam,hl⟩
     exact⟨_,Mm e.symm ((hh lam).trans hl)⟩
 · intro h
   obtain⟨e,k,hk⟩:=Mn hd he ha hb h
   let g:=((evalEquiv (Fp p) W).trans k.dualMap).trans (evalEquiv (Fp p) T).symm
   have hg (lam:Dual (Fp p) T) (w:W):lam (g w)=k lam w:=
     Module.apply_evalEquiv_symm_apply _ _ _ _
   refine⟨{f:=e.toLinearMap,g:=g.toLinearMap,r:=0,power:=?_,action:=?_,comm:=?_},
     e.bijective,g.bijective⟩
   · intro x
     apply (evalEquiv (Fp p) T).injective
     apply lex'
     intro lam
     exact (hg lam _).trans (ca' (fun z:NW p V=>z.2 x) (hk lam))
   · simp[ha,hb]
   · intro x y
     simp only[hb,lzp,a0',s0']
     apply (evalEquiv (Fp p) T).injective
     apply lex'
     intro lam
     exact (hg lam _).trans (ca' (fun z:NW p V=>z.1 x y) (hk lam))
end WF
end
end Coord
namespace Coord.WF
open Module
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W] {D:WF p V W}
lemma Mp (hd:D.Full) {T:Type} [AddCommGroup T] [Module (Fp p) T]
   (f:W→ₗ[Fp p] T) (hp':∀x,f (D.P x)=0)
   (hk:∀x y,f (D.K x y)=0) (ha:∀x w,f (D.A x w)=0) (w:W):
   f w=0:=by
 have ht:f.toAddMonoidHom.ker=⊤:=hd _ hp' hk ha
 exact show w∈f.toAddMonoidHom.ker by rw[ht];trivial
lemma Mq (hd:D.Full) (hk:∀x y,D.K x y=0):D.A=0:=by
 ext x w
 apply Mp hd (D.A x) (D.acts x) (by simp[hk]) _ w
 intro y z
 exact Mp hd ((D.A x).comp (D.A y)) (by simp[D.acts]) (by simp[hk])
   (D.nil x y) z
variable [Finite V] [Finite W] [b:Be p]
include b in
omit [Finite W] in
lemma Mr (hd:D.Full) (hr:Bc p D.Ring):∃x y,D.K x y≠0:=by
 by_contra! hk
 obtain⟨a,c,hac⟩:=BG hr
 apply hac
 rw[WK]
 simp[bracket,hk,Mq hd hk]
include b in
omit [Finite W] in
lemma width (hd:D.Full) (hr:Bc p D.Ring):2≤ finrank (Fp p) V:=by
 by_contra! hn
 obtain⟨v,hv⟩:=finrank_le_one_iff.mp (show finrank (Fp p) V≤1 by omega)
 obtain⟨x,y,hxy⟩:=Mr hd hr
 obtain⟨a,rfl⟩:=hv x
 obtain⟨c,rfl⟩:=hv y
 exact hxy (by simp[D.alt])
omit b [Finite V] [Finite W] in
lemma Ms (hw:finrank (Fp p) W≤1) [Module.Finite (Fp p) W]:
   D.A=0:=by
 obtain⟨w,hw'⟩:=finrank_le_one_iff.mp hw
 ext x z
 obtain⟨t,rfl⟩:=hw' z
 have hx:D.A x w=0:=by
   obtain⟨a,ha⟩:=hw' (D.A x w)
   have h:=D.nil x x x w
   rw[←ha,ms',←ha,ms',ms',←ha] at h
   simp only[sz'] at h
   rcases h with h|h|h|h<;>simp[←ha,h]
 simp[hx]
include b in
lemma thick (h5:5≤ p) (hr:Bc p D.Ring) (hd:D.Full) (hc:D.Cuts):
   2≤ finrank (Fp p) W:=by
 by_contra! hw
 have ha:D.A=0:=Ms (by omega)
 obtain⟨lam,hb⟩:=NT h5 hr hc hd ha
 obtain⟨x,y,hxy⟩:=Mr hd hr
 obtain⟨f,hf,hn⟩:∃f,D.Good f∧f (D.K x y)≠0:=by
   by_contra! ht
   exact hxy (hc _ ht)
 have hw':finrank (Fp p) (Dual (Fp p) W)≤1:=by
   rw[Subspace.dual_finrank_eq];omega
 obtain⟨v,hv⟩:=finrank_le_one_iff.mp hw'
 obtain⟨a,rfl⟩:=hv f
 obtain⟨c,rfl⟩:=hv lam
 obtain⟨t,ht,hP,hK,-⟩:=hf
 have han:a≠0:=fun he=>hn (by simp[he])
 have hz (w:W) (h:(a•v) w=0):(c•v) w=0:=by
   simp only[lsp,sm'] at*
   rw[(me0.mp h).resolve_left han,mu0]
 exact hb ⟨t,ht,fun x hx=>hz _ (hP x hx),fun x y hx hy=>hz _ (hK x y hx hy),
   by simp[ha]⟩
end Coord.WF
namespace Coord.WF
open Module
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
lemma skewK (D:WF p V W) (x y:V):D.K y x=-D.K x y:=by
 have h:=D.alt (x+y)
 rw[mA' D.K,lap,mA',mA',D.alt,D.alt,za',a0'] at h
 exact eq_neg_of_add_eq_zero_left (by rw[acm];exact h)
abbrev X2 (p:ℕ) [PP p]:Vec p 2:=![1,0]
abbrev Y2 (p:ℕ) [PP p]:Vec p 2:=![0,1]
def area (x y:Vec p 2):=x 0*y 1-x 1*y 0
lemma split2 (x:Vec p 2):x=x 0•X2 p+x 1•Y2 p:=by
 ext i
 fin_cases i<;>simp[X2,Y2]
lemma binary (D:WF p (Vec p 2) W) (x y:Vec p 2):
   D.K x y=area x y•D.K (X2 p) (Y2 p):=by
 calc
   _=D.K (x 0•X2 p+x 1•Y2 p) (y 0•X2 p+y 1•Y2 p):=
     congrArg₂ (fun a b=>D.K a b) (split2 x) (split2 y)
   _=_:=by
     simp only[mA',ms',lap,lsp,D.alt,
       D.skewK (X2 p) (Y2 p),sz0,za',a0',smul_neg,ssm,area,
       sub_eq_add_neg,as',neg_smul]
     rw[mc' (y 0),mc' (y 1),acm]
lemma Mt [Finite W] {D:WF p (Vec p 2) W} (hd:D.Full) (ha:D.A=0):
   finrank (Fp p) W≤3:=by
 let f:=fun t:Vec p 2×Fp p=>D.P t.1+t.2•D.K (X2 p) (Y2 p)
 let g:=AddMonoidHom.mk' f (by
   intro a c
   simp only[f,Prod.fst_add,Prod.snd_add,mA',as']
   abel)
 have ht:g.range=⊤:=by
   apply hd
   · intro x
     exact⟨(x,0),show D.P x+(0:Fp p)•_=_ by rw[zs0,a0']⟩
   · intro x y
     exact⟨(0,area x y),show D.P 0+area x y•_=_ by rw[m0',za',D.binary x y]⟩
   · simp[ha]
 have hle:=ncs _ (AddMonoidHom.range_eq_top.mp ht)
 rw[ncp,vcard,ncz,vsize p W,←psc,ple hp.out.one_lt] at hle
 exact hle
end Coord.WF
namespace Coord
open Module
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
structure Mu (p:ℕ) [PP p] where
 d:ℕ
 W:Type
 [add:AddCommGroup W]
 [mod:Module (Fp p) W]
 [fin:Finite W]
 data:WF p (Vec p d) W
instance (B:Mu p):AddCommGroup B.W:=B.add
instance (B:Mu p):Module (Fp p) B.W:=B.mod
instance (B:Mu p):Finite B.W:=B.fin
namespace Mu
def pack {d:ℕ} [Finite W] (D:WF p (Vec p d) W):Mu p where
 d:=d
 W:=W
 data:=D
def Mv (B:Mu p):Prop:=
 B.data.Full∧Bc p B.data.Ring∧ldeg p B.data.Ring< p^3
def Same (B C:Mu p):=Nonempty (B.data.Ring≃ₗ⁅ℤ⁆ C.data.Ring)
variable {B C:Mu p}
lemma Mw (hb:B.Mv) (hc:C.Mv) (he:B.Same C):B.d=C.d:=by
 obtain⟨e⟩:=he
 have heq:=(WF.Nt hb.1 hc.1 e).1
 rw[vcard,vcard] at heq
 exact Nat.pow_right_injective hp.out.one_lt heq
lemma Mx (hb:B.Mv) (hc:C.Mv) (he:B.Same C):
   B.data.A=0↔C.data.A=0:=by
 obtain⟨e⟩:=he
 obtain⟨u,hf,hg⟩:=WF.Nr hb.1 hc.1 e
 obtain⟨v,hi,hj⟩:=WF.Nr hc.1 hb.1 e.symm
 exact⟨u.central hf.2 hg.2,v.central hi.2 hj.2⟩
lemma My (hb:B.Mv):B.d+finrank (Fp p) B.W=6:=by
 have hh:=hb.2.1.1
 rw[WF.card,vcard,vsize p B.W,←pad] at hh
 exact Nat.pow_right_injective hp.out.one_lt hh
variable [b:Be p]
include b
lemma Mv.cuts (hb:B.Mv):B.data.Cuts:=
 (B.data.NB hb.2.1.small hb.1).mp (NH hb.2.1.small hb.2.2)
lemma Mv.bounds (hb:B.Mv) (h5:5≤ p):2≤ B.d∧B.d≤4:=by
 have hw:=WF.width hb.1 hb.2.1
 rw[Module.finrank_pi,Fintype.card_fin] at hw
 have ht:=WF.thick h5 hb.2.1 hb.1 hb.cuts
 have ho:=My hb
 omega
lemma Mv.Mz (hb:B.Mv) (h5:5≤ p) (ha:B.data.A=0):
   B.d=3∨B.d=4:=by
 obtain⟨d,W,D⟩:=B
 have hu:=hb.bounds h5
 have hs:=My hb
 change d+finrank (Fp p) W=6 at hs
 change 2≤ d∧d≤4 at hu
 change d=3∨d=4
 by_contra hn
 have:d=2:=by omega
 subst d
 have:=WF.Mt (D:=D) hb.1 ha
 omega
lemma Mv.admissible (hb:B.Mv) (h5:5≤ p) (ha:B.data.A=0):
   admiss B.data.space (6-B.d):=by
 have hh:=My hb
 refine⟨(B.data.Md ha hb.1).trans (by omega),?_,B.data.Mc ha hb.cuts,?_⟩
 · rintro _ ⟨lam,rfl⟩ x
   rw[WF.NX,B.data.alt,m0']
 · obtain⟨lam,hl⟩:=WF.NT h5 hb.2.1 hb.cuts hb.1 ha
   exact⟨_,⟨lam,rfl⟩,fun h=>hl ((B.data.NZ ha lam).mpr h)⟩
lemma MA {L:Type} [LieRing L] [Finite L] (hr:Bc p L) (hl:ldeg p L< p^3):
   ∃B:Mu p,B.Mv∧Nonempty (B.data.Ring≃ₗ⁅ℤ⁆ L):=by
 obtain⟨d,w,F,hF⟩:=Nf hr.small (Nb hr.small (NH hr.small hl))
 have h:=NP hr F.iso.symm
 exact⟨pack F.data,⟨F.full hF.le,h,(BA h.small hr.small F.iso).trans_lt hl⟩,⟨F.iso⟩⟩
end Mu
end Coord
namespace Coord
open Module
variable {p:ℕ} [hp:PP p]
def MB (P:Mu p→ Prop) (n:ℕ):Prop:=
 ∃(I:Type) (_:Finite I) (M:I→ Mu p),nC I=n∧
   (∀i,(M i).Mv∧P (M i))∧
   (∀i j,(M i).Same (M j)→ i=j)∧
   ∀B,B.Mv→ P B→∃i,(M i).Same B
namespace MB
variable {P Q R:Mu p→ Prop} {n m:ℕ}
lemma join (hP:MB P n) (hQ:MB Q m)
   (hd:∀B C,B.Mv→ C.Mv→ P B→ Q C→ B.Same C→ False)
   (hs:∀B,B.Mv→(R B↔P B∨Q B)):
   MB R (n+m):=by
 obtain⟨I,fi,F,hi,hf,hu,ha⟩:=hP
 obtain⟨J,fj,G,hj,hg,hv,hb⟩:=hQ
 refine⟨I⊕ J,inferInstance,Sum.elim F G,by rw[Nat.card_sum,hi,hj],?_,?_,?_⟩
 · rintro (i|j)
   · exact⟨(hf i).1,(hs _ (hf i).1).mpr (.inl (hf i).2)⟩
   · exact⟨(hg j).1,(hs _ (hg j).1).mpr (.inr (hg j).2)⟩
 · rintro (i|j) (a|c) h
   · exact ca' Sum.inl (hu i a h)
   · exact (hd _ _ (hf i).1 (hg c).1 (hf i).2 (hg c).2 h).elim
   · obtain⟨e⟩:=h
     exact (hd _ _ (hf a).1 (hg j).1 (hf a).2 (hg j).2 ⟨e.symm⟩).elim
   · exact ca' Sum.inr (hv j c h)
 · intro B hB h
   rcases (hs B hB).mp h with h|h
   · obtain⟨i,hi⟩:=ha B hB h
     exact⟨Sum.inl i,hi⟩
   · obtain⟨j,hj⟩:=hb B hB h
     exact⟨Sum.inr j,hj⟩
lemma catalogue [b:Be p] (h:MB (fun _:Mu p=>True) n):
   ∃C:Bd p false,nC C.I=n:=by
 obtain⟨I,fi,F,hi,hf,hu,ha⟩:=h
 refine⟨{ I:=I,obj:=fun i=>(F i).data.Ring,
           sound:=fun i=>(hf i).1.2.1,part:=?_,inj:=hu,all:=?_ },hi⟩
 · intro i
   exact iff_of_false (not_le.mpr (hf i).1.2.2) (by decide)
 · intro L l fin hr hl
   obtain⟨B,hB,⟨e⟩⟩:=Mu.MA hr (lt_of_not_ge (fun h=>Bool.false_ne_true (hl.mp h)))
   obtain⟨i,⟨f⟩⟩:=ha B hB trivial
   exact⟨i,⟨f.trans e⟩⟩
end MB
end Coord
namespace Orbits
variable (p:ℕ) [PP p]
abbrev Vec (d:ℕ):=Fin d→ Fp p
abbrev V3:=Vec p 3
abbrev B3:=LinearMap.BilinForm (Fp p) (V3 p)
abbrev D3:=Module.Dual (Fp p) (V3 p)
abbrev MC:=V3 p×D3 p
def admissible (B:B3 p):Prop:=
 spn (Fp p) {x:V3 p | B x x=0}=⊤∧∃x,B x x≠0
def congruent (B C:B3 p):Prop:=
 ∃(c:Fp p) (_:c≠0) (e:V3 p≃ₗ[Fp p] V3 p),
   ∀x y,C (e x) (e y)=c*B x y
def ternaryGoal:Prop:=
 ∃(I:Type) (_:Finite I) (B:I→ B3 p),nC I=(3*p+7)/2∧
   (∀i,admissible p (B i))∧
   (∀i j,congruent p (B i) (B j)→ i=j)∧
   ∀C,admissible p C→∃i,congruent p (B i) C
abbrev S3:=Submodule (Fp p) (MC p)
def lowRank (S:S3 p):Prop:=
 Module.finrank (Fp p) S=3∧
 (∃x:V3 p,∀f:D3 p,(x,f)∉S)∧
 spn (Fp p) {x:MC p | x∈S∧x.2 x.1=0}=S∧
 ∃x∈S,x.2 x.1≠0
def similar (S T:S3 p):Prop:=
 ∃(c:Fp p) (_:c≠0) (e:V3 p≃ₗ[Fp p] V3 p),
   ∀(x:V3 p) (f:D3 p),(x,f)∈S↔
     (e x,c•f.comp e.symm.toLinearMap)∈T
def lowGoal:Prop:=
 ∃(I:Type) (_:Finite I) (S:I→ S3 p),nC I=2+(p+15)/2∧
   (∀i,lowRank p (S i))∧
   (∀i j,similar p (S i) (S j)→ i=j)∧
   ∀T,lowRank p T→∃i,similar p (S i) T
abbrev V4:=Vec p 4
abbrev B4:=LinearMap.BilinForm (Fp p) (V4 p)
abbrev D4:=Module.Dual (Fp p) (V4 p)
abbrev MD:=B4 p×D4 p
abbrev S4:=Submodule (Fp p) (MD p)
def simple (z:MD p):Prop:=
 ∃f:D4 p,f≠0∧(∀x,f x=0→ z.2 x=0)∧
   ∀x y,f x=0→ f y=0→ z.1 x y=0
def plane (S:S4 p):Prop:=
 Module.finrank (Fp p) S=2∧
 (∀z∈S,∀x,z.1 x x=0)∧
 spn (Fp p) {z:MD p | z∈S∧simple p z}=S∧
 ∃z∈S,¬ simple p z
def equivalent (S T:S4 p):Prop:=
 ∃e:V4 p≃ₗ[Fp p] V4 p,∀z:MD p,z∈S↔
   (z.1.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap,z.2.comp e.symm.toLinearMap)∈T
def fourGoal:Prop:=
 ∃(I:Type) (_:Finite I) (S:I→ S4 p),nC I=5+(p+3)/2∧
   (∀i,plane p (S i))∧
   (∀i j,equivalent p (S i) (S j)→ i=j)∧
   ∀T,plane p T→∃i,equivalent p (S i) T
end Orbits
namespace Coord
open Module
variable {p:ℕ} [hp:PP p] {n d:ℕ}
def Reps {X:Type} (P:X→ Prop) (R:X→ X→ Prop) (n:ℕ):Prop:=
 ∃(I:Type) (_:Finite I) (F:I→ X),nC I=n∧
   (∀i,P (F i))∧
   (∀i j,R (F i) (F j)→ i=j)∧
   ∀x,P x→∃i,R (F i) x
def ME (p:ℕ) [PP p] (d n:ℕ):Prop:=
 Reps (fun S:Me p (Vec p d)=>admiss S (6-d)) related n
def axis (d:ℕ) (B:Mu p):Prop:=B.d=d∧B.data.A=0
variable [b:Be p]
include b
set_option synthInstance.maxSize 512 in
lemma MF (h5:5≤ p) (hd:2≤ d) (he:d≤6)
   {S:Me p (Vec p d)} (h:admiss S (6-d)):
   (Mu.pack (systemPacket h.2.1)).Mv:=by
 have hc:nC (Dual (Fp p) S)=p^(6-d):=by
   have hf:=(systemPacket h.2.1).Md rfl (Mg h.2.1)
   erw [Mh h.2.1,h.1] at hf
   rw[vsize p,hf.symm]
 have ho:nC (systemPacket h.2.1).Ring=p^6:=by
   rw[WF.card,hc,vcard,←pad,Nat.add_sub_of_le he]
 obtain⟨z,hz,hb⟩:=h.2.2.2
 rw[←Mh h.2.1] at hz
 obtain⟨lam,rfl⟩:=hz
 have hb':¬ (systemPacket h.2.1).Good lam:=
   fun hg=>hb (((systemPacket h.2.1).NZ rfl lam).mp hg)
 have hf:=Mg h.2.1
 have hw:nC (Dual (Fp p) S)≤ p^4:=hc.trans_le (npw hp.out.pos (by omega))
 exact⟨hf,WF.NV (D:=systemPacket h.2.1) h5 ho hw hf (Mi h) (by simp[systemPacket]) hb'⟩
set_option synthInstance.maxSize 512 in
lemma MG (h5:5≤ p) (hd:2≤ d) (he:d≤6) (h:ME p d n):
   MB (axis (p:=p) d) n:=by
 obtain⟨I,fi,F,hi,hf,hu,ha⟩:=h
 let M:=fun i=>Mu.pack (systemPacket (hf i).2.1)
 refine⟨I,fi,M,hi,fun i=>⟨MF h5 hd he (hf i),rfl,rfl⟩,?_,?_⟩
 · intro i j h
   apply hu i j
   have hk:=(WF.Mo (Mg (hf i).2.1) (Mg (hf j).2.1) rfl rfl).mp h
   erw [Mh (hf i).2.1,Mh (hf j).2.1] at hk
   exact hk
 · rintro B hb ⟨rfl,hz⟩
   obtain⟨i,hi'⟩:=ha _ (hb.admissible h5 hz)
   refine⟨i,(WF.Mo (Mg (hf i).2.1) hb.1 rfl hz).mpr ?_⟩
   erw [Mh (hf i).2.1]
   exact hi'
lemma MH (h5:5≤ p) (h3:ME p 3 n) (h4:Orbits.fourGoal p):
   MB (fun B:Mu p=>B.data.A=0) (n+(5+(p+3)/2)):=by
 have h:=MG (d:=4) (n:=5+(p+3)/2) h5 (by decide) (by decide) h4
 refine (MG h5 (by decide) (by decide) h3).join h ?_ ?_
 · intro B C hb hc hB hC he
   have:=Mu.Mw hb hc he
   have:=hB.1
   have:=hC.1
   omega
 · intro B hb
   exact⟨fun hz=>(hb.Mz h5 hz).imp (fun h=>⟨h,hz⟩) (fun h=>⟨h,hz⟩),
     fun h=>h.elim And.right And.right⟩
end Coord
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
abbrev a (p:ℕ) [PP p]:V3 p:=![1,0,0]
abbrev b (p:ℕ) [PP p]:V3 p:=![0,1,0]
abbrev c (p:ℕ) [PP p]:V3 p:=![0,0,1]
def vol (x y z:V3 p):Fp p:=
 x 0*(y 1*z 2-y 2*z 1)+x 1*(y 2*z 0-y 0*z 2)+x 2*(y 0*z 1-y 1*z 0)
lemma split3 (x:V3 p):x=x 0•a p+x 1•b p+x 2•c p:=by
 ext i
 fin_cases i<;>simp[a,b,c]
def cross:V3 p→ₗ[Fp p] B3 p where
 toFun x:=
   { toFun:=fun y=>
       { toFun:=vol x y
         map_add':=fun z t=>by simp only[vol,Pi.add_apply];ring
         map_smul':=fun s z=>by simp[vol];ring }
     map_add':=fun y z=>lex' fun t=>by
       change vol x (y+z) t=vol x y t+vol x z t
       simp only[vol,Pi.add_apply];ring
     map_smul':=fun s y=>lex' fun z=>by
       change vol x (s•y) z=s*vol x y z
       simp[vol];ring }
 map_add' x y:=lex' fun z=>lex' fun t=>by
   change vol (x+y) z t=vol x z t+vol y z t
   simp only[vol,Pi.add_apply];ring
 map_smul' s x:=lex' fun y=>lex' fun z=>by
   change vol (s•x) y z=s*vol x y z
   simp[vol];ring
@[simp] lemma MI (x y z:V3 p):cross x y z=vol x y z:=rfl
lemma cramer (x y z t:V3 p):
   vol x y z•t=vol t y z•x+vol x t z•y+vol x y t•z:=by
 ext i
 fin_cases i<;>simp[vol]<;>ring
lemma MJ {x:V3 p} (h:∀y z,vol x y z=0):x=0:=by
 ext i
 fin_cases i
 · simpa[vol,b,c] using h (b p) (c p)
 · simpa[vol,c,a] using h (c p) (a p)
 · simpa[vol,a,b] using h (a p) (b p)
lemma MK:Injective (cross (p:=p)):=by
 intro x y h
 apply sez.mp
 apply MJ
 intro v w
 rw[←MI,mS',h,ss']
 rfl
lemma ML (F:B3 p) (h:∀x,F x x=0):
   ∃x,cross x=F:=by
 have hs (u v:V3 p):F v u=-F u v:=by
   have hh:=h (u+v)
   rw[mA' F,lap,mA',mA',h,h,za',a0'] at hh
   exact eq_neg_of_add_eq_zero_left (by rw[acm];exact hh)
 refine⟨![F (b p) (c p),F (c p) (a p),F (a p) (b p)],?_⟩
 apply lex'
 intro x
 apply lex'
 intro y
 rw[MI]
 conv_rhs=>rw[split3 x,split3 y]
 simp only[mA',ms',lap,lsp,h,hs (b p) (c p),
   hs (c p) (a p),hs (a p) (b p),sm']
 simp[vol]
 ring
def det (e:V3 p≃ₗ[Fp p] V3 p):Fp p:=vol (e (a p)) (e (b p)) (e (c p))
set_option maxHeartbeats 700000 in
lemma MM (e:V3 p≃ₗ[Fp p] V3 p) (x y z:V3 p):
   vol (e x) (e y) (e z)=det e*vol x y z:=by
 have he (u:V3 p):e u=u 0•e (a p)+u 1•e (b p)+u 2•e (c p):=by
   conv_lhs=>rw[split3 u]
   rw[mA',mA',ms',ms',ms']
 rw[he x,he y,he z]
 simp only[det,vol,Pi.add_apply,Pi.smul_apply,sm']
 ring
lemma MN (e:V3 p≃ₗ[Fp p] V3 p):det e≠0:=by
 intro h
 have hh:=MM e (e.symm (a p)) (e.symm (b p)) (e.symm (c p))
 simp only[e.apply_symm_apply,h,zm0] at hh
 simp[vol,a,b,c] at hh
end
end Coord.Tri
namespace Coord.Tri
section
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma ann (x:V3 p):∃f:D3 p,f≠0∧f x=0:=by
 let S:=spn (Fp p) ({x}:Set (V3 p))
 have hs:S≠⊤:=by
   intro h
   have hu:finrank (Fp p) S≤1:=(finrank_span_le_card {x}).trans (by simp)
   rw[h,finrank_top,Module.finrank_pi,Fintype.card_fin] at hu
   omega
 obtain⟨y,hy⟩:∃y,y∉S:=by
   by_contra! hh
   exact hs (top_unique fun y _=>hh y)
 obtain⟨f,hf,hz⟩:=Nu (p:=p) (T:=S.toAddSubgroup) (x:=y) hy
 exact⟨f,fun h=>hf (h▸rfl),hz x (sss' (Set.mem_singleton x))⟩
lemma MO {x y z:V3 p} {f:D3 p} (hf:f≠0)
   (hx:f x=0) (hy:f y=0) (hz:f z=0):vol x y z=0:=by
 obtain⟨w,hw⟩:=lsur.mpr hf 1
 have hh:=ca' f (cramer x y z w)
 simpa[mA',ms',hx,hy,hz,hw] using hh
lemma MP {x:V3 p} {f:D3 p}
   (h:∀y z,f y=0→ f z=0→ vol x y z=0):f x=0:=by
 by_contra hn
 apply hn
 suffices x=0 by rw[this,m0']
 apply MJ
 intro y z
 have ht (a:V3 p):f (f x•a-f a•x)=0:=by
   simp[mc']
 have hh:=h _ _ (ht y) (ht z)
 have he:f x*(f x*vol x y z)=0:=by
   rw[←hh]
   simp only[vol,Pi.sub_apply,Pi.smul_apply,sm']
   ring
 exact (me0.mp ((me0.mp he).resolve_left hn)).resolve_left hn
def embed:MC p→ₗ[Fp p] NW p (V3 p):=
 LinearMap.prodMap cross LinearMap.id
lemma MQ:Injective (embed (p:=p)):=by
 intro x y he
 exact pe' (MK (ca' Prod.fst he)) (ca' (fun z:NW p (V3 p)=>z.2) he)
lemma MR (x:MC p) (y:V3 p):(embed x).1 y y=0:=by
 change vol x.1 y y=0
 unfold vol
 ring
lemma MS (x:MC p):plain (embed x)↔x.2 x.1=0:=by
 constructor
 · rintro⟨f,-,hP,hK⟩
   exact hP _ (MP (x:=x.1) hK)
 · intro h
   by_cases hf:x.2=0
   · obtain⟨f,hn,hx⟩:=ann x.1
     exact⟨f,hn,fun y _=>show x.2 y=0 by rw[hf];rfl,fun _ _=>MO hn hx⟩
   exact⟨x.2,hf,fun _ h=>h,fun _ _=>MO hf h⟩
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
def ok (S:S3 p):Prop:=
 finrank (Fp p) S=3∧
 spn (Fp p) {z | z∈S∧z.2 z.1=0}=S∧
 ∃z∈S,z.2 z.1≠0
lemma MT (S:S3 p):admiss (S.map embed) 3↔ok S:=by
 have hh:{z | z∈S.map embed∧plain z}=embed '' {z | z∈S∧z.2 z.1=0}:=by
   ext z
   constructor
   · rintro⟨⟨x,hx,rfl⟩,h⟩
     exact⟨x,⟨hx,(MS _).mp h⟩,rfl⟩
   · rintro⟨x,⟨hx,h⟩,rfl⟩
     exact⟨⟨x,hx,rfl⟩,(MS _).mpr h⟩
 rw[admiss,hh,←Submodule.map_span,(Submodule.map_injective_of_injective MQ).eq_iff,
   ←(Submodule.equivMapOfInjective _ MQ S).finrank_eq]
 constructor
 · rintro⟨hr,-,hs,z,⟨x,hx,rfl⟩,hn⟩
   exact⟨hr,hs,x,hx,fun h=>hn ((MS x).mpr h)⟩
 · rintro⟨hr,hs,x,hx,hn⟩
   refine⟨hr,?_,hs,_,⟨x,hx,rfl⟩,fun h=>hn ((MS x).mp h)⟩
   rintro z ⟨y,-,rfl⟩
   exact MR y
lemma MU {T:Me p (V3 p)} (ht:admiss T 3):
   ∃S:S3 p,ok S∧S.map embed=T:=by
 let S:=T.comap embed
 have he:S.map embed=T:=by
   apply lanti
   · rintro _ ⟨x,hx,rfl⟩
     exact hx
   · intro z hz
     obtain⟨x,hx⟩:=ML z.1 (ht.2.1 z hz)
     have hx':embed (x,z.2)=z:=pe' hx rfl
     exact⟨(x,z.2),show embed (x,z.2)∈T by rwa[hx'],hx'⟩
 exact⟨S,(MT S).mp (by rwa[he]),he⟩
lemma MV (S:S3 p) (x:MC p):embed x∈S.map embed↔x∈S:=by
 constructor
 · rintro⟨z,hz,he⟩
   exact MQ he▸hz
 · exact fun hx=>⟨x,hx,rfl⟩
lemma MW (e:V3 p≃ₗ[Fp p] V3 p) (x:V3 p) (f:D3 p):
   embed (e x,det e•f.comp e.symm.toLinearMap)=
     det e•pull e.symm (embed (x,f)):=by
 refine pe' ?_ rfl
 apply lex'
 intro y
 apply lex'
 intro z
 obtain⟨y,rfl⟩:=e.surjective y
 obtain⟨z,rfl⟩:=e.surjective z
 change vol (e x) (e y) (e z)=det e*vol x (e.symm (e y)) (e.symm (e z))
 rw[e.symm_apply_apply,e.symm_apply_apply,MM]
lemma MX {S T:S3 p} (h:related (S.map embed) (T.map embed)):
   similar p S T:=by
 obtain⟨e,he⟩:=h
 refine⟨det e,MN e,e,fun x f=>?_⟩
 rw[←MV S,←MV T,MW,Submodule.smul_mem_iff _ (MN e)]
 exact he _
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma MY {S T:S3 p} (h:similar p S T):
   related (S.map embed) (T.map embed):=by
 obtain⟨s,hs,e,he⟩:=h
 let r:=s/det e
 have hr:r≠0:=div_ne_zero hs (MN e)
 have hrs:r*det e=s:=dmc _ (MN e)
 let E:=e.trans (LinearEquiv.smulOfNeZero (Fp p) (V3 p) r hr)
 have hE (x:V3 p):E x=r•e x:=rfl
 have hpull (x:V3 p) (f:D3 p):
     embed (e x,s•f.comp e.symm.toLinearMap)=
     (r*s)•pull E.symm (embed (x,f)):=by
   apply Mm E
   rw[ms',show pull E (pull E.symm (embed (x,f)))=embed (x,f) from Ml E.symm _]
   apply pe'
   · apply lex'
     intro y
     apply lex'
     intro z
     change cross (e x) (E y) (E z)=(r*s)*vol x y z
     rw[hE,hE,ms' (cross (e x)),lsp,ms',MI,MM,
       sm',sm',←hrs]
     ring
   · apply lex'
     intro y
     change s*f (e.symm (E y))=(r*s)*f y
     rw[hE,ms',e.symm_apply_apply,ms',sm']
     ring
 have ht (x:V3 p) (f:D3 p):(x,f)∈S↔pull E.symm (embed (x,f))∈T.map embed:=by
   rw[he,←MV T,hpull,Submodule.smul_mem_iff _ (mn0 hr hs)]
 refine⟨E,fun z=>⟨?_,?_⟩⟩
 · rintro⟨⟨x,f⟩,hx,rfl⟩
   exact (ht x f).mp hx
 · intro hz
   have hz2:=hz
   obtain⟨⟨x,f⟩,-,hf⟩:=hz2
   let g:=s⁻¹•f.comp e.toLinearMap
   have hg:s•g.comp e.symm.toLinearMap=f:=by
     apply lex'
     intro y
     simp[g,hs]
   have hu:=hpull (e.symm x) g
   rw[e.apply_symm_apply,hg,hf,←ms'] at hu
   have hv:=Mm E.symm hu
   rw[hv,Submodule.smul_mem_iff _ (mn0 hr hs),MV,ht]
   rw[hv,ms',Submodule.smul_mem_iff _ (mn0 hr hs)] at hz
   exact hz
lemma MZ {n:ℕ} (h:Reps (ok (p:=p)) (similar p) n):ME p 3 n:=by
 obtain⟨I,fi,F,hi,hf,hu,ha⟩:=h
 refine⟨I,fi,fun i=>(F i).map embed,hi,fun i=>(MT _).mpr (hf i),
   fun i j h=>hu i j (MX h),?_⟩
 intro T ht
 obtain⟨S,hs,rfl⟩:=MU ht
 obtain⟨i,hh⟩:=ha S hs
 exact⟨i,MY hh⟩
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
def pair (B:B3 p):V3 p→ₗ[Fp p] MC p:=LinearMap.id.prod B
def graph (B:B3 p):S3 p:=lr (pair B)
lemma Fa (B:B3 p):Injective (pair B):=
 fun _ _ h=>ca' (fun z:MC p=>z.1) h
@[simp] lemma Fb (B:B3 p) (x:V3 p) (f:D3 p):
   (x,f)∈graph B↔B x=f:=by
 constructor
 · rintro⟨y,hy⟩
   change (y,B y)=(x,f) at hy
   have:=Prod.mk.inj hy
   exact this.1▸this.2
 · rintro rfl
   exact⟨x,rfl⟩
lemma Fc (B:B3 p):ok (graph B)↔admissible p B:=by
 have he:{z | z∈graph B∧z.2 z.1=0}=pair B '' {x | B x x=0}:=by
   ext z
   constructor
   · rintro⟨⟨x,rfl⟩,h⟩
     exact⟨x,h,rfl⟩
   · rintro⟨x,h,rfl⟩
     exact⟨⟨x,rfl⟩,h⟩
 have hr:finrank (Fp p) (graph B)=3:=by
   rw[graph,LinearMap.finrank_range_of_inj (Fa B),Module.finrank_pi,Fintype.card_fin]
 rw[ok,he,←Submodule.map_span]
 constructor
 · rintro⟨-,hs,z,⟨x,rfl⟩,hx⟩
   exact⟨Submodule.map_injective_of_injective (Fa B) (by rw[hs,Submodule.map_top];rfl),
     x,hx⟩
 · rintro⟨hs,x,hx⟩
   rw[hs,Submodule.map_top]
   exact⟨hr,rfl,_,⟨x,rfl⟩,hx⟩
set_option synthInstance.maxSize 512 in
lemma Fd (S:S3 p) (h:ok S):lowRank p S∨∃B,admissible p B∧graph B=S:=by
 by_cases hh:∃x:V3 p,∀f:D3 p,(x,f)∉S
 · exact .inl ⟨h.1,hh,h.2⟩
 push Not at hh
 let f:S→ₗ[Fp p] V3 p:=(LinearMap.fst _ _ _).comp S.subtype
 have hs:Surjective f:=by
   intro x
   obtain⟨g,hg⟩:=hh x
   exact⟨⟨(x,g),hg⟩,rfl⟩
 have hd:finrank (Fp p) S=finrank (Fp p) (V3 p):=by
   rw[h.1,Module.finrank_pi,Fintype.card_fin]
 have hi:Injective f:=
   (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=f)).mpr hs
 let e:=leb f ⟨hi,hs⟩
 let B:B3 p:=(LinearMap.snd _ _ _).comp (S.subtype.comp e.symm.toLinearMap)
 have hb (x:V3 p):pair B x=(e.symm x).val:=
   pe' (e.apply_symm_apply x).symm rfl
 have hg:graph B=S:=by
   apply lanti
   · rintro _ ⟨x,rfl⟩
     rw[hb]
     exact (e.symm x).property
   · intro z hz
     let y:S:=⟨z,hz⟩
     exact⟨e y,(hb _).trans (ca' Subtype.val (e.symm_apply_apply y))⟩
 exact .inr ⟨B,(Fc B).mp (by rwa[hg]),hg⟩
lemma Fe (B C:B3 p):similar p (graph B) (graph C)↔congruent p B C:=by
 constructor
 · rintro⟨s,hs,e,he⟩
   refine⟨s,hs,e,fun x y=>?_⟩
   have hh:=(Fb C _ _).mp ((he x (B x)).mp ((Fb B _ _).mpr rfl))
   rw[hh]
   simp
 · rintro⟨s,hs,e,he⟩
   refine⟨s,hs,e,fun x f=>?_⟩
   rw[Fb,Fb]
   constructor
   · rintro rfl
     apply lex'
     intro y
     obtain⟨y,rfl⟩:=e.surjective y
     simp[he]
   · intro h
     apply lex'
     intro y
     apply mul_left_cancel₀ hs
     rw[←he,h]
     simp
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma reverse {S T:S3 p} (h:similar p S T):similar p T S:=by
 obtain⟨s,hs,e,he⟩:=h
 refine⟨s⁻¹,inz hs,e.symm,fun x f=>?_⟩
 have hh:s•(s⁻¹•f.comp e.toLinearMap).comp e.symm.toLinearMap=f:=by
   apply lex'
   intro y
   simp[hs]
 rw[he,e.apply_symm_apply,LinearEquiv.symm_symm,hh]
lemma disjoint {S:S3 p} (h:lowRank p S) (B:B3 p) (hs:similar p (graph B) S):
   False:=by
 obtain⟨x,hx⟩:=h.2.1
 obtain⟨s,_,e,he⟩:=hs
 obtain⟨y,rfl⟩:=e.surjective x
 exact hx _ ((he y _).mp ((Fb B y _).mpr rfl))
lemma Ff (h:lowGoal p) (k:ternaryGoal p):
   ME p 3 (2+(p+15)/2+(3*p+7)/2):=by
 obtain⟨I,fi,F,hi,hf,hu,ha⟩:=h
 obtain⟨J,fj,G,hj,hg,hv,hb⟩:=k
 apply MZ
 refine⟨I⊕ J,inferInstance,Sum.elim F (fun j=>graph (G j)),
   by rw[Nat.card_sum,hi,hj],?_,?_,?_⟩
 · rintro (i|j)
   · exact⟨(hf i).1,(hf i).2.2⟩
   · exact (Fc _).mpr (hg j)
 · rintro (i|j) (a|c) he
   · exact ca' Sum.inl (hu i a he)
   · exact (disjoint (hf i) (G c) (reverse he)).elim
   · exact (disjoint (hf a) (G j) he).elim
   · exact ca' Sum.inr (hv j c ((Fe _ _).mp he))
 · intro S hS
   rcases Fd S hS with hl|⟨B,hB,rfl⟩
   · obtain⟨i,h'⟩:=ha S hl
     exact⟨Sum.inl i,h'⟩
   · obtain⟨j,h'⟩:=hb B hB
     exact⟨Sum.inr j,(Fe _ _).mpr h'⟩
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
lemma Fg (S:S3 p):similar p S S:=by
 refine⟨1,on0,LinearEquiv.refl _ _,fun x f=>?_⟩
 simp
lemma Fh {S T U:S3 p} (h:similar p S T) (k:similar p T U):
   similar p S U:=by
 obtain⟨s,hs,e,he⟩:=h
 obtain⟨t,ht,d,hd⟩:=k
 refine⟨t*s,mn0 ht hs,e.trans d,fun x f=>?_⟩
 rw[he,hd]
 have hh:t•(s•f.comp e.symm.toLinearMap).comp d.symm.toLinearMap=
     (t*s)•f.comp (e.trans d).symm.toLinearMap:=by
   apply lex'
   intro y
   simp[ma']
 rw[hh]
 rfl
def origin (S:S3 p):=S.map (LinearMap.fst (Fp p) (V3 p) (D3 p))
def pure (S:S3 p):=S.comap (LinearMap.inr (Fp p) (V3 p) (D3 p))
def support (S:S3 p):=(pure S).dualCoannihilator
lemma Fi (S:S3 p) (x:V3 p):x∈origin S↔∃f:D3 p,(x,f)∈S:=by
 constructor
 · rintro⟨⟨y,f⟩,hy,rfl⟩
   exact⟨f,hy⟩
 · rintro⟨f,hf⟩
   exact⟨(x,f),hf,rfl⟩
lemma Fj (S:S3 p) (f:D3 p):f∈pure S↔(0,f)∈S:=Iff.rfl
lemma Fk (S:S3 p) (x:V3 p):
   x∈support S↔∀f:D3 p,(0,f)∈S→ f x=0:=by
 rw[support,Submodule.mem_dualCoannihilator]
 rfl
lemma Fl {K M N:Type} [Field K] [AddCommGroup M] [Module K M]
   [AddCommGroup N] [Module K N] [FiniteDimensional K M] [FiniteDimensional K N]
   (S:Submodule K (M×N)):
   finrank K (S.map (LinearMap.fst K M N))+finrank K (S.comap (LinearMap.inr K M N))=
     finrank K S:=by
 let f:=LinearMap.fst K M N
 let g:=LinearMap.inr K M N
 have h:(S.comap g).map g=S⊓lk f:=by
   ext z
   constructor
   · rintro⟨u,hu,rfl⟩
     exact⟨hu,rfl⟩
   · rintro⟨hz,he⟩
     have ht:g z.2=z:=pe' (show z.1=0 from he).symm rfl
     exact⟨z.2,show g z.2∈S by rwa[ht],ht⟩
 have hg:Injective g:=fun _ _ h=>ca' (fun z:M×N=>z.2) h
 rw[(Submodule.equivMapOfInjective g hg (S.comap g)).finrank_eq,h]
 let l:=f.comp S.subtype
 have hrs:lr l=S.map f:=by
   ext x
   exact⟨fun⟨y,hy⟩=>⟨y.val,y.property,hy⟩,fun⟨y,hy,hx⟩=>⟨⟨y,hy⟩,hx⟩⟩
 have hks:(lk l).map S.subtype=S⊓lk f:=by
   ext z
   constructor
   · rintro⟨x,hx,rfl⟩
     exact⟨x.property,hx⟩
   · rintro⟨hz,hf⟩
     exact⟨⟨z,hz⟩,hf,rfl⟩
 rw[←hrs,←hks,←(Submodule.equivMapOfInjective _ S.subtype_injective _).finrank_eq]
 exact LinearMap.finrank_range_add_finrank_ker l
lemma Fm (S:S3 p):
   finrank (Fp p) (origin S)+finrank (Fp p) (pure S)=finrank (Fp p) S:=
 Fl S
lemma Fn {S:S3 p} (h:lowRank p S):
   finrank (Fp p) (support S)=finrank (Fp p) (origin S):=by
 have hu:=Fm S
 rw[h.1] at hu
 have hr:=Subspace.finrank_add_finrank_dualCoannihilator_eq (pure S)
 rw[Module.finrank_pi,Fintype.card_fin] at hr
 exact Nat.add_left_cancel (hr.trans ((Nat.add_comm _ _).trans hu).symm)
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p] {S T:S3 p}
lemma Fo {f:D3 p}:(0,f)∈S↔∀x∈support S,f x=0:=by
 change f∈pure S↔_
 rw[←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=pure S),Submodule.mem_dualAnnihilator]
 rfl
lemma fiber {x:V3 p} {f:D3 p} (h:(x,f)∈S) (g:D3 p):
   (x,g)∈S↔∀y∈support S,g y=f y:=by
 rw[←S.sub_mem_iff_left h,Prod.mk_sub_mk,ss',Fo]
 simp only[lsb,sez]
lemma Fq {S:S3 p} (h:lowRank p S):
   finrank (Fp p) (origin S)=1∨finrank (Fp p) (origin S)=2:=by
 have hpos:origin S≠⊥:=by
   obtain⟨⟨x,f⟩,hx,hf⟩:=h.2.2.2
   intro he
   have hu:=(Fi S x).mpr ⟨f,hx⟩
   rw[he,Submodule.mem_bot] at hu
   exact hf (show f x=0 by rw[hu,m0'])
 have hlt:origin S<⊤:=by
   obtain⟨x,hx⟩:=h.2.1
   apply lt_top_iff_ne_top.mpr
   intro he
   obtain⟨f,hf⟩:=(Fi S x).mp (show x∈origin S by rw[he];trivial)
   exact hx f hf
 have h1:=Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hpos)
 have h2:=Submodule.finrank_lt_finrank_of_lt hlt
 rw[finrank_bot] at h1
 rw[finrank_top,Module.finrank_pi,Fintype.card_fin] at h2
 omega
def relates (S T:S3 p) (e:V3 p≃ₗ[Fp p] V3 p) (s:Fp p):=
 s≠0∧∀(x:V3 p) (f:D3 p),(x,f)∈S↔
   (e x,s•f.comp e.symm.toLinearMap)∈T
variable {e:V3 p≃ₗ[Fp p] V3 p} {s:Fp p}
lemma relates.pullback (h:relates S T e s) (x:V3 p) (g:D3 p):
   (e x,g)∈T↔(x,s⁻¹•g.comp e.toLinearMap)∈S:=by
 rw[h.2]
 have he:s•(s⁻¹•g.comp e.toLinearMap).comp e.symm.toLinearMap=g:=by
   apply lex'
   intro y
   simp[h.1]
 rw[he]
lemma relates.src (h:relates S T e s) (x:V3 p):x∈origin S↔e x∈origin T:=by
 rw[Fi,Fi]
 exact⟨fun⟨f,hf⟩=>⟨_,(h.2 _ _).mp hf⟩,fun⟨f,hf⟩=>⟨_,(h.pullback _ _).mp hf⟩⟩
lemma relates.dst (h:relates S T e s) (x:V3 p):x∈support S↔e x∈support T:=by
 rw[Fk,Fk]
 constructor
 · intro hx f hf
   rw[←m0' e] at hf
   have hy:=hx _ ((h.pullback 0 f).mp hf)
   simpa[h.1] using hy
 · intro hx f hf
   have ht:=(h.2 _ _).mp hf
   rw[m0'] at ht
   simpa[h.1] using hx _ ht
lemma relates.rank (h:relates S T e s):
   finrank (Fp p) (origin S)=finrank (Fp p) (origin T):=by
 have he:(origin S).map e.toLinearMap=origin T:=by
   ext y
   obtain⟨x,rfl⟩:=e.surjective y
   rw[←h.src]
   exact⟨fun⟨z,hz,he⟩=>e.injective he▸hz,fun hx=>⟨x,hx,rfl⟩⟩
 rw[←he]
 exact (Submodule.equivMapOfInjective _ e.injective _).finrank_eq
lemma relates.aligned (h:relates S T e s):
   origin S=support S↔origin T=support T:=by
 constructor
 · intro he
   ext y
   obtain⟨x,rfl⟩:=e.surjective y
   rw[←h.src,←h.dst,he]
 · intro he
   ext x
   rw[h.src,h.dst,he]
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p] {S:S3 p}
def nullSpan (S:S3 p):=spn (Fp p) {z | z∈S∧z.2 z.1=0}
lemma Fr {f:D3 p} (h:(0,f)∈S):(0,f)∈nullSpan S:=
 sss' ⟨h,m0' f⟩
lemma Fs {x:V3 p} {f:D3 p} (h:(x,f)∈S) (hx:x∉support S):
   (x,f)∈nullSpan S:=by
 rw[Fk] at hx
 push Not at hx
 obtain⟨g,hg,hn⟩:=hx
 let t:=f x/g x
 have he:(x,f)-t•((0,g):MC p)∈nullSpan S:=by
   refine sss' ⟨S.sub_mem h (S.smul_mem t hg),?_⟩
   change (f-t•g) (x-t•(0:V3 p))=0
   rw[sz0,s0',lsb,lsp,sm',
     show t*g x=f x from dmc _ hn,ss']
 exact ((nullSpan S).sub_mem_iff_left ((nullSpan S).smul_mem t (Fr hg))).mp he
lemma Ft {v:V3 p} (hv:v∈origin S) (hn:v∉support S):nullSpan S=S:=by
 obtain⟨g,hg⟩:=(Fi S v).mp hv
 refine lanti (ssl.mpr fun _ h=>h.1) ?_
 rintro⟨x,f⟩ hx
 by_cases ht:x∈support S
 · apply ((nullSpan S).add_mem_iff_left (Fs hg hn)).mp
   apply Fs (show (x+v,f+g)∈S from S.add_mem hx hg)
   exact fun h=>hn (((support S).add_mem_iff_right ht).mp h)
 exact Fs hx ht
lemma Fu {v:V3 p} (hv:v∈origin S) (hn:v∉support S):
   ∃z∈S,z.2 z.1≠0:=by
 obtain⟨g,hg⟩:=(Fi S v).mp hv
 rw[Fk] at hn
 push Not at hn
 obtain⟨f,hf,hv⟩:=hn
 by_cases ht:g v=0
 · refine⟨_,S.add_mem hg hf,?_⟩
   change (g+f) (v+0)≠0
   rwa[a0',lap,ht,za']
 exact⟨_,hg,ht⟩
lemma Fv (hr:finrank (Fp p) S=3)
   (hs:finrank (Fp p) (origin S)<3)
   {v:V3 p} (hv:v∈origin S) (hn:v∉support S):lowRank p S:=by
 refine⟨hr,?_,Ft hv hn,Fu hv hn⟩
 by_contra! hh
 have he:origin S=⊤:=top_unique fun x _=>(Fi S x).mpr (hh x)
 rw[he,finrank_top,Module.finrank_pi,Fintype.card_fin] at hs
 exact lt_irrefl _ hs
end Coord.Tri
namespace Coord.Tri
section
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
abbrev Sub (p:ℕ) [PP p]:=Submodule (Fp p) (V3 p)
def attached (U R:Sub p) (B:B3 p):S3 p where
 carrier:={ z | z.1∈U∧∀y∈R,z.2 y=B z.1 y }
 zero_mem':=⟨U.zero_mem,fun y _=>by change (0:Fp p)=B 0 y;simp⟩
 add_mem':=fun {x y} hx hy=>⟨U.add_mem hx.1 hy.1,fun z hz=>by
   change (x.2+y.2) z=B (x.1+y.1) z
   rw[lap,hx.2 z hz,hy.2 z hz,mA',lap]⟩
 smul_mem':=fun s x hx=>⟨U.smul_mem s hx.1,fun z hz=>by
   change (s•x.2) z=B (s•x.1) z
   rw[lsp,hx.2 z hz,ms',lsp]⟩
variable {U R U' R':Sub p} {B C:B3 p}
lemma Fw {x:V3 p} {f:D3 p}:
   (x,f)∈attached U R B↔x∈U∧∀y∈R,f y=B x y:=Iff.rfl
@[simp] lemma Fx (U R:Sub p) (B:B3 p):origin (attached U R B)=U:=by
 ext x
 rw[Fi]
 exact⟨fun⟨_,hf⟩=>hf.1,fun h=>⟨B x,h,fun _ _=>rfl⟩⟩
lemma Fy (U R:Sub p) (B:B3 p):pure (attached U R B)=R.dualAnnihilator:=by
 ext f
 rw[Fj,Fw,Submodule.mem_dualAnnihilator]
 simp
@[simp] lemma Fz (U R:Sub p) (B:B3 p):support (attached U R B)=R:=by
 rw[support,Fy,Subspace.dualAnnihilator_dualCoannihilator_eq]
lemma FA (h:finrank (Fp p) U=finrank (Fp p) R) (B:B3 p):
   finrank (Fp p) (attached U R B)=3:=by
 rw[←Fm,Fx,Fy,h,Subspace.finrank_add_finrank_dualAnnihilator_eq,
   Module.finrank_pi,Fintype.card_fin]
lemma FB (S:S3 p):∃B,S=attached (origin S) (support S) B:=by
 let q:=(LinearMap.fst (Fp p) (V3 p) (D3 p)).comp S.subtype
 obtain⟨r,hr⟩:=q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
 obtain⟨l,hl⟩:=(lr q).subtype.exists_leftInverse_of_injective
   (lr q).ker_subtype
 let m:=r.comp l
 let B:B3 p:=(LinearMap.snd (Fp p) (V3 p) (D3 p)).comp (S.subtype.comp m)
 have hs (x:V3 p) (hx:x∈origin S):(x,B x)∈S:=by
   obtain⟨f,hf⟩:=(Fi S x).mp hx
   let z:lr q:=⟨x,⟨⟨(x,f),hf⟩,rfl⟩⟩
   have hl':l x=z:=LinearMap.congr_fun hl z
   have he:q (m x)=x:=by
     change q (r (l x))=_
     rw[hl']
     exact ca' Subtype.val (LinearMap.congr_fun hr z)
   have hh:(m x).val=(x,B x):=pe' he rfl
   exact hh▸(m x).property
 refine⟨B,?_⟩
 ext z
 obtain⟨x,f⟩:=z
 rw[Fw]
 exact⟨fun h=>have hx:=(Fi S x).mpr ⟨f,h⟩;⟨hx,(fiber (hs x hx) _).mp h⟩,
   fun h=>(fiber (hs x h.1) _).mpr h.2⟩
lemma FC {s:Fp p} {e:V3 p≃ₗ[Fp p] V3 p}:
   relates (attached U R B) (attached U' R' C) e s↔
     s≠0∧(∀x,x∈U↔e x∈U')∧(∀y,y∈R↔e y∈R')∧
     ∀x∈U,∀y∈R,C (e x) (e y)=s*B x y:=by
 constructor
 · intro h
   have hu:∀x,x∈U↔e x∈U':=fun x=>by simpa using h.src x
   have hv:∀y,y∈R↔e y∈R':=fun y=>by simpa using h.dst y
   refine⟨h.1,hu,hv,fun x hx y hy=>?_⟩
   have hh:=(Fw.mp ((h.2 x (B x)).mp ⟨hx,fun _ _=>rfl⟩)).2 (e y) ((hv y).mp hy)
   simpa using hh.symm
 · rintro⟨hs,hu,hv,hc⟩
   refine⟨hs,fun x f=>?_⟩
   rw[Fw,Fw,←hu]
   refine and_congr_right fun hx=>⟨?_,?_⟩
   · intro h y hy
     obtain⟨y,rfl⟩:=e.surjective y
     have ht:=(hv _).mpr hy
     simp[hc x hx y ht,h y ht]
   · intro h y hy
     have hh:=h (e y) ((hv _).mp hy)
     apply mul_left_cancel₀ hs
     simpa[hc x hx y hy] using hh
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
def line (x:V3 p):Sub p:=spn (Fp p) {x}
def sheet (x y:V3 p):Sub p:=line x⊔line y
lemma FD {x y:V3 p}:y∈line x↔∃s:Fp p,s•x=y:=
 ssl'
lemma own (x:V3 p):x∈line x:=FD.mpr ⟨1,os1 _ _⟩
lemma FE {x y z:V3 p}:z∈sheet x y↔∃s t:Fp p,s•x+t•y=z:=by
 rw[sheet,Submodule.mem_sup]
 constructor
 · rintro⟨u,hu,v,hv,rfl⟩
   obtain⟨s,rfl⟩:=FD.mp hu
   obtain⟨t,rfl⟩:=FD.mp hv
   exact⟨s,t,rfl⟩
 · rintro⟨s,t,rfl⟩
   exact⟨_,FD.mpr ⟨s,rfl⟩,_,FD.mpr ⟨t,rfl⟩,rfl⟩
lemma FF {x:V3 p} {S:Sub p} (h:x∈S):line x≤ S:=
 ssl.mpr (Set.singleton_subset_iff.mpr h)
lemma first (x y:V3 p):x∈sheet x y:=(show line x≤ sheet x y from le_sup_left) (own x)
lemma second (x y:V3 p):y∈sheet x y:=(show line y≤ sheet x y from le_sup_right) (own y)
lemma FG {x:V3 p} (hx:x≠0):finrank (Fp p) (line x)=1:=
 finrank_span_singleton hx
lemma FH {x y:V3 p} (hx:x≠0) (hy:y∉line x):
   finrank (Fp p) (sheet x y)=2:=by
 have hny:y≠0:=fun h=>hy (h▸zero_mem _)
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (line x) (line y)
 rw[FG hx,FG hny] at hh
 have hs:line x< sheet x y:=lt_of_le_not_ge le_sup_left (fun h=>hy (h (second _ _)))
 have ht:=Submodule.finrank_lt_finrank_of_lt hs
 rw[FG hx] at ht
 unfold sheet at*
 omega
lemma FI {S:Sub p} (h:finrank (Fp p) S=1) {x:V3 p} (hx:x∈S)
   (hn:x≠0):S=line x:=
 (Submodule.eq_of_le_of_finrank_eq (FF hx) ((FG hn).trans h.symm)).symm
lemma FJ {S:Sub p} (h:finrank (Fp p) S=2) {x y:V3 p}
   (hx:x∈S) (hy:y∈S) (hn:x≠0) (hi:y∉line x):S=sheet x y:=
 (Submodule.eq_of_le_of_finrank_eq (sup_le (FF hx) (FF hy))
   ((FH hn hi).trans h.symm)).symm
lemma FK {S:Sub p} (h:0< finrank (Fp p) S):∃x∈S,x≠(0:V3 p):=by
 by_contra! hn
 have he:S=⊥:=le_bot_iff.mp fun x hx=>hn x hx
 rw[he,finrank_bot] at h
 exact lt_irrefl _ h
lemma FL {U R:Sub p} (h:finrank (Fp p) U< finrank (Fp p) R):
   ∃x∈R,x∉U:=by
 by_contra! he
 exact h.not_ge (Submodule.finrank_mono fun x hx=>he x hx)
lemma outside (S:Sub p) (h:finrank (Fp p) S<3):∃x,x∉S:=by
 have ht:finrank (Fp p) S< finrank (Fp p) (⊤:Sub p):=by
   rw[finrank_top,Module.finrank_pi,Fintype.card_fin]
   exact h
 obtain⟨x,_,hx⟩:=FL ht
 exact⟨x,hx⟩
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
section
def columns (u v w:V3 p):V3 p→ₗ[Fp p] V3 p where
 toFun x:=x 0•u+x 1•v+x 2•w
 map_add' x y:=by simp only[Pi.add_apply,as'];abel
 map_smul' s x:=by simp[ms0,sa']
lemma three {u v w:V3 p} (hu:u≠0) (hv:v∉line u) (hw:w∉sheet u v):
   ∃e:V3 p≃ₗ[Fp p] V3 p,e (a p)=u∧e (b p)=v∧e (c p)=w:=by
 let f:=columns u v w
 have hi:Injective f:=by
   apply LinearMap.ker_eq_bot.mp
   refine le_bot_iff.mp ?_
   intro x hx
   change x 0•u+x 1•v+x 2•w=0 at hx
   have hz:x 2=0:=by
     by_contra hn
     apply hw
     apply ((sheet u v).smul_mem_iff hn).mp
     rw[eq_neg_of_add_eq_zero_right hx]
     exact (sheet u v).neg_mem (FE.mpr ⟨_,_,rfl⟩)
   rw[hz,zs0,a0'] at hx
   have hy:x 1=0:=by
     by_contra hn
     apply hv
     apply ((line u).smul_mem_iff hn).mp
     rw[eq_neg_of_add_eq_zero_right hx]
     exact (line u).neg_mem (FD.mpr ⟨_,rfl⟩)
   rw[hy,zs0,a0'] at hx
   have h0:=(sz'.mp hx).resolve_right hu
   change x=0
   calc
     _=_:=split3 x
     _=0:=by rw[h0,hy,hz,zs0,zs0,zs0,za',za']
 let e:=leb f ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩
 exact⟨e,show f (a p)=u by simp[f,columns,a],show f (b p)=v by simp[f,columns,b],
   show f (c p)=w by simp[f,columns,c]⟩
lemma FM (e:V3 p≃ₗ[Fp p] V3 p) (x y:V3 p):
   x∈line y↔e x∈line (e y):=by
 rw[FD,FD]
 simp only[←ms',e.injective.eq_iff]
lemma FN (e:V3 p≃ₗ[Fp p] V3 p) (x u v:V3 p):
   x∈sheet u v↔e x∈sheet (e u) (e v):=by
 rw[FE,FE]
 simp only[←ms',←mA',e.injective.eq_iff]
lemma a_ne:a p≠0:=fun h=>by
 have:=cf' h 0
 simp[a] at this
lemma b_ne:b p≠0:=fun h=>by
 have:=cf' h 1
 simp[b] at this
lemma FO:b p∉line (a p):=by
 intro h
 obtain⟨s,hs⟩:=FD.mp h
 have:=cf' hs 1
 simp[a,b] at this
lemma FP:c p∉sheet (a p) (b p):=by
 intro h
 obtain⟨s,t,hs⟩:=FE.mp h
 have:=cf' hs 2
 simp[a,b,c] at this
end
end Coord.Tri
namespace Coord.Tri
section
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma FQ {S:S3 p} (h:lowRank p S) (hd:finrank (Fp p) (origin S)=1):
   origin S≠support S:=by
 intro he
 obtain⟨⟨v,g⟩,hv,hg⟩:=h.2.2.2
 change g v≠0 at hg
 have hn:v≠0:=fun h=>hg (by rw[h,m0'])
 have hh:=FI hd ((Fi S v).mpr ⟨g,hv⟩) hn
 have hs:S≤(pure S).comap (LinearMap.snd (Fp p) (V3 p) (D3 p)):=by
   conv_lhs=>rw[←h.2.2.1]
   apply ssl.mpr
   rintro⟨x,f⟩ ⟨hx,hf⟩
   change f x=0 at hf
   have hx':=(Fi S x).mpr ⟨f,hx⟩
   rw[hh] at hx'
   obtain⟨s,rfl⟩:=FD.mp hx'
   by_cases h0:s=0
   · rw[h0,zs0] at hx
     exact hx
   have ha:=S.smul_mem s hv
   have hu:(0,f-s•g)∈S:=by
     simpa only[Prod.smul_mk,Prod.mk_sub_mk,ss'] using S.sub_mem hx ha
   have ht:=Fo.mp hu v (by rw[←he,hh];exact own v)
   rw[lsb,lsp,sm',sez] at ht
   rw[ms',sm',ht] at hf
   exact (mn0 h0 (mn0 h0 hg) hf).elim
 exact hg (Fo.mp (show (0,g)∈S from hs hv) v (by rw[←he,hh];exact own v))
def flag (p:ℕ) [PP p] (i:Bool):Fp p:=if i then 1 else 0
@[simp] lemma FR {i:Bool}:flag p i=0↔i=false:=by cases i<;>simp[flag]
def term (i j:Fin 3) (r:Fp p):B3 p where
 toFun x:=
   { toFun:=fun y=>r*x i*y j
     map_add':=fun y z=>by simp[mul_add]
     map_smul':=fun t y=>by simp;ring }
 map_add' x y:=lex' fun z=>by
   change r*(x+y) i*z j=r*x i*z j+r*y i*z j
   simp[mul_add,add_mul]
 map_smul' t x:=lex' fun z=>by
   change r*(t•x) i*z j=t*(r*x i*z j)
   simp;ring
@[simp] lemma FS (i j:Fin 3) (r:Fp p) (x y:V3 p):
   term i j r x y=r*x i*y j:=rfl
def single (p:ℕ) [PP p] (i:Bool):=
 attached (line (a p)) (line (b p)) (term 0 1 (flag p i))
lemma FT (i:Bool):lowRank p (single p i):=by
 have ha:a p∉line (b p):=by
   intro h
   obtain⟨s,hs⟩:=FD.mp h
   have:=cf' hs 0
   simp[a,b] at this
 unfold single
 apply Fv (v:=a p)
 · exact FA ((FG a_ne).trans (FG b_ne).symm) _
 · rw[Fx,FG a_ne];decide
 · rw[Fx];exact own _
 · rwa[Fz]
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma FU (z:Fp p):∃(i:Bool) (s:Fp p),s≠0∧z=s*flag p i:=by
 by_cases hz:z=0
 · exact⟨false,1,on0,by simp[flag,hz]⟩
 exact⟨true,z,hz,by simp[flag]⟩
lemma FV {S:S3 p} (h:lowRank p S) (hd:finrank (Fp p) (origin S)=1):
   ∃i,similar p (single p i) S:=by
 have hd':=(Fn h).trans hd
 obtain⟨x,hx,hxn⟩:=FK (show 0< finrank (Fp p) (origin S) by omega)
 obtain⟨y,hy,hyn⟩:=FK (show 0< finrank (Fp p) (support S) by omega)
 have h1:=FI hd hx hxn
 have h2:=FI hd' hy hyn
 have hxy:y∉line x:=by
   intro ht
   exact FQ h hd (h1.trans (FI (FG hxn) ht hyn |>.trans h2.symm))
 obtain⟨z,hz⟩:=outside (sheet x y) (by rw[FH hxn hxy];decide)
 obtain⟨e,he,hf,-⟩:=three hxn hxy hz
 obtain⟨B,hB⟩:=FB S
 obtain⟨i,s,hs,hi⟩:=FU (B x y)
 refine⟨i,s,hs,e,?_⟩
 rw[h1,h2] at hB
 rw[hB]
 suffices relates (single p i) (attached (line x) (line y) B) e s from this.2
 apply FC.mpr
 refine⟨hs,fun u=>by rw[←he];exact FM e u _,fun v=>by rw[←hf];exact FM e v _,?_⟩
 intro u hu v hv
 obtain⟨r,rfl⟩:=FD.mp hu
 obtain⟨t,rfl⟩:=FD.mp hv
 simp only[ms',lsp,he,hf,hi,sm',FS]
 simp[a,b]
 ring
lemma FW {i j:Bool} (h:similar p (single p i) (single p j)):i=j:=by
 obtain⟨s,hs,e,he⟩:=h
 have hh:=FC.mp (show relates (single p i) (single p j) e s from⟨hs,he⟩)
 obtain⟨u,hu⟩:=FD.mp ((hh.2.1 _).mp (own _))
 obtain⟨v,hv⟩:=FD.mp ((hh.2.2.1 _).mp (own _))
 have hn:u≠0:=by
   intro h
   rw[h,zs0] at hu
   exact a_ne (e.injective (hu.symm.trans e.map_zero.symm))
 have hm:v≠0:=by
   intro h
   rw[h,zs0] at hv
   exact b_ne (e.injective (hv.symm.trans e.map_zero.symm))
 have h0:=hh.2.2.2 _ (own _) _ (own _)
 rw[←hu,←hv] at h0
 have ht:=(ca' (fun z:Fp p=>z=0) h0)
 simp[a,b,hn,hm,hs] at ht
 cases i<;>cases j<;>first | rfl | simp at ht
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
def north (p:ℕ) [PP p]:=sheet (a p) (b p)
def east (p:ℕ) [PP p]:=sheet (a p) (c p)
lemma FX (x:V3 p):x∈north p↔x 2=0:=by
 rw[north,FE]
 constructor
 · rintro⟨s,t,rfl⟩
   simp[a,b]
 · intro hx
   refine⟨x 0,x 1,?_⟩
   simpa only[hx,zs0,a0'] using (split3 x).symm
lemma FY (x:V3 p):x∈east p↔x 1=0:=by
 rw[east,FE]
 constructor
 · rintro⟨s,t,rfl⟩
   simp[a,c]
 · intro hx
   refine⟨x 0,x 2,?_⟩
   simpa only[hx,zs0,a0'] using (split3 x).symm
lemma FZ:finrank (Fp p) (north p)=2:=FH a_ne FO
lemma Ea:finrank (Fp p) (east p)=2:=by
 apply FH a_ne
 exact fun h=>FP ((show line (a p)≤ sheet (a p) (b p) from le_sup_left) h)
lemma Eb:north p≠east p:=by
 intro h
 have hb:b p∈north p:=second _ _
 rw[h,FY] at hb
 simp[b] at hb
lemma planes {U R:Sub p} (hu:finrank (Fp p) U=2) (hr:finrank (Fp p) R=2)
   (hn:U≠R):
   ∃e:V3 p≃ₗ[Fp p] V3 p,(∀x,x∈north p↔e x∈U)∧
     ∀x,x∈east p↔e x∈R:=by
 have hl:finrank (Fp p) (U⊔R:Sub p)≤3:=
   (Submodule.finrank_le _).trans_eq (by rw[Module.finrank_pi,Fintype.card_fin])
 have hin:=Submodule.finrank_sup_add_finrank_inf_eq U R
 obtain⟨u,hu',hn'⟩:=FK (show 0< finrank (Fp p) (U⊓R:Sub p) by omega)
 obtain⟨v,hv,hv'⟩:=FL (U:=line u) (R:=U) (by rw[FG hn',hu];decide)
 have he:=FJ hu hu'.1 hv hn' hv'
 obtain⟨w,hw,hw'⟩:∃w∈R,w∉U:=by
   by_contra! hh
   exact hn (Submodule.eq_of_le_of_finrank_eq (show R≤ U from fun x hx=>hh x hx)
     (hr.trans hu.symm)).symm
 have hc:=FJ hr hu'.2 hw hn' (fun h=>hw' (FF hu'.1 h))
 obtain⟨e,ha,hb,hc'⟩:=three hn' hv' (show w∉sheet u v by rwa[←he])
 refine⟨e,fun x=>?_,fun x=>?_⟩
 · rw[north,FN e,ha,hb,←he]
 · rw[east,FN e,ha,hc',←hc]
def rectangle (A B C D:Fp p):=
 term 0 0 A+term 0 2 B+term 1 0 C+term 1 2 D
def corner (A B C D:Fp p):=attached (north p) (east p) (rectangle A B C D)
lemma Ec (A B C D:Fp p):lowRank p (corner A B C D):=by
 unfold corner
 apply Fv (v:=b p)
 · exact FA (FZ.trans Ea.symm) _
 · rw[Fx,FZ];decide
 · rw[Fx];exact second _ _
 · rw[Fz,FY];simp[b]
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
variable {A B C D:Fp p}
lemma Ed (x y:V3 p) (A B C D:Fp p):
   rectangle A B C D x y=
   A*x 0*y 0+B*x 0*y 2+C*x 1*y 0+D*x 1*y 2:=rfl
lemma Ee (x:V3 p) (hx:x∈north p):x=x 0•a p+x 1•b p:=by
 simpa only[(FX x).mp hx,zs0,a0'] using split3 x
lemma Ef (x:V3 p) (hx:x∈east p):x=x 0•a p+x 2•c p:=by
 simpa only[(FY x).mp hx,zs0,a0'] using split3 x
lemma Eg {U R:Sub p} {F:B3 p} {s:Fp p} (hs:s≠0)
   (e:V3 p≃ₗ[Fp p] V3 p)
   (hu:∀x,x∈north p↔e x∈U) (hr:∀y,y∈east p↔e y∈R)
   (hA:F (e (a p)) (e (a p))=s*A) (hB:F (e (a p)) (e (c p))=s*B)
   (hC:F (e (b p)) (e (a p))=s*C) (hD:F (e (b p)) (e (c p))=s*D):
   similar p (corner A B C D) (attached U R F):=by
 refine⟨s,hs,e,(FC.mpr ⟨hs,hu,hr,?_⟩).2⟩
 intro x hx y hy
 rw[Ed]
 conv_lhs=>rw[Ee x hx,Ef y hy]
 simp only[mA',ms',lap,lsp,hA,hB,hC,hD,sm']
 ring
lemma Eh {S:S3 p} (h:lowRank p S) (hd:finrank (Fp p) (origin S)=2)
   (hn:origin S≠support S):
   ∃A B C D,similar p (corner A B C D) S:=by
 obtain⟨e,hu,hr⟩:=planes hd ((Fn h).trans hd) hn
 obtain⟨F,hF⟩:=FB S
 rw[hF]
 refine⟨F (e (a p)) (e (a p)),F (e (a p)) (e (c p)),F (e (b p)) (e (a p)),F (e (b p)) (e (c p)),?_⟩
 exact Eg on0 e hu hr (om1 _).symm (om1 _).symm (om1 _).symm (om1 _).symm
lemma shear (r t u v:Fp p) (hu:u≠0) (hv:v≠0):
   ∃e:V3 p≃ₗ[Fp p] V3 p,e (a p)=a p∧e (b p)=r•a p+u•b p∧
     e (c p)=t•a p+v•c p∧
     (∀x,x∈north p↔e x∈north p)∧(∀y,y∈east p↔e y∈east p):=by
 have h1:r•a p+u•b p∉line (a p):=by
   intro h
   obtain⟨s,hs⟩:=FD.mp h
   have:=cf' hs 1
   simp[a,b,hu.symm] at this
 have h2:t•a p+v•c p∉sheet (a p) (r•a p+u•b p):=by
   intro h
   obtain⟨i,j,hij⟩:=FE.mp h
   have:=cf' hij 2
   simp[a,b,c,hv.symm] at this
 obtain⟨e,ha,hb,hc⟩:=three a_ne h1 h2
 have he (x:V3 p):e x=x 0•a p+x 1•(r•a p+u•b p)+x 2•(t•a p+v•c p):=
   (ca' e (split3 x)).trans (by rw[mA',mA',ms',ms',ms',ha,hb,hc])
 refine⟨e,ha,hb,hc,fun x=>?_,fun x=>?_⟩
 · rw[FX,FX,he];simp[a,b,c,hv]
 · rw[FY,FY,he];simp[a,b,c,hu]
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
lemma move {A B C D a' b' c' d' s:Fp p} (hs:s≠0)
   (r t u v:Fp p) (hu:u≠0) (hv:v≠0)
   (ha:A=s*a') (hb:t*A+v*B=s*b') (hc:r*A+u*C=s*c')
   (hd:r*t*A+r*v*B+u*t*C+u*v*D=s*d'):
   similar p (corner a' b' c' d') (corner A B C D):=by
 obtain⟨e,h1,h2,h3,h4,h5⟩:=shear r t u v hu hv
 apply Eg hs e h4 h5
 · rw[h1];simpa[Ed,a] using ha
 · rw[h1,h3,Ed];simp[a,c];linear_combination hb
 · rw[h1,h2,Ed];simp[a,b];linear_combination hc
 · rw[h2,h3,Ed];simp[a,b,c];linear_combination hd
abbrev Ei:=Bool⊕ Option (Bool×Bool)
def seven (p:ℕ) [PP p]:Ei→ S3 p
 | .inl i=>corner 1 0 0 (flag p i)
 | .inr none=>corner 0 0 0 (1:Fp p)
 | .inr (some (i,j))=>corner 0 (flag p i) (flag p j) 0
lemma Ej (i:Ei):lowRank p (seven p i):=by
 rcases i with i|(_|⟨i,j⟩)<;>exact Ec _ _ _ _
lemma Ek (z:Fp p):∃(i:Bool) (s:Fp p),s≠0∧s*z=flag p i:=by
 obtain⟨i,t,ht,rfl⟩:=FU z
 exact⟨i,t⁻¹,inz ht,inv_mul_cancel_left₀ ht _⟩
lemma El (A B C D:Fp p):∃i,similar p (seven p i) (corner A B C D):=by
 by_cases ha:A=0
 · subst A
   obtain⟨i,v,hv,hb⟩:=Ek B
   obtain⟨j,u,hu,hc⟩:=Ek C
   by_cases hB:B=0
   · subst B
     by_cases hC:C=0
     · subst C
       by_cases hD:D=0
       · subst D
         exact⟨.inr (some (false,false)),Fg _⟩
       · refine⟨.inr none,move hD 0 0 1 1 on0 on0 ?_ ?_ ?_ ?_⟩<;>simp
     · refine⟨.inr (some (false,j)),move on0 0 (-(D/C)) u 1 hu on0 ?_ ?_ ?_ ?_⟩
       · simp
       · simp[flag]
       · simpa using hc
       · field_simp;ring
   · refine⟨.inr (some (i,j)),move on0 (-(u*D/B)) 0 u v hu hv ?_ ?_ ?_ ?_⟩
     · simp
     · simpa using hb
     · simpa using hc
     · field_simp;ring
 · obtain⟨i,v,hv,hd⟩:=Ek ((D-C/A*B)/A)
   refine⟨.inl i,move ha (-(C/A)) (-(v*B/A)) 1 v on0 hv ?_ ?_ ?_ ?_⟩
   · simp
   · field_simp;ring
   · field_simp;ring
   · rw[←hd];field_simp;ring
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma Em (x:V3 p) (hx:x∈north p) (hy:x∈east p):x=x 0•a p:=by
 simpa only[(FY x).mp hy,zs0,a0'] using Ee x hx
lemma block {e:V3 p≃ₗ[Fp p] V3 p}
   (hn:∀x,x∈north p↔e x∈north p) (he:∀x,x∈east p↔e x∈east p):
   ∃k r t u v:Fp p,k≠0∧u≠0∧v≠0∧e (a p)=k•a p∧
     e (b p)=r•a p+u•b p∧e (c p)=t•a p+v•c p:=by
 have ha:=Em _ ((hn _).mp (first _ _)) ((he _).mp (first _ _))
 have hb:=Ee _ ((hn _).mp (second _ _))
 have hc:=Ef _ ((he _).mp (second _ _))
 refine⟨_,_,_,_,_,?_,?_,?_,ha,hb,hc⟩
 · intro h
   rw[h,zs0] at ha
   exact a_ne (e.injective (ha.trans e.map_zero.symm))
 · intro h
   have:=(he (b p)).mpr ((FY _).mpr h)
   simp[FY,b] at this
 · intro h
   have:=(hn (c p)).mpr ((FX _).mpr h)
   simp[FX,c] at this
lemma En {A B C D a' b' c' d':Fp p}
   (h:similar p (corner a' b' c' d') (corner A B C D)):
   (A=0↔a'=0)∧(A=0→(B=0↔b'=0)∧(C=0↔c'=0))∧
   (B=0→ C=0→ b'=0→ c'=0→(D=0↔d'=0)):=by
 obtain⟨s,hs,e,he⟩:=h
 have hh:=FC.mp (show relates (corner a' b' c' d') (corner A B C D) e s from⟨hs,he⟩)
 obtain⟨k,r,t,u,v,hk,hu,hv,ha,hb,hc⟩:=block hh.2.1 hh.2.2.1
 have h1:=hh.2.2.2 _ (first _ _) _ (first _ _)
 have h2:=hh.2.2.2 _ (first _ _) _ (second _ _)
 have h3:=hh.2.2.2 _ (second _ _) _ (first _ _)
 have h4:=hh.2.2.2 _ (second _ _) _ (second _ _)
 rw[ha] at h1
 rw[ha,hc] at h2
 rw[hb,ha] at h3
 rw[hb,hc] at h4
 simp[Ed,a,b,c] at h1 h2 h3 h4
 refine⟨?_,?_,?_⟩
 · simpa[hk,hs] using (Iff.of_eq (ca' (fun z:Fp p=>z=0) h1))
 · intro h
   subst A
   constructor
   · simpa[hk,hv,hs] using (Iff.of_eq (ca' (fun z:Fp p=>z=0) h2))
   · simpa[hk,hu,hs] using (Iff.of_eq (ca' (fun z:Fp p=>z=0) h3))
 · rintro rfl rfl rfl rfl
   have ht:A*r=0:=by
     apply mul_right_cancel₀ hk
     simpa using h3
   simpa[ht,hu,hv,hs] using (Iff.of_eq (ca' (fun z:Fp p=>z=0) h4))
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma Eo {i j:Bool} (h:flag p i=0↔flag p j=0):i=j:=by
 rw[FR,FR] at h
 cases i<;>cases j<;>simp_all
lemma Ep {i j:Ei} (h:similar p (seven p i) (seven p j)):i=j:=by
 rcases i with i|(_|⟨i,l⟩)<;>rcases j with j|(_|⟨j,k⟩)<;>simp only[seven] at h
 · exact ca' Sum.inl (Eo ((En h).2.2 rfl rfl rfl rfl).symm)
 · exact (on0 ((En h).1.mp rfl)).elim
 · exact (on0 ((En h).1.mp rfl)).elim
 · exact (on0 ((En h).1.mpr rfl)).elim
 · rfl
 · obtain⟨h1,h2⟩:=(En h).2.1 rfl
   exact (on0 (((En h).2.2 (h1.mpr rfl) (h2.mpr rfl) rfl rfl).mp rfl)).elim
 · exact (on0 ((En h).1.mpr rfl)).elim
 · obtain⟨h1,h2⟩:=(En h).2.1 rfl
   exact (on0 (((En h).2.2 rfl rfl (h1.mp rfl) (h2.mp rfl)).mpr rfl)).elim
 · obtain⟨h1,h2⟩:=(En h).2.1 rfl
   rw[Eo h1,Eo h2]
lemma Eq (i:Ei):origin (seven p i)=north p∧support (seven p i)=east p:=by
 rcases i with i|(_|⟨i,j⟩)<;>simp[seven,corner]
lemma Er {S:S3 p} (h:lowRank p S) (hd:finrank (Fp p) (origin S)=2)
   (hn:origin S≠support S):∃i,similar p (seven p i) S:=by
 obtain⟨A,B,C,D,h1⟩:=Eh h hd hn
 obtain⟨i,h2⟩:=El A B C D
 exact⟨i,Fh h2 h1⟩
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
section
variable {p:ℕ} [hp:PP p]
def symB (r:Fp p):B3 p:=term 0 1 r+term 1 0 (1-r)
def samePlane (r:Fp p):=attached (north p) (north p) (symB r)
lemma Es (r:Fp p) (x y:V3 p):
   symB r x y=r*x 0*y 1+(1-r)*x 1*y 0:=rfl
lemma Et (r:Fp p) (x:V3 p):symB r x x=x 0*x 1:=by
 rw[Es]
 ring
lemma Eu (r:Fp p) {x:V3 p} (hx:x∈north p):
   (x,symB r x)∈samePlane r:=⟨hx,fun _ _=>rfl⟩
lemma Ev (r:Fp p):lowRank p (samePlane r):=by
 have ha:a p∈north p:=first _ _
 have hb:b p∈north p:=second _ _
 refine⟨FA rfl _,?_,?_,?_⟩
 · refine⟨c p,fun f hf=>FP (Fw.mp hf).1⟩
 · change nullSpan (samePlane r)=_
   refine lanti (ssl.mpr fun _ h=>h.1) ?_
   rintro⟨x,f⟩ h
   let T:=nullSpan (samePlane r)
   have ht (v:V3 p) (hv:v∈north p) (h0:v 0*v 1=0):(v,symB r v)∈T:=
     sss' ⟨Eu r hv,(Et r v).trans h0⟩
   have hx:=(Fw.mp h).1
   have hu:=T.add_mem (T.smul_mem (x 0) (ht _ ha (by simp[a])))
     (T.smul_mem (x 1) (ht _ hb (by simp[b])))
   have hv:(x,symB r x)∈T:=by
     have he:=Ee x hx
     rw[he,mA',ms',ms']
     exact hu
   apply (T.sub_mem_iff_left hv).mp
   have hl:=(samePlane r).sub_mem h (Eu r hx)
   rw[Prod.mk_sub_mk,ss'] at hl ⊢
   exact Fr hl
 · refine⟨_,Eu r ((north p).add_mem ha hb),?_⟩
   change symB r (a p+b p) (a p+b p)≠0
   simp[Et,a,b]
lemma Ew {S:S3 p} (h:lowRank p S) {U:Sub p}
   (hh:finrank (Fp p) U< finrank (Fp p) (origin S)):
   ∃x:V3 p,x∈origin S∧x∉U∧∃f,(x,f)∈S∧f x=0:=by
 by_contra! hn
 have ht:S≤ U.comap (LinearMap.fst (Fp p) (V3 p) (D3 p)):=by
   conv_lhs=>rw[←h.2.2.1]
   apply ssl.mpr
   rintro⟨x,f⟩ ⟨hx,hf⟩
   exact show x∈U from by
     by_contra h'
     exact hn x ((Fi S x).mpr ⟨f,hx⟩) h' f hx hf
 apply hh.not_ge
 apply Submodule.finrank_mono
 intro x hx
 obtain⟨f,hf⟩:=(Fi S x).mp hx
 exact ht hf
end
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma Ex {U:Sub p} {F:B3 p} {r s:Fp p} (hs:s≠0)
   (e:V3 p≃ₗ[Fp p] V3 p) (hu:∀x,x∈north p↔e x∈U)
   (ha:F (e (a p)) (e (a p))=0) (hb:F (e (b p)) (e (b p))=0)
   (hc:F (e (a p)) (e (b p))=s*r) (hd:F (e (b p)) (e (a p))=s*(1-r)):
   similar p (samePlane r) (attached U U F):=by
 suffices relates (samePlane r) (attached U U F) e s from⟨s,hs,e,this.2⟩
 apply FC.mpr
 refine⟨hs,hu,hu,?_⟩
 intro x hx y hy
 rw[Es]
 conv_lhs=>rw[Ee x hx,Ee y hy]
 simp only[mA',ms',lap,lsp,ha,hb,hc,hd,sm']
 ring
lemma Ey {S:S3 p} (h:lowRank p S) (hd:finrank (Fp p) (origin S)=2)
   (he:origin S=support S):∃r,similar p (samePlane r) S:=by
 obtain⟨x,hx,hn,f,hf,hf0⟩:=Ew h (U:=⊥) (by rw[finrank_bot,hd];decide)
 have hnx:x≠0:=hn
 obtain⟨y,hy,hi,g,hg,hg0⟩:=Ew h (U:=line x) (by rw[FG hnx,hd];decide)
 have hu:=FJ hd hx hy hnx hi
 obtain⟨z,hz⟩:=outside (sheet x y) (by rw[←hu,hd];decide)
 obtain⟨e,ha,hb,-⟩:=three hnx hi hz
 obtain⟨F,hF⟩:=FB S
 rw[←he] at hF
 have hx':F x x=0:=by
   rw[hF] at hf
   exact ((Fw.mp hf).2 x hx).symm.trans hf0
 have hy':F y y=0:=by
   rw[hF] at hg
   exact ((Fw.mp hg).2 y hy).symm.trans hg0
 let s:=F x y+F y x
 have hs:s≠0:=by
   intro ht
   obtain⟨⟨v,k⟩,hk,hk'⟩:=h.2.2.2
   rw[hF,Fw] at hk
   apply hk'
   change k v=0
   rw[hk.2 v hk.1]
   have hv:=hk.1
   rw[hu] at hv
   obtain⟨r,t,rfl⟩:=FE.mp hv
   simp only[mA',ms',lap,lsp,hx',hy',sm']
   unfold s at ht
   linear_combination r*t*ht
 refine⟨F x y/s,?_⟩
 rw[hF]
 apply Ex hs e
 · intro u
   rw[north,FN e,ha,hb,hu]
 · rw[ha,hx']
 · rw[hb,hy']
 · rw[ha,hb,mul_div_cancel₀ _ hs]
 · rw[ha,hb,mul_sub,mo1,mul_div_cancel₀ _ hs]
   unfold s
   ring
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p]
lemma Ez (r:Fp p):similar p (samePlane r) (samePlane (1-r)):=by
 have hab:a p∉line (b p):=by
   intro h
   obtain⟨s,hs⟩:=FD.mp h
   have:=cf' hs 0
   simp[a,b] at this
 have hc:c p∉sheet (b p) (a p):=by rw[sheet,sup_comm];exact FP
 obtain⟨e,ha,hb,-⟩:=three b_ne hab hc
 apply Ex on0 e
 · intro x
   rw[north,FN e,ha,hb,sheet,sheet,sup_comm]
 · simp[ha,Et,b]
 · simp[hb,Et,a]
 · simp[ha,hb,Es,a,b]
 · simp[ha,hb,Es,a,b]
lemma EA {r t:Fp p} (h:similar p (samePlane r) (samePlane t)):
   r=t∨r=1-t:=by
 obtain⟨s,hs,e,he⟩:=h
 have hh:=(FC.mp (show relates (samePlane r) (samePlane t) e s from⟨hs,he⟩)).2.2.2
 have ha:a p∈north p:=first _ _
 have hb:b p∈north p:=second _ _
 let x:=e (a p)
 let y:=e (b p)
 have hx:x 0*x 1=0:=by
   rw[←Et t]
   simpa[x,Et,a] using hh _ ha _ ha
 have hxy:t*(x 0*y 1)+(1-t)*(x 1*y 0)=s*r:=by
   simpa[Es,a,b,x,y,ma'] using hh _ ha _ hb
 have hyx:t*(x 1*y 0)+(1-t)*(x 0*y 1)=s*(1-r):=by
   simpa[Es,a,b,x,y,ma',mul_left_comm,mc'] using hh _ hb _ ha
 have hu:x 0*y 1+x 1*y 0=s:=by linear_combination hxy+hyx
 rcases me0.mp hx with hx|hx
 · right
   apply mul_left_cancel₀ hs
   rw[hx,zm0,za'] at hu
   rw[hx,zm0,mu0,za',hu] at hxy
   exact hxy.symm.trans (mc' _ _)
 · left
   apply mul_left_cancel₀ hs
   rw[hx,zm0,a0'] at hu
   rw[hx,zm0,mu0,a0',hu] at hxy
   exact hxy.symm.trans (mc' _ _)
def halfVal (p:ℕ) [PP p] (i:Fin ((p+1)/2)):Fp p:=((i.val:Fp p)+1)/2
lemma EB (h:5≤ p):(2:Fp p)≠0:=by
 have ht:=ZMod.val_natCast_of_lt (n:=p) (a:=2) (by omega)
 norm_num at ht
 intro hz
 rw[hz,ZMod.val_zero] at ht
 omega
lemma EC (h:5≤ p) (z:Fp p):
   ∃i,halfVal p i=z∨halfVal p i=1-z:=by
 have hn:=EB h
 let w:=2*z-1
 by_cases hw:w.val<(p+1)/2
 · refine⟨⟨w.val,hw⟩,.inl ?_⟩
   rw[halfVal,ZMod.natCast_zmod_val]
   unfold w
   field_simp;ring
 · have:NeZero w:=⟨fun he=>hw (by rw[he,ZMod.val_zero];omega)⟩
   obtain⟨k,hk⟩:=hp.out.odd_of_ne_two (by omega)
   have hv:(-w).val<(p+1)/2:=by rw[ZMod.val_neg_of_ne_zero];omega
   refine⟨⟨(-w).val,hv⟩,.inr ?_⟩
   rw[halfVal,ZMod.natCast_zmod_val]
   unfold w
   field_simp;ring
lemma ED (h:5≤ p) {i j:Fin ((p+1)/2)}
   (hij:halfVal p i=halfVal p j∨halfVal p i=1-halfVal p j):i=j:=by
 have hn:=EB h
 have hi:=ZMod.val_natCast_of_lt (n:=p) (a:=i.val) (by omega)
 have hj:=ZMod.val_natCast_of_lt (n:=p) (a:=j.val) (by omega)
 unfold halfVal at hij
 apply Fin.ext
 rcases hij with he|he
 · have ht:(i.val:Fp p)=j.val:=by
     field_simp at he
     linear_combination he
   rw[←hi,←hj,ht]
 · have ht:(i.val:Fp p)=-(j.val:Fp p):=by
     field_simp at he
     linear_combination he
   by_cases hz:(j.val:Fp p)=0
   · rw[ht,hz,ngz,ZMod.val_zero] at hi
     rw[hz,ZMod.val_zero] at hj
     omega
   · have:NeZero (j.val:Fp p):=⟨hz⟩
     rw[ht,ZMod.val_neg_of_ne_zero,hj] at hi
     omega
end Coord.Tri
namespace Coord.Tri
open Module ExG.Orbits
variable {p:ℕ} [hp:PP p] {S T:S3 p}
lemma EE (h:similar p S T):finrank (Fp p) (origin S)=finrank (Fp p) (origin T):=by
 obtain⟨s,hs,e,he⟩:=h
 exact (show relates S T e s from⟨hs,he⟩).rank
lemma EF (h:similar p S T):origin S=support S↔origin T=support T:=by
 obtain⟨s,hs,e,he⟩:=h
 exact (show relates S T e s from⟨hs,he⟩).aligned
lemma EG {i:Bool} {j:Ei} (h:similar p (single p i) (seven p j)):False:=by
 have:=EE h
 rw[single,Fx,FG a_ne,(Eq j).1,FZ] at this
 contradiction
lemma EH {i:Bool} {r:Fp p} (h:similar p (single p i) (samePlane r)):False:=by
 have:=EE h
 rw[single,Fx,FG a_ne,samePlane,Fx,FZ] at this
 contradiction
lemma EI {i:Ei} {r:Fp p} (h:similar p (seven p i) (samePlane r)):False:=by
 apply Eb (p:=p)
 rw[←(Eq i).1,←(Eq i).2,EF h,samePlane,Fx,Fz]
lemma EJ (p:ℕ) [PP p] (h5:5≤ p):lowGoal p:=by
 let I:=Bool⊕ Ei⊕ Fin ((p+1)/2)
 let F:I→ S3 p:=Sum.elim (single p) (Sum.elim (seven p) (fun i=>samePlane (halfVal p i)))
 have hi:nC I=2+(p+15)/2:=by
   have hv:nC Ei=7:=by rw[ncf];decide
   unfold I
   rw[Nat.card_sum,Nat.card_sum,hv,Nat.card_fin,show nC Bool=2 by simp]
   omega
 refine⟨I,inferInstance,F,hi,?_,?_,?_⟩
 · rintro (i|j|k)
   · exact FT _
   · exact Ej _
   · exact Ev _
 · rintro (i|j|k) (u|v|w) h
   · exact ca' Sum.inl (FW h)
   · exact (EG (i:=i) (j:=v) h).elim
   · exact (EH (i:=i) (r:=halfVal p w) h).elim
   · exact (EG (i:=u) (j:=j) (reverse h)).elim
   · exact ca' (fun z=>Sum.inr (Sum.inl z)) (Ep h)
   · exact (EI (i:=j) (r:=halfVal p w) h).elim
   · exact (EH (i:=u) (r:=halfVal p k) (reverse h)).elim
   · exact (EI (i:=v) (r:=halfVal p k) (reverse h)).elim
   · exact ca' (fun z=>Sum.inr (Sum.inr z)) (ED h5 (EA h))
 · intro S hS
   rcases Fq hS with hd|hd
   · obtain⟨i,h⟩:=FV hS hd
     exact⟨.inl i,h⟩
   by_cases he:origin S=support S
   · obtain⟨r,h⟩:=Ey hS hd he
     obtain⟨i,hi⟩:=EC h5 r
     refine⟨.inr (.inr i),?_⟩
     change similar p (samePlane (halfVal p i)) S
     rcases hi with hi|hi
     · rwa[hi]
     · rw[hi]
       exact Fh (reverse (Ez r)) h
   · obtain⟨j,h⟩:=Er hS hd he
     exact⟨.inr (.inl j),h⟩
end Coord.Tri
namespace Coord
open AddSubgroup
variable {L Q:Type} [AddCommGroup L] [AddCommGroup Q] [Finite L] [Finite Q]
omit [Finite L] [Finite Q] in
lemma EK (U H:AddSubgroup L):
   nC ↥(H⊓U)*H.relIndex U=nC U:=by
 simpa only[relIndex_bot_left,bot_inf_eq] using relIndex_inf_mul_relIndex ⊥ H U
omit [Finite Q] in
lemma EL (f:L→+L) (U:AddSubgroup L) (h:U.map f≤ U):
   nC ↥(f.ker⊓U)=(U.map f).relIndex U:=by
 apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=U.map f))
 rw[←relIndex_ker,EK,mc',relIndex_ker]
 simpa only[inf_of_le_left h] using (EK U (U.map f)).symm
lemma EM (f:L→+L) (g:Q→+Q) (q:L→+Q) (U:AddSubgroup L)
   (h:U.map f≤ U) (he:q.comp f=g.comp q):
   nC ↥(g.ker⊓U.map q)≤ nC ↥(f.ker⊓U):=by
 have hq:(U.map q).map g=(U.map f).map q:=by rw[map_map,map_map,he]
 rw[EL f U h,EL g _ (by rw[hq];exact map_mono h),hq,←relIndex_comap]
 have ht:U.map f≤((U.map f).map q).comap q:=fun x hx=>⟨x,hx,rfl⟩
 apply Nat.le_of_dvd _ (relIndex_dvd_of_le_left U ht)
 rw[←EL f U h]
 exact Nat.card_pos
end Coord
namespace Coord
variable {p:ℕ} [hp:PP p] {L Q:Type} [LieRing L] [LieRing Q]
def right (x:L):L→+L:=AddMonoidHom.mk' (fun z=>⁅z,x⁆) (fun _ _=>adl _ _ _)
def Flat (p:ℕ) (L:Type) [LieRing L]:Prop:=
 ∃(f:L→+Fp p),Surjective f∧lFr p L≤ f.ker∧
   (∀z∈f.ker,p•z=0)∧(∀y∈f.ker,∀z∈f.ker,⁅y,z⁆=0)
lemma EN (f:L→+Fp p) {x:L} (hx:f x≠0) (z:L):
   ∃n:ℕ,∃y∈f.ker,z=y+n•x:=by
 let t:=f z/f x
 refine⟨t.val,z-t.val•x,?_,(sub_add_cancel _ _).symm⟩
 change f (z-t.val•x)=0
 rw[mS',mn',nsmul_eq_mul,ZMod.natCast_zmod_val,dmc _ hx,ss']
lemma EO [Finite Q] (f:L→+Fp p) (ht:∀z∈f.ker,p•z=0)
   (hc:∀y∈f.ker,∀z∈f.ker,⁅y,z⁆=0)
   (φ:L→ₗ⁅ℤ⁆ Q) (hs:Surjective φ) (hn:lFr p Q≠⊥):
   lsoc p Q≤ f.ker.map φ.toLinearMap.toAddMonoidHom:=by
 intro z hz
 obtain⟨x,rfl⟩:=hs z
 by_cases hx:f x=0
 · exact⟨x,hx,rfl⟩
 apply (hn (le_bot_iff.mp (BK ?_ ?_))).elim
 · intro u
   obtain⟨u,rfl⟩:=hs u
   obtain⟨n,y,hy,rfl⟩:=EN f hx u
   rw[AddSubgroup.mem_bot,mA',mn',sa',←mn',ht y hy,m0',
     sc' p n,hz.2,sz0,a0']
 · intro u v
   obtain⟨u,rfl⟩:=hs u
   obtain⟨v,rfl⟩:=hs v
   obtain⟨n,y,hy,rfl⟩:=EN f hx u
   obtain⟨m,w,hw,rfl⟩:=EN f hx v
   rw[AddSubgroup.mem_bot,mA',mA',mn',mn',adl,nsmul_lie,hz.1,
     lad,lie_nsmul,←lie_skew (φ y) (φ x),hz.1,ngz,←φ.map_lie,hc y hy w hw]
   simp
end Coord
namespace Coord
variable {p:ℕ} [hp:PP p] [b:Be p]
 {L Q:Type} [LieRing L] [LieRing Q]
omit b in
lemma EP {f:L→+Fp p} (ht:∀z∈f.ker,p•z=0)
   (hc:∀y∈f.ker,∀z∈f.ker,⁅y,z⁆=0)
   {x:L} (hx:f x≠0):(right x).ker⊓f.ker≤ lsoc p L:=by
 intro y hy
 refine⟨fun z=>?_,ht _ hy.2⟩
 obtain⟨n,w,hw,rfl⟩:=EN f hx z
 rw[lad,hc y hy.2 w hw,lie_nsmul,show ⁅y,x⁆=0 from hy.1,sz0,za']
include b
lemma EQ (h:Bf p L) (hf:Flat p L)
   (φ:L→ₗ⁅ℤ⁆ Q) (hs:Surjective φ) (hn:lFr p Q≠⊥):
   lrk p (lsoc p Q)≤ lrk p (lsoc p L)∧
   lrk p (lLayer p Q 1)≤ lrk p (lLayer p L 1):=by
 have:=h.finite
 have:=(h.image φ hs).finite
 obtain⟨f,hsf,hfr,ht,hc⟩:=hf
 obtain⟨x,hx⟩:=hsf 1
 have hy:=EP ht hc (hx.trans_ne on0)
 let q:=φ.toLinearMap.toAddMonoidHom
 have he:q.comp (right x)=(right (φ x)).comp q:=
   AddMonoidHom.ext fun y=>φ.map_lie y x
 have hq:lsoc p Q≤(right (φ x)).ker:=fun z hz=>hz.1 _
 have ha (U:AddSubgroup L) (hu:lFr p L≤ U):U.map (right x)≤ U:=by
   rintro _ ⟨z,_,rfl⟩
   exact hu (BM h z x)
 constructor
 · exact (NC (le_inf hq (EO f ht hc φ hs hn))).trans
     ((Nat.log_monotone (EM _ _ q _ (ha _ hfr) he)).trans (NC hy))
 · have hfr':(lFr p L).map q=lFr p Q:=NK h φ hs
   have hu:lLayer p Q 1≤(right (φ x)).ker⊓(lFr p L).map q:=by
     rw[hfr',lLayer,p1']
     exact le_inf (inf_le_right.trans hq) inf_le_left
   have hv:(right x).ker⊓lFr p L≤ lLayer p L 1:=by
     rw[lLayer,p1']
     exact le_inf inf_le_right ((inf_le_inf_left _ hfr).trans hy)
   exact (NC hu).trans
     ((Nat.log_monotone (EM _ _ q _ (ha _ le_rfl) he)).trans (NC hv))
lemma ER (h:Bf p L) (hf:Flat p L) (h1:Low p L)
   (φ:L→ₗ⁅ℤ⁆ Q) (hs:Surjective φ) (h2:Low p Q) (hn:lFr p Q≠⊥):
   ldeg p Q≤ ldeg p L:=by
 have hu:=EQ h hf φ hs hn
 rw[NF h h1,NF (h.image φ hs) h2]
 exact Nat.add_le_add (nml _ hu.1) (nml _ hu.2)
end Coord
namespace Coord
variable {p:ℕ} [hp:PP p] [b:Be p]
 {L Q:Type} [LieRing L] [LieRing Q]
include b
lemma ES (h:Bc p L) (hl:Low p L):0< lrk p (lLayer p L 1):=by
 have ht:=(Nb h.small hl).1
 have hc (z:L) (hz:z∈lFr p L) (hn:z≠0) (he:∀u:L,⁅z,u⁆=0):
     0< lrk p (lLayer p L 1):=by
   by_contra! hh
   have hm:z∈lLayer p L 1:=by
     rw[lLayer,p1']
     exact⟨hz,he,ht z hz⟩
   have hc:=NE h.small (lLayer p L 1)
   rw[Nat.eq_zero_of_le_zero hh,p0'] at hc
   obtain⟨hs,-⟩:=Nat.card_eq_one_iff_unique.mp hc
   exact hn (ca' Subtype.val (hs.elim (⟨z,hm⟩:lLayer p L 1) 0))
 obtain⟨x,y,hxy⟩:=BG h
 by_cases h1:∀z:L,⁅⁅x,y⁆,z⁆=0
 · exact hc _ (BM h.small x y) hxy h1
 push Not at h1
 obtain⟨z,hz⟩:=h1
 by_cases h2:∀w:L,⁅⁅⁅x,y⁆,z⁆,w⁆=0
 · exact hc _ (BM h.small _ _) hz h2
 push Not at h2
 obtain⟨w,hw⟩:=h2
 exact hc _ (BM h.small _ _) hw (h.2.1 x y z w)
lemma ET (h5:5≤ p) (h:Bc p L) (hl:Low p L) (hq:Bf p Q)
   (ht:Low p Q) (ho:∃n≤5,nC Q=p^n) (hr:ldeg p L< ldeg p Q):
   lFr p Q≠⊥:=by
 intro he
 have hh:=(ES h hl).trans_le (NI h5 h.small hl hq ht ho hr)
 rw[lLayer,p1',←show lFr p Q=linvis Q p from rfl,he,bot_inf_eq,lrk,
   AddSubgroup.card_bot,Nat.log_one_right] at hh
 exact (lt_irrefl _ hh)
namespace WF
variable {V W:Type} [AddCommGroup V] [Module (Fp p) V] [Finite V]
   [AddCommGroup W] [Module (Fp p) W] [Finite W] {D:WF p V W}
def EU (D:WF p V W):Prop:=
 ∃f:Module.Dual (Fp p) V,f≠0∧(∀x,f x=0→ D.P x=0)∧
   (∀x y,f x=0→ f y=0→ D.K x y=0)∧(∀x w,f x=0→ D.A x w=0)
omit b [Finite V] [Finite W] in
lemma EU.good (h:D.EU):∀lam,D.Good lam:=by
 obtain⟨f,hf,hP,hK,hA⟩:=h
 intro lam
 exact⟨f,hf,fun x hx=>by rw[hP x hx,m0'],
   fun x y hx hy=>by rw[hK x y hx hy,m0'],fun x w hx=>by rw[hA x w hx,m0']⟩
omit [Finite W] in
lemma EU.flat (h:D.EU) (hs:Bf p D.Ring) (hd:D.Full):Flat p D.Ring:=by
 obtain⟨f,hf,hP,hK,hA⟩:=h
 let q:=f.toAddMonoidHom.comp D.pr
 refine⟨q,fun z=>?_,?_,?_,?_⟩
 · obtain⟨v,hv⟩:=lsur.mpr hf z
   exact⟨D.lift v,hv⟩
 · rw[D.Na hs hd]
   rintro _ ⟨w,rfl⟩
   change f (D.inc w).x=0
   rw[WI,m0']
 · intro z hz
   rw[power,hP z.x hz,m0']
 · intro y hy z hz
   rw[WK,bracket,hK y.x z.x hy hz,hA y.x z.w hy,hA z.x y.w hz]
   simp
lemma EV (h5:5≤ p) (h:Bc p D.Ring) (hd:D.Full) (hc:D.Cuts):¬ D.EU:=by
 intro ht
 obtain⟨d,w,E,u,hf,hg,he,ho,hs,hlt⟩:=NQ h5 h hc hd
 have hl:=(D.NB h.small hd).mpr hc
 have hq:=(E.NB hs he).mpr (u.cuts hf hg ht.good)
 have hn:=ET h5 h hl hs hq ho hlt
 exact hlt.not_ge (ER h.small (ht.flat h.small hd) hl u.hom (u.surjective hf.2 hg) hq hn)
end WF
end Coord
namespace Coord.WF
open Module
section
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W]
 {D:WF p V W} {f:Dual (Fp p) V} {l m n:Dual (Fp p) W}
def Step (D:WF p V W) (f:Dual (Fp p) V) (l m:Dual (Fp p) W):=
 ∀v w,l (D.A v w)=f v*m w
def EW (D:WF p V W) (l:Dual (Fp p) W):=∀v w,l (D.A v w)=0
def succCov (D:WF p V W) (l:Dual (Fp p) W) (x:V):=l.comp (D.A x)
lemma On.step (h:D.On l f) {x:V} (hx:f x=1):D.Step f l (D.succCov l x):=by
 intro v w
 have he:=h.2.2 (v-f v•x) w (by simp[hx])
 rw[mS',ms',lsb,lsp,mS',ms',
   sm',sez] at he
 exact he
lemma Step.advance (h:D.Step f l m) {x:V} (hx:f x=1):
   D.On m f∧D.Step f m (D.succCov m x):=by
 have he (w:W):m w=l (D.A x w):=by rw[h x,hx,om1]
 have ho:D.On m f:=by
   refine⟨fun y _=>by rw[he,D.acts,m0'],?_,?_⟩
   · intro y z hy hz
     rw[he,D.jac,mA',mN',h z,h y,hz,hy,zm0,zm0,ngz,za']
   · intro y w hy
     rw[he,D.commute,h y,hy,zm0]
 exact⟨ho,ho.step hx⟩
lemma Step.kills (h:D.Step f l m) {x:V} (hx:f x=1) (y:V):m (D.P y)=0:=by
 have ht:=h x (D.P y)
 rwa[D.acts,m0',hx,om1,eq_comm] at ht
lemma Step.last (h:D.Step f l m) (k:D.Step f m n) {x:V} (hx:f x=1):
   D.EW n:=by
 intro v w
 have ht:=ca' l (D.nil x x v w)
 change l (D.A x (D.A x (D.A v w)))=l 0 at ht
 rwa[h x,k x,hx,om1,om1,m0'] at ht
lemma Step.EX (h:D.Step f l m) (hm:m≠0) {g:Dual (Fp p) V}
   (ho:D.On l g) (v:V) (hv:g v=0):f v=0:=by
 obtain⟨w,hw⟩:=lsur.mpr hm 1
 have ht:=ho.2.2 v w hv
 rwa[h,hw,mo1] at ht
lemma EY (hc:D.Cuts) (ha:D.A≠0):
   ∃(l m:Dual (Fp p) W) (f:Dual (Fp p) V) (x:V),
   f x=1∧D.On l f∧D.Step f l m∧m≠0:=by
 obtain⟨l,hl,hn⟩:∃l,D.Good l∧¬ D.EW l:=by
   by_contra! ht
   apply ha
   ext v w
   exact hc _ fun l hl=>ht l hl v w
 obtain⟨f,hf,h⟩:=hl
 obtain⟨x,hx⟩:=lsur.mpr hf 1
 have hs:=h.step hx
 refine⟨l,_,f,x,hx,h,hs,fun he=>hn (fun v w=>?_)⟩
 rw[hs,he,lzp,mu0]
lemma EZ (hc:D.Cuts) (ha:∃x y w,D.A x (D.A y w)≠0):
   ∃(l m n:Dual (Fp p) W) (f:Dual (Fp p) V) (x:V),
   f x=1∧D.On l f∧D.On m f∧D.On n f∧
   D.Step f l m∧D.Step f m n∧D.EW n∧n≠0:=by
 obtain⟨x,y,w,hxy⟩:=ha
 obtain⟨l,hl,hn⟩:∃l,D.Good l∧l (D.A x (D.A y w))≠0:=by
   by_contra! ht
   exact hxy (hc _ ht)
 obtain⟨f,hf,h⟩:=hl
 obtain⟨u,hu⟩:=lsur.mpr hf 1
 have hs:=h.step hu
 obtain⟨hm,ht⟩:=hs.advance hu
 refine⟨l,_,_,f,u,hu,h,hm,(ht.advance hu).1,hs,ht,hs.last ht hu,fun he=>hn ?_⟩
 rw[hs,ht,he,lzp,mu0,mu0]
end
end Coord.WF
namespace Coord
open Module
variable {p:ℕ} [hp:PP p] {U V W:Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W]
 [AddCommGroup U] [Module (Fp p) U]
lemma Da {q:W→ₗ[Fp p] U} {l:Dual (Fp p) W}
   (hq:Surjective q) {w:W} (hw:q w=0) (hl:l w≠0):
   Surjective (q.prod l):=by
 rintro⟨x,y⟩
 obtain⟨v,rfl⟩:=hq x
 refine⟨v+((y-l v)/l w)•w,pe' ?_ ?_⟩
 · change q (v+_•w)=q v
   rw[mA',ms',hw,sz0,a0']
 · change l (v+_•w)=y
   rw[mA',ms',sm',dmc _ hl,add_sub_cancel]
lemma Db [Finite W] [Finite U] {q:W→ₗ[Fp p] U}
   (hq:Surjective q) (h:finrank (Fp p) W≤ finrank (Fp p) U):Injective q:=
 ((nbs q).mpr ⟨hq,lanti
   (by rw[vsize p W,vsize p U];exact npw hp.out.pos h)
   (ncs _ hq)⟩).1
namespace WF
variable {D:WF p V W} {f:Dual (Fp p) V} {l m n:Dual (Fp p) W}
lemma Step.surj (h:D.Step f l m) (ht:D.EW m) (hm:m≠0)
   {x:V} (hx:f x=1):Surjective (m.prod l):=by
 have hs:=lsur.mpr hm
 obtain⟨w,hw⟩:=hs 1
 exact Da hs (ht x w) (by rw[h,hx,hw,om1];exact on0)
lemma Step.surj3 (h:D.Step f l m) (k:D.Step f m n) (ht:D.EW n) (hn:n≠0)
   {x:V} (hx:f x=1):Surjective ((n.prod m).prod l):=by
 obtain⟨w,hw⟩:=lsur.mpr hn 1
 refine Da (k.surj ht hn hx) (w:=D.A x (D.A x w)) (pe' (ht x _) ?_) ?_
 · change m (D.A x (D.A x w))=0
   rw[k,ht x,mu0]
 · rw[h,k,hx,hw,om1,om1]
   exact on0
lemma Step.uniform (h:D.Step f l m) (k:D.Step f m n) (ht:D.EW n) (hn:n≠0)
   {x:V} (hx:f x=1) (hl:D.On l f) [Finite W] (hd:finrank (Fp p) W≤3):
   D.EU:=by
 have hi:=Db (h.surj3 k ht hn hx) (by simpa[Module.finrank_prod] using hd)
 have hz (w:W) (hl':l w=0) (hm':m w=0) (hn':n w=0):w=0:=
   hi (by rw[m0'];exact pe' (pe' hn' hm') hl')
 have hm:=(h.advance hx).1
 have ho:=(k.advance hx).1
 exact⟨f,fun h=>by simp[h] at hx,
   fun u hu=>hz _ (hl.1 _ hu) (hm.1 _ hu) (ho.1 _ hu),
   fun u v hu hv=>hz _ (hl.2.1 _ _ hu hv) (hm.2.1 _ _ hu hv) (ho.2.1 _ _ hu hv),
   fun u w hu=>hz _ (hl.2.2 _ _ hu) (hm.2.2 _ _ hu) (ho.2.2 _ _ hu)⟩
def Wn (D:WF p V W):Prop:=∀x y w,D.A x (D.A y w)=0
variable [Finite W]
lemma Dc (hc:D.Cuts) (hn:¬ D.EU) (hd:finrank (Fp p) W≤3):
   D.Wn:=by
 by_contra h
 unfold Wn at h
 push Not at h
 obtain⟨l,m,n,f,x,hx,hl,_,_,ha,hb,ht,hn'⟩:=EZ hc h
 exact hn (ha.uniform hb ht hn' hx hl hd)
omit [Finite W] in
lemma Step.still (h:D.Step f l m) {x:V} (hx:f x=1) (hs:D.Wn):D.EW m:=by
 intro y w
 have hh:=h x (D.A y w)
 rwa[hs,m0',hx,om1,eq_comm] at hh
lemma Dd (hc:D.Cuts) (hn:¬ D.EU) (hd:finrank (Fp p) W≤2):
   D.A=0:=by
 by_contra ha
 obtain⟨l,m,f,x,hx,hl,hs,hm⟩:=EY hc ha
 have hst:=hs.still hx (Dc hc hn (by omega))
 have hi:=Db (hs.surj hst hm hx) (by simpa[Module.finrank_prod] using hd)
 have hz (w:W) (hl':l w=0) (hm':m w=0):w=0:=
   hi (by rw[m0'];exact pe' hm' hl')
 have ho:=(hs.advance hx).1
 exact hn ⟨f,fun h=>by simp[h] at hx,fun u hu=>hz _ (hl.1 _ hu) (ho.1 _ hu),
   fun u v hu hv=>hz _ (hl.2.1 _ _ hu hv) (ho.2.1 _ _ hu hv),
   fun u w hu=>hz _ (hl.2.2 _ _ hu) (ho.2.2 _ _ hu)⟩
end WF
end Coord
namespace Coord.WF
open Module
section
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
 {D:WF p V W} {U:Submodule (Fp p) W}
def De (D:WF p V W) (U:Submodule (Fp p) W):=
 ∀x,U≤ U.comap (D.A x)
def modAct (h:D.De U):V→ₗ[Fp p] (W ⧸ U)→ₗ[Fp p] (W ⧸ U):=
 (AddMonoidHom.mk' (fun x=>U.mapQ U (D.A x) (h x)) (by
   intro x y
   apply lex'
   intro w
   obtain⟨w,rfl⟩:=U.mkQ_surjective w
   change U.mkQ (D.A (x+y) w)=U.mkQ (D.A x w)+U.mkQ (D.A y w)
   rw[mA',lap,mA'])).toZModLinearMap p
lemma Df (h:D.De U) (x:V) (w:W):
   modAct h x (U.mkQ w)=U.mkQ (D.A x w):=rfl
def descend (h:D.De U):WF p V (W ⧸ U) where
 P:=U.mkQ.comp D.P
 K:=bi (fun x y=>U.mkQ (D.K x y))
   (fun x y z=>by rw[mA',lap,mA'])
   (fun x y z=>by rw[mA',mA'])
 A:=modAct h
 alt x:=by change U.mkQ (D.K x x)=0;rw[D.alt,m0']
 acts x y:=by change U.mkQ (D.A x (D.P y))=0;rw[D.acts,m0']
 commute x y w:=by
   obtain⟨w,rfl⟩:=U.mkQ_surjective w
   simp only[Df,D.commute x y]
 jac x y z:=by
   change U.mkQ (D.A x (D.K y z))=-U.mkQ (D.A z (D.K x y))+U.mkQ (D.A y (D.K x z))
   rw[D.jac,mA',mN']
 nil x y z w:=by
   obtain⟨w,rfl⟩:=U.mkQ_surjective w
   simp only[Df,D.nil,m0']
def down (h:D.De U):Ng D (descend h) where
 f:=LinearMap.id
 g:=U.mkQ
 r:=0
 power _:=rfl
 action _ _:=rfl
 comm x y:=by
   rw[lzp,lzp,m0',m0',a0',s0']
   rfl
def Miss (D:WF p V W) (U:Submodule (Fp p) W):Prop:=
 ∃w∉U,∀l,D.Good l→(∀v∈U,l v=0)→ l w=0
lemma Dg (h:D.De U) (hm:D.Miss U):¬ (descend h).Cuts:=by
 obtain⟨w,hw,hh⟩:=hm
 intro hc
 apply hw
 apply (Submodule.Quotient.mk_eq_zero U).mp
 apply hc
 rintro l ⟨f,hf,hP,hK,hA⟩
 apply hh (l.comp U.mkQ)
 · exact⟨f,hf,hP,hK,fun x v hx=>hA x (U.mkQ v) hx⟩
 · intro v hv
   change l (Submodule.Quotient.mk v)=0
   rw[(Submodule.Quotient.mk_eq_zero U).mpr hv,m0']
variable [Finite V] [Finite W] [b:Be p]
include b
lemma Dh (h5:5≤ p) (ho:nC D.Ring=p^6) (hw:nC W≤ p^4)
   (hf:D.Full) (hc:D.Cuts) (h:D.De U) (hm:D.Miss U):
   Bc p D.Ring∧ldeg p D.Ring< p^3:=by
 have:Finite (W ⧸ U):=Finite.of_surjective _ U.mkQ_surjective
 have hs:Bf p D.Ring:=⟨dvd_of_eq ho,D.five⟩
 have hr:lrk p (lFr p D.Ring)≤4:=by
   rw[lrk,NR hs hf]
   exact (Nat.log_monotone hw).trans_eq (nlp hp.out.one_lt _)
 have hlt:=NG h5 hs ((D.NB hs hf).mpr hc) hr
 let u:=down h
 have hg:Surjective u.g:=U.mkQ_surjective
 have he:=u.full hf hg
 have hu:=u.surjective Function.surjective_id hg
 have hq:=hs.image u.hom hu
 have hge:p^3≤ ldeg p (descend h).Ring:=le_of_not_gt fun ht=>
   Dg h hm (((descend h).NB hq he).mp (NH hq ht))
 exact⟨⟨ho,D.five,_,_,u.hom,hu,hlt.trans_le hge⟩,hlt⟩
end
end Coord.WF
namespace Coord.WF
open Module
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V]
 [AddCommGroup W] [Module (Fp p) W]
 {D:WF p V W} {f:Dual (Fp p) V} {l m:Dual (Fp p) W}
lemma Step.stable (h:D.Step f l m) (ht:D.EW m):
   D.De (lk l⊓lk m):=by
 intro y w hw
 exact⟨show l (D.A y w)=0 by rw[h,show m w=0 from hw.2,mu0],ht y w⟩
lemma Step.miss (h:D.Step f l m) (ht:D.EW m) (hm:m≠0)
   {x:V} (hx:f x=1) (hb:¬ D.Good l):
   D.Miss (lk l⊓lk m):=by
 obtain⟨v,hv⟩:=lsur.mpr hm 1
 let z:=D.A x v
 have hz:l z=1:=by unfold z;rw[h x,hx,hv,om1]
 have hzm:m z=0:=ht _ _
 refine⟨z,fun h=>on0 (hz.symm.trans h.1),?_⟩
 intro g hg hk
 by_contra hg'
 have hval (w:W) (hw:m w=0):g w=l w*g z:=by
   have h0:w-l w•z∈lk l⊓lk m:=by
     constructor
     · change l (w-l w•z)=0
       simp[hz]
     · change m (w-l w•z)=0
       simp[hw,hzm]
   have he:=hk _ h0
   rwa[mS',ms',sm',sez] at he
 have hk' (w:W) (hw:m w=0) (hg:g w=0):l w=0:=
   (me0.mp ((hval w hw).symm.trans hg)).resolve_right hg'
 obtain⟨u,hu,ho⟩:=hg
 have hf (y:V) (hy:u y=0):f y=0:=by
   have h0:=hk' _ (ht y v) (ho.2.2 y v hy)
   rwa[h,hv,mo1] at h0
 have hon:=(h.advance hx).1
 exact hb ⟨u,hu,fun y hy=>hk' _ (hon.1 y (hf y hy)) (ho.1 y hy),
   fun a b ha hb=>hk' _ (hon.2.1 a b (hf a ha) (hf b hb)) (ho.2.1 a b ha hb),
   fun y w hy=>by rw[h,hf y hy,zm0]⟩
variable [Finite V] [Finite W] [b:Be p]
include b
lemma Step.root (h:D.Step f l m) (ht:D.EW m) (hm:m≠0)
   {x:V} (hx:f x=1) (hb:¬ D.Good l)
   (h5:5≤ p) (ho:nC D.Ring=p^6) (hw:nC W≤ p^4)
   (hd:D.Full) (hc:D.Cuts):Bc p D.Ring∧ldeg p D.Ring< p^3:=
 Dh h5 ho hw hd hc (h.stable ht) (h.miss ht hm hx hb)
end Coord.WF
namespace Coord.WF
open Module
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
 {D:WF p V W} {f:Dual (Fp p) V} {l m:Dual (Fp p) W}
lemma proportional {f g:Dual (Fp p) V} {x:V} (hx:f x=1)
   (h:∀v,f v=0→ g v=0) (v:V):g v=f v*g x:=by
 have hh:=h (v-f v•x) (by simp[hx])
 rwa[mS',ms',sm',sez] at hh
lemma Step.on (hs:D.Step f l m) (hm:m≠0) (hfn:f≠0) (hl:D.Good l):D.On l f:=by
 obtain⟨g,hg,h⟩:=hl
 obtain⟨u,hu⟩:=lsur.mpr hg 1
 have hf (v:V) (hv:f v=0):g v=0:=by
   by_cases hn:f u=0
   · have hz:f=0:=lex' fun y=>by
       rw[proportional hu (hs.EX hm h),hn,mu0];rfl
     exact (hfn hz).elim
   have ht:=proportional hu (hs.EX hm h) v
   exact (me0.mp (ht.symm.trans hv)).resolve_right hn
 exact⟨fun v hv=>h.1 _ (hf v hv),fun v w hv hw=>h.2.1 _ _ (hf v hv) (hf w hw),
   fun v w hv=>h.2.2 v w (hf v hv)⟩
variable [Finite W]
lemma Step.third (hs:D.Step f l m) (hm:m≠0) {x:V} (hx:f x=1)
   (ht:D.EW m) (hc:D.Cuts) (hw:finrank (Fp p) W=3):
   ∃n,D.Good n∧Bijective ((m.prod l).prod n):=by
 have hml:=hs.surj ht hm hx
 obtain⟨y,hy,hn⟩:∃y,m.prod l y=0∧y≠0:=by
   by_contra! hh
   have hi:=(injective_iff_map_eq_zero (m.prod l)).mpr hh
   have he:=(leb (m.prod l) ⟨hi,hml⟩).finrank_eq
   simp[hw,Module.finrank_prod] at he
 obtain⟨n,hg,hny⟩:∃n,D.Good n∧n y≠0:=by
   by_contra! hh
   exact hn (hc _ hh)
 have hsur:=Da hml hy hny
 exact⟨n,hg,Db hsur (by simp[hw,Module.finrank_prod]),hsur⟩
omit [Finite W] in
lemma Step.factor (hs:D.Step f l m) (ht:D.EW m) (hd:D.Wn) (hf:f≠0)
   {n:Dual (Fp p) W} (hi:Bijective ((m.prod l).prod n)):
   ∀v w,m w=0→ D.A v w=0:=by
 intro v w hw
 let z:=D.A v w
 have hz:m z=0:=ht v w
 have hzl:l z=0:=(hs _ _).trans (by rw[hw,mu0])
 by_contra hn
 have hzn:n z≠0:=by
   intro he
   apply hn
   apply hi.1
   rw[m0']
   exact pe' (pe' hz hzl) he
 obtain⟨u,hu⟩:=hi.2 ((1,0),0)
 have hm:m u=1:=ca' (fun z:(Fp p×Fp p)×Fp p=>z.1.1) hu
 have hspan (y:W) (hy:m y=0) (hyl:l y=0):∀t,D.A t y=0:=by
   have he:y=(n y/n z)•z:=by
     apply hi.1
     rw[ms']
     refine pe' (pe' ?_ ?_) ?_
     · change m y=_*m z
       rw[hy,hz,mu0]
     · change l y=_*l z
       rw[hyl,hzl,mu0]
     · exact (dmc _ hzn).symm
   intro t
   rw[he,ms',show D.A t z=0 from hd _ _ _,sz0]
 obtain⟨x,hx⟩:=lsur.mpr hf 1
 have hu':=hs x u
 rw[hx,hm,om1] at hu'
 have he:=hspan (w-l w•D.A x u) (by simp[hw,ht x u]) (by simp[hu']) v
 rw[mS',ms',hd,sz0,s0'] at he
 exact hn he
end Coord.WF
namespace Coord.WF
open Module
section
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
 {D:WF p V W} {f:Dual (Fp p) V} {l m n:Dual (Fp p) W}
structure Di (D:WF p V W) where
 l:Dual (Fp p) W
 m:Dual (Fp p) W
 n:Dual (Fp p) W
 f:Dual (Fp p) V
 g:Dual (Fp p) V
 x:V
 hx:f x=1
 st:D.EW m
 rise:D.Step f l m
 rise':D.Step g n m
 on_l:D.On l f
 good_n:D.Good n
 bij:Bijective ((m.prod l).prod n)
lemma Step.triple (hs:D.Step f l m) (ht:D.EW m) (hd:D.Wn)
   {x:V} (hx:f x=1) (hl:D.On l f) (hn:D.Good n)
   (hi:Bijective ((m.prod l).prod n)):Nonempty (Di D):=by
 obtain⟨c,hc⟩:=hi.2 ((1,0),0)
 have hm:m c=1:=ca' (fun z:(Fp p×Fp p)×Fp p=>z.1.1) hc
 let g:=n.comp (D.A.flip c)
 refine⟨⟨l,m,n,f,g,x,hx,ht,hs,?_,hl,hn,hi⟩⟩
 intro v w
 have hf:f≠0:=fun h=>by simp[h] at hx
 have he:=hs.factor ht hd hf hi v (w-m w•c) (by simp[hm])
 rw[mS',ms',sez] at he
 rw[he,ms',sm',mc']
 rfl
lemma Dj [Finite W] (hc:D.Cuts) (hn:¬ D.EU)
   (ha:D.A≠0) (hw:finrank (Fp p) W=3):Nonempty (Di D):=by
 have hd:=Dc hc hn hw.le
 obtain⟨l,m,f,x,hx,hl,hs,hm⟩:=EY hc ha
 have ht:=hs.still hx hd
 obtain⟨n,hg,hi⟩:=hs.third hm hx ht hc hw
 exact hs.triple ht hd hx hl hg hi
namespace Di
variable (T:Di D)
lemma m_ne:T.m≠0:=by
 obtain⟨c,hc⟩:=T.bij.2 ((1,0),0)
 have hm:T.m c=1:=ca' (fun z:(Fp p×Fp p)×Fp p=>z.1.1) hc
 intro h
 simp[h] at hm
lemma f_ne:T.f≠0:=fun h=>by have:=T.hx;simp[h] at this
lemma on_m:D.On T.m T.f:=(T.rise.advance T.hx).1
lemma mP (v:V):T.m (D.P v)=0:=T.rise.kills T.hx v
lemma on_n (hg:T.g≠0):D.On T.n T.g:=T.rise'.on T.m_ne hg T.good_n
lemma mK (hd:D.Full):∃v w,T.m (D.K v w)≠0:=by
 by_contra! hk
 exact T.m_ne (lex' (Mp hd T.m T.mP hk T.st))
def pair (T:Di D):W≃ₗ[Fp p] (Fp p×Fp p)×Fp p:=
 leb _ T.bij
lemma ext {y z:W} (hm:T.m y=T.m z) (hl:T.l y=T.l z) (hn:T.n y=T.n z):
   y=z:=T.bij.1 (pe' (pe' hm hl) hn)
lemma zero {y:W} (hm:T.m y=0) (hl:T.l y=0) (hn:T.n y=0):
   y=0:=T.ext (hm.trans T.m.map_zero.symm) (hl.trans T.l.map_zero.symm) (hn.trans T.n.map_zero.symm)
lemma common (h:D.On T.n T.f):D.EU:=
 ⟨T.f,T.f_ne,fun _ hv=>T.zero (T.on_m.1 _ hv) (T.on_l.1 _ hv) (h.1 _ hv),
   fun _ _ hv hw=>T.zero (T.on_m.2.1 _ _ hv hw) (T.on_l.2.1 _ _ hv hw) (h.2.1 _ _ hv hw),
   fun _ _ hv=>T.zero (T.on_m.2.2 _ _ hv) (T.on_l.2.2 _ _ hv) (h.2.2 _ _ hv)⟩
end Di
end
end Coord.WF
namespace Coord.WF
open Module
section
variable {p:ℕ} [hp:PP p] {V W:Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
 {D:WF p V W} {f:Dual (Fp p) V} {l:Dual (Fp p) W}
lemma On.wedge (h:D.On l f) {x:V} (hx:f x=1) (y z:V):
   l (D.K y z)=f y*l (D.K x z)-f z*l (D.K x y):=by
 have hh:=h.2.1 (y-f y•x) (z-f z•x) (by simp[hx]) (by simp[hx])
 rw[mS' D.K,ms' D.K,lsb,lsp,mS' (D.K y),ms' (D.K y),
   mS' (D.K x),ms' (D.K x),D.alt,sz0,s0',D.skewK x y,mS',mS',ms',ms',
   mN',sm',sm'] at hh
 linear_combination hh
lemma On.power (h:D.On l f) {x:V} (hx:f x=1) (y:V):
   l (D.P y)=f y*l (D.P x):=
 proportional (g:=l.comp D.P) hx h.1 y
namespace Di
variable (T:Di D)
lemma split (hn:¬ D.EU):
   T.g=0∨∃y,T.f y=0∧T.g y=1:=by
 by_cases hg:T.g=0
 · exact .inl hg
 have h:=T.on_n hg
 obtain⟨y,hy,hg'⟩:∃y,T.f y=0∧T.g y≠0:=by
   by_contra! ht
   exact hn (T.common ⟨fun v hv=>h.1 _ (ht v hv),
     fun v w hv hw=>h.2.1 _ _ (ht v hv) (ht w hw),
     fun v w hv=>h.2.2 _ _ (ht v hv)⟩)
 exact .inr ⟨(T.g y)⁻¹•y,by simp[hy],by simp[hg']⟩
def t:=T.m.comp (D.K T.x)
lemma wedge (y z:V):T.m (D.K y z)=T.f y*T.t z-T.f z*T.t y:=
 T.on_m.wedge T.hx y z
lemma t_x:T.t T.x=0:=by rw[t,lcp,D.alt,m0']
lemma Dk (hd:D.Full):∃y,T.f y=0∧T.t y=1:=by
 obtain⟨v,w,hn⟩:=T.mK hd
 have ht:T.t≠0:=by
   intro he
   simp[T.wedge v w,he] at hn
 obtain⟨y,hy⟩:=lsur.mpr ht 1
 exact⟨y-T.f y•T.x,by simp[T.hx],by simp[T.t_x,hy]⟩
lemma Dl {y:V} (hy:T.f y=0) (hg:T.g y=1) (v w:V):
   T.m (D.K v w)=T.t y*(T.f v*T.g w-T.f w*T.g v):=by
 have h:=(T.rise'.advance hg).1.wedge hg v w
 rw[T.wedge y w,T.wedge y v,hy] at h
 linear_combination h
lemma t_ne (hd:D.Full) {y:V} (hy:T.f y=0) (hg:T.g y=1):T.t y≠0:=by
 obtain⟨v,w,h⟩:=T.mK hd
 exact fun ht=>h (by rw[T.Dl hy hg,ht,zm0])
end Di
end
end Coord.WF
namespace Coord.BT
open Module
section
variable {p:ℕ} [hp:PP p]
abbrev V (p:ℕ):=Vec p 3
structure Code (p:ℕ) where
 j:Fp p
 d:Fp p
 g:Fp p
 h:Fp p
 i:Fp p
 r:Fp p
 s:Fp p
def det2 (k l:Fin 3) (x y:V p):Fp p:=x k*y l-x l*y k
def act (F:Code p) (x w:V p):V p:=![0,x 0*w 0,F.j*x 1*w 0]
def pow (F:Code p) (x:V p):V p:=![0,F.d*x 0,F.g*x 0+F.h*x 1+F.i*x 2]
def com (F:Code p) (x y:V p):V p:=
 ![det2 0 1 x y,0,F.r*det2 0 2 x y+F.s*det2 1 2 x y]
def model (F:Code p):WF p (V p) (V p) where
 P:=(AddMonoidHom.mk' (pow F) (by
   intro x y;ext k;fin_cases k<;>simp[pow]<;>ring)).toZModLinearMap p
 K:=bi (com F) (by
   intro x y z;ext k;fin_cases k<;>simp[com,det2]<;>ring) (by
   intro x y z;ext k;fin_cases k<;>simp[com,det2]<;>ring)
 A:=bi (act F) (by
   intro x y z;ext k;fin_cases k<;>simp[act]<;>ring) (by
   intro x y z;ext k;fin_cases k<;>simp[act]<;>ring)
 alt x:=by
   change com F x x=0
   ext k;fin_cases k<;>simp[com,det2]<;>ring
 acts x y:=by
   change act F x (pow F y)=0
   ext k;fin_cases k<;>simp[act,pow]
 commute x y z:=by
   change act F x (act F y z)=act F y (act F x z)
   ext k;fin_cases k<;>simp[act]
 jac x y z:=by
   change act F x (com F y z)=-act F z (com F x y)+act F y (com F x z)
   ext k;fin_cases k<;>simp[com,det2,act]<;>ring
 nil x y z w:=by
   change act F x (act F y (act F z w))=0
   ext k;fin_cases k<;>simp[act]
lemma mP (F:Code p) (x:V p):(model F).P x=pow F x:=rfl
lemma mK (F:Code p) (x y:V p):(model F).K x y=com F x y:=rfl
lemma mA (F:Code p) (x w:V p):(model F).A x w=act F x w:=rfl
def cov (k:Fin 3):Dual (Fp p) (V p):=LinearMap.proj k
@[simp] lemma Dm (k:Fin 3) (x:V p):cov k x=x k:=rfl
lemma nz (k:Fin 3):(cov k:Dual (Fp p) (V p))≠0:=by
 intro h
 have he:cov k (fun _=>(1:Fp p))=0:=by rw[h];rfl
 exact on0 he
lemma step1 (F:Code p):(model F).Step (cov 0) (cov 1) (cov 0):=fun _ _=>rfl
lemma fixed (F:Code p):(model F).EW (cov 0):=fun _ _=>rfl
lemma axis1 (F:Code p):(model F).A (Tri.a p) (Tri.a p)=Tri.b p:=by
 rw[mA];simp[act,Tri.a,Tri.b]
lemma moving (F:Code p):(model F).A≠0:=by
 intro he
 apply Tri.b_ne (p:=p)
 rw[←axis1 F,he]
 rfl
lemma orgood (F:Code p):(model F).On (cov 1) (cov 0):=by
 refine⟨?_,?_,?_⟩
 · intro x hx
   change F.d*x 0=0
   rw[show x 0=0 from hx,mu0]
 · exact fun _ _ _ _=>rfl
 · intro x w hx
   rw[step1 F,hx,zm0]
lemma cuts (F:Code p) (h:(model F).Good (cov 2)):(model F).Cuts:=by
 have ho:=((step1 F).advance (x:=Tri.a p) (by rfl)).1
 intro w hw
 ext k
 fin_cases k
 · exact hw (cov 0) ⟨cov 0,nz _,ho⟩
 · exact hw (cov 1) ⟨cov 0,nz _,orgood F⟩
 · exact hw (cov 2) h
end
end Coord.BT
namespace Coord.BT
open Module
section
variable {p:ℕ} [hp:PP p] {F:Code p}
def Bad (F:Code p):Prop:=
 F.h≠F.j*(F.d+F.g)∨F.i≠0∨F.s≠F.j*F.r
def slope (F:Code p):Dual (Fp p) (V p):=cov 0+F.j•cov 1
def mix (p:ℕ) [PP p]:Dual (Fp p) (V p):=cov 1+cov 2
lemma rising (F:Code p):(model F).Step (slope F) (mix p) (cov 0):=by
 intro v w
 change v 0*w 0+F.j*v 1*w 0=(v 0+F.j*v 1)*w 0
 rw[add_mul]
lemma Dn (F:Code p):slope F (Tri.a p)=1:=by simp[slope,Tri.a]
lemma Do (h:Bad F):¬ (model F).Good (mix p):=by
 intro hh
 have hn:slope F≠0:=fun he=>by have:=Dn F;simp[he] at this
 have ho:=(rising F).on (nz _) hn hh
 let v:V p:=![-F.j,1,0]
 have hv:slope F v=0:=by simp[slope,v]
 have hc:slope F (Tri.c p)=0:=by simp[slope,Tri.c]
 have h1:=ho.1 v hv
 have h2:=ho.1 _ hc
 have h3:=ho.2.1 _ _ hv hc
 simp[mix,mP,pow,mK,com,det2,v,Tri.c] at h1 h2 h3
 rcases h with h|h|h
 · apply h;linear_combination h1
 · exact h h2
 · apply h;linear_combination h3
lemma full (h:Bad F):(model F).Full:=by
 intro U hP hK hA
 let S:=AddSubgroup.toZModSubmodule p U
 have ha:Tri.a p∈S:=by
   have he:(model F).K (Tri.a p) (Tri.b p)=Tri.a p:=by
     rw[mK];simp[com,det2,Tri.a,Tri.b]
   exact he▸hK _ _
 have hb:Tri.b p∈S:=by
   rw[←axis1 F]
   exact hA _ _
 have hc:Tri.c p∈S:=by
   by_contra ht
   have hv (w:V p) (hw:w∈S):w 2=0:=by
     by_contra hn
     apply ht
     apply (S.smul_mem_iff hn).mp
     apply (S.add_mem_iff_right (S.add_mem (S.smul_mem (w 0) ha) (S.smul_mem (w 1) hb))).mp
     rw[←Tri.split3]
     exact hw
   have hl (w:V p) (hw:w∈S):mix p w=cov 1 w:=by simp[mix,hv w hw]
   have ho:=orgood F
   exact Do h ⟨cov 0,nz _,fun v h=>(hl _ (hP v)).trans (ho.1 _ h),
     fun v w h k=>(hl _ (hK v w)).trans (ho.2.1 _ _ h k),
     fun v w h=>(hl _ (hA v w)).trans (ho.2.2 _ _ h)⟩
 refine top_unique fun w _=>?_
 change w∈S
 rw[Tri.split3 w]
 exact S.add_mem (S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)) (S.smul_mem _ hc)
lemma sound [b:Be p] (h5:5≤ p) (h:Bad F) (hn:(model F).Good (cov 2)):
   (Mu.pack (model F)).Mv:=by
 have ho:nC (model F).Ring=p^6:=by rw[WF.card,vcard,←pad]
 have hw:nC (V p)≤ p^4:=by
   rw[vcard];exact npw hp.out.pos (by decide)
 exact⟨full h,(rising F).root (fixed F) (nz _) (Dn F) (Do h)
   h5 ho hw (full h) (cuts F hn)⟩
end
end Coord.BT
namespace Coord.BT
open Module Tri
section
variable {p:ℕ} [hp:PP p] {F G:Code p}
structure Dp (F G:Code p) where
 u:WF.Ng (model F) (model G)
 hf:Bijective u.f
 hg:Bijective u.g
namespace Dp
variable (E:Dp F G)
abbrev f:=E.u.f
abbrev g:=E.u.g
abbrev r:=E.u.r
abbrev k:=E.g (a p) 0
lemma action (v w:V p):E.g (act F v w)=act G (E.f v) (E.g w):=E.u.action _ _
lemma power (v:V p):E.g (pow F v)=pow G (E.f v):=E.u.power _
lemma bracket (v w:V p):E.g (com F v w)=com G (E.f v) (E.f w)+
   act G (E.f v) (E.r w)-act G (E.f w) (E.r v):=E.u.comm _ _
lemma a_k {F:Code p} (w:V p):act F (a p) w=w 0•b p:=by
 ext j
 fin_cases j<;>simp[act,a,b]
lemma g0 (w:V p):E.g w 0=E.k*w 0:=by
 obtain⟨v,hv⟩:=E.hf.2 (a p)
 change E.f v=a p at hv
 have ht:act F v w=w 0•act F v (a p):=by
   ext i;fin_cases i<;>simp[act,a]<;>ring
 have he:=E.action v w
 rw[ht,ms',E.action,hv,a_k,a_k] at he
 have hh:=cf' he 1
 simpa[b,k,mc',eq_comm] using hh
lemma k_ne:E.k≠0:=by
 obtain⟨w,hw⟩:=E.hg.2 (a p)
 change E.g w=a p at hw
 intro h
 have he:=E.g0 w
 simp[h,hw,a] at he
lemma det (x y:V p):det2 0 1 (E.f x) (E.f y)=E.k*det2 0 1 x y:=by
 have h:=cf' (E.bracket x y) 0
 rw[E.g0] at h
 simpa[com,act] using h.symm
lemma fc0:E.f (c p) 0=0:=by
 obtain⟨v,hv⟩:=E.hf.2 (b p)
 change E.f v=b p at hv
 have hh:=E.det (c p) v
 simpa[hv,det2,b,c] using hh
lemma fc1:E.f (c p) 1=0:=by
 obtain⟨v,hv⟩:=E.hf.2 (a p)
 change E.f v=a p at hv
 have hh:=E.det v (c p)
 simpa[hv,det2,a,c] using hh
lemma fc2:E.f (c p) 2≠0:=by
 intro h
 have he:=split3 (E.f (c p))
 rw[E.fc0,E.fc1,h,zs0,zs0,zs0,za',za'] at he
 have h0:=E.hf.1 (he.trans E.f.map_zero.symm)
 have:=cf' h0 2
 simp[c] at this
lemma gb:E.g (b p)=act G (E.f (a p)) (E.g (a p)):=by
 rw[←E.action,a_k];simp[a]
lemma f0 (hj:F.j=0) (v:V p):E.f v 0=E.f (a p) 0*v 0:=by
 have ht:act F v (a p)=v 0•b p:=by
   ext i;fin_cases i<;>simp[act,hj,a,b]
 have he:=E.action v (a p)
 rw[ht,ms',E.gb] at he
 have hh:=cf' he 1
 apply mul_right_cancel₀ E.k_ne
 change E.f v 0*E.g (a p) 0=_
 simp only[Pi.smul_apply,sm',act,Matrix.cons_val_one,Matrix.cons_val_zero] at hh
 rw[←hh]
 unfold k
 ring
lemma fa0 (hj:F.j=0):E.f (a p) 0≠0:=by
 obtain⟨v,hv⟩:=E.hf.2 (a p)
 change E.f v=a p at hv
 intro h
 have he:=E.f0 hj v
 simp[hv,h,a] at he
lemma fb0 (hj:F.j=0):E.f (b p) 0=0:=by rw[E.f0 hj];simp[b]
lemma fb1 (hj:F.j=0):E.f (b p) 1≠0:=by
 intro h
 have he:=E.det (a p) (b p)
 apply E.k_ne
 rw[det2,E.fb0 hj,h] at he
 simpa[det2,a,b] using he.symm
include E in
lemma passive (hj:F.j=0):G.j=0:=by
 have he:=E.action (b p) (a p)
 have ht:act F (b p) (a p)=0:=by ext i;fin_cases i<;>simp[act,hj,a,b]
 rw[ht,m0'] at he
 have hh:G.j*E.f (b p) 1*E.k=0:=cf' he.symm 2
 exact (me0.mp ((me0.mp hh).resolve_right E.k_ne)).resolve_right (E.fb1 hj)
end Dp
end
end Coord.BT
namespace Coord.BT.Dp
open Module Tri
variable {p:ℕ} [hp:PP p] {F G:Code p} (E:Dp F G)
lemma gb2 (hj:F.j=0):E.g (b p) 2=0:=by rw[E.gb];simp[act,E.passive hj]
lemma g2 (hj:F.j=0) (v:V p):
   E.g v 2=v 0*E.g (a p) 2+v 2*E.g (c p) 2:=by
 conv_lhs=>rw[split3 v,mA',mA',ms',ms',ms']
 simp[E.gb2 hj]
lemma gc2 (hj:F.j=0):E.g (c p) 2≠0:=by
 intro hn
 obtain⟨w,hw⟩:=E.hg.2 (c p)
 change E.g w=c p at hw
 have h0:=E.g0 w
 rw[hw] at h0
 have hz:w 0=0:=(me0.mp (show E.k*w 0=0 from h0.symm)).resolve_left E.k_ne
 have he:=E.g2 hj w
 simp[hw,hz,hn,c] at he
include E
lemma Dq (hj:F.j=0) (hg:F.g=0):F.d=0↔G.d=0:=by
 have ht:pow F (a p)=F.d•b p:=by
   ext i;fin_cases i<;>simp[pow,hg,a,b]
 have hh:=E.power (a p)
 rw[ht,ms',E.gb] at hh
 have he:F.d*(E.f (a p) 0*E.k)=G.d*E.f (a p) 0:=cf' hh 1
 simpa[E.fa0 hj,E.k_ne] using Iff.of_eq (ca' (fun z=>z=0) he)
lemma Dr (hj:F.j=0):F.i=0↔G.i=0:=by
 have he:=cf' (E.power (c p)) 2
 rw[E.g2 hj] at he
 have hh:=Iff.of_eq (ca' (fun z=>z=0) he)
 simpa[pow,c,E.gc2 hj,E.fc2,E.fc0,E.fc1] using hh
lemma Ds (hj:F.j=0) (hi:F.i=0):F.h=0↔G.h=0:=by
 have he:=cf' (E.power (b p)) 2
 rw[E.g2 hj] at he
 have hh:=Iff.of_eq (ca' (fun z=>z=0) he)
 have hgi:=(E.Dr hj).mp hi
 simpa[pow,b,E.gc2 hj,E.fb0 hj,E.fb1 hj,hgi] using hh
lemma Dt (hj:F.j=0):F.s=0↔G.s=0:=by
 have he:=cf' (E.bracket (b p) (c p)) 2
 rw[E.g2 hj] at he
 have hh:=Iff.of_eq (ca' (fun z=>z=0) he)
 simpa[com,act,det2,b,c,E.gc2 hj,E.fb0 hj,E.fb1 hj,E.fc0,E.fc1,E.fc2,E.passive hj] using hh
lemma Du (hj:F.j=0) (hs:F.s=0):F.r=0↔G.r=0:=by
 have he:=cf' (E.bracket (a p) (c p)) 2
 rw[E.g2 hj] at he
 have hh:=Iff.of_eq (ca' (fun z=>z=0) he)
 have hgs:=(E.Dt hj).mp hs
 simpa[com,act,det2,a,c,E.gc2 hj,E.fa0 hj,E.fc0,E.fc2,E.passive hj,hgs] using hh
end Coord.BT.Dp
namespace Coord.BT.Dp
open Module Tri
variable {p:ℕ} [hp:PP p] {F G:Code p} (E:Dp F G)
def double (F:Code p):=F.j=1∧F.g=0∧F.i=0∧F.r=0
lemma gc (hj:F.j=1):E.g (c p)=act G (E.f (b p)) (E.g (a p)):=by
 rw[←E.action]
 have ht:act F (b p) (a p)=c p:=by simp[act,b,a,c,hj]
 rw[ht]
lemma Dv (h:double F):pow F (a p)=F.d•b p:=by
 ext i
 fin_cases i<;>simp[pow,a,b,h.2.1]
lemma Dw (h:double F):pow F (b p)=F.h•c p:=by
 ext i
 fin_cases i<;>simp[pow,b,c]
lemma Dx (h:double F) (h':double G):
   F.d*(E.f (a p) 0*E.k)=G.d*E.f (a p) 0∧
   F.d*(E.f (a p) 1*E.k)=G.h*E.f (a p) 1∧
   F.h*(E.f (b p) 0*E.k)=G.d*E.f (b p) 0∧
   F.h*(E.f (b p) 1*E.k)=G.h*E.f (b p) 1:=by
 have h1:=E.power (a p)
 have h2:=E.power (b p)
 rw[Dv h,ms',E.gb] at h1
 rw[Dw h,ms',E.gc h.1] at h2
 refine⟨cf' h1 1,?_,cf' h2 1,?_⟩
 · simpa[pow,act,h'.1,h'.2.1,h'.2.2.1,k] using cf' h1 2
 · simpa[pow,act,h'.1,h'.2.1,h'.2.2.1,k] using cf' h2 2
lemma Dy (h:double F) (h':double G):
   E.f (a p) 0*E.r (c p) 0=0∧
   E.f (a p) 1*(G.s*E.f (c p) 2+E.r (c p) 0)=0∧
   F.s*(E.f (b p) 0*E.k)=E.f (b p) 0*E.r (c p) 0∧
   F.s*(E.f (b p) 1*E.k)=E.f (b p) 1*(G.s*E.f (c p) 2+E.r (c p) 0):=by
 have h1:=E.bracket (a p) (c p)
 have h2:=E.bracket (b p) (c p)
 have ha:com F (a p) (c p)=0:=by
   ext i;fin_cases i<;>simp[com,det2,a,c,h.2.2.2]
 have hb:com F (b p) (c p)=F.s•c p:=by
   ext i;fin_cases i<;>simp[com,det2,b,c]
 rw[ha,m0'] at h1
 rw[hb,ms',E.gc h.1] at h2
 have e1:=cf' h1 1
 have e2:=cf' h1 2
 have e3:=cf' h2 1
 have e4:=cf' h2 2
 simp[act,com,det2,E.fc0,E.fc1,h'.1,h'.2.2.2] at e1 e2 e3 e4
 refine⟨me0.mpr e1,?_,e3,?_⟩
 · linear_combination-e2
 · unfold k
   linear_combination e4
lemma Dz (h:double F) (h':double G):
   ((G.d=E.k*F.d∧G.h=E.k*F.h)∨(G.d=E.k*F.h∧G.h=E.k*F.d))∧
   (F.s=0↔G.s=0):=by
 obtain⟨ha,hb,hc,hd⟩:=E.Dx h h'
 obtain⟨h1,h2,h3,h4⟩:=E.Dy h h'
 have he:=E.det (a p) (b p)
 have hh:E.f (a p) 0*E.f (b p) 1≠0∨E.f (a p) 1*E.f (b p) 0≠0:=by
   by_contra! hn
   have he':det2 0 1 (E.f (a p)) (E.f (b p))=0:=by rw[det2,hn.1,hn.2,s0']
   rw[he'] at he
   apply E.k_ne
   simpa[det2,a,b] using he.symm
 rcases hh with hq|hq
 · obtain⟨hu,ht⟩:=mul_ne_zero_iff.mp hq
   refine⟨.inl ⟨mul_right_cancel₀ hu ?_,mul_right_cancel₀ ht ?_⟩,?_⟩
   · rw[←ha];ring
   · rw[←hd];ring
   · have h0:=(me0.mp h1).resolve_left hu
     rw[h0,a0'] at h4
     simpa[ht,E.k_ne,E.fc2] using Iff.of_eq (ca' (fun z=>z=0) h4)
 · obtain⟨hw,hv⟩:=mul_ne_zero_iff.mp hq
   refine⟨.inr ⟨mul_right_cancel₀ hv ?_,mul_right_cancel₀ hw ?_⟩,?_⟩
   · rw[←hc];ring
   · rw[←hb];ring
   · have h0:=eq_neg_of_add_eq_zero_right ((me0.mp h2).resolve_left hw)
     rw[h0] at h3
     simpa[hv,E.k_ne,E.fc2] using Iff.of_eq (ca' (fun z=>z=0) h3)
end Coord.BT.Dp
namespace Coord.BT
open Tri Module
section
variable {p:ℕ} [hp:PP p]
abbrev Kind:=Bool×Option Bool
abbrev DA:=Bool×Kind
def code1 (d:Fp p):Kind→ Code p
 | (false,none)=>⟨0,d,0,0,1,1,0⟩
 | (false,some false)=>⟨0,d,0,1,0,0,0⟩
 | (false,some true)=>⟨0,d,0,0,1,0,0⟩
 | (true,none)=>⟨0,d,0,0,0,0,1⟩
 | (true,some false)=>⟨0,d,0,1,0,0,1⟩
 | (true,some true)=>⟨0,d,0,0,1,0,1⟩
def oneRep (p:ℕ) [PP p] (i:DA):Code p:=code1 (flag p i.1) i.2
lemma oneProps (i:DA):
   (oneRep p i).j=0∧(oneRep p i).g=0∧(oneRep p i).d=flag p i.1∧Bad (oneRep p i):=by
 rcases i with⟨_,(_|_),(_|(_|_))⟩<;>simp[oneRep,code1,Bad]
lemma by_y (d h s:Fp p):(model ⟨0,d,0,h,0,0,s⟩).Good (cov 2):=by
 refine⟨cov 1,nz _,?_,?_,?_⟩
 · intro x hx;simp only[Dm] at hx;simp[mP,pow,hx]
 · intro x y hx hy;simp only[Dm] at hx hy;simp[mK,com,det2,hx,hy]
 · intro x w _;simp[mA,act]
lemma by_z (d i r s:Fp p):(model ⟨0,d,0,0,i,r,s⟩).Good (cov 2):=by
 refine⟨cov 2,nz _,?_,?_,?_⟩
 · intro x hx;simp only[Dm] at hx;simp[mP,pow,hx]
 · intro x y hx hy;simp only[Dm] at hx hy;simp[mK,com,det2,hx,hy]
 · intro x w _;simp[mA,act]
lemma DB [Be p] (h5:5≤ p) (i:DA):
   (Mu.pack (model (oneRep p i))).Mv:=by
 apply sound h5 (oneProps _).2.2.2
 rcases i with⟨i,(_|_),(_|(_|_))⟩
 · exact by_z (flag p i) 1 1 0
 · exact by_y (flag p i) 1 0
 · exact by_z (flag p i) 1 0 0
 · exact by_z (flag p i) 0 0 1
 · exact by_y (flag p i) 1 1
 · exact by_z (flag p i) 1 0 1
def readKind (F:Code p):Kind:=
 (decide (F.s≠0),if F.s=0∧F.r≠0 then none else
   if F.i≠0 then some true else if F.h≠0 then some false else none)
lemma DC (d:Fp p) (i:Kind):readKind (code1 d i)=i:=by
 rcases i with⟨(_|_),(_|(_|_))⟩<;>simp[readKind,code1]
lemma DD {F G:Code p} (E:Dp F G) (hj:F.j=0):readKind F=readKind G:=by
 have hs:=E.Dt hj
 have hi:=E.Dr hj
 have hr:(F.s=0∧F.r≠0)↔(G.s=0∧G.r≠0):=by
   by_cases h:F.s=0
   · simp[h,hs.mp h,E.Du hj h]
   · simp[h,mt hs.mpr h]
 unfold readKind
 simp only[hr]
 by_cases h:F.i=0
 · simp[h,hi.mp h,E.Ds hj h,hs]
 · simp[h,mt hi.mpr h,hs]
lemma DE {i j:DA} (E:Dp (oneRep p i) (oneRep p j)):i=j:=by
 have hi:=oneProps (p:=p) i
 have hj:=oneProps (p:=p) j
 have hd:=E.Dq hi.1 hi.2.1
 rw[hi.2.2.1,hj.2.2.1] at hd
 have ht:=DD E hi.1
 rw[oneRep,oneRep,DC,DC] at ht
 exact pe' (Eo hd) ht
end
end Coord.BT
namespace Coord.BT
open Tri Module
section
variable {p:ℕ} [hp:PP p]
abbrev DF (p:ℕ):=Bool⊕ Bool×Fin ((p+1)/2)
def code2 (d h s:Fp p):Code p:=⟨1,d,0,h,0,0,s⟩
def twoRep (p:ℕ) [PP p]:DF p→ Code p
 | .inl k=>code2 (flag p k) (flag p k) 1
 | .inr (k,i)=>code2 (halfVal p i) (halfVal p i-1) (flag p k)
lemma twoProps (i:DF p):Dp.double (twoRep p i)∧Bad (twoRep p i):=by
 rcases i with k|⟨k,i⟩
 · simp[Dp.double,Bad,twoRep,code2]
 · refine⟨⟨rfl,rfl,rfl,rfl⟩,.inl ?_⟩
   simp[twoRep,code2]
lemma DG [Be p] (h5:5≤ p) (i:DF p):
   (Mu.pack (model (twoRep p i))).Mv:=by
 apply sound h5 (twoProps _).2
 have hh (d h s:Fp p):(model (code2 d h s)).Good (cov 2):=by
   refine⟨cov 1,nz _,?_,?_,?_⟩
   · intro x hx;simp only[Dm] at hx;simp[mP,pow,code2,hx]
   · intro x y hx hy;simp only[Dm] at hx hy;simp[mK,com,det2,code2,hx,hy]
   · intro x w hx;simp only[Dm] at hx;simp[mA,act,code2,hx]
 rcases i with k|⟨k,i⟩<;>exact hh _ _ _
lemma DH (h5:5≤ p) {i j:DF p} (E:Dp (twoRep p i) (twoRep p j)):
   i=j:=by
 obtain⟨hh,hz⟩:=E.Dz (twoProps _).1 (twoProps _).1
 have hn:=E.k_ne
 rcases i with i|⟨r,i⟩<;>rcases j with j|⟨s,j⟩<;>simp only[twoRep,code2] at hh hz
 · have he:flag p j=E.k*flag p i:=hh.elim And.left And.left
   refine ca' Sum.inl (Eo (p:=p) ?_)
   rw[he,me0]
   simp only[hn,false_or]
 · rcases hh with⟨a,b⟩|⟨a,b⟩<;>exfalso<;>
     have:(1:Fp p)=0:=by linear_combination a-b
   all_goals exact on0 this
 · rcases hh with⟨a,b⟩|⟨a,b⟩
   · exact (hn (by linear_combination b-a)).elim
   · exact (hn (by linear_combination a-b)).elim
 · refine ca' Sum.inr (pe' (Eo hz) (ED h5 ?_))
   rcases hh with⟨a,b⟩|⟨a,b⟩
   · have hu:E.k=1:=by linear_combination b-a
     rw[hu,om1] at a
     exact .inl a.symm
   · have hu:E.k=-1:=by linear_combination a-b
     rw[hu] at a
     right
     linear_combination a
end
end Coord.BT
namespace Coord.BT
section
open Tri Module
variable {p:ℕ} [hp:PP p]
def lower (a b u c v w:Fp p):V p→ₗ[Fp p] V p where
 toFun x:=![a*x 0,b*x 1+c*x 0,u*x 2+v*x 1+w*x 0]
 map_add' x y:=by ext j;fin_cases j<;>simp<;>ring
 map_smul' t x:=by ext j;fin_cases j<;>simp<;>ring
lemma DI {a b u:Fp p} (ha:a≠0) (hb:b≠0) (hu:u≠0)
   (c v w:Fp p):Bijective (lower a b u c v w):=by
 apply (nbi _).mpr
 refine⟨?_,rfl⟩
 apply (injective_iff_map_eq_zero _).mpr
 intro x hx
 have h0:=cf' hx 0
 have h1:=cf' hx 1
 have h2:=cf' hx 2
 simp[lower,ha] at h0
 simp[lower,h0,hb] at h1
 simp[lower,h0,h1,hu] at h2
 ext i
 fin_cases i<;>simp[h0,h1,h2]
set_option maxHeartbeats 600000 in
lemma DJ {F G:Code p} (hj:F.j=0) (hh:G.j=0) (hg:G.g=0)
   (a b u c v w k:Fp p) (ha:a≠0) (hb:b≠0) (hu:u≠0) (hk:k≠0)
   (hd:G.d=a*b*F.d) (h1:k*F.g=G.h*c+G.i*w)
   (h2:k*F.h=G.h*b+G.i*v) (h3:k*F.i=G.i*u)
   (h4:k*F.r=(G.r*a+G.s*c)*u) (h5:k*F.s=G.s*b*u):
   Nonempty ((model F).Ring≃ₗ⁅ℤ⁆ (model G).Ring):=by
 let m:=(G.r*a+G.s*c)*v-G.s*b*w
 let f:=lower a b u c v w
 let g:=lower (a*b) (a*(a*b)) k 0 0 m
 let ht:WF.Ng (model F) (model G):=by
   refine { f:=f,g:=g,r:=0,power:=?_,action:=?_,comm:=?_ }
   · intro x
     rw[mP,mP]
     ext i
     fin_cases i<;>simp[f,g,lower,pow,hd,hg]
     · ring
     · linear_combination x 0*h1+x 1*h2+x 2*h3
   · intro x y
     rw[mA,mA]
     ext i
     fin_cases i<;>simp[act,f,g,lower,hj,hh]<;>ring
   · intro x y
     simp only[lzp,m0',a0',s0',mK]
     ext i
     fin_cases i<;>simp[com,det2,f,g,lower,m]
     · ring
     · linear_combination (x 0*y 2-x 2*y 0)*h4+(x 1*y 2-x 2*y 1)*h5
 exact⟨ht.iso (DI ha hb hu c v w)
   (DI (mn0 ha hb) (mn0 ha (mn0 ha hb)) hk 0 0 m)⟩
end
end Coord.BT
namespace Coord.BT
open Tri Module
variable {p:ℕ} [hp:PP p]
def DK (F:Code p):Prop:=
 F.j=0∧(F.i=0→ F.s*F.g=F.r*F.h)∧(F.s=0→ F.i=0→ F.h≠0)
lemma DL (z a:Fp p):
   ∃(i:Bool) (b:Fp p),b≠0∧flag p i=a*b*z:=by
 obtain⟨i,b,hb,hi⟩:=Ek (a*z)
 exact⟨i,b,hb,by rw[hi.symm];ring⟩
lemma DM (z b:Fp p):
   ∃(i:Bool) (a:Fp p),a≠0∧flag p i=a*b*z:=by
 obtain⟨i,a,ha,hi⟩:=DL z b
 exact⟨i,a,ha,by rw[hi];ring⟩
def DN (F:Code p):Prop:=
 ∃i:DA,Nonempty ((model F).Ring≃ₗ⁅ℤ⁆ (model (oneRep p i)).Ring)
lemma DO {F:Code p} (h:DK F) (hs:F.s=0) (hr:F.r=0):
   DN F:=by
 obtain⟨j,b,hb,hd⟩:=DL F.d 1
 by_cases hi:F.i=0
 · have hh:=h.2.2 hs hi
   let k:=b/F.h
   refine⟨(j,false,some false),DJ h.1 rfl rfl 1 b 1 (k*F.g) 0 0 k
     on0 hb on0 (div_ne_zero hb hh) hd ?_ ?_ ?_ ?_ ?_⟩<;>
     simp[oneRep,code1,hi,hs,hr,k,hh]
 · refine⟨(j,false,some true),DJ h.1 rfl rfl 1 b F.i 0 F.h F.g 1
     on0 hb hi on0 hd ?_ ?_ ?_ ?_ ?_⟩<;>
     simp[oneRep,code1,hs,hr]
lemma DP {F:Code p} (h:DK F) (hs:F.s=0) (hr:F.r≠0):
   DN F:=by
 have hi:F.i≠0:=by
   intro hi
   have ht:=h.2.1 hi
   rw[hs,zm0] at ht
   exact (mn0 hr (h.2.2 hs hi)) ht.symm
 let a:=F.r/F.i
 obtain⟨j,b,hb,hd⟩:=DL F.d a
 refine⟨(j,false,none),DJ h.1 rfl rfl a b F.i 0 F.h F.g 1
   (div_ne_zero hr hi) hb hi on0 hd ?_ ?_ ?_ ?_ ?_⟩<;>
   simp[oneRep,code1,hs,a,hi]
lemma DQ {F:Code p} (h:DK F) (hs:F.s≠0):DN F:=by
 by_cases hi:F.i=0
 · obtain⟨j,a,ha,hd⟩:=DM F.d 1
   have he:=h.2.1 hi
   by_cases hh:F.h=0
   · have hg:F.g=0:=(me0.mp (he.trans (by rw[hh,mu0]))).resolve_left hs
     refine⟨(j,true,none),DJ h.1 rfl rfl a 1 F.s (F.r/F.s) 0 0 1
       ha on0 hs on0 hd ?_ ?_ ?_ ?_ ?_⟩<;>
       simp[oneRep,code1,hi,hh,hg,hs]
   · let k:=F.h⁻¹
     refine⟨(j,true,some false),DJ h.1 rfl rfl a 1 (k*F.s) (k*F.g) 0 0 k
       ha on0 (mn0 (inz hh) hs) (inz hh) hd ?_ ?_ ?_ ?_ ?_⟩<;>
       simp[oneRep,code1,hi,k,hh]
     all_goals field_simp;linear_combination-he
 · let b:=F.s/F.i
   obtain⟨j,a,ha,hd⟩:=DM F.d b
   refine⟨(j,true,some true),DJ h.1 rfl rfl a b F.i (F.r/F.i) F.h F.g 1
     ha (div_ne_zero hs hi) hi on0 hd ?_ ?_ ?_ ?_ ?_⟩<;>
     simp[oneRep,code1,b,hi]
lemma DR {F:Code p} (h:DK F):DN F:=by
 by_cases hs:F.s=0
 · by_cases hr:F.r=0
   · exact DO h hs hr
   exact DP h hs hr
 exact DQ h hs
end Coord.BT
namespace Coord.BT
open Module Tri
variable {p:ℕ} [hp:PP p]
lemma DS (l:Dual (Fp p) (V p)) (v:V p):
   l v=v 0*l (a p)+v 1*l (b p)+v 2*l (c p):=by
 conv_lhs=>rw[split3 v,mA',mA',ms',ms',ms']
 rfl
lemma DT (d:Fp p) (l:Dual (Fp p) (V p)):
   (model (code2 d d 0)).Good l:=by
 let f:Dual (Fp p) (V p):=l (b p)•cov 0+l (c p)•cov 1
 have hf (x:V p):f x=l (b p)*x 0+l (c p)*x 1:=rfl
 have hP (x:V p) (hx:f x=0):l ((model (code2 d d 0)).P x)=0:=by
   rw[hf] at hx
   rw[DS,mP]
   simp[pow,code2]
   linear_combination d*hx
 have hK (x y:V p) (hx:det2 0 1 x y=0):l ((model (code2 d d 0)).K x y)=0:=by
   rw[DS,mK];simp[com,code2,hx]
 have hA (x w:V p) (hx:f x=0):l ((model (code2 d d 0)).A x w)=0:=by
   rw[hf] at hx
   rw[DS,mA]
   simp[act,code2]
   linear_combination w 0*hx
 by_cases h:f=0
 · refine⟨cov 0,nz _,fun x _=>hP x (by rw[h];rfl),?_,fun x w _=>hA x w (by rw[h];rfl)⟩
   intro x y hx hy
   apply hK
   simp only[Dm] at hx hy
   simp[det2,hx,hy]
 refine⟨f,h,hP,?_,hA⟩
 intro x y hx hy
 apply hK
 rw[hf] at hx hy
 unfold det2
 by_cases hb:l (b p)=0
 · have hc:l (c p)≠0:=fun he=>h (by simp[f,hb,he])
   apply mul_left_cancel₀ hc
   linear_combination x 0*hy-y 0*hx
 apply mul_left_cancel₀ hb
 linear_combination y 1*hx-x 1*hy
lemma DU [Be p] (F:Code p) (hs:Bf p (model F).Ring)
   (hd:(model F).Full):p^2≤ nC (lLayer p (model F).Ring 1):=by
 let D:=model F
 have hin (x:Vec p 2):D.inc ![0,x 0,x 1]∈lLayer p D.Ring 1:=by
   rw[lLayer,p1',←show lFr p D.Ring=linvis D.Ring p from rfl,D.Na hs hd]
   refine⟨⟨_,rfl⟩,fun z=>?_,?_⟩
   · rw[WF.WK,WF.bracket,WF.WI,WF.WJ,m0',
       lzp,m0',lzp]
     have he:D.A z.x ![0,x 0,x 1]=0:=by
       change act F z.x ![0,x 0,x 1]=0
       ext i;fin_cases i<;>simp[act]
     rw[he,a0',s0',m0']
   · rw[←mn',kill p,m0']
 rw[←vcard p 2]
 apply ncin (fun x=>(⟨_,hin x⟩:lLayer p D.Ring 1))
 intro x y h
 have he:(![0,x 0,x 1]:V p)=![0,y 0,y 1]:=D.inj (ca' Subtype.val h)
 ext i
 fin_cases i
 · exact cf' he 1
 · exact cf' he 2
end Coord.BT
namespace Coord.BT
open Module Tri
variable {p:ℕ} [hp:PP p] [bri:Be p]
include bri
lemma DV (h5:5≤ p) (d:Fp p):¬ (Mu.pack (model (code2 d d 0))).Mv:=by
 intro hv
 let D:=model (code2 d d 0)
 have hd:D.Full:=hv.1
 have hr:Bc p D.Ring:=hv.2.1
 have hc:D.Cuts:=hv.cuts
 obtain⟨n,w,E,u,hf,hg,he,ho,hs,hlt⟩:=WF.NQ h5 hr hc hd
 have hq:=(E.NB hs he).mpr (u.cuts hf hg (DT d))
 have hl:=(D.NB hr.small hd).mpr hc
 have hh:=npw hp.out.pos (NI h5 hr.small hl hs hq ho hlt)
 rw[←NE hr.small,←NE hs] at hh
 have h2:=(DU _ hr.small hd).trans hh
 have hw:nC (Vec p w)≤ p^2:=by
   obtain⟨k,hk,hk'⟩:=ho
   have hk'':=hk'.trans_le (npw hp.out.pos hk)
   rw[E.card,←ncr (Equiv.ofBijective u.f hf),vcard p 3,
     show p^5=p^3*p^2 by rw[←pad]] at hk''
   exact Nat.le_of_mul_le_mul_left hk'' (by have:=hp.out.pos;positivity)
 have hi:lLayer p E.Ring 1≤ lFr p E.Ring:=by rw[lLayer,p1'];exact inf_le_left
 have heq:lFr p E.Ring≤ lLayer p E.Ring 1:=by
   let i:lLayer p E.Ring 1→ lFr p E.Ring:=fun z=>⟨z.val,hi z.property⟩
   have ht:Bijective i:=by
     apply (nbi i).mpr
     refine⟨fun x y h=>se' (ca' (fun z:lFr p E.Ring=>z.val) h),lanti (cadd hi) ?_⟩
     rw[WF.NR hs he]
     exact hw.trans h2
   intro z hz
   obtain⟨x,hx⟩:=ht.2 ⟨z,hz⟩
   exact (show x.val=z from ca' Subtype.val hx)▸x.property
 have hz (v:Vec p n) (w:Vec p w):E.A v w=0:=by
   have hm:E.inc w∈lsoc p E.Ring:=
     (heq (show E.inc w∈lFr p E.Ring by rw[E.Na hs he];exact⟨w,rfl⟩)).2
   apply E.inj
   rw[←E.WN,←lie_skew,hm.1,ngz,m0']
 have hu (v:V p):u.g (D.A v (a p))=0:=by rw[u.action,hz]
 have hb:u.g (b p)=0:=by rw[←axis1 (code2 d d 0)];exact hu _
 have hc':u.g (c p)=0:=by
   have he':D.A (b p) (a p)=c p:=by
     change act (code2 d d 0) (b p) (a p)=c p
     simp[act,b,a,c,code2]
   rw[←he'];exact hu _
 have ht:Surjective (fun t:Fp p=>t•u.g (a p)):=by
   intro z
   obtain⟨v,rfl⟩:=hg z
   refine⟨v 0,?_⟩
   conv_rhs=>rw[split3 v,mA',mA',ms',ms',ms',hb,hc']
   simp
 have hsmall:=ncs _ ht
 rw[ncz] at hsmall
 have hbig:=h2.trans (cadd hi)
 rw[WF.NR hs he] at hbig
 exact (show p< p^2 from by simpa using npt hp.out.one_lt (show 1<2 by decide)).not_ge
   (hbig.trans hsmall)
end Coord.BT
namespace Coord.BT
open Module Tri
section
variable {p:ℕ} [hp:PP p]
lemma DW {d h s k u t:Fp p} (hk:k≠0) (hu:u≠0) (ht:k*s=u*t):
   Nonempty ((model (code2 d h s)).Ring≃ₗ⁅ℤ⁆ (model (code2 (k*d) (k*h) t)).Ring):=by
 let f:=lower k 1 u 0 0 0
 let g:=lower k (k*k) k 0 0 0
 let l:WF.Ng (model (code2 d h s)) (model (code2 (k*d) (k*h) t)):=by
   refine { f:=f,g:=g,r:=0,power:=?_,action:=?_,comm:=?_ }
   · intro x
     ext i;fin_cases i<;>simp[mP,pow,lower,code2,f,g]<;>ring
   · intro x w
     ext i;fin_cases i<;>simp[mA,act,lower,code2,f,g]<;>ring
   · intro x y
     simp only[lzp,m0',a0',s0',mK]
     ext i
     fin_cases i<;>simp[com,det2,f,g,lower,code2]
     · ring
     · linear_combination (x 1*y 2-x 2*y 1)*ht
 exact⟨l.iso (DI hk on0 hu 0 0 0)
   (DI hk (mn0 hk hk) hk 0 0 0)⟩
def flipV (p:ℕ) [PP p]:V p→ₗ[Fp p] V p where
 toFun x:=![x 1,x 0,x 2]
 map_add' x y:=by ext i;fin_cases i<;>simp
 map_smul' t x:=by ext i;fin_cases i<;>simp
def flipW (p:ℕ) [PP p]:V p→ₗ[Fp p] V p where
 toFun x:=![-x 0,-x 2,-x 1]
 map_add' x y:=by ext i;fin_cases i<;>simp[acm]
 map_smul' t x:=by ext i;fin_cases i<;>simp
def adjust (l:Dual (Fp p) (V p)):V p→ₗ[Fp p] V p where
 toFun x:=![l x,0,0]
 map_add' x y:=by ext i;fin_cases i<;>simp
 map_smul' t x:=by ext i;fin_cases i<;>simp
lemma DX (d h s:Fp p):
   Nonempty ((model (code2 d h s)).Ring≃ₗ⁅ℤ⁆ (model (code2 (-h) (-d) s)).Ring):=by
 let l:WF.Ng (model (code2 d h s)) (model (code2 (-h) (-d) s)):=by
   refine { f:=flipV p,g:=flipW p,r:=adjust ((-s)•cov 2),power:=?_,action:=?_,comm:=?_ }
   · intro x
     ext i;fin_cases i<;>simp[mP,pow,code2,flipV,flipW]
   · intro x w
     ext i;fin_cases i<;>simp[mA,act,code2,flipV,flipW]
   · intro x y
     ext i
     fin_cases i<;>simp[mK,mA,act,com,det2,code2,adjust,flipV,flipW]<;>ring
 have hv:Function.Involutive (flipV p):=by
   intro x;ext i;fin_cases i<;>simp[flipV]
 have hw:Function.Involutive (flipW p):=by
   intro x;ext i;fin_cases i<;>simp[flipW]
 exact⟨l.iso hv.bijective hw.bijective⟩
end
end Coord.BT
namespace Coord.BT
open Module Tri
variable {p:ℕ} [hp:PP p]
def DY (d h s:Fp p):Prop:=
 ∃i:DF p,Nonempty ((model (code2 d h s)).Ring≃ₗ⁅ℤ⁆ (model (twoRep p i)).Ring)
lemma DZ (h5:5≤ p) (d s:Fp p):DY d (d-1) s:=by
 obtain⟨i,ht⟩:=EC h5 d
 obtain⟨j,u,hu,hj⟩:=FU s
 have H:=DW (d:=d) (h:=d-1) (k:=1) (s:=s) (t:=flag p j) on0 hu ((om1 _).trans hj)
 rw[om1,om1] at H
 obtain⟨e⟩:=H
 refine⟨.inr (j,i),?_⟩
 rw[twoRep]
 rcases ht with ht|ht
 · rw[ht];exact⟨e⟩
 · obtain⟨f⟩:=DX d (d-1) (flag p j)
   rw[ht,show 1-d-1=-d by ring,show 1-d=-(d-1) by ring]
   exact⟨e.trans f⟩
lemma Ra (h5:5≤ p) {d h s:Fp p} (ht:d=h→ s≠0):
   DY d h s:=by
 by_cases hd:d=h
 · subst h
   obtain⟨i,k,hk,he⟩:=Ek d
   refine⟨.inl i,?_⟩
   rw[twoRep,←he]
   exact DW hk (mn0 hk (ht rfl)) (mo1 _).symm
 · let k:=(d-h)⁻¹
   have hne:d-h≠0:=sub_ne_zero.mpr hd
   have hk:k≠0:=inz hne
   have he:k*h=k*d-1:=by unfold k;field_simp;ring
   obtain⟨i,⟨e⟩⟩:=DZ h5 (k*d) (k*s)
   obtain⟨f⟩:=DW (d:=d) (h:=h) hk on0 (om1 (k*s)).symm
   rw[he] at f
   exact⟨i,⟨f.trans e⟩⟩
lemma Rb [Be p] (h5:5≤ p) {d h s:Fp p}
   (hr:(Mu.pack (model (code2 d h s))).Mv):DY d h s:=
 Ra h5 (by rintro rfl rfl;exact DV h5 _ hr)
end Coord.BT
namespace Coord.BT
section
open Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 {D:WF p (V p) W}
def rows (f g h:Dual (Fp p) W):W→ₗ[Fp p] V p where
 toFun x:=![f x,g x,h x]
 map_add' x y:=by ext i;fin_cases i<;>simp
 map_smul' s x:=by ext i;fin_cases i<;>simp
lemma Rc {f g h:Dual (Fp p) W} (hi:Bijective ((f.prod g).prod h)):
   Bijective (rows f g h):=by
 constructor
 · intro x y he
   exact hi.1 (pe' (pe' (cf' he 0) (cf' he 1)) (cf' he 2))
 · intro y
   obtain⟨x,hx⟩:=hi.2 ((y 0,y 1),y 2)
   obtain⟨hfg,hh⟩:=Prod.mk.inj (show ((f x,g x),h x)=_ from hx)
   obtain⟨hf,hg⟩:=Prod.mk.inj hfg
   exact⟨x,by ext i;fin_cases i<;>simp[rows,hf,hg,hh]⟩
lemma Rd {f g:Dual (Fp p) (V p)} {x y:V p}
   (hx:f x=1) (hy:f y=0) (hg:g y=1):
   ∃e:V p≃ₗ[Fp p] V p,(∀v,e v 0=f v)∧(∀v,e v 1=g v):=by
 have hf:f≠0:=fun h=>by simp[h] at hx
 have hs:=Da (lsur.mpr hf) hy (hg.trans_ne on0)
 obtain⟨z,hz,hn⟩:∃z,(f.prod g) z=0∧z≠0:=by
   by_contra! hh
   have hi:=(injective_iff_map_eq_zero (f.prod g)).mpr hh
   have he:=(leb _ ⟨hi,hs⟩).finrank_eq
   simp[V,Vec,Module.finrank_prod] at he
 obtain⟨h,hh,_⟩:=Nu (p:=p) (T:=⊥) (x:=z) hn
 have hu:=Da hs hz hh
 have hi:=Db hu (by simp[V,Vec,Module.finrank_prod])
 exact⟨leb (rows f g h) (Rc ⟨hi,hu⟩),fun _=>rfl,fun _=>rfl⟩
structure Re (D:WF p (V p) W) extends WF.Di D where
 e:V p≃ₗ[Fp p] V p
 j:Fp p
 k:Fp p
 hk:k≠0
 first:∀v,e v 0=f v
 second:∀v,g v=j*e v 1
 area:∀v w,k*m (D.K v w)=det2 0 1 (e v) (e w)
lemma Rf (T:WF.Di D) (hd:D.Full) (hn:¬ D.EU):
   ∃C:Re D,C.j=0∨C.j=1:=by
 rcases T.split hn with hg|⟨y,hy,hg⟩
 · obtain⟨y,hy,ht⟩:=T.Dk hd
   obtain⟨e,he,he'⟩:=Rd T.hx hy ht
   refine⟨⟨T,e,0,1,on0,he,fun v=>by simp[hg],?_⟩,Or.inl rfl⟩
   intro v w
   rw[om1,T.wedge,det2,he,he,he',he',mc' (T.f w)]
 · have ht:=T.t_ne hd hy hg
   obtain⟨e,he,he'⟩:=Rd T.hx hy hg
   refine⟨⟨T,e,1,(T.t y)⁻¹,inz ht,he,fun v=>by rw[om1,he'],?_⟩,Or.inr rfl⟩
   intro v w
   rw[T.Dl hy hg,inv_mul_cancel_left₀ ht,det2,he,he,he',he',mc' (T.f w)]
end
end Coord.BT
namespace Coord.BT.Re
section
open Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 {D:WF p (V p) W} (T:Re D)
def X:=T.e.symm (a p)
def Y:=T.e.symm (b p)
def Z:=T.e.symm (c p)
@[simp] lemma eX:T.e T.X=a p:=T.e.apply_symm_apply _
@[simp] lemma eY:T.e T.Y=b p:=T.e.apply_symm_apply _
@[simp] lemma eZ:T.e T.Z=c p:=T.e.apply_symm_apply _
lemma fx:T.f T.X=1:=by rw[←T.first,T.eX];rfl
lemma fy:T.f T.Y=0:=by rw[←T.first,T.eY];rfl
lemma fz:T.f T.Z=0:=by rw[←T.first,T.eZ];rfl
lemma vec (v:V p):v=T.e v 0•T.X+T.e v 1•T.Y+T.e v 2•T.Z:=by
 apply T.e.injective
 rw[mA',mA',ms',ms',ms',T.eX,T.eY,T.eZ]
 exact split3 _
lemma linear (l:Dual (Fp p) (V p)) (v:V p):
   l v=l T.X*T.e v 0+l T.Y*T.e v 1+l T.Z*T.e v 2:=by
 conv_lhs=>rw[T.vec v,mA',mA',ms',ms',ms']
 simp only[sm']
 ring
lemma alt (B:Orbits.B3 p) (h:∀v,B v v=0) (v w:V p):
   B v w=B T.X T.Y*det2 0 1 (T.e v) (T.e w)+
     B T.X T.Z*det2 0 2 (T.e v) (T.e w)+B T.Y T.Z*det2 1 2 (T.e v) (T.e w):=by
 obtain⟨x,rfl⟩:=ML B h
 conv_lhs=>rw[T.vec v,T.vec w]
 have hsk (u v:V p):cross x v u=-cross x u v:=by simp[vol];ring
 simp only[mA',ms',lap,lsp,sm',h,
   hsk T.X T.Y,hsk T.X T.Z,hsk T.Y T.Z,det2]
 ring
def tweak:Dual (Fp p) (V p):=T.k•T.l.comp (D.K T.X)
def P:Dual (Fp p) (V p):=T.k•T.n.comp D.P
def B:Orbits.B3 p:=bi (fun v w=>
   T.k*T.n (D.K v w)-(T.g v*T.tweak w-T.g w*T.tweak v))
 (by intro x y z;rw[mA' D.K,lap,mA',mA',mA'];ring)
 (by intro x y z;rw[mA',mA',mA',mA'];ring)
lemma Rg (v w:V p):T.B v w=
   T.k*T.n (D.K v w)-(T.g v*T.tweak w-T.g w*T.tweak v):=rfl
def raw:Code p:=⟨T.j,T.k*T.l (D.P T.X),T.P T.X,T.P T.Y,T.P T.Z,T.B T.X T.Z,T.B T.Y T.Z⟩
def weight:W→ₗ[Fp p] V p:=
 (lower T.k T.k T.k 0 0 (-(T.B T.X T.Y)*T.k)).comp (rows T.m T.l T.n)
lemma Rh (w:W):T.weight w=
   ![T.k*T.m w,T.k*T.l w,T.k*T.n w-T.B T.X T.Y*(T.k*T.m w)]:=by
 ext i;fin_cases i<;>simp[weight,lower,rows]<;>ring
lemma Ri:Bijective T.weight:=
 (DI T.hk T.hk T.hk _ _ _).comp (Rc T.bij)
end
end Coord.BT.Re
namespace Coord.BT.Re
section
open Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 {D:WF p (V p) W} (T:Re D)
lemma wP (x:V p):T.weight (D.P x)=pow T.raw (T.e x):=by
 rw[T.Rh,T.toDi.mP]
 have ht:=T.linear T.P x
 change T.k*T.n (D.P x)=_ at ht
 have hl:=T.on_l.power T.fx x
 rw[←T.first] at hl
 ext i
 fin_cases i<;>simp[pow,raw,hl,ht]<;>ring
lemma wA (x:V p) (w:W):T.weight (D.A x w)=act T.raw (T.e x) (T.weight w):=by
 rw[T.Rh,T.Rh,T.st x,T.rise x,T.rise' x,T.second,←T.first]
 ext i
 fin_cases i<;>simp[act,raw]<;>ring
lemma wK (v w:V p):T.weight (D.K v w)=
   com T.raw (T.e v) (T.e w)+act T.raw (T.e v) (adjust T.tweak w)-
     act T.raw (T.e w) (adjust T.tweak v):=by
 have hl:T.k*T.l (D.K v w)=T.e v 0*T.tweak w-T.e w 0*T.tweak v:=by
   rw[T.on_l.wedge T.fx,←T.first,←T.first]
   simp[tweak];ring
 have ht:T.k*T.n (D.K v w)-T.B T.X T.Y*det2 0 1 (T.e v) (T.e w)=
     (T.raw.r*det2 0 2 (T.e v) (T.e w)+T.raw.s*det2 1 2 (T.e v) (T.e w)+
     T.raw.j*T.e v 1*T.tweak w)-T.raw.j*T.e w 1*T.tweak v:=by
   have he:=T.alt T.B (fun x=>by simp[Rg,D.alt]) v w
   rw[T.Rg v w,T.second v,T.second w] at he
   unfold raw
   linear_combination he
 rw[T.Rh,T.area,hl,ht]
 ext i;fin_cases i<;>simp[act,com,adjust]
def hom:WF.Ng D (model T.raw) where
 f:=T.e.toLinearMap
 g:=T.weight
 r:=adjust T.tweak
 power:=T.wP
 action:=T.wA
 comm:=T.wK
def iso:D.Ring≃ₗ⁅ℤ⁆ (model T.raw).Ring:=T.hom.iso T.e.bijective T.Ri
lemma full (hd:D.Full):(model T.raw).Full:=
 T.hom.full hd T.Ri.2
lemma valid [Be p] (hd:D.Full) (hr:Bc p D.Ring) (hl:ldeg p D.Ring< p^3):
   (Mu.pack (model T.raw)).Mv:=by
 have h:=NP hr T.iso
 exact⟨T.full hd,h,(BA hr.small h.small T.iso).symm.trans_lt hl⟩
lemma Rj (h:T.j=1):T.raw=code2 T.raw.d T.raw.h T.raw.s:=by
 have hg (v:V p):T.g v=T.e v 1:=by rw[T.second,h,om1]
 have hn:T.g≠0:=fun he=>by have:=hg T.Y;simp[he,b] at this
 have ha:=T.toDi.on_n hn
 have hx:T.g T.X=0:=by rw[hg,T.eX];rfl
 have hz:T.g T.Z=0:=by rw[hg,T.eZ];rfl
 have hp (v:V p) (hv:T.g v=0):T.P v=0:=by simp[P,ha.1 v hv]
 have hb:T.B T.X T.Z=0:=by simp[Rg,ha.2.1 T.X T.Z hx hz,hx,hz]
 simp[raw,h,hp T.X hx,hp T.Z hz,hb,code2]
end
end Coord.BT.Re
namespace Coord.BT
open Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 {D:WF p (V p) W}
lemma Rk {F:Code p} (h:F.j=0) (hs:F.s=0) (hi:F.i=0) (hh:F.h=0):
   (model F).EU:=by
 refine⟨cov 0,nz _,?_,?_,?_⟩
 · intro x hx
   rw[Dm] at hx
   ext k;fin_cases k<;>simp[mP,pow,hi,hh,hx]
 · intro x y hx hy
   rw[Dm] at hx hy
   ext k;fin_cases k<;>simp[mK,com,det2,hx,hy,hs]
 · intro x w hx
   rw[Dm] at hx
   ext k;fin_cases k<;>simp[mA,act,h,hx]
lemma Rl {l:Dual (Fp p) W} (h:D.Good l) (x y z:V p):
   l (D.K y z)*l (D.P x)-l (D.K x z)*l (D.P y)+l (D.K x y)*l (D.P z)=0:=by
 obtain⟨f,hf,h⟩:=h
 obtain⟨u,hu⟩:=lsur.mpr hf 1
 rw[h.wedge hu y z,h.wedge hu x z,h.wedge hu x y,h.power hu x,h.power hu y,h.power hu z]
 ring
lemma Re.Rm [Be p] (T:Re D) (h5:5≤ p) (h:T.j=0)
   (hv:(Mu.pack (model T.raw)).Mv):DK T.raw:=by
 refine⟨h,?_,fun hs hi hh=>WF.EV h5 hv.2.1 hv.1 hv.cuts (Rk h hs hi hh)⟩
 have hz (v:V p):T.g v=0:=by rw[T.second,h,zm0]
 intro hi
 change T.k*T.n (D.P T.Z)=0 at hi
 have hn:=(me0.mp hi).resolve_left T.hk
 have he:=Rl T.good_n T.X T.Y T.Z
 rw[hn,mu0,a0'] at he
 simp only[Re.raw,Re.Rg,hz,zm0,ss',s0',
   Re.P,lsp,lcp,sm']
 linear_combination T.k^2*he
end Coord.BT
namespace Coord.BT
section
open Module Tri
variable {p:ℕ} [hp:PP p] [bri:Be p]
abbrev Idx (p:ℕ):=DA⊕ DF p
def rep (p:ℕ) [PP p]:Idx p→ Code p:=Sum.elim (oneRep p) (twoRep p)
def group3 (p:ℕ) [PP p] (i:Idx p):=Mu.pack (model (rep p i))
include bri in
lemma Rn (h5:5≤ p) (i:Idx p):(group3 p i).Mv:=by
 rcases i with i|i
 · exact DB h5 i
 · exact DG h5 i
omit bri in
lemma separate {i:DA} {j:DF p} (E:Dp (oneRep p i) (twoRep p j)):False:=
 on0 (((twoProps j).1.1).symm.trans (E.passive (oneProps i).1))
include bri
lemma Ro (h5:5≤ p) (i j:Idx p) (he:(group3 p i).Same (group3 p j)):i=j:=by
 obtain⟨e⟩:=he
 have hi:=(Rn h5 i).1
 have hj:=(Rn h5 j).1
 obtain⟨u,hf,hg⟩:=WF.Nr hi hj e
 have hu:Dp (rep p i) (rep p j):=⟨u,hf,hg⟩
 cases i with
 | inl i=>
   cases j with
   | inl j=>exact ca' Sum.inl (DE (i:=i) (j:=j) hu)
   | inr j=>exact (separate (i:=i) (j:=j) hu).elim
 | inr i=>
   cases j with
   | inl j=>
     obtain⟨v,h1,h2⟩:=WF.Nr hj hi e.symm
     exact (separate (i:=j) (j:=i) ⟨v,h1,h2⟩).elim
   | inr j=>exact ca' Sum.inr (DH h5 (i:=i) (j:=j) hu)
lemma cover {W:Type} [AddCommGroup W] [Module (Fp p) W] [Finite W]
   (h5:5≤ p) {D:WF p (V p) W} (hv:(Mu.pack D).Mv) (ha:D.A≠0):
   ∃i:Idx p,Nonempty ((model (rep p i)).Ring≃ₗ⁅ℤ⁆ D.Ring):=by
 have hh:=Mu.My hv
 change 3+finrank (Fp p) W=6 at hh
 have hn:¬D.EU:=WF.EV h5 hv.2.1 hv.1 hv.cuts
 obtain⟨T⟩:=WF.Dj (D:=D) hv.cuts hn ha (show finrank (Fp p) W=3 by omega)
 obtain⟨C,hC⟩:=Rf T hv.1 hn
 have hc:=C.valid hv.1 hv.2.1 hv.2.2
 rcases hC with hC|hC
 · obtain⟨i,⟨e⟩⟩:=DR (C.Rm h5 hC hc)
   exact⟨.inl i,⟨(C.iso.trans e).symm⟩⟩
 · generalize he:C.raw=F at hc
   have hi:F=code2 F.d F.h F.s:=by rw[←he];exact C.Rj hC
   obtain⟨d,t,s,hf⟩:∃d t s,F=code2 d t s:=⟨_,_,_,hi⟩
   have hE:Nonempty (D.Ring≃ₗ⁅ℤ⁆ (model F).Ring):=by rw[←he];exact⟨C.iso⟩
   rw[hf] at hc hE
   obtain⟨e⟩:=hE
   obtain⟨i,⟨f⟩⟩:=Rb h5 hc
   exact⟨.inr i,⟨(e.trans f).symm⟩⟩
lemma count3 (h5:5≤ p):
   MB (fun B:Mu p=>B.d=3∧B.data.A≠0) (p+15):=by
 have hodd:=hp.out.eq_two_or_odd.resolve_left (show p≠2 by omega)
 refine⟨Idx p,inferInstance,group3 p,?_,fun i=>⟨Rn h5 i,rfl,moving _⟩,Ro h5,?_⟩
 · have hi:nC DA=12:=by rw[ncf];decide
   have hb:nC Bool=2:=by simp
   unfold Idx DF
   rw[Nat.card_sum,hi,Nat.card_sum,ncp,hb,Nat.card_fin]
   omega
 · rintro⟨d,W,D⟩ hv ⟨hd,ha⟩
   change d=3 at hd
   subst d
   exact cover h5 (D:=D) hv ha
end
end Coord.BT
namespace Orbits.Tern
open Matrix
variable {p:ℕ} [PP p]
abbrev M3 (p:ℕ):=Matrix (Fin 3) (Fin 3) (Fp p)
def G (g h k κ:Fp p):M3 p:=!![0,1+g,h;1-g,0,k;-h,-k,κ]
def F (M:M3 p):B3 p:=Matrix.toLinearMap₂' (Fp p) M
def R (M N:M3 p):Prop:=
 ∃(c:Fp p) (P:M3 p),c≠0∧IsUnit P.det∧Pᵀ*N*P=c•M
lemma R.refl (M:M3 p):R M M:=
 ⟨1,1,on0,by simp,by simp⟩
lemma R.trans {M N K:M3 p} (h1:R M N) (h2:R N K):R M K:=by
 obtain⟨c,P,hc,hP,e1⟩:=h1
 obtain⟨d,Q,hd,hQ,e2⟩:=h2
 refine⟨d*c,Q*P,mn0 hd hc,?_,?_⟩
 · rw[det_mul];exact hQ.mul hP
 · rw[transpose_mul]
   calc Pᵀ*Qᵀ*K*(Q*P)=Pᵀ*(Qᵀ*K*Q)*P:=by simp only[Matrix.mul_assoc]
   _=Pᵀ*(d•N)*P:=by rw[e2]
   _=d•(Pᵀ*N*P):=by rw[Matrix.mul_smul,Matrix.smul_mul]
   _=(d*c)•M:=by rw[e1,ssm]
lemma Rp {M N:M3 p} (h:R M N):congruent p (F M) (F N):=by
 obtain⟨c,P,hc,hP,e⟩:=h
 let inst:=Matrix.invertibleOfIsUnitDet P hP
 refine⟨c,hc,P.toLinearEquiv' inst,fun x y=>?_⟩
 have h1:=ca' (fun B:B3 p=>B x y) (Matrix.toLinearMap₂'_comp N P P)
 simp only[LinearMap.compl₁₂_apply] at h1
 have h2:(P.toLinearEquiv' inst) x=Matrix.toLin' P x:=rfl
 have h3:(P.toLinearEquiv' inst) y=Matrix.toLin' P y:=rfl
 rw[h2,h3]
 unfold F
 rw[h1,e,ms']
 rfl
lemma Rq:Injective (F:M3 p→ B3 p):=
 (Matrix.toLinearMap₂' (Fp p)).injective
lemma Rr {M N:M3 p} (h:congruent p (F M) (F N)):R M N:=by
 obtain⟨c,hc,e,he⟩:=h
 refine⟨c,LinearMap.toMatrix' e.toLinearMap,hc,?_,?_⟩
 · rw[LinearMap.det_toMatrix'];exact e.isUnit_det'
 · apply Rq
   unfold F
   rw[←Matrix.toLinearMap₂'_comp,Matrix.toLin'_toMatrix',ms']
   refine lex' fun x=>lex' fun y=>?_
   simp only[LinearMap.compl₁₂_apply,LinearEquiv.coe_coe,lsp,sm']
   exact he x y
lemma Rs {B C:B3 p} (h:congruent p B C):congruent p C B:=by
 obtain⟨c,hc,e,he⟩:=h
 refine⟨c⁻¹,inz hc,e.symm,fun x y=>?_⟩
 have:=he (e.symm x) (e.symm y)
 simp only[LinearEquiv.apply_symm_apply] at this
 rw[this,←ma',inv_mul_cancel₀ hc,om1]
lemma Rt {M N:M3 p} {c:Fp p} {P:M3 p} (e:Pᵀ*N*P=c•M):
   Pᵀ*(N+Nᵀ)*P=c•(M+Mᵀ):=by
 have e2:=ca' transpose e
 simp only[transpose_mul,transpose_transpose,transpose_smul,←Matrix.mul_assoc] at e2
 rw[Matrix.mul_add,Matrix.add_mul,e,e2,sa']
lemma Ru {M N:M3 p} (h:R M N):
   ∃d:Fp p,d≠0∧M.det=d*N.det∧(M+Mᵀ).det=d*(N+Nᵀ).det:=by
 obtain⟨c,P,hc,hP,e⟩:=h
 have h1:=ca' det e
 have h2:=ca' det (Rt e)
 simp only[det_mul,det_smul,det_transpose,Fintype.card_fin] at h1 h2
 have hd:P.det≠0:=hP.ne_zero
 refine⟨P.det^2/c^3,div_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 3 hc),?_,?_⟩
 · field_simp;linear_combination-h1
 · field_simp;linear_combination-h2
lemma Rv {M N:M3 p} (h:R M N) (ρ:Fp p)
   (hN:adjugate N=ρ•adjugate (N+Nᵀ)):adjugate M=ρ•adjugate (M+Mᵀ):=by
 obtain⟨c,P,hc,hP,e⟩:=h
 have h1:=ca' adjugate e
 have h2:=ca' adjugate (Rt e)
 rw[adjugate_mul_distrib,adjugate_mul_distrib,adjugate_smul] at h1 h2
 have:c^(Fintype.card (Fin 3)-1)•adjugate M=
     c^(Fintype.card (Fin 3)-1)•(ρ•adjugate (M+Mᵀ)):=by
   rw[←h1,sc',←h2,hN,Matrix.smul_mul,Matrix.mul_smul]
 exact smul_right_injective _ (pow_ne_zero _ hc) this
lemma Rw {M N:M3 p} (h:R M N) (hN:Nᵀ=N):Mᵀ=M:=by
 obtain⟨c,P,hc,hP,e⟩:=h
 have e2:=ca' transpose e
 simp only[transpose_mul,transpose_transpose,transpose_smul,hN,←Matrix.mul_assoc] at e2
 rw[e] at e2
 exact (smul_right_injective _ hc e2).symm
lemma Rx (g h k κ:Fp p):R (G (-g) (-k) (-h) κ) (G g h k κ):=by
 refine⟨1,!![0,1,0;1,0,0;0,0,-1],on0,?_,?_⟩
 · simp[det_fin_three]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>ring
lemma Ry (h2:(2:Fp p)≠0) (g h k t:Fp p):
   R (G (g+t*h) h (k+t*g+t^2*h/2) 1) (G g h k 1):=by
 refine⟨1,!![1,-t^2/2,-t;0,1,0;0,t,1],on0,?_,?_⟩
 · simp[det_fin_three]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>field_simp<;>ring
lemma Rz (g h k l:Fp p) (hl:l≠0):
   R (G g (l*h) (k/l) 1) (G g h k 1):=by
 refine⟨1,!![l,0,0;0,1/l,0;0,0,1],on0,?_,?_⟩
 · simp[det_fin_three,hl]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>field_simp<;>ring
lemma RA (g h k κ:Fp p) (hκ:κ≠0):
   R (G g h (k/κ) 1) (G g h k κ):=by
 refine⟨κ,!![κ,0,0;0,1,0;0,0,1],hκ,?_,?_⟩
 · simp[det_fin_three,hκ]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>field_simp<;>ring
lemma RB (g h k t:Fp p):R (G (g+t*h) h k 0) (G g h k 0):=by
 refine⟨1,!![1,0,0;0,1,0;0,t,1],on0,?_,?_⟩
 · simp[det_fin_three]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>ring
lemma RC (h:Fp p) (hh:h≠0):R (G 0 1 0 0) (G 0 h 0 0):=by
 refine⟨1,!![1,0,0;0,1,0;0,0,1/h],on0,?_,?_⟩
 · simp[det_fin_three,hh]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>field_simp
lemma RD (h k:Fp p) (hh:h≠0) (hk:k≠0):R (G 0 1 1 0) (G 0 h k 0):=by
 refine⟨h*k,!![k,0,0;0,h,0;0,0,1],mn0 hh hk,?_,?_⟩
 · simp[det_fin_three,hh,hk]
 · ext i j;fin_cases i<;>fin_cases j<;>
     simp[G,Matrix.mul_apply,Fin.sum_univ_three]<;>ring
end Orbits.Tern
namespace Orbits.Tern
open Matrix
variable {p:ℕ} [PP p]
lemma RE (h5:5≤ p):(2:Fp p)≠0:=by
 intro h
 have:((2:ℕ):Fp p)=0:=by exact_mod_cast h
 rw[ZMod.natCast_eq_zero_iff] at this
 have:=Nat.le_of_dvd (by norm_num) this
 omega
lemma RF (C:B3 p) (h2:(2:Fp p)≠0) (hC:admissible p C):
   ∃u v:V3 p,C u u=0∧C v v=0∧C u v+C v u≠0:=by
 by_contra hne
 push_neg at hne
 obtain⟨hspan,x,hx⟩:=hC
 have k1:∀u,C u u=0→∀y,C u y+C y u=0:=by
   intro u hu y
   have hle:spn (Fp p) {x:V3 p | C x x=0}≤ lk (C u+C.flip u):=by
     rw[ssl]
     intro v hv
     simp only[SetLike.mem_coe,lmk,lap,LinearMap.BilinForm.flip_apply]
     exact hne u v hu hv
   rw[hspan] at hle
   have:=hle (Submodule.mem_top (x:=y))
   simpa only[lmk,lap,LinearMap.BilinForm.flip_apply] using this
 have hle:spn (Fp p) {x:V3 p | C x x=0}≤
     lk (C.flip x+C x):=by
   rw[ssl]
   intro v hv
   simp only[SetLike.mem_coe,lmk,lap,LinearMap.BilinForm.flip_apply]
   exact k1 v hv x
 rw[hspan] at hle
 have:=hle (Submodule.mem_top (x:=x))
 simp only[lmk,lap,LinearMap.BilinForm.flip_apply] at this
 apply hx
 have:(2:Fp p)*C x x=0:=by linear_combination this
 exact (me0.mp this).resolve_left h2
lemma RG (C:B3 p) (u v:V3 p):
   ∃w:V3 p,w≠0∧C u w+C w u=0∧C v w+C w v=0:=by
 let f:V3 p→ₗ[Fp p] Fp p×Fp p:=
   LinearMap.prod (C u+C.flip u) (C v+C.flip v)
 have hk:lk f≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by simp)
 obtain⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).mp hk
 rw[lmk] at hw
 have e1:=ca' Prod.fst hw
 have e2:=ca' Prod.snd hw
 simp[f] at e1 e2
 exact⟨w,hw0,e1,e2⟩
lemma gram (C:B3 p) (Q:M3 p) (i j:Fin 3):
   (Q*LinearMap.toMatrix₂' (Fp p) C*Qᵀ) i j=C (Q i) (Q j):=by
 have e:=LinearMap.toMatrix₂'_compl₁₂ C (Matrix.toLin' Qᵀ) (Matrix.toLin' Qᵀ)
 rw[LinearMap.toMatrix'_toLin',transpose_transpose] at e
 rw[←e,LinearMap.toMatrix₂'_apply,LinearMap.compl₁₂_apply,Matrix.toLin'_apply,
   Matrix.toLin'_apply]
 have hc:∀i,Qᵀ*ᵥ Pi.single i 1=Q i:=fun i=>by
   funext k
   first
   | simp[mulVec_single_one]
   | simp[mulVec,dotProduct,Pi.single_apply]
 rw[hc,hc]
lemma step0 (C:B3 p) (h2:(2:Fp p)≠0) (hC:admissible p C):
   ∃g h k κ:Fp p,R (G g h k κ) (LinearMap.toMatrix₂' (Fp p) C):=by
 obtain⟨u,v0,hu,hv0,huv⟩:=RF C h2 hC
 set s:=C u v0+C v0 u with hs
 set v:=(2/s)•v0 with hvdef
 have hv:C v v=0:=by simp[v,hv0]
 have huv2:C u v+C v u=2:=by
   simp only[v,ms',lsp,sm']
   rw[←mul_add,←hs];field_simp
 obtain⟨w,hw0,hw1,hw2⟩:=RG C u v
 let Q:M3 p:=Matrix.of ![u,v,w]
 have hQ:∀x:V3 p,Qᵀ*ᵥ x=x 0•u+x 1•v+x 2•w:=by
   intro x;funext k
   simp[Q,mulVec,dotProduct,Fin.sum_univ_three];ring
 refine⟨C u v-1,C u w,C v w,C w w,1,Qᵀ,on0,?_,?_⟩
 · rw[det_transpose,isUnit_iff_ne_zero]
   intro hdet
   rw[←det_transpose] at hdet
   obtain⟨x,hx0,hx⟩:=(Matrix.exists_mulVec_eq_zero_iff).mpr hdet
   rw[hQ] at hx
   have a1:=ca' (fun z=>C u z+C z u) hx
   have a2:=ca' (fun z=>C v z+C z v) hx
   simp only[mA',ms',lap,lsp,sm',
     m0',lzp] at a1 a2
   have x1:x 1=0:=by
     have:(2:Fp p)*x 1=0:=by
       linear_combination a1-2*x 0*hu-x 1*huv2-x 2*hw1
     exact (me0.mp this).resolve_left h2
   have x0:x 0=0:=by
     have:(2:Fp p)*x 0=0:=by
       linear_combination a2-x 0*huv2-2*x 1*hv-x 2*hw2
     exact (me0.mp this).resolve_left h2
   rw[x0,x1,zs0,zs0,za',za',sz'] at hx
   have x2:x 2=0:=hx.resolve_right hw0
   apply hx0;funext i;fin_cases i<;>simp[x0,x1,x2]
 · rw[transpose_transpose,os1]
   ext i j
   rw[gram]
   have hq:∀i,Q i=![u,v,w] i:=fun i=>rfl
   rw[hq,hq]
   fin_cases i<;>fin_cases j<;>simp[G,hu,hv]<;>
     first | ring1 | linear_combination huv2 | linear_combination hw1 | linear_combination hw2
end Orbits.Tern
namespace Orbits.Tern
open Matrix
variable {p:ℕ} [PP p]
lemma RH (h2:(2:Fp p)≠0) (g h k:Fp p) (hh:h≠0):
   ∃m,R (G 0 (-m) 1 1) (G g h k 1):=by
 have s1:=Ry h2 g h k (-g/h)
 have e0:g+(-g/h)*h=0:=by rw[dmc _ hh];ring
 rw[e0] at s1
 set k':=k+(-g/h)*g+(-g/h)^2*h/2
 by_cases hk:k'=0
 · rw[hk] at s1
   have s2:=Rx (0:Fp p) h 0 1
   have s3:=Rz (-0) (-0) (-h) (-h) (nnz.mpr hh)
   have e:G (-0:Fp p) (-h*-0) (-h/ -h) 1=G 0 (-0) 1 1:=by
     rw[div_self (nnz.mpr hh)];simp
   rw[e] at s3
   exact⟨0,s3.trans (s2.trans s1)⟩
 · have s2:=Rz 0 h k' k' hk
   have e:G (0:Fp p) (k'*h) (k'/k') 1=G 0 (-(-(k'*h))) 1 1:=by
     rw[div_self hk,neg_neg]
   rw[e] at s2
   exact⟨-(k'*h),s2.trans s1⟩
lemma red3 (h2:(2:Fp p)≠0) (g h k:Fp p):
   R (G 0 0 0 1) (G g h k 1)∨∃m,R (G 0 (-m) 1 1) (G g h k 1):=by
 by_cases hh:h=0
 · subst hh
   by_cases hk:k=0
   · subst hk
     by_cases hg:g=0
     · subst hg;exact Or.inl (R.refl _)
     · right
       have s1:=Ry h2 g 0 0 1
       have e1:G (g+1*0) 0 (0+1*g+1^2*0/2) 1=G g 0 g 1:=by
         congr 1<;>ring
       rw[e1] at s1
       have s2:=Rx g 0 g 1
       obtain⟨m,hm⟩:=RH h2 (-g) (-g) (-0) (nnz.mpr hg)
       exact⟨m,hm.trans (s2.trans s1)⟩
   · right
     have s2:=Rx g 0 k 1
     obtain⟨m,hm⟩:=RH h2 (-g) (-k) (-0) (nnz.mpr hk)
     exact⟨m,hm.trans s2⟩
 · exact Or.inr (RH h2 g h k hh)
lemma RI (g h k:Fp p) (hh:h≠0):
   R (G 0 1 0 0) (G g h k 0)∨R (G 0 1 1 0) (G g h k 0):=by
 have s1:=RB g h k (-g/h)
 have e0:g+(-g/h)*h=0:=by rw[dmc _ hh];ring
 rw[e0] at s1
 by_cases hk:k=0
 · subst hk;exact Or.inl ((RC h hh).trans s1)
 · exact Or.inr ((RD h k hh hk).trans s1)
def sv (i:Fin ((p+1)/2)):Fp p:=(i.val:Fp p)
lemma RJ (hodd:p % 2=1) (g:Fp p):
   ∃i:Fin ((p+1)/2),g=sv i∨g=-sv i:=by
 haveI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
 have hp2:=(Fact.out:p.Prime).two_le
 by_cases hg:g.val<(p+1)/2
 · exact⟨⟨g.val,hg⟩,Or.inl (by simp[sv,ZMod.natCast_zmod_val])⟩
 · have hg0:g≠0:=by
     rintro rfl;rw[ZMod.val_zero] at hg;omega
   have hlt:=ZMod.val_lt g
   refine⟨⟨(-g).val,?_⟩,Or.inr ?_⟩
   · rw[ZMod.neg_val,if_neg hg0];omega
   · simp[sv,ZMod.natCast_zmod_val]
lemma RK (hodd:p % 2=1) (i j:Fin ((p+1)/2)) (h:sv i^2=sv j^2):
   i=j:=by
 have hi:=i.isLt
 have hj:=j.isLt
 have hij:(sv i-sv j)*(sv i+sv j)=0:=by linear_combination h
 rcases me0.mp hij with h1 | h1
 · have:((i.val:ℕ):Fp p)=(j.val:ℕ):=sez.mp h1
   rw[ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),
     Nat.mod_eq_of_lt (by omega)] at this
   exact Fin.ext this
 · have:((i.val+j.val:ℕ):Fp p)=0:=by push_cast;exact h1
   rw[ZMod.natCast_eq_zero_iff] at this
   have:=Nat.eq_zero_of_dvd_of_lt this (by omega)
   exact Fin.ext (by omega)
abbrev I (p:ℕ):=Option (Fp p⊕ Fin ((p+1)/2)⊕ Bool)
def T:I p→ M3 p
 | none=>G 0 0 0 1
 | some (Sum.inl m)=>G 0 (-m) 1 1
 | some (Sum.inr (Sum.inl i))=>G (sv i) 0 0 0
 | some (Sum.inr (Sum.inr false))=>G 0 1 0 0
 | some (Sum.inr (Sum.inr true))=>G 0 1 1 0
lemma complete (h2:(2:Fp p)≠0) (hodd:p % 2=1) (C:B3 p) (hC:admissible p C):
   ∃i,congruent p (F (T i)) C:=by
 obtain⟨g,h,k,κ,hR⟩:=step0 C h2 hC
 have hCF:F (LinearMap.toMatrix₂' (Fp p) C)=C:=
   (LinearMap.toMatrix₂' (Fp p)).symm_apply_apply C
 suffices H:∃i,R (T i) (G g h k κ) by
   obtain⟨i,hi⟩:=H
   exact⟨i,hCF▸Rp (hi.trans hR)⟩
 have r2:∀g h k:Fp p,h≠0→∃i,R (T i) (G g h k 0):=by
   intro g h k hh
   rcases RI g h k hh with H | H
   · exact⟨some (Sum.inr (Sum.inr false)),H⟩
   · exact⟨some (Sum.inr (Sum.inr true)),H⟩
 by_cases hκ:κ=0
 · subst hκ
   by_cases hh:h=0
   · subst hh
     by_cases hk:k=0
     · subst hk
       obtain⟨i,hi | hi⟩:=RJ hodd g
       · exact⟨some (Sum.inr (Sum.inl i)),by rw[hi];exact R.refl _⟩
       · refine⟨some (Sum.inr (Sum.inl i)),?_⟩
         have s:=Rx g 0 0 0
         have e:-g=sv i:=by rw[hi,neg_neg]
         rw[e,ngz] at s
         exact s
     · obtain⟨i,hi⟩:=r2 (-g) (-k) (-0) (nnz.mpr hk)
       exact⟨i,hi.trans (Rx g 0 k 0)⟩
   · exact r2 g h k hh
 · have s:=RA g h k κ hκ
   rcases red3 h2 g h (k/κ) with H | ⟨m,H⟩
   · exact⟨none,H.trans s⟩
   · exact⟨some (Sum.inl m),H.trans s⟩
lemma qG (g h k κ:Fp p) (x:V3 p):F (G g h k κ) x x=2*x 0*x 1+κ*x 2^2:=by
 simp[F,Matrix.toLinearMap₂'_apply',G,dotProduct,mulVec,Fin.sum_univ_three];ring
lemma RL {S:Set (V3 p)} (h0:![1,0,0]∈spn (Fp p) S)
   (h1:![0,1,0]∈spn (Fp p) S) (h2:![0,0,1]∈spn (Fp p) S):
   spn (Fp p) S=⊤:=by
 rw[eq_top_iff,←(Pi.basisFun (Fp p) (Fin 3)).span_eq,ssl]
 rintro _ ⟨i,rfl⟩
 rw[SetLike.mem_coe]
 fin_cases i
 · convert h0 using 1;funext j;fin_cases j<;>simp
 · convert h1 using 1;funext j;fin_cases j<;>simp
 · convert h2 using 1;funext j;fin_cases j<;>simp
lemma adm0 (h2:(2:Fp p)≠0) (g h k:Fp p):admissible p (F (G g h k 0)):=by
 refine⟨RL (sss' ?_) (sss' ?_)
   (sss' ?_),![1,1,0],?_⟩
 · show F (G g h k 0) _ _=0;rw[qG];simp
 · show F (G g h k 0) _ _=0;rw[qG];simp
 · show F (G g h k 0) _ _=0;rw[qG];simp
 · rw[qG];simpa using h2
lemma adm1 (h2:(2:Fp p)≠0) (g h k:Fp p):admissible p (F (G g h k 1)):=by
 set S:=spn (Fp p) {x:V3 p | F (G g h k 1) x x=0}
 have hz:![(2:Fp p),-1,2]∈S:=sss' (by
   show F (G g h k 1) _ _=0;rw[qG];simp;ring)
 have h0:![(1:Fp p),0,0]∈S:=sss' (by
   show F (G g h k 1) _ _=0;rw[qG];simp)
 have h1:![(0:Fp p),1,0]∈S:=sss' (by
   show F (G g h k 1) _ _=0;rw[qG];simp)
 have e:![(0:Fp p),0,1]=
     (2⁻¹:Fp p)•![2,-1,2]-![1,0,0]+(2⁻¹:Fp p)•![0,1,0]:=by
   funext j;fin_cases j<;>simp<;>field_simp<;>ring
 have h22:![(0:Fp p),0,1]∈S:=by
   rw[e];exact add_mem (sub_mem (S.smul_mem _ hz) h0) (S.smul_mem _ h1)
 exact⟨RL h0 h1 h22,![0,0,1],by rw[qG];simp⟩
lemma adm (h2:(2:Fp p)≠0) (i:I p):admissible p (F (T i)):=by
 rcases i with _ | m | s | _ | _
 · exact adm1 h2 _ _ _
 · exact adm1 h2 _ _ _
 · exact adm0 h2 _ _ _
 · exact adm0 h2 _ _ _
 · exact adm0 h2 _ _ _
lemma detG (g h k κ:Fp p):(G g h k κ).det=(g^2-1)*κ-2*h*k:=by
 rw[det_fin_three];simp[G];ring
lemma detGs (g h k κ:Fp p):(G g h k κ+(G g h k κ)ᵀ).det=-8*κ:=by
 rw[det_fin_three];simp[G];ring
lemma adjD (h2:(2:Fp p)≠0) (s:Fp p):
   adjugate (G s 0 0 0)=((1-s^2)/4)•adjugate (G s 0 0 0+(G s 0 0 0)ᵀ):=by
 have h4:(4:Fp p)≠0:=by
   have:=mn0 h2 h2;norm_num at this;exact this
 ext i j;fin_cases i<;>fin_cases j<;>simp[G,adjugate_fin_three]<;>field_simp<;>ring
lemma distinct (h2:(2:Fp p)≠0) (hodd:p % 2=1) (i j:I p)
   (h:congruent p (F (T i)) (F (T j))):i=j:=by
 have h1:R (T i) (T j):=Rr h
 have h1':R (T j) (T i):=Rr (Rs h)
 obtain⟨d,hd,ed,es⟩:=Ru h1
 have h8:(8:Fp p)≠0:=by
   have:=mn0 (mn0 h2 h2) h2;norm_num at this;exact this
 have h8d:=mn0 h8 hd
 have h2d:=mn0 h2 hd
 have sym0:(T (none:I p))ᵀ=T none:=by
   ext a b;fin_cases a<;>fin_cases b<;>simp[T,G]
 have nsym:∀m:Fp p,(T (some (Sum.inl m):I p))ᵀ≠T (some (Sum.inl m)):=by
   intro m hm
   have:=cf' (cf' hm 2) 1
   simp[T,G] at this
   apply h2;linear_combination this
 have adjR:∀(M:M3 p) (s:Fin ((p+1)/2)),R M (T (some (Sum.inr (Sum.inl s))))→
     adjugate M=((1-sv s^2)/4)•adjugate (M+Mᵀ):=
   fun M s hM=>Rv hM _ (adjD h2 _)
 have hA:∀ρ:Fp p,adjugate (T (some (Sum.inr (Sum.inr false)):I p))≠
     ρ•adjugate (T (some (Sum.inr (Sum.inr false)))+(T (some (Sum.inr (Sum.inr false))))ᵀ):=by
   intro ρ hρ
   have:=cf' (cf' hρ 1) 1
   simp[T,G,adjugate_fin_three] at this
 have h4:(4:Fp p)≠0:=by
   have:=mn0 h2 h2;norm_num at this;exact this
 rcases i with _ | m | s | _ | _<;>rcases j with _ | m' | s' | _ | _<;>
   simp only[T,detG,detGs] at ed es
 · rfl
 · exact absurd (Rw h1' sym0) (nsym _)
 · exact absurd (h8 (by linear_combination-es)) id
 · exact absurd (h8 (by linear_combination-es)) id
 · exact absurd (h8 (by linear_combination-es)) id
 · exact absurd (Rw h1 sym0) (nsym _)
 · have hd1:d=1:=by
     have:(8:Fp p)*(d-1)=0:=by linear_combination es
     exact sez.mp ((me0.mp this).resolve_left h8)
   subst hd1
   have:(2:Fp p)*(m-m')=0:=by linear_combination ed
   rw[sez.mp ((me0.mp this).resolve_left h2)]
 · exact absurd (h8 (by linear_combination-es)) id
 · exact absurd (h8 (by linear_combination-es)) id
 · exact absurd (h8 (by linear_combination-es)) id
 · exact absurd (h8d (by linear_combination es)) id
 · exact absurd (h8d (by linear_combination es)) id
 · have H:=adjR _ _ h1
   have:=cf' (cf' H 2) 2
   simp[T,G,adjugate_fin_three] at this
   field_simp at this
   have h4e:(4:Fp p)*(sv s^2-sv s'^2)=0:=by linear_combination-this
   rw[RK hodd s s' (sez.mp ((me0.mp h4e).resolve_left h4))]
 · exact absurd (adjR _ _ h1') (hA _)
 · exact absurd (h2d (by linear_combination ed)) id
 · exact absurd (h8d (by linear_combination es)) id
 · exact absurd (h8d (by linear_combination es)) id
 · exact absurd (adjR _ _ h1) (hA _)
 · rfl
 · exact absurd (h2d (by linear_combination ed)) id
 · exact absurd (h8d (by linear_combination es)) id
 · exact absurd (h8d (by linear_combination es)) id
 · exact absurd (h2 (by linear_combination-ed)) id
 · exact absurd (h2 (by linear_combination-ed)) id
 · rfl
lemma RM (hodd:p % 2=1):nC (I p)=(3*p+7)/2:=by
 haveI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
 rw[ncf]
 simp only[Fintype.card_option,Fintype.card_sum,ZMod.card,Fintype.card_fin,
   Fintype.card_bool]
 omega
end Orbits.Tern
theorem ternary_count (p:ℕ) [PP p] (h5:5≤ p):ExG.Orbits.ternaryGoal p:=by
 open ExG.Orbits.Tern in
 have h2:=RE (p:=p) h5
 have hodd:p % 2=1:=by
   rcases (Fact.out:p.Prime).eq_two_or_odd with h | h
   · omega
   · exact h
 haveI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
 exact⟨ExG.Orbits.Tern.I p,inferInstance,fun i=>ExG.Orbits.Tern.F (ExG.Orbits.Tern.T i),
   ExG.Orbits.Tern.RM hodd,ExG.Orbits.Tern.adm h2,
   ExG.Orbits.Tern.distinct h2 hodd,ExG.Orbits.Tern.complete h2 hodd⟩
namespace Orbits.Four
open LinearMap
abbrev E (p:ℕ):=Fp p×Fp p
abbrev F (p:ℕ):=E p×E p
abbrev W (p:ℕ):=V4 p×Fp p
abbrev Map (p:ℕ):=W p→ₗ[Fp p] E p
abbrev Tot (p:ℕ):=W p→ₗ[Fp p] F p
variable {p:ℕ} [hp:PP p]
def j (p:ℕ):V4 p→ₗ[Fp p] W p:=inl _ _ _
def t (p:ℕ):W p:=(0,1)
def det (a b:E p):=a.1*b.2-a.2*b.1
def alt (z:MD p):=∀x,z.1 x x=0
def extB (z:MD p) (x y:W p):=z.1 x.1 y.1+z.2 x.1*y.2-z.2 y.1*x.2
def wedge (m:Map p):MD p:=
 (LinearMap.mk₂ (Fp p) (fun x y=>det (m (j p x)) (m (j p y)))
   (by intros;simp[det];ring) (by intros;simp[det];ring)
   (by intros;simp[det];ring) (by intros;simp[det];ring),
  ⟨⟨fun x=>det (m (j p x)) (m (t p)),by intros;simp[det];ring⟩,by intros;simp[det];ring⟩)
lemma b0 (m:Map p) (x y:V4 p):(wedge m).1 x y=det (m (x,0)) (m (y,0)):=rfl
lemma b1 (m:Map p) (x:V4 p):(wedge m).2 x=det (m (x,0)) (m (t p)):=rfl
lemma e0 (z:MD p) (x y:V4 p):extB z (x,0) (y,0)=z.1 x y:=by simp[extB]
lemma e1 (z:MD p) (x:V4 p):extB z (x,0) (t p)=z.2 x:=by simp[extB,t]
lemma RN {z w:MD p} (e:∀x y,extB z x y=extB w x y):z=w:=by
 refine pe' (lex' fun x=>lex' fun y=>?_) (lex' fun x=>?_)
 · rw[←e0,←e0,e]
 · rw[←e1,←e1,e]
lemma sum (z w:MD p) (x y:W p):extB (z+w) x y=extB z x y+extB w x y:=by
 simp[extB];ring
lemma scale (a:Fp p) (z:MD p) (x y:W p):extB (a•z) x y=a*extB z x y:=by
 simp[extB];ring
lemma zero (x y:W p):extB (0:MD p) x y=0:=by simp[extB]
lemma RO (x:W p):(x.1,0)+x.2•t p=x:=by ext<;>simp[t]
lemma rep (m:Map p) (x y:W p):extB (wedge m) x y=det (m x) (m y):=by
 have h (x:W p):m x=m (x.1,0)+x.2•m (t p):=by rw[←ms',←mA',RO]
 unfold extB
 rw[b0,b1,b1]
 conv_rhs=>rw[h x,h y]
 simp[det];ring
lemma RP (m:Map p):alt (wedge m):=by intro x;rw[b0];unfold det;ring
lemma skew {z:MD p} (hz:alt z) (x y:V4 p):z.1 y x=-z.1 x y:=by
 have h:=hz (x+y)
 rw[mA',mA' z.1,lap,lap,hz,hz,za',a0'] at h
 exact eq_neg_of_add_eq_zero_left h
lemma RQ (a b:E p) (x y:Fp p) (h:x*a.1+y*a.2=0) (k:x*b.1+y*b.2=0)
   (hn:x≠0∨y≠0):det a b=0:=by
 rcases hn with hn|hn
 · apply mul_left_cancel₀ hn
   unfold det;linear_combination b.2*h-a.2*k
 · apply mul_left_cancel₀ hn
   unfold det;linear_combination a.1*k-b.1*h
lemma RR (m:Map p):simple p (wedge m):=by
 by_cases hl:(wedge m).2=0
 · let f:=(LinearMap.fst (Fp p) _ _).comp (m.comp (j p))
   by_cases hf:f=0
   · let g:D4 p:=LinearMap.proj 0
     refine⟨g,fun h=>on0 (α:=Fp p)
       (ca' (fun l:D4 p=>l (fun _=>1)) h),by simp[hl],?_⟩
     have h (x:V4 p):(m (x,0)).1=0:=DFunLike.congr_fun hf x
     intro x y _ _;rw[b0];simp[det,h]
   · refine⟨f,hf,by simp[hl],?_⟩
     intro x y hx hy
     change (m (x,0)).1=0 at hx
     change (m (y,0)).1=0 at hy
     rw[b0];simp[det,hx,hy]
 · refine⟨_,hl,fun _=>id,?_⟩
   intro x y hx hy
   rw[b1] at hx hy
   have ht:(m (t p)).2≠0∨-(m (t p)).1≠0:=by
     by_contra! he
     apply hl
     apply lex';intro a;rw[b1];simp[det,he.1,neg_eq_zero.mp he.2]
   rw[b0];apply RQ _ _ _ _ _ _ ht
   · unfold det at hx;linear_combination hx
   · unfold det at hy;linear_combination hy
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
def row (z:MD p) (x:W p):Module.Dual (Fp p) (W p):=
 ⟨⟨extB z x,by intros;simp[extB];ring⟩,by intros;simp[extB];ring⟩
lemma antisym {z:MD p} (hz:alt z) (a b:W p):extB z a b=-extB z b a:=by
 unfold extB;rw[skew hz b.1 a.1];ring
lemma factor {z:MD p} (hz:alt z) (f:Module.Dual (Fp p) (W p)) (hf:f≠0)
   (h:∀x y,f x=0→ f y=0→ extB z x y=0):∃m:Map p,z=wedge m:=by
 obtain⟨a,ha⟩:=lsur.mpr hf 1
 refine⟨f.prod (row z a),RN fun x y=>?_⟩
 rw[rep]
 change extB z x y=f x*extB z a y-extB z a x*f y
 have t:=h (x-f x•a) (y-f y•a) (by simp[ha]) (by simp[ha])
 have red (x y:W p):extB z (x-f x•a) y=extB z x y-f x*extB z a y:=by
   rw[antisym hz,antisym hz x,antisym hz a]
   change-(row z y (x-f x•a))=-(row z y x)-f x*-(row z y a)
   rw[mS',ms',sm'];ring
 have red' (x y:W p):extB z x (y-f y•a)=extB z x y-f y*extB z x a:=
   by change row z x _=row z x y-f y*row z x a;rw[mS',ms',sm']
 have aa:extB z a a=0:=by simp[extB,hz a.1]
 rw[red,red',red',aa,antisym hz x a] at t
 linear_combination t
lemma RS {z:MD p} (hz:alt z) (hs:simple p z):∃m:Map p,z=wedge m:=by
 obtain⟨f,hf,hl,hb⟩:=hs
 refine factor hz (f.comp (fst _ _ _)) (fun h=>hf (lex' fun x=>
   DFunLike.congr_fun h (x,0))) ?_
 intro x y hx hy
 change f x.1=0 at hx
 change f y.1=0 at hy
 simp[extB,hb _ _ hx hy,hl _ hx,hl _ hy]
lemma plucker {z:MD p} (hz:alt z) (hs:simple p z) (a b c d:W p):
   extB z a b*extB z c d-extB z a c*extB z b d+extB z a d*extB z b c=0:=by
 obtain⟨m,rfl⟩:=RS hz hs
 simp only[rep,det]
 ring
lemma RT (g:E p→ₗ[Fp p] Fp p) (x:E p):
   g x=g (1,0)*x.1+g (0,1)*x.2:=by
 have h:x=x.1•((1,0):E p)+x.2•((0,1):E p):=by ext<;>simp
 conv_lhs=>rw[h,mA',ms',ms',sm',sm']
 ring
lemma RU {g:E p→ₗ[Fp p] Fp p} (hg:g≠0) {x y:E p}
   (hx:g x=0) (hy:g y=0):det x y=0:=by
 rw[RT g x] at hx
 rw[RT g y] at hy
 apply RQ _ _ _ _ hx hy
 by_contra! e
 exact hg (lex' fun a=>by rw[RT];simp[e.1,e.2])
lemma onto {m:Map p} (hm:wedge m≠0):Surjective m:=by
 rw[←LinearMap.range_eq_top]
 by_contra he
 obtain⟨x,hx⟩:∃x,x∉lr m:=by
   by_contra! h0
   exact he (top_unique fun x _=>h0 x)
 obtain⟨g,hg,h⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
 have h0 (a:W p):g (m a)=0:=(Submodule.mem_bot (R:=Fp p)).mp
   (h▸(show g (m a)∈(lr m).map g from⟨_,⟨a,rfl⟩,rfl⟩))
 exact hm (RN fun a b=>by rw[rep,zero];exact RU (g:=g) (fun e=>hg (by rw[e];rfl)) (h0 a) (h0 b))
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
def pencil (u v:MD p):E p→ₗ[Fp p] MD p:=
 ⟨⟨fun x=>x.1•u+x.2•v,by intros;simp[as'];abel⟩,by intros;simp[sa',ms0]⟩
def space (m n:Map p):=lr (pencil (wedge m) (wedge n))
lemma RV {m n:Map p} {z:MD p}:
   z∈space m n↔∃a b:Fp p,a•wedge m+b•wedge n=z:=by
 constructor
 · rintro⟨⟨a,b⟩,h⟩;exact⟨a,b,h⟩
 · rintro⟨a,b,h⟩;exact⟨(a,b),h⟩
lemma generators (m n:Map p):wedge m∈space m n∧wedge n∈space m n:=
 ⟨RV.mpr ⟨1,0,by simp⟩,RV.mpr ⟨0,1,by simp⟩⟩
lemma RW {m n:Map p} {S:S4 p} (a:wedge m∈S) (b:wedge n∈S):space m n≤ S:=by
 intro _ h
 obtain⟨x,y,rfl⟩:=RV.mp h
 exact S.add_mem (S.smul_mem x a) (S.smul_mem y b)
lemma RX {z:MD p} (h:simple p z) (a:Fp p):simple p (a•z):=by
 obtain⟨f,hf,hg,hb⟩:=h
 exact⟨f,hf,fun x hx=>by simp[hg _ hx],fun x y hx hy=>by simp[hb _ _ hx hy]⟩
lemma RY (m n:Map p) (a b:Fp p):alt (a•wedge m+b•wedge n):=by
 intro x
 simp[RP m x,RP n x]
lemma single {m n:Map p} (hs:Surjective (m.prod n)) {a b:Fp p}
   (hu:simple p (a•wedge m+b•wedge n)):a=0∨b=0:=by
 obtain⟨x,hx⟩:=hs ((1,0),(0,0))
 obtain⟨y,hy⟩:=hs ((0,1),(0,0))
 obtain⟨z,hz⟩:=hs ((0,0),(1,0))
 obtain⟨w,hw⟩:=hs ((0,0),(0,1))
 have t:=plucker (RY m n a b) hu x y z w
 simpa[sum,scale,rep,(Prod.mk.inj hx).1,(Prod.mk.inj hx).2,(Prod.mk.inj hy).1,(Prod.mk.inj hy).2,
   (Prod.mk.inj hz).1,(Prod.mk.inj hz).2,(Prod.mk.inj hw).1,(Prod.mk.inj hw).2,det] using t
lemma coords {m n:Map p} (hs:Surjective (m.prod n)):
   Injective (pencil (wedge m) (wedge n)):=by
 obtain⟨x,hx⟩:=hs ((1,0),(0,0))
 obtain⟨y,hy⟩:=hs ((0,1),(0,0))
 obtain⟨z,hz⟩:=hs ((0,0),(1,0))
 obtain⟨w,hw⟩:=hs ((0,0),(0,1))
 rintro⟨a,b⟩ ⟨c,d⟩ e
 change a•wedge m+b•wedge n=c•wedge m+d•wedge n at e
 apply pe'
 · simpa[sum,scale,rep,(Prod.mk.inj hx).1,(Prod.mk.inj hx).2,(Prod.mk.inj hy).1,(Prod.mk.inj hy).2,det]
     using ca' (fun v=>extB v x y) e
 · simpa[sum,scale,rep,(Prod.mk.inj hz).1,(Prod.mk.inj hz).2,(Prod.mk.inj hw).1,(Prod.mk.inj hw).2,det]
     using ca' (fun v=>extB v z w) e
lemma dimE (p:ℕ) [PP p]:Module.finrank (Fp p) (E p)=2:=by simp[E,Module.finrank_prod]
lemma RZ {m n:Map p} (h:Injective (pencil (wedge m) (wedge n))):
   Module.finrank (Fp p) (space m n)=2:=(finrank_range_of_inj h).trans (dimE p)
lemma Xa {m n:Map p} (hs:Surjective (m.prod n)):plane p (space m n):=by
 obtain⟨a,b⟩:=generators m n
 refine⟨RZ (coords hs),?_,?_,wedge m+wedge n,(space m n).add_mem a b,?_⟩
 · intro z hz
   obtain⟨i,j,rfl⟩:=RV.mp hz
   exact RY _ _ _ _
 · apply lanti (ssl.mpr (fun _ h=>h.1))
   exact RW (sss' ⟨a,RR _⟩) (sss' ⟨b,RR _⟩)
 · intro h
   have t:=single hs (a:=1) (b:=1) (by simpa using h)
   simp at t
lemma together (m n:Map p) (hm:wedge m≠0) (hn:wedge n≠0) {z:MD p}
   (hz:z∈space m n) (bad:¬simple p z):Surjective (m.prod n):=by
 rw[←range_eq_top]
 by_contra h
 obtain⟨x,hx⟩:∃x,x∉lr (m.prod n):=by
   by_contra! h0
   exact h (top_unique fun x _=>h0 x)
 obtain⟨g,hg,e⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
 let g1:=g.comp (inl _ _ (E p))
 let g2:=g.comp (inr _ (E p) _)
 have val (a b:E p):g (a,b)=g1 a+g2 b:=by
   change g _=g (a,0)+g (0,b);rw[←mA'];simp
 have e' (a:W p):g1 (m a)+g2 (n a)=0:=by
   rw[←val]
   exact (Submodule.mem_bot (R:=Fp p)).mp (e▸
     (show g (m a,n a)∈(lr (m.prod n)).map g from⟨_,⟨a,rfl⟩,rfl⟩))
 have h1:g1.comp m≠0:=by
   intro he
   have ht (a:W p):g1 (m a)=0:=DFunLike.congr_fun he a
   obtain⟨u,hu⟩:=onto hm x.1
   obtain⟨v,hv⟩:=onto hn x.2
   apply hg
   change g (x.1,x.2)=0
   rw[val,←hu,←hv,ht,za']
   simpa[ht] using e' v
 have h2:g2≠0:=by
   intro he
   apply h1
   apply lex';intro a
   simpa[he] using e' a
 have h3:g1≠0:=fun he=>h1 (by simp[he])
 obtain⟨a,b,rfl⟩:=RV.mp hz
 apply bad
 suffices ∃f:Map p,a•wedge m+b•wedge n=wedge f by
   obtain⟨f,hf⟩:=this
   rw[hf];exact RR _
 apply factor (RY _ _ _ _) _ h1
 intro v w hv hw
 change g1 (m v)=0 at hv
 change g1 (m w)=0 at hw
 have hv':g2 (n v)=0:=by simpa[hv] using e' v
 have hw':g2 (n w)=0:=by simpa[hw] using e' w
 rw[sum,scale,scale,rep,rep,RU h3 hv hw,RU h2 hv' hw'];ring
end Orbits.Four
namespace Orbits.Four
open LinearMap Submodule
variable {p:ℕ} [hp:PP p]
lemma indep {V:Type} [AddCommGroup V] [Module (Fp p) V]
   {u v:V} (hn:u≠0) (ho:v∉spn (Fp p) {u}):
   Injective (fun x:E p=>x.1•u+x.2•v):=by
 rintro⟨a,b⟩ ⟨c,d⟩ he
 change a•u+b•v=c•u+d•v at he
 have e:(a-c)•u+(b-d)•v=0:=by
   rw[sub_smul,sub_smul,show a•u=c•u+d•v-b•v from eq_sub_of_add_eq he];abel
 by_cases h0:b-d=0
 · rw[h0,zs0,a0',sz'] at e
   exact pe' (sez.mp (e.resolve_right hn)) (sez.mp h0)
 · exact (ho (mem_span_singleton.mpr ⟨-((b-d)⁻¹*(a-c)),by
     rw[neg_smul,ms0,eq_neg_of_add_eq_zero_left e,smul_neg,neg_neg,inv_smul_smul₀ h0]⟩)).elim
lemma Xb {V:Type} [AddCommMonoid V] [Module (Fp p) V]
   {A B:Submodule (Fp p) V} (le:A≤ B) (da:Module.finrank (Fp p) A=2)
   (db:Module.finrank (Fp p) B=2):A=B:=by
 letI:AddCommGroup V:=Module.addCommMonoidToAddCommGroup (Fp p)
 have:FiniteDimensional (Fp p) B:=Module.finite_of_finrank_pos (by rw[db];decide)
 exact Submodule.eq_of_le_of_finrank_eq le (da.trans db.symm)
set_option maxHeartbeats 400000 in
lemma extract {S:S4 p} (h:plane p S):
   ∃m n:Map p,Surjective (m.prod n)∧S=space m n:=by
 obtain⟨hd,ha,hg,z,hz,hb⟩:=h
 have aux (T:S4 p) (ht:z∉T):∃u∈S,simple p u∧u∉T:=by
   by_contra! he
   exact ht ((show S≤ T from hg▸ssl.mpr fun x hx=>he _ hx.1 hx.2) hz)
 have zero:simple p (0:MD p):=by
   let f:D4 p:=LinearMap.proj 0
   exact⟨f,fun e=>on0 (α:=Fp p) (DFunLike.congr_fun e (fun _=>1)),by simp,by simp⟩
 obtain⟨u,hu,hs,hn⟩:=aux ⊥ (fun e=>hb ((show z=0 from e)▸zero))
 obtain⟨v,hv,ht,ho⟩:=aux (spn (Fp p) {u}) (by
   intro hz'
   obtain⟨a,ha⟩:=mem_span_singleton.mp hz'
   exact hb (ha▸RX hs a))
 obtain⟨m,rfl⟩:=RS (ha _ hu) hs
 obtain⟨n,rfl⟩:=RS (ha _ hv) ht
 have hi:Injective (pencil (wedge m) (wedge n)):=
   indep (u:=wedge m) (v:=wedge n) hn ho
 have hS:space m n=S:=Xb (V:=MD p) (A:=space m n) (B:=S) (RW hu hv) (RZ hi) hd
 exact⟨m,n,together m n hn (fun e=>ho (e▸zero_mem _)) (hS.symm▸hz) hb,hS.symm⟩
lemma swap {m n:Map p} (h:Surjective (m.prod n)):Surjective (n.prod m):=by
 rintro⟨x,y⟩
 obtain⟨v,hv⟩:=h (y,x)
 exact⟨v,pe' (Prod.mk.inj hv).2 (Prod.mk.inj hv).1⟩
lemma swapped (m n:Map p):space m n=space n m:=
 lanti (RW (generators _ _).2 (generators _ _).1)
   (RW (generators _ _).2 (generators _ _).1)
lemma Xc {m n:Map p} (h:Surjective (m.prod n)):Surjective m:=by
 intro x
 obtain⟨v,hv⟩:=h (x,0)
 exact⟨v,(Prod.mk.inj hv).1⟩
lemma nzero {m:Map p} (hm:Surjective m):wedge m≠0:=by
 obtain⟨x,hx⟩:=hm (1,0)
 obtain⟨y,hy⟩:=hm (0,1)
 intro he
 have t:=rep m x y
 rw[hx,hy,he,zero] at t
 simp[det] at t
lemma mates {m n x y:Map p} (hs:Surjective (m.prod n))
   (ht:Surjective (x.prod y)) (he:space m n=space x y):
   (∃a b:Fp p,a≠0∧b≠0∧wedge m=a•wedge x∧wedge n=b•wedge y)∨
   (∃a b:Fp p,a≠0∧b≠0∧wedge m=a•wedge y∧wedge n=b•wedge x):=by
 have aux (u:Map p) (hu:wedge u∈space m n) (hn:Surjective u):
     ∃a:Fp p,a≠0∧(wedge u=a•wedge x∨wedge u=a•wedge y):=by
   obtain⟨a,b,hb⟩:=RV.mp (he.le hu)
   rcases single ht (a:=a) (b:=b) (by rw[hb];exact RR _) with rfl|rfl
   · rw[zs0,za'] at hb
     exact⟨b,fun e=>nzero hn (by rw[←hb,e,zs0]),.inr hb.symm⟩
   · rw[zs0,a0'] at hb
     exact⟨a,fun e=>nzero hn (by rw[←hb,e,zs0]),.inl hb.symm⟩
 obtain⟨a,ha,h1⟩:=aux _ (generators m n).1 (Xc hs)
 obtain⟨b,hb,h2⟩:=aux _ (generators m n).2 (Xc (swap hs))
 have bad (v:MD p) (h:wedge m=a•v) (k:wedge n=b•v):False:=by
   have t:pencil (wedge m) (wedge n) (b,0)=pencil (wedge m) (wedge n) (0,a):=by
     change b•wedge m+(0:Fp p)•wedge n=(0:Fp p)•wedge m+a•wedge n
     rw[h,k,zs0,zs0,a0',za',sc']
   exact hb (Prod.mk.inj (coords hs t)).1
 rcases h1 with h1|h1<;>rcases h2 with h2|h2
 · exact (bad _ h1 h2).elim
 · exact .inl ⟨a,b,ha,hb,h1,h2⟩
 · exact .inr ⟨a,b,ha,hb,h1,h2⟩
 · exact (bad _ h1 h2).elim
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
variable {V R:Type} [AddCommGroup V] [Module (Fp p) V] [AddCommGroup R] [Module (Fp p) R]
lemma Xd (f:V→ₗ[Fp p] R) (hf:Surjective f):
   ∃e:(lk f×R)≃ₗ[Fp p] V,∀x,f (e x)=x.2:=by
 obtain⟨g,hg⟩:=f.exists_rightInverse_of_surjective (range_eq_top.mpr hf)
 have rt (x:R):f (g x)=x:=DFunLike.congr_fun hg x
 let e:=(lk f).subtype.coprod g
 have ev (x:lk f×R):e x=x.1.val+g x.2:=rfl
 have proj (x:lk f×R):f (e x)=x.2:=by
   rw[ev,mA',rt,show f x.1=0 from x.1.property,za']
 refine⟨leb e ⟨?_,?_⟩,proj⟩
 · intro x y he
   have h:x.2=y.2:=by rw[←proj,he,proj]
   rw[ev,ev,h] at he
   exact pe' (se' (add_right_cancel he)) h
 · intro v
   exact⟨(⟨v-g (f v),by rw[lmk,mS',rt,ss']⟩,f v),sub_add_cancel _ _⟩
lemma Xe [FiniteDimensional (Fp p) V] [FiniteDimensional (Fp p) R]
   (f g:V→ₗ[Fp p] R) (hf:Surjective f) (hg:Surjective g):
   ∃e:V≃ₗ[Fp p] V,∀x,g (e x)=f x:=by
 obtain⟨a,ha⟩:=Xd f hf
 obtain⟨b,hb⟩:=Xd g hg
 have eq:=a.finrank_eq.trans b.finrank_eq.symm
 rw[Module.finrank_prod,Module.finrank_prod] at eq
 let l:=LinearEquiv.ofFinrankEq (lk f) (lk g) (Nat.add_right_cancel eq)
 let d:=l.prodCongr (LinearEquiv.refl (Fp p) R)
 refine⟨a.symm.trans (d.trans b),fun x=>?_⟩
 change g (b (d (a.symm x)))=_
 rw[hb]
 change (a.symm x).2=_
 rw[←ha,LinearEquiv.apply_symm_apply]
lemma Xf [FiniteDimensional (Fp p) V] [FiniteDimensional (Fp p) R]
   (f g:V→ₗ[Fp p] R) (h:lr f=lr g):
   ∃e:V≃ₗ[Fp p] V,∀x,g (e x)=f x:=by
 let k:=g.codRestrict (lr f) (fun x=>h.ge ⟨x,rfl⟩)
 have hk:Surjective k:=by
   intro y
   obtain⟨v,hv⟩:=h.le y.property
   exact⟨v,se' hv⟩
 obtain⟨e,he⟩:=Xe f.rangeRestrict k (range_eq_top.mp f.range_rangeRestrict) hk
 exact⟨e,fun x=>ca' Subtype.val (he x)⟩
lemma post (f g:V→ₗ[Fp p] R) (hf:Surjective f) (hg:Surjective g)
   (h:lk f=lk g):
   ∃e:R≃ₗ[Fp p] R,∀x,e (f x)=g x:=by
 obtain⟨a,ha⟩:=f.exists_rightInverse_of_surjective (range_eq_top.mpr hf)
 have rt (x:R):f (a x)=x:=DFunLike.congr_fun ha x
 let e:=g.comp a
 have ev (x:V):e (f x)=g x:=by
   change g (a (f x))=g x
   rw[←sez,←mS']
   apply h.le
   rw[lmk,mS',rt,ss']
 refine⟨leb e ⟨?_,?_⟩,ev⟩
 · intro x y he
   have h':a x-a y∈lk g:=by rw[lmk,mS',sez];exact he
   rw[←h,lmk,mS',rt,rt,sez] at h';exact h'
 · intro x
   obtain⟨v,rfl⟩:=hg x
   exact⟨f v,ev v⟩
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
abbrev G (p:ℕ):=E p≃ₗ[Fp p] E p
abbrev Xg (p:ℕ):=V4 p≃ₗ[Fp p] V4 p
def hat (e:Xg p):W p≃ₗ[Fp p] W p:=e.prodCongr (LinearEquiv.refl _ _)
def pull (e:Xg p) (z:MD p):MD p:=
 (z.1.compl₁₂ e.toLinearMap e.toLinearMap,z.2.comp e.toLinearMap)
def moved (m n x y:Map p):Prop:=
 ∃(e:Xg p) (g h:G p),(∀a,x (hat e a)=g (m a))∧∀a,y (hat e a)=h (n a)
lemma Xh (e:Xg p) (z:MD p) (x y:W p):
   extB (pull e z) x y=extB z (hat e x) (hat e y):=rfl
lemma Ml (e:Xg p) (z:MD p):pull e (pull e.symm z)=z:=by
 apply RN
 intro x y
 rw[Xh,Xh]
 have h (x:W p):hat e.symm (hat e x)=x:=by simp[hat]
 rw[h,h]
lemma Xi (e:Xg p) (m n:Map p) (a b:Fp p):
   pull e (a•wedge m+b•wedge n)=
     a•wedge (m.comp (hat e).toLinearMap)+b•wedge (n.comp (hat e).toLinearMap):=by
 apply RN
 intro x y
 simp only[Xh,sum,scale,rep,comp_apply,LinearEquiv.coe_coe]
lemma Xj (e:Xg p) (m n:Map p) (z:MD p):
   pull e.symm z∈space m n↔z∈space (m.comp (hat e).toLinearMap) (n.comp (hat e).toLinearMap):=by
 rw[RV,RV]
 constructor
 · rintro⟨a,b,h⟩
   exact⟨a,b,by rw[←Xi,h,Ml]⟩
 · rintro⟨a,b,h⟩
   rw[←Xi] at h
   exact⟨a,b,by rw[←h];exact (Ml e.symm _).symm⟩
lemma Xk (g:G p) (x y:E p):
   det (g x) (g y)=det (g (1,0)) (g (0,1))*det x y:=by
 have h (a:E p):g a=a.1•g (1,0)+a.2•g (0,1):=by
   rw[←ms',←ms',←mA'];congr 1;ext<;>simp
 rw[h x,h y]
 simp[det];ring
lemma Xl {m n x y:Map p} (hm:Surjective (m.prod n))
   (ht:Surjective (x.prod y)) (he:moved m n x y):
   equivalent p (space m n) (space x y):=by
 obtain⟨e,g,h,hg,hh⟩:=he
 let r:=x.comp (hat e).toLinearMap
 let s:=y.comp (hat e).toLinearMap
 have hrs:Surjective (r.prod s):=ht.comp (hat e).surjective
 have aux (g:G p) (m r:Map p) (he:∀a,r a=g (m a)):
     wedge r=det (g (1,0)) (g (0,1))•wedge m:=by
   apply RN
   intro a b
   rw[scale,rep,rep,he,he,Xk]
 have eq:space r s=space m n:=by
   refine Xb (V:=MD p) (A:=space r s) (B:=space m n) ?_ (RZ (coords hrs)) (RZ (coords hm))
   apply RW
   · rw[aux g m r hg];exact (space m n).smul_mem _ (generators m n).1
   · rw[aux h n s hh];exact (space m n).smul_mem _ (generators m n).2
 refine⟨e,fun z=>?_⟩
 exact (show z∈space m n↔z∈space r s by rw[eq]).trans (Xj e x y z).symm
lemma rad {m:Map p} (h:Surjective m) (a:W p):
   m a=0↔∀b,extB (wedge m) a b=0:=by
 constructor
 · intro ha b;rw[rep,ha];simp[det]
 · intro ht
   obtain⟨x,hx⟩:=h (0,1)
   obtain⟨y,hy⟩:=h (1,0)
   exact pe' (by simpa[rep,hx,det] using ht x) (by simpa[rep,hy,det] using ht y)
lemma identify {m x:Map p} (hm:Surjective m) (hx:Surjective x) {a:Fp p}
   (ha:a≠0) (he:wedge m=a•wedge x):∃g:G p,∀v,x v=g (m v):=by
 have eq:lk m=lk x:=by
   ext v
   rw[mem_ker,mem_ker,rad hm,rad hx,he]
   simp only[scale,me0,or_iff_right ha]
 obtain⟨g,hg⟩:=post m x hm hx eq
 exact⟨g,fun v=>(hg v).symm⟩
lemma Xm {m n x y:Map p} (hm:Surjective (m.prod n))
   (ht:Surjective (x.prod y)) (he:equivalent p (space m n) (space x y)):
   moved m n x y∨moved m n y x:=by
 obtain⟨e,h⟩:=he
 let r:=x.comp (hat e).toLinearMap
 let s:=y.comp (hat e).toLinearMap
 have hrs:Surjective (r.prod s):=ht.comp (hat e).surjective
 have eq:space m n=space r s:=SetLike.ext fun z=>(h z).trans (Xj e x y z)
 rcases mates hm hrs eq with⟨a,b,ha,hb,h1,h2⟩|⟨a,b,ha,hb,h1,h2⟩
 · obtain⟨g,hg⟩:=identify (Xc hm) (Xc hrs) ha h1
   obtain⟨k,hk⟩:=identify (Xc (swap hm)) (Xc (swap hrs)) hb h2
   exact .inl ⟨e,g,k,hg,hk⟩
 · obtain⟨g,hg⟩:=identify (Xc hm) (Xc (swap hrs)) ha h1
   obtain⟨k,hk⟩:=identify (Xc (swap hm)) (Xc hrs) hb h2
   exact .inr ⟨e,g,k,hg,hk⟩
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
structure Tag (p:ℕ) where
 u:E p
 d:E p→ₗ[Fp p] Fp p
abbrev Tag.val (a:Tag p):=a.d a.u
def valid (a b:Tag p):Prop:=(a.d=0∧b.d=0)∨a.val+b.val=1
structure Data (m n:Map p) (a b:Tag p):Prop where
 sur:Surjective (m.prod n)
 left:m (t p)=a.u
 right:n (t p)=b.u
 ok:valid a b
 im:∀x y,(∃z:V4 p,m (z,0)=x∧n (z,0)=y)↔a.d x+b.d y=0
lemma Data.swapD {m n:Map p} {a b:Tag p} (h:Data m n a b):Data n m b a:=by
 refine⟨swap h.sur,h.right,h.left,?_,?_⟩
 · rcases h.ok with he|he
   · exact .inl he.symm
   · exact .inr ((acm _ _).trans he)
 · intro x y
   rw[acm,←h.im]
   simp only[and_comm]
lemma encode (m n:Map p) (hs:Surjective (m.prod n)):∃a b,Data m n a b:=by
 let r:=(m.prod n).comp (j p)
 have eq (x y:E p):(∃z:V4 p,m (z,0)=x∧n (z,0)=y)↔(x,y)∈lr r:=
   exists_congr fun z=>⟨fun e=>pe' e.1 e.2,fun e=>Prod.mk.inj e⟩
 by_cases ht:lr r=⊤
 · exact⟨⟨_,0⟩,⟨_,0⟩,hs,rfl,rfl,.inl ⟨rfl,rfl⟩,fun x y=>by rw[eq,ht];simp⟩
 obtain⟨x,hx⟩:∃x,x∉lr r:=by
   by_contra! h0
   exact ht (top_unique fun x _=>h0 x)
 obtain⟨d,hd,he⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
 let u:=m.prod n (t p)
 have dp (z:V4 p):d (r z)=0:=(Submodule.mem_bot (R:=Fp p)).mp (he▸
   (show d (r z)∈(lr r).map d from⟨_,⟨z,rfl⟩,rfl⟩))
 have proj (w:W p):d (m.prod n w)=w.2*d u:=by
   conv_lhs=>rw[←RO w,mA',ms',mA',ms']
   exact (ca' (·+w.2*d u) (dp w.1)).trans (za' _)
 have hn:d u≠0:=by
   obtain⟨w,rfl⟩:=hs x
   rw[proj] at hd
   exact right_ne_zero_of_mul hd
 let g:=(d u)⁻¹•d
 let a:=g.comp (inl _ _ (E p))
 let b:=g.comp (inr _ (E p) _)
 have ab (x y:E p):a x+b y=(d u)⁻¹*d (x,y):=by
   change g (x,0)+g (0,y)=g (x,y)
   rw[←mA'];simp
 refine⟨⟨m (t p),a⟩,⟨n (t p),b⟩,hs,rfl,rfl,.inr ((ab _ _).trans (inv_mul_cancel₀ hn)),?_⟩
 intro x y
 change _↔a x+b y=0
 rw[eq,ab,me0,or_iff_right (inz hn)]
 constructor
 · rintro⟨z,hz⟩;rw[←hz,dp]
 · intro hv
   obtain⟨w,hw⟩:=hs (x,y)
   rw[←hw,proj,me0,or_iff_left hn] at hv
   exact⟨w.1,by change m.prod n (w.1,0)=_;rwa[←hv,Prod.mk.eta]⟩
lemma realize {a b:Tag p} (h:valid a b):∃m n,Data m n a b:=by
 let u:F p:=(a.u,b.u)
 let d:=a.d.coprod b.d
 let e:V4 p≃ₗ[Fp p] F p:=LinearEquiv.ofFinrankEq _ _ (by simp[V4,Vec,F,E,Module.finrank_prod])
 let f:Tot p:=⟨⟨fun w=>e w.1+(w.2-d (e w.1))•u,by
   intro x y;simp only[Prod.fst_add,Prod.snd_add,mA'];module⟩,by
     intro c w;simp only[Prod.smul_fst,Prod.smul_snd,ms',sm',RingHom.id_apply];module⟩
 let m:=(fst (Fp p) (E p) (E p)).comp f
 let n:=(snd (Fp p) (E p) (E p)).comp f
 have ft:f (t p)=u:=by change e 0+(1-d (e 0))•u=u;simp
 have sur (x:F p):f (e.symm x,d x)=x:=by change e (e.symm x)+(d x-d (e (e.symm x)))•u=x;simp
 refine⟨m,n,fun x=>⟨_,sur x⟩,ca' Prod.fst ft,ca' Prod.snd ft,h,?_⟩
 intro x y
 change _↔d (x,y)=0
 constructor
 · rintro⟨z,hx,hy⟩
   rw[←show f (z,0)=(x,y) from pe' hx hy]
   rcases h with⟨ha,hb⟩|hh
   · simp[d,ha,hb]
   · change d (e z+(0-d (e z))•u)=0
     rw[mA',ms',sm',show d u=1 from hh];ring
 · intro ht
   have hh:=sur (x,y)
   rw[ht] at hh
   exact⟨_,Prod.mk.inj hh⟩
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
def Same (a b:Tag p):Prop:=∃g:G p,b.u=g a.u∧∀x,b.d (g x)=a.d x
variable {m n r s:Map p} {a b c d:Tag p} (h:Data m n a b) (k:Data r s c d)
include h
lemma Data.formula (v:W p):
   a.d (m v)+b.d (n v)=v.2*(a.val+b.val):=by
 have e:=(h.im _ _).mp (show ∃u:V4 p,m (u,0)=m (v.1,0)∧n (u,0)=n (v.1,0) from⟨_,rfl,rfl⟩)
 conv_lhs=>rw[←RO v]
 simp only[mA',ms',h.left,h.right,sm']
 unfold Tag.val
 linear_combination e
include k
lemma matched (he:moved m n r s):Same a c∧Same b d:=by
 obtain⟨e,g,l,hg,hl⟩:=he
 have t:hat e (t p)=t p:=by simp[hat,t]
 have u:c.u=g a.u:=by rw[←k.left,←h.left,←hg,t]
 have v:d.u=l b.u:=by rw[←k.right,←h.right,←hl,t]
 have eq (w:W p):c.d (g (m w))+d.d (l (n w))=w.2*(c.val+d.val):=by
   rw[←hg,←hl,k.formula];rfl
 have both:c.val+d.val=a.val+b.val:=by
   rcases h.ok with⟨ha,hb⟩ | hab
   · obtain⟨z,hz,hz'⟩:=(h.im a.u b.u).mpr (by simp[ha,hb])
     have j:=eq (z,0)
     rw[hz,hz',←u,←v,zm0] at j
     simpa[Tag.val,ha,hb] using j
   rcases k.ok with⟨hc,hd⟩|hcd
   · obtain⟨z,hz,hz'⟩:=(k.im c.u d.u).mpr (by simp[hc,hd])
     have j:=h.formula (e.symm z,0)
     have e':hat e (e.symm z,0)=(z,0):=by simp[hat]
     have ha:=hg (e.symm z,0)
     have hb:=hl (e.symm z,0)
     rw[e',hz,u] at ha
     rw[e',hz',v] at hb
     rw[←g.injective ha,←l.injective hb,zm0] at j
     simpa[Tag.val,hc,hd] using j.symm
   exact hcd.trans hab.symm
 have e0 (x y:E p):c.d (g x)+d.d (l y)=a.d x+b.d y:=by
   obtain⟨w,hw⟩:=h.sur (x,y)
   rw[←(Prod.mk.inj hw).1,←(Prod.mk.inj hw).2,eq,h.formula,both]
 exact⟨⟨g,u,fun x=>by simpa using e0 x 0⟩,⟨l,v,fun y=>by simpa using e0 0 y⟩⟩
lemma Xn (i:Same a c) (j':Same b d):moved m n r s:=by
 obtain⟨g,hg,eg⟩:=i
 obtain⟨l,hl,el⟩:=j'
 let f:=(g.toLinearMap.comp m).prod (l.toLinearMap.comp n)
 let q:=r.prod s
 have he:lr (f.comp (j p))=lr (q.comp (j p)):=by
   apply SetLike.ext
   rintro⟨x,y⟩
   constructor
   · rintro⟨z,hz⟩
     obtain⟨hx,hy⟩:=Prod.mk.inj hz
     change g (m (z,0))=x at hx
     change l (n (z,0))=y at hy
     obtain⟨w,hw,hw'⟩:=(k.im x y).mpr (by
       rw[←hx,←hy,eg,el];exact (h.im _ _).mp ⟨z,rfl,rfl⟩)
     exact⟨w,pe' hw hw'⟩
   · rintro⟨z,hz⟩
     have t:=(k.im x y).mp ⟨z,Prod.mk.inj hz⟩
     obtain⟨w,hw,hw'⟩:=(h.im (g.symm x) (l.symm y)).mpr (by rw[←eg,←el];simpa using t)
     exact⟨w,pe' ((ca' g hw).trans (g.apply_symm_apply _))
       ((ca' l hw').trans (l.apply_symm_apply _))⟩
 obtain⟨e,he⟩:=Xf _ _ he
 have eq (w:W p):q (hat e w)=f w:=by
   have t:q (hat e (t p))=f (t p):=by
     rw[show hat e (t p)=t p by simp[hat,t]]
     exact pe' (k.left.trans (hg.trans (ca' g h.left.symm)))
       (k.right.trans (hl.trans (ca' l h.right.symm)))
   have v:=he w.1
   change q (hat e (w.1,0))=f (w.1,0) at v
   conv_lhs=>rw[←RO w,mA',ms',mA',ms',t,v,←ms',←mA',RO]
 exact⟨e,g,l,fun w=>ca' Prod.fst (eq w),fun w=>ca' Prod.snd (eq w)⟩
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
lemma Same.refl (a:Tag p):Same a a:=⟨LinearEquiv.refl _ _,rfl,fun _=>rfl⟩
lemma Same.symm {a b:Tag p} (h:Same a b):Same b a:=by
 obtain⟨g,hg,e⟩:=h
 exact⟨g.symm,by rw[hg,g.symm_apply_apply],fun x=>by rw[←e,g.apply_symm_apply]⟩
lemma Same.trans {a b c:Tag p} (h:Same a b) (k:Same b c):Same a c:=by
 obtain⟨g,hg,e⟩:=h
 obtain⟨l,hl,i⟩:=k
 exact⟨g.trans l,by rw[hl,hg];rfl,fun x=>(i _).trans (e _)⟩
lemma Same.inv {a b:Tag p} (h:Same a b):
   (a.d=0↔b.d=0)∧(a.u=0↔b.u=0)∧a.val=b.val:=by
 obtain⟨g,hg,e⟩:=h
 refine⟨⟨fun h=>?_,fun h=>?_⟩,by rw[hg,map_eq_zero_iff g g.injective],by unfold Tag.val;rw[hg,e]⟩
 · apply lex';intro x;obtain⟨y,rfl⟩:=g.surjective x;rw[e,h];rfl
 · apply lex';intro x;rw[←e,h];rfl
def bit (p:ℕ) (b:Bool):Fp p:=if b then 1 else 0
def off (p:ℕ) (b:Bool):Tag p:=⟨(bit p b,0),0⟩
def on (p:ℕ) (b:Bool):Tag p:=⟨(0,bit p b),fst _ _ _⟩
def hit (x:Fp p):Tag p:=⟨(x,0),fst _ _ _⟩
lemma Xo (a b:E p) (d:E p→ₗ[Fp p] Fp p) (ha:d a≠0)
   (hb:d b=0) (hn:b≠0):∃e:G p,e (1,0)=a∧e (0,1)=b:=by
 let g:E p→ₗ[Fp p] E p:=⟨⟨fun x=>x.1•a+x.2•b,by intros;simp[as'];abel⟩,
   by intros;simp[sa',ms0]⟩
 have hi:Injective g:=by
   apply (LinearMap.ker_eq_bot (f:=g)).mp
   apply eq_bot_iff.mpr
   rintro⟨x,y⟩ h
   change x•a+y•b=0 at h
   have e:=ca' d h
   rw[mA',ms',ms',hb,sz0,a0',m0',sz',or_iff_left ha] at e
   rw[e,zs0,za',sz',or_iff_left hn] at h
   exact pe' e h
 exact⟨leb g ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩,
   by change (1:Fp p)•a+(0:Fp p)•b=_;simp,by change (0:Fp p)•a+(1:Fp p)•b=_;simp⟩
lemma Xp {d:E p→ₗ[Fp p] Fp p} (hd:d≠0):
   ∃b:E p,d b=0∧b≠0:=by
 refine⟨(d (0,1),-d (1,0)),?_,?_⟩
 · rw[RT];simp;ring
 · intro h
   obtain⟨h1,h2⟩:=Prod.mk.inj h
   exact hd (lex' fun x=>by rw[RT];simp[h1,neg_eq_zero.mp h2])
lemma Xq {a:Tag p} (h:a.d=0):∃b:Bool,Same (off p b) a:=by
 by_cases ht:a.u=0
 · exact⟨false,LinearEquiv.refl _ _,by rw[ht];rfl,fun x=>by rw[h];rfl⟩
 obtain⟨d,hd,-⟩:=Submodule.exists_dual_map_eq_bot_of_notMem
   (show a.u∉(⊥:Submodule (Fp p) (E p)) from ht) inferInstance
 obtain⟨b,hb,hn⟩:=Xp (show d≠0 from fun e=>hd (e▸rfl))
 obtain⟨g,hg,-⟩:=Xo _ _ d hd hb hn
 exact⟨true,g,hg.symm,fun x=>by rw[h];rfl⟩
lemma Xr {d:E p→ₗ[Fp p] Fp p} (x y:E p) (hx:d x=1)
   (hy:d y=0) (hn:y≠0):
   ∃g:G p,g (1,0)=x∧g (0,1)=y∧∀v,d (g v)=v.1:=by
 obtain⟨g,a,b⟩:=Xo x y d (by rw[hx];exact on0) hy hn
 refine⟨g,a,b,fun v=>?_⟩
 have e:=RT (d.comp g.toLinearMap) v
 simp only[comp_apply,LinearEquiv.coe_coe,a,b,hx,hy,om1,zm0,a0'] at e
 exact e
lemma Xs {a:Tag p} (h:a.d≠0) (hv:a.val=0):∃b:Bool,Same (on p b) a:=by
 obtain⟨x,hx⟩:=lsur.mpr h 1
 by_cases hu:a.u=0
 · obtain⟨y,hy,hn⟩:=Xp h
   obtain⟨g,-,-,e⟩:=Xr _ _ hx hy hn
   exact⟨false,g,by simp[on,bit,hu,show ((0,0):E p)=0 from rfl],e⟩
 · obtain⟨g,-,hg,e⟩:=Xr x a.u hx hv hu
   exact⟨true,g,hg.symm,e⟩
lemma Xt {a:Tag p} (h:a.val≠0):Same (hit a.val) a:=by
 have hd:a.d≠0:=fun he=>h (by unfold Tag.val;rw[he];rfl)
 obtain⟨y,hy,hn⟩:=Xp hd
 have ht:a.d (a.val⁻¹•a.u)=1:=by rw[ms',sm',inv_mul_cancel₀ h]
 obtain⟨g,hg,-,e⟩:=Xr _ _ ht hy hn
 refine⟨g,?_,e⟩
 change a.u=g (a.val,0)
 rw[show (a.val,0)=a.val•((1,0):E p) by simp,ms',hg,smul_inv_smul₀ h]
end Orbits.Four
namespace Orbits.Four
abbrev Half (p:ℕ):=Fin ((p-1)/2)
def alpha {p:ℕ} (i:Half p):Fp p:=↑(i.val+2)
variable {p:ℕ} [hp:PP p]
lemma av (i:Half p):(alpha i).val=i.val+2:=
 ZMod.val_natCast_of_lt (by have:=i.isLt;omega)
lemma oneval (p:ℕ) [hp:PP p]:(1:Fp p).val=1:=
 by simpa using ZMod.val_natCast_of_lt hp.out.one_lt
lemma an (i:Half p):alpha i≠0∧1-alpha i≠0:=by
 constructor
 · intro he
   have h:=av i
   rw[he,ZMod.val_zero] at h;omega
 · intro he
   have h:=av i
   rw[←sez.mp he,oneval] at h;omega
lemma weights {x y:Fp p} (hx:x≠0) (hy:y≠0) (he:x+y=1):
   2≤ x.val∧2≤ y.val∧x.val+y.val=1+p:=by
 have h1:0< x.val:=Nat.pos_of_ne_zero (fun h=>hx (by rw[←ZMod.natCast_zmod_val x,h,Nat.cast_zero]))
 have h2:0< y.val:=Nat.pos_of_ne_zero (fun h=>hy (by rw[←ZMod.natCast_zmod_val y,h,Nat.cast_zero]))
 have ht:p≤ x.val+y.val:=by
   by_contra! hn
   have e:=ZMod.val_add_of_lt hn
   rw[he,oneval] at e
   omega
 have e:=ZMod.val_add_val_of_le ht
 rw[he,oneval] at e
 have:=x.val_lt
 have:=y.val_lt
 omega
lemma Xu {x y:Fp p} (hx:x≠0) (hy:y≠0) (he:x+y=1):
   ∃i:Half p,(alpha i=x∧1-alpha i=y)∨(alpha i=y∧1-alpha i=x):=by
 obtain⟨a,b,c⟩:=weights hx hy he
 rcases le_total x.val y.val with h|h
 · let i:Half p:=⟨x.val-2,by omega⟩
   have e:alpha i=x:=by unfold alpha;rw[show i.val+2=x.val by dsimp[i];omega,ZMod.natCast_zmod_val]
   exact⟨i,.inl ⟨e,by rw[e,←he,add_sub_cancel_left]⟩⟩
 · let i:Half p:=⟨y.val-2,by omega⟩
   have e:alpha i=y:=by unfold alpha;rw[show i.val+2=y.val by dsimp[i];omega,ZMod.natCast_zmod_val]
   exact⟨i,.inr ⟨e,by rw[e,←he,add_sub_cancel_right]⟩⟩
lemma Xv (i j:Half p) (h:alpha i=alpha j∨alpha i=1-alpha j):i=j:=by
 apply Fin.ext
 rcases h with h|h
 · have e:=ca' ZMod.val h
   rw[av,av] at e;omega
 · have e:=(weights (an i).1 (an j).1 (by rw[h,sub_add_cancel])).2.2
   rw[av,av] at e
   have hi:=i.isLt
   have hj:=j.isLt
   omega
end Orbits.Four
namespace Orbits.Four
open LinearMap
variable {p:ℕ} [hp:PP p]
abbrev Key (p:ℕ):=Fin 7⊕ Half p
def fixed (p:ℕ) [PP p] (i:Fin 7):Tag p×Tag p:=
 match i.val with
 | 0=>(off p false,off p false)
 | 1=>(off p false,off p true)
 | 2=>(off p true,off p true)
 | 3=>(hit 1,off p false)
 | 4=>(hit 1,off p true)
 | 5=>(hit 1,on p false)
 | _=>(hit 1,on p true)
def tags {p:ℕ} [PP p]:Key p→ Tag p×Tag p
 | .inl i=>fixed p i
 | .inr i=>(hit (alpha i),hit (1-alpha i))
lemma Xw (i:Key p):valid (tags i).1 (tags i).2:=by
 rcases i with i|i
 · fin_cases i<;>simp[tags,fixed,valid,off,on,hit,Tag.val]
 · right;change alpha i+(1-alpha i)=1;ring
def Fits (a b:Tag p) (i:Key p):=
 (Same a (tags i).1∧Same b (tags i).2)∨(Same a (tags i).2∧Same b (tags i).1)
lemma Fits.swap {a b:Tag p} {i:Key p} (h:Fits a b i):Fits b a i:=
 h.elim (fun j=>.inr j.symm) (fun j=>.inl j.symm)
lemma onevs {a b:Tag p} (ha:a.val=1) (hb:b.val=0):∃i,Fits a b i:=by
 have h1:Same a (hit 1):=by
   have t:=Xt (a:=a) (by rw[ha];exact on0)
   rw[ha] at t;exact t.symm
 by_cases h:b.d=0
 · obtain⟨i,hi⟩:=Xq h
   cases i
   · exact⟨.inl 3,.inl ⟨h1,hi.symm⟩⟩
   · exact⟨.inl 4,.inl ⟨h1,hi.symm⟩⟩
 · obtain⟨i,hi⟩:=Xs h hb
   cases i
   · exact⟨.inl 5,.inl ⟨h1,hi.symm⟩⟩
   · exact⟨.inl 6,.inl ⟨h1,hi.symm⟩⟩
lemma Xx {a b:Tag p} (h:valid a b):∃i,Fits a b i:=by
 rcases h with⟨ha,hb⟩|he
 · obtain⟨i,hi⟩:=Xq ha
   obtain⟨j,hj⟩:=Xq hb
   cases i<;>cases j
   · exact⟨.inl 0,.inl ⟨hi.symm,hj.symm⟩⟩
   · exact⟨.inl 1,.inl ⟨hi.symm,hj.symm⟩⟩
   · exact⟨.inl 1,.inr ⟨hi.symm,hj.symm⟩⟩
   · exact⟨.inl 2,.inl ⟨hi.symm,hj.symm⟩⟩
 by_cases ha:a.val=0
 · rw[ha,za'] at he
   obtain⟨i,hi⟩:=onevs he ha
   exact⟨i,hi.swap⟩
 by_cases hb:b.val=0
 · rw[hb,a0'] at he
   exact onevs he hb
 obtain⟨i,hi⟩:=Xu ha hb he
 refine⟨.inr i,?_⟩
 rcases hi with⟨hi,hj⟩|⟨hi,hj⟩
 · exact .inl ⟨show Same a (hit (alpha i)) by rw[hi];exact (Xt ha).symm,
     show Same b (hit (1-alpha i)) by rw[hj];exact (Xt hb).symm⟩
 · exact .inr ⟨show Same a (hit (1-alpha i)) by rw[hj];exact (Xt ha).symm,
     show Same b (hit (alpha i)) by rw[hi];exact (Xt hb).symm⟩
open Classical in
def score (a:Tag p):ℕ:=
 if a.d=0 then (if a.u=0 then 0 else 1)
 else if a.val=0 then (if a.u=0 then 2 else 3) else 5
lemma Same.Xy {a b:Tag p} (e:Same a b):score a=score b:=by
 simp only[score,e.inv.1,e.inv.2.1,e.inv.2.2]
lemma Xz {x:Fp p} (h:x≠0):score (hit x)=5:=by
 have ht:(fst (Fp p) (Fp p) (Fp p))≠0:=fun he=>
   on0 (α:=Fp p) (DFunLike.congr_fun he (1,0))
 simp[score,hit,Tag.val,h,ht]
lemma XA (i:Fin 7):
   score (fixed p i).1+score (fixed p i).2=(if i.val<3 then i.val else i.val+2):=by
 have ht:(fst (Fp p) (Fp p) (Fp p))≠0:=fun he=>
   on0 (α:=Fp p) (DFunLike.congr_fun he (1,0))
 fin_cases i<;>simp[fixed,Xz on0,score,off,on,hit,Tag.val,bit,ht,Prod.mk_eq_zero]
lemma XB (i:Half p):
   score (tags (.inr i)).1+score (tags (.inr i)).2=10:=by
 simp only[tags,Xz (an i).1,Xz (an i).2]
lemma distinct (i j:Key p) (h:Fits (tags i).1 (tags i).2 j):i=j:=by
 have e:score (tags i).1+score (tags i).2=score (tags j).1+score (tags j).2:=by
   rcases h with⟨a,b⟩|⟨a,b⟩
   · rw[a.Xy,b.Xy]
   · rw[a.Xy,b.Xy,acm]
 rcases i with i|i<;>rcases j with j|j
 · change score (fixed p i).1+score (fixed p i).2=score (fixed p j).1+score (fixed p j).2 at e
   rw[XA,XA] at e
   exact ca' Sum.inl (Fin.ext (by split_ifs at e<;>omega))
 · rw[XB] at e
   change score (fixed p i).1+score (fixed p i).2=10 at e
   rw[XA] at e;split_ifs at e<;>omega
 · rw[XB] at e
   change 10=score (fixed p j).1+score (fixed p j).2 at e
   rw[XA] at e;split_ifs at e<;>omega
 · exact ca' Sum.inr (Xv i j (h.elim (fun t=>.inl t.1.inv.2.2) (fun t=>.inr t.1.inv.2.2)))
end Orbits.Four
namespace Orbits
open Four
theorem four_count (p:ℕ) [hp:PP p] (h5:5≤ p):fourGoal p:=by
 choose m n h using fun i:Key p=>Four.realize (Xw i)
 refine⟨Key p,inferInstance,fun i=>space (m i) (n i),?_,fun i=>Xa (h i).sur,?_,?_⟩
 · rw[Nat.card_sum,Nat.card_fin,Nat.card_fin]
   omega
 · intro i j he
   apply distinct
   rcases Xm (h i).sur (h j).sur he with e|e
   · exact .inl (matched (h i) (h j) e)
   · exact .inr (matched (h i) (h j).swapD e)
 · intro S hs
   obtain⟨x,y,s,rfl⟩:=extract hs
   obtain⟨a,b,t⟩:=encode x y s
   obtain⟨i,hi⟩:=Xx t.ok
   refine⟨i,?_⟩
   rcases hi with⟨u,v⟩|⟨u,v⟩
   · exact Xl (h i).sur t.sur (Xn (h i) t u.symm v.symm)
   · rw[swapped x y]
     exact Xl (h i).sur t.swapD.sur (Xn (h i) t.swapD v.symm u.symm)
end Orbits
namespace Coord
variable {p:ℕ} [hp:PP p] [bri:Be p]
include bri
lemma XC {B:Mu p} (h5:5≤ p) (hv:B.Mv) (ha:B.data.A≠0):
   B.d=2∨B.d=3:=by
 obtain⟨h1,h2⟩:=hv.bounds h5
 by_contra hn
 have hs:=Mu.My hv
 apply ha
 exact WF.Dd hv.cuts (WF.EV h5 hv.2.1 hv.1 hv.cuts) (by omega)
lemma XD (h5:5≤ p) (h4:Orbits.fourGoal p)
   (h2:MB (fun B:Mu p=>B.d=2∧B.data.A≠0) 11):
   ∃C:Bd p false,nC C.I=(7*p+91)/2:=by
 have hc:=MH h5 (Tri.Ff (Tri.EJ p h5) (ternary_count p h5)) h4
 have ha:MB (fun B:Mu p=>B.data.A≠0) (11+(p+15)):=by
   refine h2.join (BT.count3 h5) ?_ ?_
   · intro B C hb hc hB hC h
     have he:=Mu.Mw hb hc h
     have:=hB.1
     have:=hC.1
     omega
   · intro B hv
     exact⟨fun hn=>(XC h5 hv hn).imp (fun h=>⟨h,hn⟩) (fun h=>⟨h,hn⟩),
       fun h=>h.elim And.right And.right⟩
 have hodd:=hp.out.eq_two_or_odd.resolve_left (show p≠2 by omega)
 have hn:(7*p+91)/2=(2+(p+15)/2+(3*p+7)/2+(5+(p+3)/2))+(11+(p+15)):=by omega
 rw[hn]
 exact MB.catalogue (hc.join ha
   (fun _ _ hb hc hz hne h=>hne ((Mu.Mx hb hc h).mp hz))
   (fun _ _=>iff_of_true trivial (Classical.em _)))
end Coord
namespace Coord.WF
variable {p:ℕ} [hp:PP p] {V W V' W':Type}
 [AddCommGroup V] [Module (Fp p) V] [AddCommGroup W] [Module (Fp p) W]
 [AddCommGroup V'] [Module (Fp p) V'] [AddCommGroup W'] [Module (Fp p) W']
 {D:WF p V W} {E:WF p V' W'}
lemma generate (hd:D.Full) (U:Submodule (Fp p) W)
   (hP:∀x,D.P x∈U) (hK:∀x y,D.K x y∈U) (hA:∀x,U≤ U.comap (D.A x)):
   U=⊤:=by
 have h2 (x y:V):U.comap ((D.A x).comp (D.A y))=⊤:=by
   let S:=U.comap ((D.A x).comp (D.A y))
   have ht:S.toAddSubgroup=⊤:=hd _
     (fun v=>hA x (hA y (hP v))) (fun v w=>hA x (hA y (hK v w)))
     (fun v w=>show D.A x (D.A y (D.A v w))∈U by rw[D.nil];exact U.zero_mem)
   exact top_unique fun w _=>show w∈S.toAddSubgroup by rw[ht];trivial
 have h1 (x:V):U.comap (D.A x)=⊤:=by
   let S:=U.comap (D.A x)
   have ht:S.toAddSubgroup=⊤:=hd _
     (fun v=>hA x (hP v)) (fun v w=>hA x (hK v w))
     (fun v w=>show w∈U.comap ((D.A x).comp (D.A v)) by rw[h2];trivial)
   exact top_unique fun w _=>show w∈S.toAddSubgroup by rw[ht];trivial
 have ht:U.toAddSubgroup=⊤:=hd _ hP hK
   (fun v w=>show w∈U.comap (D.A v) by rw[h1];trivial)
 exact top_unique fun w _=>show w∈U.toAddSubgroup by rw[ht];trivial
lemma Ng.onto (u:Ng D E) (hr:u.r=0) (he:E.Full) (hf:Surjective u.f):
   Surjective u.g:=by
 apply LinearMap.range_eq_top.mp
 apply generate he
 · intro x
   obtain⟨x,rfl⟩:=hf x
   exact⟨_,u.power x⟩
 · intro x y
   obtain⟨x,rfl⟩:=hf x
   obtain⟨y,rfl⟩:=hf y
   exact⟨D.K x y,by rw[u.comm,hr];simp⟩
 · intro v w hw
   obtain⟨v,rfl⟩:=hf v
   obtain⟨z,rfl⟩:=hw
   exact⟨_,u.action v z⟩
end Coord.WF
namespace Coord.Two
open WF Module
section
variable {p:ℕ} [hp:PP p]
abbrev V (p:ℕ):=Vec p 2
abbrev Z (p:ℕ):=Vec p 4
abbrev C (p:ℕ) [PP p]:Z p:=![1,0,0,0]
abbrev T (p:ℕ) [PP p]:Z p:=![0,1,0,0]
abbrev R (p:ℕ) [PP p]:Z p:=![0,0,1,0]
abbrev Q (p:ℕ) [PP p]:Z p:=![0,0,0,1]
lemma split4 (w:Z p):w=w 0•C p+w 1•T p+w 2•R p+w 3•Q p:=by
 ext i
 fin_cases i<;>simp[C,T,R,Q]
structure Data (p:ℕ) where
 k:Fp p
 h:Fp p
 a:Fp p
 b:Fp p
 e:Fp p
 zero:k*e=0
 right:e*h=e
 hasR:k≠0∨a≠0
 hasQ:h≠0∨b≠0
variable (F:Data p)
def act (x:V p) (w:Z p):Z p:=![0,x 0*w 0,F.k*x 0*w 1,F.h*x 1*w 0]
def pow (x:V p):Z p:=![0,F.e*x 1,F.a*x 0,F.b*x 1]
def com (x y:V p):Z p:=![area x y,0,0,0]
def model:WF p (V p) (Z p) where
 P:=(AddMonoidHom.mk' (pow F) (by
   intro x y;ext k;fin_cases k<;>simp[pow]<;>ring)).toZModLinearMap p
 K:=bi com (by
   intro x y z;ext k;fin_cases k<;>simp[com,area]<;>ring) (by
   intro x y z;ext k;fin_cases k<;>simp[com,area]<;>ring)
 A:=bi (act F) (by
   intro x y z;ext k;fin_cases k<;>simp[act]<;>ring) (by
   intro x y z;ext k;fin_cases k<;>simp[act]<;>ring)
 alt x:=by
   change com x x=0
   ext k;fin_cases k<;>simp[com,area]<;>ring
 acts x y:=by
   change act F x (pow F y)=0
   ext i;fin_cases i<;>simp[-mul_eq_zero,act,pow]
   linear_combination x 0*y 1*F.zero
 commute x y z:=by
   change act F x (act F y z)=act F y (act F x z)
   ext k;fin_cases k<;>simp[act]<;>ring
 jac x y z:=by
   change act F x (com y z)=-act F z (com x y)+act F y (com x z)
   ext k;fin_cases k<;>simp[com,area,act]<;>ring
 nil x y z w:=by
   change act F x (act F y (act F z w))=0
   ext k;fin_cases k<;>simp[act]
lemma mP (x:V p):(model F).P x=pow F x:=rfl
lemma mK (x y:V p):(model F).K x y=com x y:=rfl
lemma mA (x:V p) (w:Z p):(model F).A x w=act F x w:=rfl
lemma full:(model F).Full:=by
 intro U hP hK hA
 let S:=AddSubgroup.toZModSubmodule p U
 have hc:C p∈S:=by
   have he:(model F).K (X2 p) (Y2 p)=C p:=by simp[mK,com,area,X2,Y2,C]
   rw[←he];exact hK _ _
 have ht:T p∈S:=by
   have he:(model F).A (X2 p) (C p)=T p:=by simp[mA,act,X2,T,C]
   rw[←he];exact hA _ _
 have hr:R p∈S:=by
   rcases F.hasR with h|h
   · have he:(model F).A (X2 p) (T p)=F.k•R p:=by
       ext i;fin_cases i<;>simp[mA,act,X2,T,R]
     apply (S.smul_mem_iff h).mp
     rw[←he];exact hA _ _
   · have he:(model F).P (X2 p)=F.a•R p:=by
       ext i;fin_cases i<;>simp[mP,pow,X2,R]
     apply (S.smul_mem_iff h).mp
     rw[←he];exact hP _
 have hq:Q p∈S:=by
   rcases F.hasQ with h|h
   · have he:(model F).A (Y2 p) (C p)=F.h•Q p:=by
       ext i;fin_cases i<;>simp[mA,act,Y2,C,Q]
     apply (S.smul_mem_iff h).mp
     rw[←he];exact hA _ _
   · have he:(model F).P (Y2 p)=F.e•T p+F.b•Q p:=by
       ext i;fin_cases i<;>simp[mP,pow,Y2,T,Q]
     apply (S.smul_mem_iff h).mp
     apply (S.add_mem_iff_right (S.smul_mem F.e ht)).mp
     rw[←he];exact hP _
 refine top_unique fun w _=>?_
 change w∈S
 rw[split4 w]
 exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hc) (S.smul_mem _ ht))
   (S.smul_mem _ hr)) (S.smul_mem _ hq)
lemma moving:(model F).A≠0:=by
 intro he
 have ht:(model F).A (X2 p) (C p)=T p:=by simp[mA,act,X2,T,C]
 rw[he] at ht
 exact on0 (show (1:Fp p)=0 from cf' ht.symm 1)
end
end Coord.Two
namespace Coord.Two
open WF Module
section
variable {p:ℕ} [hp:PP p] (F:Data p)
def row {n:ℕ} (i:Fin n):Dual (Fp p) (Vec p n):=LinearMap.proj i
@[simp] lemma XE {n:ℕ} (i:Fin n) (x:Vec p n):row i x=x i:=rfl
lemma XF {n:ℕ} (i:Fin n):(row i:Dual (Fp p) (Vec p n))≠0:=by
 intro h
 have he:row i (fun _=>(1:Fp p))=0:=by rw[h];rfl
 exact on0 he
def mix (s t:Fp p):Dual (Fp p) (Z p):=row 1+s•row 2+t•row 3
def slope (t:Fp p):Dual (Fp p) (V p):=row 0+(t*F.h)•row 1
lemma unit (t:Fp p):slope F t (X2 p)=1:=by simp[slope,X2]
lemma step (s t:Fp p) (hs:F.k*s=0):
   (model F).Step (slope F t) (mix s t) (row 0):=by
 intro x w
 simp[mix,slope,mA,act]
 linear_combination x 0*w 1*hs
lemma cuts:(model F).Cuts:=by
 have hr:(model F).Good (row 2):=by
   refine⟨row 0,XF _,?_,?_,?_⟩
   · intro x hx;simp only[XE] at hx;simp[mP,pow,hx]
   · intro x y _ _;rfl
   · intro x w hx;simp only[XE] at hx;simp[mA,act,hx]
 have hq:(model F).Good (row 3):=by
   refine⟨row 1,XF _,?_,?_,?_⟩
   · intro x hx;simp only[XE] at hx;simp[mP,pow,hx]
   · intro x y _ _;rfl
   · intro x w hx;simp only[XE] at hx;simp[mA,act,hx]
 have hc:(model F).Good (row 0):=by
   refine⟨row 0,XF _,fun _ _=>rfl,?_,fun _ _ _=>rfl⟩
   intro x y hx hy;simp only[XE] at hx hy
   simp[mK,com,area,hx,hy]
 have hs:∃s t:Fp p,F.k*s=0∧F.e+t*F.b=s*F.a*(t*F.h):=by
   by_cases h:F.e=0
   · exact⟨0,0,by simp,by simp[h]⟩
   by_cases hb:F.b=0
   · have hk:=(me0.mp F.zero).resolve_right h
     have ha:=F.hasR.resolve_left (not_not.mpr hk)
     exact⟨F.e/F.a,1,by simp[hk],by rw[dmc _ ha,om1,om1,F.right,hb];ring⟩
   · exact⟨0,-F.e/F.b,by simp,by rw[dmc _ hb];ring⟩
 obtain⟨s,t,hk,he⟩:=hs
 have ht:(model F).Good (mix s t):=by
   refine⟨slope F t,fun hz=>by have:=unit F t;simp[hz] at this,?_,?_,?_⟩
   · intro x hx
     simp[slope] at hx
     simp[mix,mP,pow]
     linear_combination s*F.a*hx+x 1*he
   · intro x y _ _;simp[mix,mK,com]
   · intro x w hx;rw[step F s t hk,hx,zm0]
 intro w hw
 have hz:=hw _ ht
 have h2:w 2=0:=hw _ hr
 have h3:w 3=0:=hw _ hq
 ext i;fin_cases i
 · exact hw _ hc
 · simpa[mix,h2,h3] using hz
 · exact h2
 · exact h3
lemma bad (hk:F.k=0):
   ∃s t,¬ (model F).Good (mix s t):=by
 by_contra! h
 have he (s t:Fp p):F.e+t*F.b=s*F.a*(t*F.h):=by
   have hn:slope F t≠0:=fun hz=>by have:=unit F t;simp[hz] at this
   have ho:=(step F s t (by rw[hk,zm0])).on (XF _) hn (h s t)
   have hy:=ho.1 ![-(t*F.h),1] (by simp[slope])
   simp[mix,mP,pow] at hy
   linear_combination hy
 have ha:=F.hasR.resolve_left (not_not.mpr hk)
 have hb:F.b=0:=by linear_combination he 0 1-he 0 0
 have ht:F.a*F.h=0:=by linear_combination he 0 1-he 1 1
 exact mn0 ha (F.hasQ.resolve_right (not_not.mpr hb)) ht
end
end Coord.Two
namespace Coord.Two
open WF Module
section
variable {p:ℕ} [hp:PP p] (F:Data p)
lemma on_y {W:Type} [AddCommGroup W] [Module (Fp p) W]
   {D:WF p (V p) W} {l:Dual (Fp p) W} {f:Dual (Fp p) (V p)}
   (ho:D.On l f) {x y:V p} {z:W} (hx:l (D.A x z)≠0) (hy:l (D.A y z)=0):
   f y=0:=by
 have he:=ho.2.2 (f y•x-f x•y) z (by simp[mc'])
 rw[mS',ms',ms',lsb,lsp,lsp,
   mS',ms',ms',hy,sz0,s0',sm'] at he
 exact (me0.mp he).resolve_right hx
lemma miss (hk:F.k≠0):(model F).Miss (spn (Fp p) {Q p-R p}):=by
 refine⟨R p,?_,?_⟩
 · intro h
   obtain⟨t,ht⟩:=ssl'.mp h
   have hz:=cf' ht 3
   simp[Q,R] at hz
   have he:=cf' ht 2
   simp[Q,R,hz] at he
 rintro l ⟨f,_,ho⟩ hl
 by_contra hr
 have hq:=hl (Q p-R p) (sss' (Set.mem_singleton _))
 rw[mS',sez] at hq
 have ha:(model F).A (X2 p) (T p)=F.k•R p:=by
   ext i;fin_cases i<;>simp[mA,act,X2,T,R]
 have hb:(model F).A (Y2 p) (T p)=0:=by
   ext i;fin_cases i<;>simp[mA,act,Y2,T]
 have hy:f (Y2 p)=0:=on_y ho (x:=X2 p) (z:=T p)
   (by rw[ha,ms',sm'];exact mn0 hk hr) (by rw[hb,m0'])
 rcases F.hasQ with h|h
 · have he:=ho.2.2 _ (C p) hy
   have ht:(model F).A (Y2 p) (C p)=F.h•Q p:=by
     ext i;fin_cases i<;>simp[mA,act,Y2,C,Q]
   rw[ht,ms',sm',hq] at he
   exact mn0 h hr he
 · have he:=ho.1 _ hy
   have hz:=(me0.mp F.zero).resolve_left hk
   have ht:(model F).P (Y2 p)=F.b•Q p:=by
     ext i;fin_cases i<;>simp[mP,pow,Y2,Q,hz]
   rw[ht,ms',sm',hq] at he
   exact mn0 h hr he
lemma valid [Be p] (h5:5≤ p):(Mu.pack (model F)).Mv:=by
 have ho:nC (model F).Ring=p^6:=by rw[WF.card,vcard,vcard,←pad]
 have hw:nC (Z p)≤ p^4:=(vcard p 4).le
 refine⟨full F,?_⟩
 by_cases hk:F.k=0
 · obtain⟨s,t,hh⟩:=bad F hk
   exact (step F s t (by rw[hk,zm0])).root (fun _ _=>rfl)
     (XF _) (unit F t) hh h5 ho hw (full F) (cuts F)
 · refine Dh (D:=model F) h5 ho hw (full F) (cuts F) ?_ (miss F hk)
   intro x w hw
   obtain⟨t,rfl⟩:=ssl'.mp hw
   have hz:(model F).A x (Q p-R p)=0:=by
     ext i;fin_cases i<;>simp[mA,act,Q,R]
   rw[Submodule.mem_comap,ms',hz,sz0]
   exact Submodule.zero_mem _
end
end Coord.Two
namespace Coord.Two
open WF Module
section
variable {p:ℕ} [hp:PP p] {F G:Data p}
structure Dp (F G:Data p) where
 u:WF.Ng (model F) (model G)
 hf:Bijective u.f
 hg:Bijective u.g
namespace Dp
variable (E:Dp F G)
abbrev f:=E.u.f
abbrev g:=E.u.g
abbrev d:=E.g (C p) 0
lemma action (v:V p) (w:Z p):E.g (act F v w)=act G (E.f v) (E.g w):=E.u.action _ _
lemma power (v:V p):E.g (pow F v)=pow G (E.f v):=E.u.power _
lemma g0 (w:Z p):E.g w 0=E.d*w 0:=by
 obtain⟨v,hv⟩:=E.hf.2 (X2 p)
 change E.f v=X2 p at hv
 have ht:act F v w=w 0•act F v (C p)+w 1•act F v (T p):=by
   ext i;fin_cases i<;>simp[act,C,T]<;>ring
 have hT:E.g (T p) 0=0:=by
   have hh:=E.action (X2 p) (C p)
   rw[show act F (X2 p) (C p)=T p by simp[act,X2,C,T]] at hh
   rw[hh];rfl
 have he:=E.action v w
 rw[ht,mA',ms',ms',E.action,E.action,hv] at he
 simpa[act,hT,X2,mc',eq_comm,d] using cf' he 1
lemma dne:E.d≠0:=by
 obtain⟨w,hw⟩:=E.hg.2 (C p)
 change E.g w=C p at hw
 intro h
 have he:=E.g0 w
 simp[hw,h,C] at he
lemma det:E.d=area (E.f (X2 p)) (E.f (Y2 p)):=by
 have h:=E.u.comm (X2 p) (Y2 p)
 rw[show (model F).K (X2 p) (Y2 p)=C p by simp[mK,com,area,X2,Y2,C]] at h
 simpa[mK,com,mA,act] using cf' h 0
lemma gT:E.g (T p)=act G (E.f (X2 p)) (E.g (C p)):=by
 rw[←E.action];simp[act,X2,C,T]
lemma gQ:F.h•E.g (Q p)=act G (E.f (Y2 p)) (E.g (C p)):=by
 rw[←E.action,←ms']
 congr 1
 ext i;fin_cases i<;>simp[act,Y2,C,Q]
lemma fY:E.f (Y2 p) 0=0:=by
 have hy:=cf' E.gQ 1
 change F.h*E.g (Q p) 1=E.f (Y2 p) 0*E.d at hy
 by_cases h:F.h=0
 · exact (me0.mp (hy.symm.trans (by rw[h,zm0]))).resolve_right E.dne
 by_cases hk:G.k=0
 · have ht:E.g (Q p) 2=0:=by
     have hh:=cf' E.gQ 2
     change F.h*E.g (Q p) 2=G.k*_*_ at hh
     rw[hk,zm0,zm0] at hh
     exact (me0.mp hh).resolve_left h
   have he:=E.power (Y2 p)
   have hh:pow F (Y2 p)=F.e•T p+F.b•Q p:=by
     ext i;fin_cases i<;>simp[pow,Y2,T,Q]
   rw[hh,mA',ms',ms',E.gT] at he
   have hz:G.a*E.f (Y2 p) 0=0:=by
     simpa[pow,act,ht,hk] using cf' he.symm 2
   exact (me0.mp hz).resolve_left (G.hasR.resolve_left (not_not.mpr hk))
 · obtain⟨x,hx⟩:=E.hf.2 (X2 p)
   change E.f x=X2 p at hx
   have he:=E.action x (act F (Y2 p) (C p))
   have hz:act F x (act F (Y2 p) (C p))=0:=by
     ext i;fin_cases i<;>simp[act,Y2,C]
   rw[hz,m0',E.action,hx] at he
   have hh:G.k*1*(E.f (Y2 p) 0*E.d)=0:=cf' he.symm 2
   simpa[hk,E.dne] using hh
lemma d_eq:E.d=E.f (X2 p) 0*E.f (Y2 p) 1:=by rw[E.det,area,E.fY,mu0,s0']
lemma xne:E.f (X2 p) 0≠0:=by have hh:=E.dne;rw[E.d_eq] at hh;exact left_ne_zero_of_mul hh
lemma yne:E.f (Y2 p) 1≠0:=by have hh:=E.dne;rw[E.d_eq] at hh;exact right_ne_zero_of_mul hh
include E
lemma Ds:F.h=0↔G.h=0:=by
 have he:=ca' (fun z=>z=0) E.gQ
 have hq:E.g (Q p)≠0:=by
   intro hz
   have hv:=E.hg.1 (hz.trans E.g.map_zero.symm)
   exact on0 (show (1:Fp p)=0 from cf' hv 3)
 have hz:act G (E.f (Y2 p)) (E.g (C p))=0↔G.h=0:=by
   constructor
   · intro h
     have ht:G.h*E.f (Y2 p) 1*E.d=0:=cf' h 3
     simpa[E.yne,E.dne] using ht
   · intro h;ext i;fin_cases i<;>simp[act,E.fY,h]
 exact (show F.h=0↔F.h•E.g (Q p)=0 by simp[hq]).trans ((Iff.of_eq he).trans hz)
lemma XG:F.k=0↔G.k=0:=by
 have he:=E.action (X2 p) (T p)
 rw[E.gT] at he
 have h1:act F (X2 p) (T p)=0↔F.k=0:=by
   constructor
   · intro h;simpa[act,X2,T] using cf' h 2
   · intro h;ext i;fin_cases i<;>simp[act,X2,T,h]
 have h2:act G (E.f (X2 p)) (act G (E.f (X2 p)) (E.g (C p)))=0↔G.k=0:=by
   constructor
   · intro h
     have ht:G.k*E.f (X2 p) 0*(E.f (X2 p) 0*E.d)=0:=cf' h 2
     simpa[E.xne,E.dne] using ht
   · intro h;ext i;fin_cases i<;>simp[act,h]
 rw[←h1,←h2,←he]
 exact⟨fun h=>by rw[h,m0'],fun h=>E.hg.1 (h.trans E.g.map_zero.symm)⟩
end Dp
end
end Coord.Two
namespace Coord.Two.Dp
open WF Module
variable {p:ℕ} [hp:PP p] {F G:Data p} (E:Dp F G)
lemma py:F.e•E.g (T p)+F.b•E.g (Q p)=pow G (E.f (Y2 p)):=by
 rw[←E.power,←ms',←ms',←mA']
 congr 1
 ext i;fin_cases i<;>simp[pow,Y2,T,Q]
lemma px:F.a•E.g (R p)=pow G (E.f (X2 p)):=by
 rw[←E.power,←ms']
 congr 1
 ext i;fin_cases i<;>simp[pow,X2,R]
lemma e_eq (hh:F.h=1):G.e=E.f (X2 p) 0*E.f (X2 p) 0*F.e:=by
 have hq:=E.gQ
 rw[hh,os1] at hq
 have he:=E.py
 rw[E.gT,hq] at he
 have ht:F.e*(E.f (X2 p) 0*E.d)+F.b*(E.f (Y2 p) 0*E.d)=G.e*E.f (Y2 p) 1:=
   cf' he 1
 rw[E.fY,zm0,mu0,a0'] at ht
 apply mul_right_cancel₀ E.yne
 rw[←ht,E.d_eq];ring
include E
lemma XH (h:F.e=0) (h':G.e=0):F.b=0↔G.b=0:=by
 have he:=E.py
 rw[h,zs0,za'] at he
 have hq:E.g (Q p)≠0:=by
   intro hz
   have hv:=E.hg.1 (hz.trans E.g.map_zero.symm)
   exact on0 (show (1:Fp p)=0 from cf' hv 3)
 have hz:pow G (E.f (Y2 p))=0↔G.b=0:=by
   constructor
   · intro h
     have ht:G.b*E.f (Y2 p) 1=0:=cf' h 3
     exact (me0.mp ht).resolve_right E.yne
   · intro hb;ext i;fin_cases i<;>simp[pow,E.fY,h',hb]
 rw[←hz,←he]
 simp[hq]
lemma XI (h:F.k=1) (h':G.k=1):F.a=0↔G.a=0:=by
 have he:=E.action (X2 p) (T p)
 have ht:act F (X2 p) (T p)=R p:=by simp[act,X2,T,R,h]
 rw[ht,E.gT] at he
 have hr:E.g (R p) 2≠0:=by
   rw[he]
   change G.k*E.f (X2 p) 0*(E.f (X2 p) 0*E.d)≠0
   simp[h',E.xne,E.dne]
 have ha:F.a*E.g (R p) 2=G.a*E.f (X2 p) 0:=cf' E.px 2
 simpa[hr,E.xne] using Iff.of_eq (ca' (fun t=>t=0) ha)
end Coord.Two.Dp
namespace Coord.Two
section
open WF Module Tri
variable {p:ℕ} [hp:PP p]
abbrev XJ:=Option (Bool⊕ Bool)
abbrev XK:=Bool×Option Bool
abbrev Idx:=XJ⊕ XK
def sigma (n:Fp p) (i:Bool):Fp p:=(High.ee n (some i):Fp p)
lemma nonzero {n:Fp p} (hn:¬ IsSquare n) (i:Bool):sigma n i≠0:=
 High.eunit hn _
def sh (n:Fp p):XJ→ Data p
 | none=>⟨0,0,1,1,0,by simp,by simp,.inr on0,.inr on0⟩
 | some (.inl j)=>⟨0,1,1,flag p j,0,by simp,by simp,.inr on0,.inl on0⟩
 | some (.inr j)=>⟨0,1,1,0,sigma n j,by simp,by simp,.inr on0,.inl on0⟩
def lg (p:ℕ) [PP p]:XK→ Data p
 | (i,none)=>⟨1,0,flag p i,1,0,by simp,by simp,.inl on0,.inr on0⟩
 | (i,some j)=>⟨1,1,flag p i,flag p j,0,by simp,by simp,.inl on0,.inl on0⟩
def rep (n:Fp p):Idx→ Data p:=Sum.elim (sh n) (lg p)
lemma sh_k (n:Fp p) (i:XJ):(sh n i).k=0:=by rcases i with _|(_|_)<;>rfl
lemma lg_k (p:ℕ) [PP p] (i:XK):(lg p i).k=1:=by
 rcases i with⟨_,(_|_)⟩<;>rfl
lemma lg_a (p:ℕ) [PP p] (i:XK):(lg p i).a=flag p i.1:=by
 rcases i with⟨_,(_|_)⟩<;>rfl
lemma sh_h (n:Fp p) (i:Bool⊕ Bool):(sh n (some i)).h=1:=by cases i<;>rfl
lemma XL {n:Fp p} (hn:¬ IsSquare n) {i j:XJ}
   (E:Dp (sh n i) (sh n j)):i=j:=by
 have hh:=E.Ds
 rcases i with _|i<;>rcases j with _|j
 · rfl
 · exact (on0 ((sh_h _ j).symm.trans (hh.mp rfl))).elim
 · exact (on0 ((sh_h _ i).symm.trans (hh.mpr rfl))).elim
 have he:=E.e_eq (sh_h _ i)
 have ht:=E.xne
 cases i with
 | inl i=>
   cases j with
   | inl j=>
     have hb:flag p i=0↔flag p j=0:=E.XH rfl rfl
     rw[Eo hb]
   | inr j=>
     exact (nonzero hn j (he.trans (mu0 _))).elim
 | inr i=>
   cases j with
   | inl j=>exact (mn0 (mn0 ht ht) (nonzero hn i) he.symm).elim
   | inr j=>
     have hs:some i=some j:=High.Wp hn (some i) (some j) ht (by
       simp only[High.cc,Int.cast_one,om1]
       exact he)
     rw[Option.some.inj hs]
lemma XM {i j:XK} (E:Dp (lg p i) (lg p j)):i=j:=by
 have ha:=E.XI (lg_k _ i) (lg_k _ j)
 rw[lg_a,lg_a] at ha
 refine pe' (Eo ha) ?_
 have hh:=E.Ds
 rcases i with⟨i,_|i'⟩<;>rcases j with⟨j,_|j'⟩
 · rfl
 · exact (on0 (hh.mp rfl)).elim
 · exact (on0 (hh.mpr rfl)).elim
 · have hb:flag p i'=0↔flag p j'=0:=E.XH rfl rfl
   exact ca' some (Eo hb)
lemma inj {n:Fp p} (hn:¬ IsSquare n) {i j:Idx} (E:Dp (rep n i) (rep n j)):
   i=j:=by
 have hk:=E.XG
 rcases i with i|i<;>rcases j with j|j
 · exact ca' Sum.inl (XL hn (i:=i) (j:=j) E)
 · exact (on0 ((lg_k p j).symm.trans (hk.mp (sh_k n i)))).elim
 · exact (on0 ((lg_k p i).symm.trans (hk.mpr (sh_k n j)))).elim
 · exact ca' Sum.inr (XM (p:=p) (i:=i) (j:=j) E)
end
end Coord.Two
namespace Coord.Two
section
open Module WF
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 {D:WF p (V p) W} {x y:V p}
def cols (x y:V p):V p→ₗ[Fp p] V p where
 toFun z:=z 0•x+z 1•y
 map_add' z w:=by simp[as'];abel
 map_smul' t z:=by simp[ms0,sa']
lemma XN (x y v:V p):cols x y v=v 0•x+v 1•y:=rfl
lemma XO (x y u v:V p):area (cols x y u) (cols x y v)=area u v*area x y:=by
 simp[area,XN];ring
lemma XP (h:area x y≠0):Bijective (cols x y):=by
 apply (nbs _).mpr
 refine⟨fun w=>⟨![area w y/area x y,area x w/area x y],?_⟩,rfl⟩
 ext i
 fin_cases i<;>simp[XN]<;>field_simp<;>unfold area<;>ring
lemma dep (hy:y≠0) (h:area x y=0):∃t:Fp p,x=t•y:=by
 by_cases hz:y 0=0
 · have hn:y 1≠0:=fun hh=>hy (by rw[split2 y,hz,hh,zs0,zs0,za'])
   have hx:x 0=0:=by simpa[area,hz,hn] using h
   refine⟨x 1/y 1,?_⟩
   ext i;fin_cases i<;>simp[hz,hx,dmc _ hn]
 · refine⟨x 0/y 0,?_⟩
   ext i;fin_cases i<;>simp[dmc _ hz]
   field_simp
   unfold area at h
   linear_combination-h
lemma comp (hy:y≠0):∃x,area x y≠0:=by
 by_contra! hz
 have h0:=hz (Y2 p)
 have h1:=hz (X2 p)
 simp[Y2,X2,area] at h0 h1
 exact hy (by rw[split2 y,h0,h1,zs0,zs0,za'])
lemma basisK (D:WF p (V p) W) (x y u v:V p):
   D.K (cols x y u) (cols x y v)=area u v•D.K x y:=by
 rw[D.binary,XO,ms0,←D.binary x y]
def wt (c z r q:W):Z p→ₗ[Fp p] W where
 toFun w:=w 0•c+w 1•z+w 2•r+w 3•q
 map_add' x y:=by simp[as'];abel
 map_smul' t x:=by simp[ms0,sa']
structure Axes (D:WF p (V p) W) (F:Data p) (x y:V p) (r q:W):Prop where
 base:area x y≠0
 px:D.P x=F.a•r
 py:D.P y=F.e•D.A x (D.K x y)+F.b•q
 ay:D.A y (D.K x y)=F.h•q
 xx:D.A x (D.A x (D.K x y))=F.k•r
 yx:D.A y (D.A x (D.K x y))=0
 r0:∀u,D.A u r=0
 q0:∀u,D.A u q=0
namespace Axes
variable {F:Data p} {r q:W} (h:Axes D F x y r q)
include h
lemma power (v:V p):
   wt (D.K x y) (D.A x (D.K x y)) r q (pow F v)=D.P (cols x y v):=by
 rw[XN,mA',ms',ms',h.px,h.py]
 simp[wt,pow,sa',ssm,mc']
 abel
lemma action (v:V p) (w:Z p):
   wt (D.K x y) (D.A x (D.K x y)) r q (act F v w)=
   D.A (cols x y v) (wt (D.K x y) (D.A x (D.K x y)) r q w):=by
 rw[XN,mA',ms',ms',lap,lsp,
   lsp]
 simp[wt,act,h.r0,h.q0,h.ay,h.xx,h.yx,sa',ssm,mc',ma',mul_left_comm]
def morph:Ng (model F) D where
 f:=cols x y
 g:=wt (D.K x y) (D.A x (D.K x y)) r q
 r:=0
 power:=h.power
 action:=h.action
 comm u v:=by simp[basisK,wt,mK,com]
lemma iso [Finite W] (hd:D.Full) (hw:finrank (Fp p) W=4):
   Nonempty ((model F).Ring≃ₗ⁅ℤ⁆ D.Ring):=by
 have hf:=XP h.base
 have hg:=h.morph.onto rfl hd hf.2
 refine⟨h.morph.iso hf ((nbs _).mpr ⟨hg,?_⟩)⟩
 rw[vcard,vsize p W,hw]
end Axes
end
end Coord.Two
namespace Coord.Two
open WF Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
   {D:WF p (V p) W} {n:Fp p}
def XQ (n:Fp p) (D:WF p (V p) W):=
 ∃i:Idx,Nonempty ((model (rep n i)).Ring≃ₗ⁅ℤ⁆ D.Ring)
lemma relation [Finite W] (hw:finrank (Fp p) W=4)
   (hc:D.Cuts) (ha:D.A≠0) (hs:D.Wn):
   ∃x y,(x≠0∨y≠0)∧D.P y=D.A x (D.K (X2 p) (Y2 p)):=by
 obtain⟨l,m,f,x,hx,_,h,hm⟩:=EY hc ha
 let u:V p×V p→+W:=AddMonoidHom.mk' (fun t=>D.A t.1 (D.K (X2 p) (Y2 p))-D.P t.2)
   (by intro a b;simp only[Prod.fst_add,Prod.snd_add,mA',lap];abel)
 by_contra! hn
 have hi:Injective u:=by
   apply (injective_iff_map_eq_zero u).mpr
   rintro⟨a,b⟩ hab
   change D.A a (D.K (X2 p) (Y2 p))-D.P b=0 at hab
   by_contra hne
   have ht:a≠0∨b≠0:=by
     by_contra! hz
     exact hne (pe' hz.1 hz.2)
   exact hn a b ht (sez.mp hab).symm
 have hh:Bijective u:=by
   refine (nbi u).mpr ⟨hi,?_⟩
   rw[ncp,vcard,vsize p W,hw,←pad]
 apply hm
 ext w
 obtain⟨⟨a,b⟩,rfl⟩:=hh.2 w
 change m (D.A a (D.K (X2 p) (Y2 p))-D.P b)=0
 rw[mS',h.still hx hs,h.kills hx,s0']
lemma stretch (D:WF p (V p) W) (x y v:V p) (s:Fp p):
   D.A v (D.K (s•x) y)=(s*area x y)•D.A v (D.K (X2 p) (Y2 p)):=by
 rw[ms',lsp,D.binary x y,ms',ms',ms0]
lemma XR [Finite W] (h5:5≤ p) (hn:¬ IsSquare n)
   (hd:D.Full) (hw:finrank (Fp p) W=4) (hc:D.Cuts) (ha:D.A≠0)
   (hs:D.Wn):XQ n D:=by
 obtain⟨u,y,hu,h⟩:=relation hw hc ha hs
 by_cases hy:y=0
 · subst y
   obtain⟨x,hx⟩:=comp (hu.resolve_right (not_not.mpr rfl))
   have hz:D.A u (D.K x u)=0:=by
     rw[D.binary,ms',←h,m0',sz0]
   have ht:Axes D (sh n none) x u (D.P x) (D.P u):=
     ⟨hx,by simp[sh],by simp[sh],by simp[sh,hz],by rw[sh_k,zs0,hs],hs _ _ _,fun v=>D.acts v _,
       fun v=>D.acts v _⟩
   exact⟨.inl none,ht.iso hd hw⟩
 have build (x:V p) (hx:area x y≠0) (i:Bool⊕ Bool)
     (he:D.P y=(sh n (some i)).e•D.A x (D.K x y)+
       (sh n (some i)).b•D.A y (D.K x y)):XQ n D:=by
   have ht:Axes D (sh n (some i)) x y (D.P x) (D.A y (D.K x y)):=
     ⟨hx,by cases i<;>simp[sh],he,by rw[sh_h,os1],by rw[sh_k,zs0,hs],
       hs _ _ _,fun v=>D.acts v _,fun v=>hs _ _ _⟩
   exact⟨.inl (some i),ht.iso hd hw⟩
 by_cases hu':area u y=0
 · obtain⟨t,rfl⟩:=dep hy hu'
   obtain⟨x,hx⟩:=comp hy
   obtain⟨i,s,hs',he⟩:=FU (t/area x y)
   have hh:area (s•x) y=s*area x y:=by simp[area];ring
   apply build (s•x) (hh.symm▸mn0 hs' hx) (.inl i)
   simp only[sh,zs0,za',h,stretch]
   simp only[ms',lsp,ms0]
   rw[←ms0,←ms0,show flag p i*s*area x y=t by
     rw[mc' (flag p i),←he,dmc _ hx]]
 · obtain⟨i,s,hs',he⟩:=High.Wo h5 hn _ (inz hu')
   have hh:area (s⁻¹•u) y=s⁻¹*area u y:=by simp[area];ring
   apply build (s⁻¹•u) (by rw[hh];exact mn0 (inz hs') hu') (.inr i)
   simp only[sh,zs0,a0',sigma,←he,h,stretch]
   simp only[ms',lsp]
   rw[←ms0,←ms0,show s*s*(area u y)⁻¹*(s⁻¹*area u y)*s⁻¹=1 by
     field_simp,os1]
end Coord.Two
namespace Coord.Two
open WF Module
section
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
structure XS (D:WF p (V p) W) where
 l:Dual (Fp p) W
 m:Dual (Fp p) W
 n:Dual (Fp p) W
 f:Dual (Fp p) (V p)
 x:V p
 y:V p
 fx:f x=1
 fy:f y=0
 base:area x y≠0
 on_l:D.On l f
 a:D.Step f l m
 b:D.Step f m n
 st:D.EW n
 ne:n≠0
namespace XS
variable {D:WF p (V p) W} (L:XS D)
lemma get (hc:D.Cuts) (hs:¬D.Wn):Nonempty (XS D):=by
 unfold Wn at hs
 push Not at hs
 obtain⟨l,m,n,f,x,hx,hl,_,_,ha,hb,ht,hn⟩:=EZ hc hs
 let y:V p:=f (X2 p)•Y2 p-f (Y2 p)•X2 p
 refine⟨l,m,n,f,x,y,hx,by simp only[y,mS',ms',sm',mc',ss'],?_,hl,ha,hb,ht,hn⟩
 have hy:area x y=f x:=by
   conv_rhs=>rw[split2 x,mA',ms',ms']
   simp[area,y,X2,Y2]
 rw[hy,hx]
 exact on0
abbrev c:=D.K L.x L.y
abbrev z:=D.A L.x L.c
abbrev r:=D.A L.x L.z
abbrev t:=D.A L.y L.c
def Dark (w:W):=L.n w=0∧L.m w=0∧L.l w=0
lemma nc (hd:D.Full):L.n L.c≠0:=by
 intro hz
 have hk:L.n (D.K (X2 p) (Y2 p))=0:=by
   unfold c at hz
   rw[D.binary,ms',sm'] at hz
   exact (me0.mp hz).resolve_left L.base
 apply L.ne
 ext w
 exact Mp hd L.n (L.b.kills L.fx) (by intro x y;rw[D.binary,ms',hk,sz0]) L.st w
lemma dt:L.Dark L.t:=by
 exact⟨L.st _ _,by rw[t,L.b,L.fy,zm0],by rw[t,L.a,L.fy,zm0]⟩
lemma dp:L.Dark (D.P L.y):=⟨L.b.kills L.fx _,L.a.kills L.fx _,L.on_l.1 _ L.fy⟩
lemma closed (v:V p) {w:W} (h:L.Dark w):L.Dark (D.A v w):=
 ⟨L.st _ _,by rw[L.b,h.1,mu0],by rw[L.a,h.2.1,mu0]⟩
lemma something (hd:D.Full) (hn:¬ D.EU) (ht:L.t=0):D.P L.y≠0:=by
 intro hy
 have ha (w:W):D.A L.y w=0:=by
   have h0:D.A L.y (D.K (X2 p) (Y2 p))=0:=by
     unfold t c at ht
     rw[D.binary,ms'] at ht
     exact (sz'.mp ht).resolve_left L.base
   have hk (x y:V p):D.A L.y (D.K x y)=0:=by rw[D.binary,ms',h0,sz0]
   apply Mp hd (D.A L.y) (D.acts _) hk _ w
   intro v z
   apply Mp hd ((D.A L.y).comp (D.A v)) (by simp[D.acts]) _ (D.nil _ _) z
   intro x y
   rw[lcp,D.commute,hk,m0']
 have sp (v:V p) (hv:L.f v=0):∃a:Fp p,v=a•L.y:=by
   obtain⟨u,rfl⟩:=(XP L.base).2 v
   simp[XN,L.fx,L.fy] at hv
   exact⟨u 1,by rw[XN,hv,zs0,za']⟩
 apply hn
 refine⟨L.f,fun h=>by have:=L.fx;simp[h] at this,?_,?_,?_⟩
 · intro v hv
   obtain⟨s,rfl⟩:=sp v hv
   rw[ms',hy,sz0]
 · intro v u hv hu
   obtain⟨s,rfl⟩:=sp v hv
   obtain⟨b,rfl⟩:=sp u hu
   rw[ms' D.K,lsp,ms',D.alt,sz0,sz0]
 · intro v w hv
   obtain⟨s,rfl⟩:=sp v hv
   rw[ms',lsp,ha,sz0]
end XS
end
end Coord.Two
namespace Coord.Two.XS
open WF Module
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 [Finite W] {D:WF p (V p) W} (L:XS D) {q:W}
lemma line (hw:finrank (Fp p) W=4) (hc:D.Cuts)
   (hq:L.Dark q) (hne:q≠0) {w:W} (h:L.Dark w):∃d:Fp p,w=d•q:=by
 obtain⟨g,_,hg⟩:∃g,D.Good g∧g q≠0:=by
   by_contra! hn
   exact hne (hc q hn)
 have hu:=L.a.surj3 L.b L.st L.ne L.fx
 have he:((L.n.prod L.m).prod L.l) q=0:=pe' (pe' hq.1 hq.2.1) hq.2.2
 have hi:=Db (Da hu he hg) (by simp[finrank_prod,hw])
 refine⟨g w/g q,hi ?_⟩
 have hz:((L.n.prod L.m).prod L.l) w=0:=pe' (pe' h.1 h.2.1) h.2.2
 apply pe'
 · change ((L.n.prod L.m).prod L.l) w=((L.n.prod L.m).prod L.l) (_•q)
   rw[hz,ms',he,sz0]
 · change g w=g (_•q)
   rw[ms',sm',dmc _ hg]
lemma fixed (hw:finrank (Fp p) W=4) (hc:D.Cuts)
   (hq:L.Dark q) (hne:q≠0) (v:V p):D.A v q=0:=by
 obtain⟨d,hd⟩:=L.line hw hc hq hne (L.closed v hq)
 have ht:=D.nil v v v q
 rw[hd,ms',hd,ms',ms',hd] at ht
 by_cases hz:d=0
 · rw[hd,hz,zs0]
 simp[hz,hne] at ht
lemma splitP (hd:D.Full) (hw:finrank (Fp p) W=4) (hc:D.Cuts)
   (hq:L.Dark q) (hne:q≠0):
   ∃a d:Fp p,D.P L.x=a•L.r+d•q:=by
 have hn:L.l L.r≠0:=by rw[r,z,L.a,L.b,L.fx,om1,om1];exact L.nc hd
 let a:=L.l (D.P L.x)/L.l L.r
 have ht:L.Dark (D.P L.x-a•L.r):=by
   refine⟨?_,?_,?_⟩
   · rw[mS',ms',L.b.kills L.fx,r,L.st,sz0,s0']
   · rw[mS',ms',L.a.kills L.fx,r,L.b,z,L.st,mu0,sz0,s0']
   · rw[mS',ms',sm',show a*L.l L.r=_ from dmc _ hn,ss']
 obtain⟨d,he⟩:=L.line hw hc hq hne ht
 exact⟨a,d,by rw[acm];exact sub_eq_iff_eq_add.mp he⟩
end Coord.Two.XS
namespace Coord.Two.XS
open WF Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 [Finite W] {D:WF p (V p) W} (L:XS D)
lemma XT (hw:finrank (Fp p) W=4) (hc:D.Cuts) (ht:L.t≠0)
   {a d:Fp p} (hx:D.P L.x=a•L.r+d•L.t) (hy:D.P L.y=0):d=0:=by
 obtain⟨g,⟨u,hu,ho⟩,hg⟩:∃g,D.Good g∧g L.t≠0:=by
   by_contra! hn
   exact ht (hc L.t hn)
 have hy':u L.y≠0:=fun hz=>hg (ho.2.2 _ _ hz)
 have hr:g L.r=0:=by
   by_contra hr
   apply hy'
   apply on_y ho (x:=L.x) (z:=L.z) hr
   rw[z,D.commute L.y L.x,show D.A L.y L.c=L.t from rfl,
     L.fixed hw hc L.dt ht,m0']
 have hp':=ho.1 (u L.y•L.x-u L.x•L.y) (by simp[mc'])
 rw[mS',ms',ms',hx,hy,sz0,s0',ms',mA',ms',ms',
   hr,sz0,za',sm',sm'] at hp'
 exact (me0.mp ((me0.mp hp').resolve_left hy')).resolve_right hg
lemma choose (hd:D.Full) (hw:finrank (Fp p) W=4) (hc:D.Cuts) (hn:¬D.EU):
   ∃(x:V p) (q:W) (h a b:Fp p),(h=0∧b=1∨h=1)∧
     area x L.y≠0∧D.A L.y (D.K x L.y)=h•q∧
     D.P x=a•D.A x (D.A x (D.K x L.y))∧D.P L.y=b•q∧
     (∀v,D.A v q=0):=by
 obtain⟨q,h,b,hh,he,hy,hq,hne⟩:∃(q:W) (h b:Fp p),
     (h=0∧b=1∨h=1)∧L.t=h•q∧D.P L.y=b•q∧L.Dark q∧q≠0:=by
   by_cases ht:L.t=0
   · exact⟨D.P L.y,0,1,.inl ⟨rfl,rfl⟩,by rw[ht,zs0],(os1 _ _).symm,
       L.dp,L.something hd hn ht⟩
   obtain⟨b,hb⟩:=L.line hw hc L.dt ht L.dp
   exact⟨L.t,1,b,.inr rfl,(os1 _ _).symm,hb,L.dt,ht⟩
 obtain⟨a,d,hx⟩:=L.splitP hd hw hc hq hne
 have hz:=L.fixed hw hc hq hne
 have h0 (v:V p):D.A v L.t=0:=by rw[he,ms',hz,sz0]
 obtain⟨s,hs⟩:∃s:Fp p,d+s*b=0:=by
   by_cases hb:b=0
   · have hh':=hh.resolve_left fun h=>on0 (h.2.symm.trans hb)
     rw[hh',os1] at he
     rw[hb,zs0] at hy
     rw[←he] at hx
     exact⟨0,by rw[L.XT hw hc (he.symm▸hne) hx hy,zm0,za']⟩
   exact⟨-d/b,by rw[dmc _ hb,add_neg_cancel]⟩
 have hk:D.K (L.x+s•L.y) L.y=L.c:=by
   rw[mA',ms',lap,lsp,D.alt,sz0,a0']
 refine⟨L.x+s•L.y,q,h,a,b,hh,?_,by rw[hk];exact he,?_,hy,hz⟩
 · rw[show area (L.x+s•L.y) L.y=area L.x L.y by simp[area];ring]
   exact L.base
 · have h1:D.A L.y L.z=0:=by rw[z,D.commute];exact h0 _
   have hr:D.A (L.x+s•L.y) (D.A (L.x+s•L.y) L.c)=L.r:=by
     rw[mA',ms',lap,lap,lsp,
       lsp]
     change D.A L.x (L.z+s•L.t)+s•D.A L.y (L.z+s•L.t)=L.r
     rw[mA',ms',mA',ms',h0,h0,h1,sz0,a0',a0',sz0,a0']
   rw[hk,hr,mA',ms',hx,hy,add_assoc,ssm,←as',hs,zs0,a0']
end Coord.Two.XS
namespace Coord.Two
open WF Module Tri
variable {p:ℕ} [hp:PP p] {W:Type} [AddCommGroup W] [Module (Fp p) W]
 [Finite W] {D:WF p (V p) W}
lemma factors {h a b:Fp p} (hh:h=0∧b=1∨h=1):
   ∃(i:XK) (s v:Fp p),s≠0∧v≠0∧(lg p i).h=h∧
     (lg p i).a*(s*(s*(s*v)))=s*a∧(lg p i).b*(v*(s*v))=v*b:=by
 obtain⟨i,u,hu,he⟩:=FU a
 obtain⟨j,t,ht,hj,hb⟩:∃(j:Option Bool) (t:Fp p),t≠0∧
     (lg p (i,j)).h=h∧b=t*(lg p (i,j)).b:=by
   rcases hh with⟨rfl,rfl⟩|rfl
   · exact⟨none,1,on0,rfl,by simp[lg]⟩
   obtain⟨j,t,ht,hb⟩:=FU b
   exact⟨some j,t,ht,rfl,hb⟩
 refine⟨(i,j),u/t,t/(u/t),div_ne_zero hu ht,div_ne_zero ht (div_ne_zero hu ht),hj,?_,?_⟩
 · rw[lg_a,he]
   dsimp only
   field_simp
 · rw[hb]
   field_simp
lemma XU (n:Fp p) (hd:D.Full) (hw:finrank (Fp p) W=4) (hc:D.Cuts)
   (hn:¬ D.EU) (hs:¬D.Wn):XQ n D:=by
 obtain⟨L⟩:=XS.get hc hs
 obtain⟨x,q,h,a,b,hh,ha,ht,hx,hy,hz⟩:=L.choose hd hw hc hn
 obtain⟨i,s,v,hs,hv,hi,he,hb⟩:=factors (a:=a) hh
 let y:=L.y
 let r:=D.A x (D.A x (D.K x y))
 let X:=s•x
 let Y:=v•y
 let r':=(s*(s*(s*v)))•r
 let q':=(v*(s*v))•q
 have hk:D.K X Y=(s*v)•D.K x y:=by
   unfold X Y
   rw[ms' D.K,lsp,ms',ms0]
 have ht':D.A Y (D.K X Y)=(lg p i).h•q':=by
   rw[hk,hi]
   unfold Y y q'
   rw[ms' D.A,lsp,ms',ht,ssm,ssm,ssm]
   rw[show v*(s*v)*h=h*(v*(s*v)) by ring]
 have he' (j:XK):(lg p j).e=0:=by rcases j with⟨_,(_|_)⟩<;>rfl
 refine⟨.inr i,?_⟩
 have hh':Axes D (lg p i) X Y r' q':=by
   refine⟨?_,?_,?_,ht',?_,?_,?_,?_⟩
   · rw[show area X Y=s*v*area x L.y by simp[area,X,Y,y];ring]
     exact mn0 (mn0 hs hv) ha
   · unfold X r' r y
     rw[ms',hx,ssm,ssm,he]
   · rw[he',zs0,za']
     unfold Y q' y
     rw[ms',hy,ssm,ssm,hb]
   · rw[lg_k,os1,hk]
     simp[X,r',r,ssm,ma',mul_left_comm,mc']
   · rw[D.commute,ht',ms']
     unfold q'
     rw[ms',hz,sz0,sz0]
   · intro u;unfold r' r;rw[ms',D.nil,sz0]
   · intro u;unfold q';rw[ms',hz,sz0]
 exact hh'.iso hd hw
end Coord.Two
namespace Coord
open Module Two
variable {p:ℕ} [hp:PP p] [b:Be p]
include b in
lemma Two.cover {W:Type} [AddCommGroup W] [Module (Fp p) W] [Finite W]
   (n:Fp p) (hn:¬ IsSquare n) (h5:5≤ p) {D:WF p (Two.V p) W}
   (hv:(Mu.pack D).Mv) (ha:D.A≠0):XQ n D:=by
 have hh:=Mu.My hv
 change 2+finrank (Fp p) W=6 at hh
 have hw:finrank (Fp p) W=4:=by omega
 by_cases hs:D.Wn
 · exact XR h5 hn hv.1 hw hv.cuts ha hs
 · exact XU n hv.1 hw hv.cuts (WF.EV h5 hv.2.1 hv.1 hv.cuts) hs
theorem binary_count (p:ℕ) [PP p] [b':Be p] (h5:5≤ p):
   MB (fun B:Mu p=>B.d=2∧B.data.A≠0) 11:=by
 obtain⟨n,hn⟩:=High.nsq h5
 refine⟨Two.Idx,inferInstance,fun i=>Mu.pack (model (rep n i)),?_,?_,?_,?_⟩
 · rw[ncf];decide
 · exact fun i=>⟨valid _ h5,rfl,moving _⟩
 · rintro i j ⟨e⟩
   obtain⟨u,hf,hg⟩:=WF.Nr (full (rep n i)) (full (rep n j)) e
   exact Two.inj hn ⟨u,hf,hg⟩
 · rintro⟨d,W,D⟩ hv ⟨hd,ha⟩
   change d=2 at hd
   subst d
   exact Two.cover n hn h5 (D:=D) hv ha
end Coord
end ExG
end
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17902.main := by
 intro p hp h5
 letI:Fact p.Prime:=⟨hp⟩
 letI:ExG.Be p:=ExG.bridgeOf p h5
 exact ExG.combined h5 (ExG.Coord.XD h5 (ExG.Orbits.four_count p h5)
   (ExG.Coord.binary_count p h5)) (ExG.high_count p h5)
