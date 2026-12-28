import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Four distinct seven-node carriers

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
-/

section
open Finset
open scoped Classical
namespace FourGrid
variable {α:Type} [DecidableEq α]

theorem bound_on_lines {C:Finset α} {D:Finset (Finset α)}
    (sub:C⊆D.biUnion id) (one:∀ a∈D,(C∩a).card≤1) :
    C.card≤D.card:=by
  have sb:C⊆D.biUnion (fun a=>C∩a):=by
    intro x hx
    obtain ⟨a,ha,xa⟩:=mem_biUnion.mp (sub hx)
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hx,xa⟩⟩
  calc
    _≤_:=card_le_card sb
    _≤∑ a∈D,(C∩a).card:=card_biUnion_le
    _≤∑ _a∈D,1:=sum_le_sum one
    _=D.card:=by simp

theorem forced {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    {K:Finset (Finset α)} (kd:K⊆D)
    (small:∀ a∈K,(Z∩a).card≤1) :
    let P:=Z∩K.biUnion id
    P.card≤K.card∧
    ∀ C:Finset α,(∀ a∈D,(C∩a).card≤1)→
      (C∩Z).card + K.card≤5 + (C∩P).card:=by
  intro P
  constructor
  · apply bound_on_lines (show P⊆K.biUnion id from inter_subset_right)
    intro a ha
    exact (card_le_card (inter_subset_inter_right (show P⊆Z from inter_subset_left))).trans
      (small a ha)
  intro C hc
  let B:=(C∩Z) \ (C∩P)
  have sub:B⊆(D \ K).biUnion id:=by
    intro x hx
    obtain ⟨xz,np⟩:=mem_sdiff.mp hx
    obtain ⟨xc,xz⟩:=mem_inter.mp xz
    obtain ⟨a,ha,xa⟩:=mem_biUnion.mp (cover xz)
    refine mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun ak=>np ?_⟩,xa⟩
    exact mem_inter.mpr ⟨xc,mem_inter.mpr ⟨xz,mem_biUnion.mpr ⟨a,ak,xa⟩⟩⟩
  have bd:=bound_on_lines sub (by
    intro a ha
    have bs:B⊆C:=sdiff_subset.trans inter_subset_left
    exact (card_le_card (inter_subset_inter_right bs)).trans (hc a (mem_sdiff.mp ha).1))
  have sz:B.card + (C∩P).card=(C∩Z).card:=
    card_sdiff_add_card_eq_card (inter_subset_inter_left (show P⊆Z from inter_subset_left))
  have:=card_sdiff_add_card_eq_card kd
  omega

theorem pair {D:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    {K:Finset (Finset α)} (kd:K⊆D)
    (small:∀ a∈K,(Z∩a).card≤1)
    {C E:Finset α}
    (hc:∀ a∈D,(C∩a).card≤1)
    (he:∀ a∈D,(E∩a).card≤1)
    (one:(C∩E).card≤1) :
    (C∩Z).card + (E∩Z).card + K.card≤11:=by
  let P:=Z∩K.biUnion id
  obtain ⟨p,h⟩:=forced size cover kd small
  have c:=h C hc
  have e:=h E he
  have u:((C∩P)∪(E∩P)).card≤K.card:=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans p
  have v:((C∩P)∩(E∩P)).card≤1:=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans one
  have:=card_union_add_card_inter (C∩P) (E∩P)
  change (C∩Z).card + K.card≤5 + (C∩P).card at c
  change (E∩Z).card + K.card≤5 + (E∩P).card at e
  omega

theorem charges {D A:Finset (Finset α)} (ad:A⊆D)
    (meet:∀ a∈A,∃ b∈D,b∉A∧¬ Disjoint a b) :
    (D.biUnion id).card + A.card≤∑ l∈D,l.card:=by
  let B:=D \ A
  let Y:=B.biUnion id
  have occ:∀ a∈A,(a \ Y).card + 1≤a.card:=by
    intro a ha
    obtain ⟨b,hb,bn,ne⟩:=meet a ha
    obtain ⟨p,pa,pb⟩:=not_disjoint_iff.mp ne
    have py:p∈Y:=mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,bn⟩,pb⟩
    have pos:0 < (a∩Y).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,py⟩⟩
    have:=card_sdiff_add_card_inter a Y
    omega
  have sub:D.biUnion id⊆Y∪A.biUnion (fun a=>a \ Y):=by
    intro p hp
    by_cases py:p∈Y
    · exact mem_union_left _ py
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp hp
    have aa:a∈A:=by
      by_contra no
      exact py (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,pa⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,aa,mem_sdiff.mpr ⟨pa,py⟩⟩)
  have size:(D.biUnion id).card≤(∑ l∈B,l.card) + ∑ l∈A,(l \ Y).card:=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have sum:=sum_le_sum occ
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sum
  rw [← sum_sdiff ad]
  unfold B at size
  omega

theorem avoid_seven {X a b:Finset α} {S:Finset (Finset α)} {x:α}
    (sub:b⊆X) (seven:b.card=7) (s:S.card=7)
    (cov:S.biUnion id=X.erase x) (used:a∈S)
    (meet:∀ l∈S,(b∩l).card≤1) (dj:Disjoint a b):x∈b:=by
  by_contra n
  have sb:b⊆(S.erase a).biUnion id:=by
    intro p pb
    have px:p∈S.biUnion id:=by
      rw [cov]
      exact mem_erase.mpr ⟨by rintro rfl; exact n pb,sub pb⟩
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp px
    refine mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨?_,hl⟩,pl⟩
    rintro rfl
    exact disjoint_left.mp dj pl pb
  have u:=bound_on_lines sb (fun l hl=>meet l (mem_erase.mp hl).2)
  rw [seven,card_erase_of_mem used,s] at u
  omega

theorem six_alone {D S:Finset (Finset α)}
    (cap:∀ l∈D,l.card≤7)
    (thin:(S∩D).card≤2∧((S∩D).card=2→((S∩D).biUnion id).card=14))
    {a:Finset α} (ad:a∈D) (used:a∈S) (six:a.card=6) :
    ∀ b∈D,b≠a→b∉S:=by
  intro b bd ba bs
  have sub:({b,a}:Finset (Finset α))⊆S∩D:=by
    exact insert_subset (mem_inter.mpr ⟨bs,bd⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨used,ad⟩))
  have eq:=eq_of_subset_of_card_le sub ((show (S∩D).card≤2 from thin.1).trans
    (by simp [ba]))
  have h:=thin.2 (by rw [← eq]; simp [ba])
  rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at h
  have:=card_union_le b a
  have:=cap b bd
  omega

theorem six_cost {D U K:Finset (Finset α)} {Z:Finset α}
    (ud:U⊆D) (kd:K⊆D) (uk:Disjoint U K)
    (choice:∀ a∈U,∃ x∈Z,∀ b∈K,Disjoint a b→x∈b)
    (distinct:∀ b∈K,(U.filter fun a=>Disjoint a b).card≤1)
    (price:ℕ) (total:(∑ l∈D,l.card)≤(D.biUnion id).card + price) :
    (K.Nonempty→U.card≤1 + price)∧
    (U.Nonempty→K.card≤1 + price)∧
    (2≤U.card→K.card≤price):=by
  have charge (A:Finset (Finset α)) (ad:A⊆D)
      (meet:∀ a∈A,∃ b∈D,b∉A∧¬ Disjoint a b):A.card≤price:=by
    have h:=charges ad meet
    omega
  have many (h:2≤U.card) (b:Finset α) (hb:b∈K):∃ a∈U,¬ Disjoint a b:=by
    by_contra! all
    have e:=distinct b hb
    rw [filter_true_of_mem all] at e
    omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    let A:=U.filter fun a=>¬ Disjoint a b
    have t:A.card≤price:=by
      apply charge _ ((filter_subset _ _).trans ud)
      intro a ha
      exact ⟨b,kd hb,fun h=>disjoint_left.mp uk (mem_filter.mp h).1 hb,(mem_filter.mp ha).2⟩
    have h:=distinct b hb
    have e:=card_filter_add_card_filter_not (s:=U) (fun a=>Disjoint a b)
    unfold A at t
    omega
  · rintro ⟨a,ha⟩
    obtain ⟨x,_,hx⟩:=choice a ha
    have na:a∉K:=disjoint_left.mp uk ha
    by_cases has:∃ t∈K,x∈t
    · obtain ⟨t,ht,xt⟩:=has
      have e:(K.erase t).card≤price:=by
        apply charge _ ((erase_subset ..).trans kd)
        intro b hb
        obtain ⟨_,bk⟩:=mem_erase.mp hb
        by_cases ab:Disjoint a b
        · exact ⟨t,kd ht,notMem_erase _ _,fun dj=>disjoint_left.mp dj (hx b bk ab) xt⟩
        exact ⟨a,ud ha,fun e=>na (mem_erase.mp e).2,fun dj=>ab dj.symm⟩
      rw [card_erase_of_mem ht] at e
      omega
    · have e:K.card≤price:=by
        apply charge K kd
        intro b hb
        exact ⟨a,ud ha,na,fun dj=>has ⟨b,hb,hx b hb dj.symm⟩⟩
      omega
  · intro h
    apply charge K kd
    intro b hb
    obtain ⟨a,ha,ab⟩:=many h b hb
    exact ⟨a,ud ha,disjoint_left.mp uk ha,fun dj=>ab dj.symm⟩

theorem used_sixes {D:Finset (Finset α)} {X Z:Finset α} {S:α→Finset (Finset α)}
    (sub:∀ l∈D,l⊆X)
    (cap:∀ l∈D,l.card≤7)
    (small:∀ b∈D,b.card=7→(Z∩b).card≤1)
    (cov:∀ x∈Z,(S x).card=7∧(S x).biUnion id=X.erase x)
    (meet:∀ x∈Z,∀ b∈D,∀ l∈S x,b≠l→(b∩l).card≤1)
    (thin:∀ x∈Z,((S x)∩D).card≤2∧
      (((S x)∩D).card=2→(((S x)∩D).biUnion id).card=14))
    (price:ℕ) (low:price≤1)
    (total:(∑ l∈D,l.card)≤(D.biUnion id).card + price) :
    let U:=D.filter fun a=>a.card=6∧∃ x∈Z,a∈S x
    let K:=D.filter fun b=>b.card=7
    (1≤K.card→U.card≤1 + price)∧
    (2≤K.card→U.card≤price)∧
    (3≤K.card→U.card=0):=by
  intro U K
  have uk:Disjoint U K:=by
    refine disjoint_left.mpr fun a u k=>?_
    have six:=(mem_filter.mp u).2.1
    have seven:=(mem_filter.mp k).2
    omega
  have disj (a) (au:a∈U) (x) (xz:x∈Z) (used:a∈S x)
      (b) (bk:b∈K) (dj:Disjoint a b):x∈b:=by
    obtain ⟨bd,seven⟩:=mem_filter.mp bk
    obtain ⟨ad,six,_⟩:=mem_filter.mp au
    have ba:b≠a:=by rintro rfl; omega
    have n:=six_alone cap (thin x xz) ad used six b bd ba
    exact avoid_seven (sub b bd) seven (cov x xz).1 (cov x xz).2 used
      (fun l hl=>meet x xz b bd l hl (fun e=>n (e.symm ▸ hl))) dj
  have choose (a) (au:a∈U):∃ x∈Z,∀ b∈K,Disjoint a b→x∈b:=by
    obtain ⟨x,hx,u⟩:=(mem_filter.mp au).2.2
    exact ⟨x,hx,disj a au x hx u⟩
  have distinct (b) (bk:b∈K):(U.filter fun a=>Disjoint a b).card≤1:=by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨au,ab⟩:=mem_filter.mp ha
    obtain ⟨cu,cb⟩:=mem_filter.mp hc
    obtain ⟨ad,six,x,hx,u⟩:=mem_filter.mp au
    obtain ⟨cd,_,y,hy,v⟩:=mem_filter.mp cu
    have xy:=card_le_one.mp (small b (mem_filter.mp bk).1 (mem_filter.mp bk).2)
      x (mem_inter.mpr ⟨hx,disj a au x hx u b bk ab⟩)
      y (mem_inter.mpr ⟨hy,disj c cu y hy v b bk cb⟩)
    subst y
    by_contra ne
    exact six_alone cap (thin x hx) ad u six c cd (Ne.symm ne) v
  obtain ⟨h₁,h₂,h₃⟩:=six_cost (U:=U) (K:=K) (filter_subset _ _) (filter_subset _ _) uk choose distinct price total
  refine ⟨fun h=>h₁ (card_pos.mp h),?_,?_⟩
  · intro h
    by_contra! large
    have:=h₂ (card_pos.mp (by omega:0 < U.card))
    have:=h₃ (by omega:2≤U.card)
    omega
  · intro h
    by_contra! large
    have:=h₂ (card_pos.mp (by omega:0 < U.card))
    omega

theorem seven_pair {D:Finset (Finset α)} {X Z:Finset α} {S:α→Finset (Finset α)}
    (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (sub:∀ l∈D,l⊆X)
    (small:∀ b∈D,b.card=7→(Z∩b).card≤1)
    (cov:∀ x∈Z,(S x).card=7∧(S x).biUnion id=X.erase x)
    (meet:∀ x∈Z,∀ b∈D,∀ l∈S x,b≠l→(b∩l).card≤1)
    (unique:∀ W⊆D,W.card=2→(W.biUnion id).card=14→
      ((X.filter fun x=>W⊆S x)∩D.biUnion id).card≤1)
    {a b:Finset α} (ad:a∈D) (bd:b∈D)
    (sa:a.card=7) (sb:b.card=7) (ab:Disjoint a b) :
    let J:=(X.filter fun x=>({a,b}:Finset (Finset α))⊆S x)∩D.biUnion id
    J.card≤1∧(Z.filter fun x=>a∈S x)⊆J∪(Z∩b)∧
    (Z.filter fun x=>a∈S x).card≤2:=by
  intro J
  have ne:a≠b:=by
    rintro rfl
    have:=disjoint_self.mp ab
    simp [this] at sa
  have cj:J.card≤1:=by
    apply unique _ (insert_subset ad (singleton_subset_iff.mpr bd)) (by simp [ne])
    rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,card_union_of_disjoint ab,sa,sb]
  have incl:(Z.filter fun x=>a∈S x)⊆J∪(Z∩b):=by
    intro x hx
    obtain ⟨xz,u⟩:=mem_filter.mp hx
    by_cases v:b∈S x
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨zx xz,
        insert_subset u (singleton_subset_iff.mpr v)⟩,zd xz⟩)
    have xb:=avoid_seven (sub b bd) sb (cov x xz).1 (cov x xz).2 u
      (fun l hl=>meet x xz b bd l hl (fun e=>v (e.symm ▸ hl))) ab
    exact mem_union_right _ (mem_inter.mpr ⟨xz,xb⟩)
  exact ⟨cj,incl,(card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add cj (small b bd sb)))⟩

theorem isolated {D:Finset (Finset α)}
    (total:(∑ l∈D,l.card)≤(D.biUnion id).card + 1)
    {a b c:Finset α} (ad:a∈D) (bd:b∈D) (cd:c∈D)
    (ab:a≠b) (ac:a≠c) (bc:b≠c) (hit:¬ Disjoint a b) :
    Disjoint a c:=by
  by_contra bad
  have s:({b,c}:Finset (Finset α))⊆D:=insert_subset bd (singleton_subset_iff.mpr cd)
  have n:a∉({b,c}:Finset (Finset α)):=by simp [ab,ac]
  have h:=charges s (by
    intro t ht
    refine ⟨a,ad,n,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact fun dj=>hit dj.symm
    · exact fun dj=>bad dj.symm)
  rw [card_insert_of_notMem (by simp [bc]),card_singleton] at h
  omega
end FourGrid
end

section

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point:=ℝ × ℝ
abbrev Equation:=ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):=u.1 * p.1 + u.2.1 * p.2 + u.2.2=0
noncomputable def lineSet (X:Finset Point) (u:Equation):=X.filter (through u)

theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7→Equation}
    (cover:∀ p∈X,(∃ i,through (L i) p)↔p≠x) :
    (univ.biUnion fun i=>lineSet X (L i))=X.erase x:=by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
  constructor
  · rintro ⟨i,hp,hi⟩
    exact ⟨(cover p hp).mp ⟨i,hi⟩,hp⟩
  · rintro ⟨hne,hp⟩
    obtain ⟨i,hi⟩:=(cover p hp).mpr hne
    exact ⟨i,hp,hi⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve:=MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):=MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve→ₐ[ℝ] ℝ:=MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve:=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2

theorem form_through (u:Equation) (p:Point) :
    valAt p (form u)=0↔through u p:=by
  simp [valAt,form,through]

theorem form_degree (u:Equation):(form u).totalDegree≤1:=by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2→₀ ℕ):=
  {m | m.sum (fun _ e=>e)≤d}
private theorem exps_iff (d:ℕ) (m:Fin 2→₀ ℕ) :
    m∈exps d↔m 0 + m 1≤d:=by
  simp only [exps,Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
private def expEquiv (d:ℕ):↥(exps d) ≃ (Σ i:Fin (d+1),Fin (i.val+1)) where
  toFun m:=⟨⟨m.1 0 + m.1 1,Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij:=⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,ij.1.val - ij.2.val],by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val)≤d
    have:=ij.2.isLt
    have:=ij.1.isLt
    omega⟩
  left_inv m:=by
    ext i
    fin_cases i <;> simp
  right_inv ij:=by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j + (i - j)=i:=by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d)=(d+2)*(d+1)/2:=by
  let E:=expEquiv d
  let:Fintype ↥(exps d):=Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d))=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i=>i),sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1)=(d+1)*d + 2*(d+1) by ring]
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def samples (A:Finset Point) (d:ℕ):DSpace d→ₗ[ℝ] (↥A→ℝ) where
  toFun f p:=valAt p.val f.val
  map_add' f g:=by
    ext p
    change valAt p.val (f.val + g.val)=_
    exact map_add _ _ _
  map_smul' a f:=by
    ext p
    change valAt p.val (a • f.val)=a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃ q:DSpace n,∀ y:↥A,samples A n q y=if y=x then 1 else 0:=by
  obtain ⟨L,_,cov⟩:=h.2 x.val x.property
  let F:=∏ i:Fin n,form (L i)
  have degree:F.totalDegree≤n:=by
    refine (totalDegree_finsetProd univ (fun i=>form (L i))).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin n)))
      (fun i _=>form_degree (L i)))
  have hx:valAt x.val F≠0:=by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e=>(cov x.val x.property).mp ⟨i,(form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩,?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F)=_
  rw [map_smul,smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i,hi⟩:=(cov y.val y.property).mpr (fun he=>e (Subtype.ext he))
    have z:valAt y.val F=0:=by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]

theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n):=by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp

theorem interpolation_inj {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Injective (samples A n):=by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]

theorem vanishing_zero {n:ℕ} {A:Finset Point} (h:IsGC n A) (f:Curve)
    (hd:f.totalDegree≤n) (hv:∀ p∈A,valAt p f=0):f=0:=by
  let g:DSpace n:=⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z:g=0:=by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p=>hv p.val p.property
  exact congrArg Subtype.val z

theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card < (d+2)*(d+1)/2) :
    ∃ f:Curve,f≠0∧f.totalDegree≤d∧∀ p∈A,valAt p f=0:=by
  by_contra hh
  have hinj:Function.Injective (samples A d):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val,fun e=>hn (Subtype.ext e),(mem_restrictTotalDegree _ _ _).mp
      f.property,?_⟩
    exact fun p hp=>congrFun hf ⟨p,hp⟩
  have m:=LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem off_curve {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤d) :
    (n-d+2)*(n-d+1)/2≤(A.filter fun p=>valAt p f≠0).card:=by
  by_contra! small
  obtain ⟨g,ng,dg,zeros⟩:=small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z:valAt p f=0
  · rw [z,zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩),mul_zero]

theorem curve_capacity {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤d) :
    (A.filter fun p=>valAt p f=0).card + (n-d+2)*(n-d+1)/2≤(n+2)*(n+1)/2:=by
  rw [← h.1,← card_filter_add_card_filter_not (s:=A) (fun p=>valAt p f=0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _

theorem form_ne_zero {u:Equation} (hu:u.1≠0∨u.2.1≠0):form u≠0:=by
  intro z
  have hv (p:Point):through u p:=(form_through u p).mp (by rw [z,map_zero])
  have c:=hv (0,0)
  have a:=hv (1,0)
  have b:=hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith

theorem union_capacity {n:ℕ} {A:Finset Point} (h:IsGC n A)
    {ι:Type} (s:Finset ι) (L:ι→Equation)
    (good:∀ i∈s,(L i).1≠0∨(L i).2.1≠0) (e:s.card≤n) :
    (s.biUnion fun i=>lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2≤(n+2)*(n+1)/2:=by
  let f:=∏ i∈s,form (L i)
  have nn:f≠0:=prod_ne_zero_iff.mpr fun i hi=>form_ne_zero (good i hi)
  have degree:f.totalDegree≤ s.card:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s:=s) (fun i _=>form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i,hi,hpi⟩:=mem_biUnion.mp hp
  obtain ⟨ha,z⟩:=mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha,?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)

theorem exclusive_nodes {A:Finset Point} (h:IsGC 7 A)
    {x:Point} (hx:x∈A) {L:Fin 7→Equation}
    (good:∀ i,(L i).1≠0∨(L i).2.1≠0)
    (cov:∀ y∈A,(∃ i,through (L i) y)↔y≠x)
    (i:Fin 7) :
    2≤((lineSet A (L i)) \ ((univ.erase i).biUnion fun j=>lineSet A (L j))).card:=by
  let B:=(univ.erase i).biUnion fun j=>lineSet A (L j)
  have en:(univ.erase i).card=6:=by simp
  have p:=union_capacity h (univ.erase i) L (fun j _=>good j) (by omega)
  rw [en] at p
  have b:B.card≤33:=by unfold B; omega
  have ss:B⊆A.erase x:=by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q:(A.erase x) \ B⊆lineSet A (L i) \ B:=by
    intro y hy
    obtain ⟨he,no⟩:=mem_sdiff.mp hy
    obtain ⟨ne,ha⟩:=mem_erase.mp he
    obtain ⟨j,z⟩:=(cov y ha).mpr ne
    have ji:j=i:=by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨a,mem_univ _⟩,mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩,no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss,card_erase_of_mem hx,h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u:Equation):Prop:=u.1≠0∨u.2.1≠0
def IsLine (A S:Finset Point):Prop:=∃ u:Equation,proper u∧S=lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop:=
  ∀ u:Equation,proper u→(lineSet A u).card≤k

lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S⊆A:=by
  obtain ⟨u,_,rfl⟩:=h
  exact filter_subset _ _

lemma IsLine.le {A S:Finset Point} (h:IsLine A S) {k:ℕ} (cap:Capped A k) :
    S.card≤k:=by
  obtain ⟨u,g,rfl⟩:=h
  exact cap u g
private theorem same_direction {u v:Equation} {x y:Point} (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1 * v.2.1 - u.2.1 * v.1=0:=by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1)=0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2)=0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd

theorem through_of_shared {u v:Equation} {x y z:Point} (g:proper u) (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y)
    (hz:through u z):through v z:=by
  have d:=same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b

theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S≠T):(S∩T).card≤1:=by
  obtain ⟨u,hu,rfl⟩:=h
  obtain ⟨v,hv,rfl⟩:=g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _=>⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A:Finset Point) (x:Point) (S:Finset (Finset Point)):Prop:=
  S.card=7∧(∀ l∈S,IsLine A l)∧S.biUnion id=A.erase x

theorem cover_as_sets {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    {L:Fin 7→Equation} (good:∀ i,proper (L i))
    (cov:∀ p∈A,(∃ i,through (L i) p)↔p≠x) :
    IsCover A x (univ.image (fun i=>lineSet A (L i))):=by
  have inj:Function.Injective (fun i=>lineSet A (L i)):=by
    intro i j eq
    change lineSet A (L i)=lineSet A (L j) at eq
    by_contra diff
    have cap:=exclusive_nodes h hx good cov i
    have sub:lineSet A (L i)⊆((univ.erase i).biUnion fun k=>lineSet A (L k)):=by
      exact fun a ha=>mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩,eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩:=mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov

theorem obtain_cover {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A) :
    ∃ S,IsCover A x S:=by
  obtain ⟨L,good,cov⟩:=h.2 x hx
  exact ⟨_,cover_as_sets (L:=L) h hx good cov⟩
def users (A:Finset Point) (S:Point→Finset (Finset Point)) (l:Finset Point):=
  A.filter fun y=>l∈S y
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def restrictLine (m b:ℝ):Curve→ₐ[ℝ] Polynomial ℝ:=
  MvPolynomial.aeval ![Polynomial.X,Polynomial.C m * Polynomial.X + Polynomial.C b]
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d):=
  LinearMap.ker (samples R d)
def V (m b:ℝ) (R:Finset Point) (d:ℕ):Submodule ℝ (Polynomial ℝ):=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)

theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d↔∀ p∈R,valAt p f.val=0:=by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp=>congrFun h ⟨p,hp⟩,fun h=>funext fun p=>h p.val p.property⟩

theorem mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ} :
    p∈V m b R d↔∃ f:Curve,f.totalDegree≤d∧
      (∀ x∈R,valAt x f=0)∧restrictLine m b f=p:=by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b:ℝ) (R:Finset Point) (d:ℕ) :
    Module.Finite ℝ (V m b R d):=by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def residualProduct (S:Point→Finset (Finset Point)) (l:Finset Point)
    (u:Finset Point→Equation) (y:Point):Curve:=
  ∏ t∈(S y).erase l,form (u t)

theorem residual_separator {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point}
    {u:Finset Point→Equation} (line:∀ t,IsLine A t→t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (residualProduct S l u y).totalDegree≤6∧valAt y (residualProduct S l u y)≠0∧
      ∀ x∈A,x∉l→x≠y→valAt x (residualProduct S l u y)=0:=by
  obtain ⟨ha,hl⟩:=mem_filter.mp hy
  have hh:=cov y ha
  unfold residualProduct
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:=sum_le_sum (s:=(S y).erase l) (fun t _=>form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k:=(mem_erase.mp ht).2
    have a:y∈t:=by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a:x∈(S y).biUnion id:=by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩:=mem_biUnion.mp a
    change x∈t at hxt
    have neq:t≠l:=fun e=>hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2

theorem user_product {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (m b:ℝ)
    {u:Finset Point→Equation} (line:∀ t,IsLine A t→t=lineSet A (u t))
    {y:Point} (hy:y∈users A S l) :
    (∏ t∈(S y).erase l,restrictLine m b (form (u t)))∈V m b (A \ (l∪users A S l)) 6:=by
  obtain ⟨hf,_,z⟩:=residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩:=mem_sdiff.mp hx
    exact z x xa (fun a=>xn (mem_union_left _ a))
      (fun e=>xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
open Polynomial

theorem linear_coprime_of_sep {P Q:ℝ[X]} (deg:P.natDegree=1)
    (sep:∀ r:ℝ,P.eval r=0→Q.eval r≠0):IsCoprime P Q:=by
  have nz:P≠0:=ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d:P.degree=1:=by rw [degree_eq_natDegree nz,deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩:=Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e:P.eval r=0:=hr
  apply sep r e
  rw [eval_mul,e,zero_mul]

theorem common_dvd_prod_inter {α:Type*} [DecidableEq α]
    {B C:Finset α} {f:α→ℝ[X]}
    (co:∀ u∈B,∀ v∈C,u≠v→IsCoprime (f u) (f v))
    {g:ℝ[X]} (hB:g ∣ ∏ u∈B,f u) (hC:g ∣ ∏ u∈C,f u) :
    g ∣ ∏ u∈B∩C,f u:=by
  have cop:IsCoprime (∏ u∈B,f u) (∏ v∈C \ (B∩C),f v):=by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc,hn⟩:=mem_sdiff.mp hv
    exact co u hu v hvc fun e=>hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B∩C⊆C from inter_subset_right)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical

theorem transverse_forms {A:Finset Point} (T:Finset (Finset Point))
    (u:Finset Point→Equation) (good:∀ t∈T,proper (u t))
    (trace:∀ t∈T,t=lineSet A (u t)) :
    ∃ m b:ℝ,(∀ p∈A,p.2≠m*p.1+b)∧
      (∀ t∈T,(restrictLine m b (form (u t))).natDegree=1)∧
      (∀ t∈T,∀ w∈T,t≠w→∀ r:ℝ,
        (restrictLine m b (form (u t))).eval r=0→
        (restrictLine m b (form (u w))).eval r≠0):=by
  let slopes:=T.image fun t=>-(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩:=slopes.exists_notMem
  have nz (t) (ht:t∈T):(u t).1 + (u t).2.1*m≠0:=by
    intro e
    by_cases c:(u t).2.1=0
    · exact (good t ht).elim (fun h=>h (by simpa [c] using e)) (fun h=>h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i:↥(T ×ˢ T)):Set ℝ:=
    {b | i.val.1≠i.val.2∧∃ r:ℝ,through (u i.val.1) (r,m*r+b)∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i:↥(T ×ˢ T)):(bad i).Finite:=by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht:=(mem_product.mp i.property).1
    have hw:=(mem_product.mp i.property).2
    by_contra bc
    have diff:(r,m*r+b)≠(s,m*s+c):=by
      simp only [Ne,Prod.mk.injEq]
      rintro ⟨rfl,e⟩
      exact bc (add_left_cancel e)
    apply ne
    refine (trace _ ht).trans (Eq.trans ?_ (trace _ hw).symm)
    unfold lineSet
    apply filter_congr
    intro z _
    exact ⟨through_of_shared (good _ ht) diff hr hs hr' hs',
      through_of_shared (good _ hw) diff hr' hs' hr hs⟩
  let pts:=A.image fun p=>p.2 - m*p.1
  obtain ⟨b,hb⟩:=(pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t):restrictLine m b (form (u t))=
      C ((u t).1+(u t).2.1*m) * X + C ((u t).2.1*b+(u t).2.2):=by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r:ℝ) (h:(restrictLine m b (form (u t))).eval r=0) :
      through (u t) (r,m*r+b):=by
    simp only [val,eval_add,eval_mul,eval_C,eval_X] at h
    unfold through
    dsimp
    linear_combination h
  refine ⟨m,b,?_,?_,?_⟩
  · intro p hp e
    exact hb (.inl (mem_image.mpr ⟨p,hp,by linarith⟩))
  · intro t ht
    rw [val,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (nz t ht),natDegree_X]
    · rw [natDegree_C_mul (nz t ht),natDegree_X,natDegree_C]; decide
  · intro t ht w hw ne r hr hr'
    exact hb (.inr (Set.mem_iUnion.mpr ⟨⟨(t,w),mem_product.mpr ⟨ht,hw⟩⟩,
      ne,r,root t r hr,root w r hr'⟩))
end
end OMA.S_g_gasca_maeztu_7
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
noncomputable def timesX:K[X]→ₗ[K] K[X]:=LinearMap.mulLeft K X
abbrev Space (K:Type*) [Field K]:=Submodule K K[X]
noncomputable def Up (V:Space K):=V ⊔ V.map timesX
noncomputable def Down (V:Space K):=V ⊓ V.comap timesX

theorem injX:Function.Injective (timesX (K:=K)):=by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h

theorem map_dim (V:Space K) :
    finrank K (V.map timesX)=finrank K V:=
  (Submodule.equivMapOfInjective (timesX (K:=K)) (injX (K:=K)) V).finrank_eq.symm

theorem conservation (V:Space K) [FiniteDimensional K V] :
    finrank K (Up V) + finrank K (Down V)=2 * finrank K V:=by
  have h:(Down V).map timesX=V ⊓ V.map timesX:=by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq,map_dim,two_mul]

theorem ne_bot (V:Space K) (h:0 < finrank K V):V≠⊥:=by
  intro eq
  subst V
  simp at h

theorem strict (V:Space K) (h:0 < finrank K V)
    {d:ℕ} (bound:∀ p∈V,p.natDegree≤d):V < Up V:=by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i:ℕ):∃ q∈V,q≠0∧i≤q.natDegree:=by
    induction i with
    | zero=>exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih=>
      obtain ⟨q,hq,nz,deg⟩:=ih
      refine ⟨X*q,incl ((show V.map timesX≤Up V from le_sup_right) (show timesX q∈V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩:=aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V:Space K) [FiniteDimensional K V]:FiniteDimensional K (Up V):=by
  unfold Up
  infer_instance

theorem growth (V:Space K) [FiniteDimensional K V] (h:0 < finrank K V)
    {d:ℕ} (bound:∀ p∈V,p.natDegree≤d) :
    finrank K V + 1≤finrank K (Up V):=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)

theorem equality (V:Space K) [FiniteDimensional K V] (h:0 < finrank K V)
    {d:ℕ} (bound:∀ p∈V,p.natDegree≤d)
    (small:finrank K (Up V)≤finrank K V + 1) :
    ∃ g:K[X],g≠0∧∀ p∈V,g ∣ p∧p.natDegree + 1≤g.natDegree + finrank K V:=by
  by_cases one:finrank K V=1
  · obtain ⟨g,hg,nz⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e:(K ∙ g)=V:=Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd:Down V≤V:=inf_le_left
  let _:FiniteDimensional K (Down V):=Submodule.finiteDimensional_of_le hd
  have size:finrank K (Down V) + 1=finrank K V:=by
    have:=conservation V
    have:=growth V h bound
    omega
  have pos:0 < finrank K (Down V):=by omega
  have bd:∀ p∈Down V,p.natDegree≤d:=fun p hp=>bound p (hd hp)
  have le:Up (Down V)≤V:=by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq:=Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩:=equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
  change g ∣ a + X*c∧(a + X*c).natDegree + 1≤_
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1:=(H a ha).2
  have d2:=(H c hc).2
  have:=natDegree_add_le a (X*c)
  have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
  rw [natDegree_X] at hm
  omega
termination_by finrank K V
decreasing_by omega
end BinaryGrowth
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
def SliceData:Prop:=
  ∀ (m b:ℝ) (R:Finset Point),(∀ p∈R,p.2≠m*p.1+b)→
    (∀ i,∀ p∈V m b R i,p.natDegree≤ i)∧
    (∀ i,BinaryGrowth.Up (V m b R i)≤V m b R (i+1))∧
    (∀ i,finrank ℝ (V m b R (i+1)) + finrank ℝ (I R i)=finrank ℝ (I R (i+1)))∧
    finrank ℝ (V m b R 0)=finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem mem_V_succ {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p∈V m b R (d+1):=by
  obtain ⟨f,h,z,e⟩:=mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩

theorem mul_X_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):Polynomial.X * p∈V m b R (d+1):=by
  obtain ⟨f,h,z,rfl⟩:=mem_V.mp hp
  refine mem_V.mpr ⟨X 0 * f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]

theorem natDegree_mem_V {m b:ℝ} {R:Finset Point} {d:ℕ} {p:Polynomial ℝ}
    (hp:p∈V m b R d):p.natDegree≤d:=by
  obtain ⟨f,h,_,rfl⟩:=mem_V.mp hp
  let x:Fin 2→Polynomial ℝ:=![Polynomial.X,Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i:Fin 2):(x i).natDegree≤1:=by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree≤1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree≤d
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hi).trans h)
  apply sum_le_sum
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b:ℝ):Curve:=X 1 - (C m * X 0 + C b)
private theorem axis_val (m b:ℝ) (p:Point) :
    valAt p (axis m b)=p.2 - (m*p.1 + b):=by
  simp [valAt,axis]
private theorem axis_ne (m b:ℝ):axis m b≠0:=by
  intro e
  have a:=axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b:ℝ):(axis m b).totalDegree=1:=by
  have h:(axis m b).totalDegree≤1:=by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e:=(totalDegree_eq_zero_iff_eq_C (p:=axis m b)).mp (by omega)
  have a:=axis_val m b (0,b)
  have c:=axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b:ℝ):restrictLine m b (axis m b)=0:=by
  simp [restrictLine,axis]
private theorem axis_dvd (m b:ℝ) {f:Curve} (h:restrictLine m b f=0) :
    axis m b ∣ f:=by
  let g:Curve→ₐ[ℝ] Curve:=
    (Polynomial.aeval (R:=ℝ) (X 0:Curve)).comp (restrictLine m b)
  have d (p:Curve):axis m b ∣ p - g p:=by
    induction p using MvPolynomial.induction_on with
    | C a=>
      have eq:g (C a)=C a:=g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq=>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp=>
      have hi:axis m b ∣ (X i:Curve) - g (X i):=by
        fin_cases i
        · simp [g,restrictLine]
        · have eg:g (X 1)=C m * X 0 + C b:=by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b ∣ X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p * X i - g p * g (X i)=(p-g p)*X i + g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e:g f=0:=by simp only [g,AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b:ℝ) (R:Finset Point) (d:ℕ) :
    ↥(I R d)→ₗ[ℝ] ↥(I R (d+1)) where
  toFun p:=⟨⟨axis m b * p.val.val,by
    rw [mem_restrictTotalDegree]
    have pd:=(mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩,by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b * p.val.val)=0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q:=Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p:=Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b:ℝ) (R:Finset Point) (d:ℕ) :
    ↥(I R d)→ₗ[ℝ] Polynomial ℝ:=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b:ℝ) (R:Finset Point) (d:ℕ) :
    LinearMap.range (proj m b R d)=V m b R d:=by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀ p∈R,p.2≠m*p.1+b) :
    LinearMap.ker (proj m b R (d+1))=LinearMap.range (axisMul m b R d):=by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val=0↔_
  constructor
  · intro h
    obtain ⟨g,e⟩:=axis_dvd m b h
    have dg:g.totalDegree≤d:=by
      by_cases z:g=0
      · simp [z]
      have t:=(mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q:DSpace d:=⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz:q∈I R d:=by
      apply mem_I.mpr
      intro x hx
      have a:=mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b * q.val.val)=0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G:Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f:E→ₗ[ℝ] F) (g:G→ₗ[ℝ] E) (W:Submodule ℝ F)
    (inj:Function.Injective g) (hr:LinearMap.range f=W)
    (hk:LinearMap.ker f=LinearMap.range g) :
    finrank ℝ W + finrank ℝ G=finrank ℝ E:=by
  have t:=f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G:Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f:E→ₗ[ℝ] Polynomial ℝ) (g:G→ₗ[ℝ] E) (W:Submodule ℝ (Polynomial ℝ))
    (inj:Function.Injective g) (hr:LinearMap.range f=W)
    (hk:LinearMap.ker f=LinearMap.range g) :
    finrank ℝ W + finrank ℝ G=finrank ℝ E:=
  rank_restriction (F:=Polynomial ℝ) f g W inj hr hk

theorem slice_dim (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀ p∈R,p.2≠m*p.1+b) :
    finrank ℝ (V m b R (d+1)) + finrank ℝ (I R d)=finrank ℝ (I R (d+1)):=by
  have inj:Function.Injective (axisMul m b R d):=by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x:↥(I R (d+1))=>x.val.val) e)))
  have q:=rank_restriction_real (E:=↥(I R (d+1))) (G:=↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q

theorem slice_zero (m b:ℝ) (R:Finset Point) :
    finrank ℝ (V m b R 0)=finrank ℝ (I R 0):=by
  have inj:Function.Injective (proj m b R 0):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d:=(mem_restrictTotalDegree _ _ _).mp p.val.property
    have e:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val=0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val=0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]

theorem slice_sum (m b:ℝ) (R:Finset Point) (d:ℕ)
    (avoid:∀ p∈R,p.2≠m*p.1+b) :
    (∑ i∈range (d+1),finrank ℝ (V m b R i))=finrank ℝ (I R d):=by
  induction d with
  | zero=>simpa using slice_zero m b R
  | succ d ih=>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem all_slices:SliceData:=by
  intro m b R avoid
  refine ⟨fun _ _ hp=>natDegree_mem_V hp,?_,fun d=>slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp=>mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem irreducible_crossing {u:Equation} {p q:Point}
    (hp:through u p) (hq:¬ through u q):Irreducible (form u):=by
  have e:(form u).totalDegree=1:=by
    have a:=(form_through _ _).mpr hp
    have b:=mt (form_through _ _).mp hq
    have d:=form_degree u
    by_contra hn
    have c:=(totalDegree_eq_zero_iff_eq_C (p:=form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt,aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f:form u=0:=by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F:Curve} (hp:Prime F) {ι:Type} (s:Finset ι)
    (g:ι→Curve) (hd:F ∣ ∏ i∈s,g i):∃ i∈s,F ∣ g i:=by
  induction s using Finset.induction_on with
  | empty=>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih=>
    rw [prod_insert ha,hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a,mem_insert_self ..,h⟩
    obtain ⟨j,hj,h⟩:=ih h
    exact ⟨j,mem_insert_of_mem hj,h⟩
private theorem cp_through {u v:Equation} (d:form u ∣ form v) {p:Point}
    (h:through u p):through v p:=by
  have a:=(form_through _ _).mpr h
  have b:=map_dvd (valAt p) d
  rw [a,zero_dvd_iff] at b
  exact (form_through _ _).mp b

theorem trace_factor {X:Finset Point} {u:Equation} {x:Point}
    (hu:(lineSet X u).Nonempty) (hx:¬ through u x)
    {n:ℕ} {L:Fin n→Equation} (hL:∀ j,¬ through (L j) x)
    (d:form u ∣ ∏ j,form (L j)) :
    ∃ j,lineSet X (L j)=lineSet X u:=by
  obtain ⟨y,hy⟩:=hu
  have hy':=(mem_filter.mp hy).2
  have hu':=irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩:=cp_factor hu'.prime univ (fun j=>form (L j)) d
  have hr:=hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i,?_⟩
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _=>⟨cp_through hr,cp_through hi⟩
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem gc_separator_multiple {X:Finset Point} {n:ℕ} (h:IsGC n X)
    {x:Point} {P F:Curve} (hp:P.totalDegree≤n) (hf:F.totalDegree≤n)
    (hn:F≠0) (zp:∀ y∈X,y≠x→valAt y P=0)
    (zf:∀ y∈X,y≠x→valAt y F=0):F ∣ P:=by
  have nz:valAt x F≠0:=by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e:y=x
    · subst y; exact hx
    exact zf y hy e
  let c:=valAt x P / valAt x F
  refine ⟨C c,sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub,map_mul,show valAt y (C c)=c by simp [valAt]]
    by_cases e:y=x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e,zf y hy e,zero_mul,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Separates (d:ℕ) (Y:Finset Point) (x:Point) (G:Curve):Prop:=
  G.totalDegree≤d∧valAt x G≠0∧∀ y∈Y,y≠x→valAt y G=0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop:=
  ∃ G,Separates d Y x G

theorem interpolate_users {Y:Finset Point} {d:ℕ} (g:↥Y→ℝ)
    (h:∀ x:↥Y,g x≠0→CanSep d Y x.val) :
    ∃ G:DSpace d,samples Y d G=g:=by
  have step (x:↥Y):∃ G:DSpace d,∀ y:↥Y,
      samples Y d G y=if y=x then g x else 0:=by
    by_cases e:g x=0
    · exact ⟨0,fun y=>by simp [e]⟩
    obtain ⟨P,hp,hx,hz⟩:=h x e
    refine ⟨⟨(g x / valAt x.val P) • P,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩,?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P)=_
    rw [map_smul,smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee=>he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x,G x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp

theorem exists_nonuser {Y:Finset Point} {d:ℕ}
    (hcard:(d+2)*(d+1)/2 < Y.card):∃ x∈Y,¬ CanSep d Y x:=by
  by_contra! hh
  have hs:Function.Surjective (samples Y d):=
    fun g=>interpolate_users g (fun x _=>hh _ x.property)
  have:Module.Finite ℝ (DSpace d):=Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide:0 < 2)
    nlinarith)
  have le:=LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at le
  exact hcard.not_ge le

theorem second_nonuser {Y:Finset Point} {d:ℕ} {x:Point}
    (hx:x∈Y) (hn:¬ CanSep d Y x) {G:Curve} (hd:G.totalDegree≤d)
    (hxG:valAt x G≠0) :
    ∃ y∈Y,y≠x∧¬ CanSep d Y y∧valAt y G≠0:=by
  by_contra! hc
  let g:↥Y→ℝ:=fun y=>if y.val=x then 0 else valAt y.val G
  have hc' (y:↥Y) (hy:g y≠0):CanSep d Y y.val:=by
    by_cases he:y.val=x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩:=interpolate_users g hc'
  have e (y:Point) (hy:y∈Y):valAt y F.val=if y=x then 0 else valAt y G:=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem line_separates_two {p q:Point} (ne:q≠p) :
    ∃ L:Curve,L.totalDegree≤1∧valAt q L=0∧valAt p L≠0:=by
  by_cases eq:q.1=p.1
  · have e:p.2≠q.2:=fun h=>ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem user_away_gen {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} {y:Point}
    (hy:y∈users A S l):y∉l:=by
  obtain ⟨ha,hl⟩:=mem_filter.mp hy
  intro h
  have a:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A:Finset Point) :
    ∃ u:Finset Point→Equation,∀ t,IsLine A t→t=lineSet A (u t):=by
  have e:∀ t,IsLine A t→∃ v,t=lineSet A v:=by
    intro t h
    obtain ⟨v,_,hv⟩:=h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:=users A S l
    let R:=A \ (l∪U)
    finrank ℝ (I R 6)=U.card:=by
  intro U R
  let ev:=(samples U 6).comp (I R 6).subtype
  have inj:Function.Injective ev:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩:=hl
    have d:f.val.val.totalDegree≤6:=(mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero:form v * f.val.val=0:=by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl:x∈l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu:x∈U
      · have z':valAt x f.val.val=0:=congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr:x∈R:=mem_sdiff.mpr ⟨hx,fun a=>(mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr,mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur:Function.Surjective ev:=by
    obtain ⟨u,line⟩:=equations_for_gen A
    have sep:∀ y:↥U,∃ q:↥(I R 6),∀ x:↥U,ev q x=if x=y then 1 else 0:=by
      intro y
      obtain ⟨d,nz,z⟩:=residual_separator cov line y.property
      let g:DSpace 6:=⟨residualProduct S l u y.val,(mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem:g∈I R 6:=by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩:=mem_sdiff.mp hx
        exact z x xa (fun a=>xn (mem_union_left _ a))
          (fun e=>xn (mem_union_right _ (e.symm ▸ y.property)))
      let t:↥(I R 6):=⟨g,mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t,?_⟩
      intro x
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val=_
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e:valAt x.val g.val=0:=z _ (mem_filter.mp x.property).1
          (user_away_gen cov x.property) (fun a=>ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y:↥U,g y • q y,?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
    simp
  have e:=(LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e

theorem user_ranks_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) :
    let U:=users A S l
    let R:=A \ (l∪U)
    finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card + U.card:=by
  intro U R
  refine ⟨user_rank_six_gen h cov hl,?_⟩
  have sur:Function.Surjective (samples R 7):=by
    intro f
    let g:↥A→ℝ:=fun p=>if hp:p.val∈R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩:=interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax:=(mem_sdiff.mp x.property).1
    have z:=congrFun hq (⟨x.val,ax⟩:↥A)
    change valAt x.val q.val=_
    simpa [g,x.property,samples] using z
  have dim:=(samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub:l∪U⊆A:=union_subset hl.sub (filter_subset _ _)
  have dis:Disjoint l U:=disjoint_left.mpr (fun _ hl hu=>user_away_gen cov hu hl)
  have a:=card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c:R.card=(7+2)*(7+1)/2 - (l.card+U.card):=by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical

theorem common_dvd_subfamily {α β:Type*} [DecidableEq β] (S:α→Finset β) (f:β→ℝ[X])
    {U:Finset α} (co:∀ a∈U.biUnion S,∀ b∈U.biUnion S,a≠b→
      IsCoprime (f a) (f b))
    {g:ℝ[X]} (dv:∀ x∈U,g ∣ ∏ u∈S x,f u)
    (V:Finset α) (sub:V⊆U) (hne:V.Nonempty) :
    ∃ W:Finset β,(∀ x∈V,W⊆S x)∧g ∣ ∏ u∈W,f u:=by
  induction V using Finset.induction_on with
  | empty=>simp at hne
  | @insert x V _ ih=>
    have xu:x∈U:=sub (mem_insert_self x V)
    have vu:V⊆U:=(subset_insert x V).trans sub
    by_cases hv:V.Nonempty
    · obtain ⟨W,ws,wd⟩:=ih vu hv
      refine ⟨W∩S x,?_,common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩:=hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim

theorem all_users_common {U:Finset Point} (hu:U.Nonempty)
    (S:Point→Finset (Finset Point)) {l:Finset Point} (hl:∀ x∈U,l∈S x)
    (f:Finset Point→ℝ[X])
    (deg:∀ u∈U.biUnion S,(f u).natDegree=1)
    (sep:∀ u∈U.biUnion S,∀ v∈U.biUnion S,u≠v→
      ∀ r:ℝ,(f u).eval r=0→(f v).eval r≠0)
    {g:ℝ[X]} (dv:∀ x∈U,g ∣ ∏ u∈(S x).erase l,f u) :
    ∃ W:Finset (Finset Point),l∈W∧g.natDegree + 1≤W.card∧
      ∀ x∈U,W⊆S x:=by
  let T (x:Point):=(S x).erase l
  have sub:U.biUnion T⊆U.biUnion S:=by
    intro t ht
    obtain ⟨x,hx,tx⟩:=mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co:∀ a∈U.biUnion T,∀ b∈U.biUnion T,a≠b→IsCoprime (f a) (f b):=
    fun a ha b hb ne=>linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩:=common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩:=hu
  have nl:l∉W:=fun hw=>notMem_erase _ _ (ws x hx hw)
  have d:∀ u∈W,(f u).natDegree=1:=
    fun u h=>deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz:(∏ u∈W,f u)≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0 < (f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d,sum_const,smul_eq_mul,mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
end
end OMA.S_g_gasca_maeztu_7
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
def Excess (m u:ℕ):Prop:=
  (m≤6∧8≤u)∨(m≤5∧5≤u)∨(m≤4∧3≤u)∨(m≤3∧2≤u)

theorem strong_sextic (V:ℕ→Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree≤ i)
    (up:∀ i,Up (V i)≤V (i+1))
    (many:Excess (finrank K (V 7)) (∑ i∈Finset.range 7,finrank K (V i)))
    (six:∃ p∈V 6,p.natDegree=6) :
    ∃ g:K[X],8≤g.natDegree + finrank K (V 7)∧∀ p∈V 6,g ∣ p:=by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1≤finrank K (V (i+1)):=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩:=six
  unfold Excess at many
  have h0:0 < finrank K (V 0)→finrank K (V 0) + 1≤finrank K (V 1):=step 0
  have h1:0 < finrank K (V 1)→finrank K (V 1) + 1≤finrank K (V 2):=step 1
  have h2:0 < finrank K (V 2)→finrank K (V 2) + 1≤finrank K (V 3):=step 2
  have h3:0 < finrank K (V 3)→finrank K (V 3) + 1≤finrank K (V 4):=step 3
  have h4:0 < finrank K (V 4)→finrank K (V 4) + 1≤finrank K (V 5):=step 4
  have h5:0 < finrank K (V 5)→finrank K (V 5) + 1≤finrank K (V 6):=step 5
  have h6:0 < finrank K (V 6)→finrank K (V 6) + 1≤finrank K (V 7):=step 6
  have pos:0 < finrank K (V 6):=by
    by_contra! hn
    omega
  have last:=h6 pos
  have upper:finrank K (V 6)≤5:=by have:=h6 pos; omega
  by_cases hi:finrank K (V 7)≤finrank K (V 6) + 1
  · have small:finrank K (Up (V 6))≤finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  have five:0 < finrank K (V 5)∧finrank K (V 6)≤finrank K (V 5) + 1:=by
    omega
  have s:finrank K (V 5) + 1≤finrank K (V 6):=step 5 (by omega)
  have small:finrank K (Up (V 5))≤finrank K (V 6):=Submodule.finrank_mono (up 5)
  have eq:Up (V 5)=V 6:=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:=growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩:=equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q:K[X]) (hq:q∈V 6):g ∣ q∧
      q.natDegree≤g.natDegree + finrank K (V 5):=by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hq
    change g ∣ a + X*c∧(a + X*c).natDegree≤_
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1:=(hg a ha).2
    have d2:=(hg c hc).2
    have:=natDegree_add_le a (X*c)
    have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have:=(aux p hp).2; omega,fun q hq=>(aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical

theorem strong_users {A:Finset Point} (h:IsGC 7 A)
    (S:Point→Finset (Finset Point)) (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l)
    (excess:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W:Finset (Finset Point),9≤W.card + l.card∧l∈W∧∀ x∈users A S l,W⊆S x:=by
  let U:=users A S l
  have non:U.Nonempty:=card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mem_filter.mp hy).2
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):=(hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t:=by
    obtain ⟨y,hy,ht⟩:=mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:=transverse_forms (A:=A) (U.biUnion S) u
    (fun t ht=>(hu t (all t ht)).1) (fun t ht=>line t (all t ht))
  let R:=A \ (l∪U)
  let f:=fun t=>restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6:=
    user_product cov m b line hy
  have av:∀ p∈R,p.2≠m*p.1+b:=fun p hp=>avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:=all_slices m b R av
  have ranks:finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card + U.card:=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7)=l.card:=by
    have s:finrank ℝ (V m b R 7) + finrank ℝ (I R 6)=finrank ℝ (I R 7):=step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many:BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i∈range 7,finrank ℝ (V m b R i)):=by
    rw [top,show (∑ i∈range 7,finrank ℝ (V m b R i))=finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree=1:=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree=6:=by
    have nz (t) (ht:t∈(S x).erase l):f t≠0:=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩:=BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g) (fun y hy=>dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem maximal_users_general {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {D:Finset (Finset Point)} (size:D.card≤7)
    (lines:∀ l∈D,IsLine A l∧l.Nonempty)
    (rich:(A \ D.biUnion id).card=(7-D.card+2)*(7-D.card+1)/2)
    (x:Point) (hx:x∈A \ D.biUnion id):D⊆S x:=by
  obtain ⟨xa,avoid⟩:=mem_sdiff.mp hx
  have hs:=cov x xa
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈D):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq hs.1).symm
  let L:Fin 7→Equation:=fun i=>u (e i).val
  have ls (i:Fin 7):(e i).val=lineSet A (L i):=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht:t∈D):¬ through (u t) x:=by
    intro m
    have hit:x∈t:=by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i:Fin 7):¬ through (L i) x:=by
    intro m
    have hit:x∈(e i).val:=by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small:((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2:=by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩:=small_vanishing (7-D.card) _ small
  let B:=∏ t∈D,form (u t)
  have bn:B≠0:=by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd:(B*T).totalDegree≤7:=by
    have b:B.totalDegree≤D.card:=by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:=D) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀ y∈A,y≠x→valAt y (B*T)=0:=by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd:(∏ i,form (L i)).totalDegree≤7:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin 7))) (fun i _=>form_degree (L i)))
  have pz:∀ y∈A,y≠x→valAt y (∏ i,form (L i))=0:=by
    intro y hy ne
    have hit:y∈(S x).biUnion id:=by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
    obtain ⟨i,hi⟩:=e.surjective ⟨t,ht⟩
    have m:y∈(e i).val:=by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv:=gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di:form (u t) ∣ B:=dvd_prod_of_mem (fun j=>form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty:=by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:=trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
end
end OMA.S_g_gasca_maeztu_7
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K:Type*} [Field K]
end BinaryGrowth
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem partner_degree {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
  have d:=form_degree u
  by_contra no
  have e:=(totalDegree_eq_zero_iff_eq_C (p:=form u)).mp (by omega)
  have eq (p:Point):valAt p (form u)=valAt (0,0) (form u):=by
    rw [e]
    simp [valAt]
  have a:=eq (1,0)
  have b:=eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha=>ha a) (fun hb=>hb b)

theorem partner_product {D:Finset (Finset Point)} {u:Finset Point→Equation}
    (good:∀ L∈D,proper (u L)) :
    (∏ L∈D,form (u L)).totalDegree=D.card:=by
  induction D using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have g:=good a (mem_insert_self ..)
    have gs:∀ L∈s,proper (u L):=fun L hl=>good L (mem_insert_of_mem hl)
    have nz:(∏ L∈s,form (u L))≠0:=
      prod_ne_zero_iff.mpr fun L hl=>form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
def cost (l:Finset Point):ℕ:=
  (if l.card=3 then 2 else 0) + (if l.card=4 then 7 else 0) +
  (if l.card=5 then 13 else 0) + (if l.card=6 then 20 else 0)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
  {F:Finset (Finset Point)} {l:Finset Point}

theorem six_union_capacity (h:IsGC 7 A) (size:F.card=6)
    (lines:∀ k∈F,IsLine A k):(F.biUnion id).card≤33:=by
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:F.biUnion id=F.biUnion (fun t=>lineSet A (u t)):=by
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a:=union_capacity h F u (fun t ht=>(hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega

theorem IsCover.erase_bound (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F) :
    ((F.erase l).biUnion id).card≤33∧35≤l.card + ((F.erase l).biUnion id).card:=by
  have e:F.biUnion id=l∪(F.erase l).biUnion id:=by
    conv_lhs=>rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b:=card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk=>hs.2.1 k (mem_erase.mp hk).2),b⟩

theorem IsCover.line_lower (h:IsGC 7 A) (hx:x∈A) (hs:IsCover A x F)
    (hl:l∈F):2≤l.card:=by
  obtain ⟨u,v⟩:=IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def mulBy (G:Curve) (d:ℕ):DSpace d→ₗ[ℝ] Curve:=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype

theorem mulBy_inj {G:Curve} (nz:G≠0) (d:ℕ):Function.Injective (mulBy G d):=by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)

theorem deg_mem {d:ℕ} (w:DSpace d):w.val.totalDegree≤d:=(mem_restrictTotalDegree _ _ _).mp w.2

theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
  simpa using partner_product (D:={∅}) (u:=fun _=>u) (fun _ _=>hu)

theorem deg_prime {f:Curve} (deg:f.totalDegree=1):Prime f:=by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha=>isUnit_iff_ne_zero.mpr fun z=>?_).prime
  have hf:f=0:=by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u:Equation} (hu:proper u):Prime (form u):=deg_prime (form_deg hu)

theorem split_dvd {F:Finset (Finset Point)} {f:Finset Point→Curve}
    (pr:∀ t∈F,Prime (f t)) {c:Curve} (d:c ∣ ∏ t∈F,f t) :
    ∃ G⊆F,Associated c (∏ t∈G,f t):=by
  induction F using Finset.induction_on generalizing c with
  | empty=>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih=>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩:=ih (fun t ht=>pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m=>ha (sub m))]
    exact eq.symm.mul_mul as
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A:Finset Point) (u:Finset Point→Equation):Prop:=
  ∀ t,IsLine A t→proper (u t)∧t=lineSet A (u t)

theorem eqs_exist (A:Finset Point):∃ u,Eqs A u:=by
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u:Finset Point→Equation) (T:Finset (Finset Point)):Curve:=∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {u:Finset Point→Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}

theorem Eqs.mem (hu:Eqs A u) {t:Finset Point} (ht:IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (form (u t))=0↔p∈t:=by
  rw [form_through]
  conv_rhs=>rw [(hu t ht).2]
  simp [lineSet,hp]

theorem Eqs.zero (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (lp u T)=0↔p∈T.biUnion id:=by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t=>and_congr_right fun ht=>hu.mem (lines t ht) hp

theorem Eqs.same (hu:Eqs A u) (hl:IsLine A L) (hm:IsLine A M)
    (d:form (u L) ∣ form (u M)):L=M:=by
  have e:=(form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa:=hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩:=d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa:=hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩:=e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])

theorem Eqs.dvd (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) (hl:IsLine A L)
    (d:form (u L) ∣ lp u T):L∈T:=by
  obtain ⟨t,ht,e⟩:=(form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht

theorem assoc_facts {F P:Curve} (nz:P≠0) (as:Associated F P) :
    F.totalDegree=P.totalDegree∧(∀ p,valAt p F=0↔valAt p P=0):=by
  obtain ⟨w,hw⟩:=as.dvd
  obtain ⟨v,hv⟩:=as.symm.dvd
  have nF:F≠0:=fun e=>nz (by rw [hw,e,zero_mul])
  have nw:w≠0:=fun e=>nz (by rw [hw,e,mul_zero])
  have nv:v≠0:=fun e=>nF (by rw [hv,e,mul_zero])
  have a:=(congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b:=(congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p=>⟨fun z=>by rw [hw,map_mul,z,zero_mul],
    fun z=>by rw [hv,map_mul,z,zero_mul]⟩⟩

theorem Eqs.split (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) {F:Curve} (d:F ∣ lp u T) :
    ∃ G⊆T,G.card=F.totalDegree∧(∀ p∈A,valAt p F=0↔p∈G.biUnion id)∧
      ∀ t∈G,form (u t) ∣ F:=by
  obtain ⟨G,sub,as⟩:=split_dvd (F:=T) (f:=fun t=>form (u t)) (c:=F)
    (fun t ht=>form_prime (hu t (lines t ht)).1) d
  have good:∀ t∈G,proper (u t):=fun t ht=>(hu t (lines t (sub ht))).1
  have nz:lp u G≠0:=prod_ne_zero_iff.mpr fun t ht=>form_ne_zero (good t ht)
  obtain ⟨a,b⟩:=assoc_facts (P:=lp u G) nz as
  have n:(lp u G).totalDegree=G.card:=partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht=>lines t (sub ht)) hp)
  intro t ht
  have one:form (u t) ∣ lp u G:=dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
structure Quartic (A:Finset Point) (S:Point→Finset (Finset Point)) (L:Finset Point)
    (F:Curve):Prop where
  nz:F≠0
  deg:F.totalDegree=4
  zero:∀ p∈A,p∉L→p∉users A S L→valAt p F=0
variable (h:IsGC 7 A) (c:Capped A 6) (cov:∀ y∈A,IsCover A y (S y)) (hu:Eqs A u)
include h c cov
omit h c cov in

theorem Quartic.off {F:Curve} (q:Quartic A S L F) (hu:Eqs A u) (hl:IsLine A L) :
    ∀ p∈A,p∉users A S L→valAt p (form (u L) * F)=0:=by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a=>q.zero p hp a no
include hu
omit h c in
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Aligned (x y z:Point):Prop:=
  (y.1-x.1)*(z.2-x.2)=(y.2-x.2)*(z.1-x.1)

theorem Aligned.symm {x y z:Point} (h:Aligned x y z):Aligned x z y:=by
  unfold Aligned at *; linarith

theorem Aligned.trans {x y z w:Point} (ne:y≠x) (h:Aligned x y z) (g:Aligned x y w) :
    Aligned x z w:=by
  unfold Aligned at *
  by_cases a:y.1 - x.1=0
  · have b:y.2 - x.2≠0:=fun b=>ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z:Point):Equation:=(y.2-z.2,z.1-y.1,y.1*z.2-z.1*y.2)

theorem join_proper {y z:Point} (ne:y≠z):proper (join y z):=by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))

theorem join_left (y z:Point):through (join y z) y:=by unfold through join; ring

theorem join_right (y z:Point):through (join y z) z:=by unfold through join; ring

theorem join_through {x y z:Point}:through (join y z) x↔Aligned x y z:=by
  unfold through join Aligned
  constructor <;> intro h <;> linarith

theorem pairing_separator (x:Point):∀ (d:ℕ) (E:Finset Point),x∉E→E.card≤2*d→
    (∀ y∈E,(E.filter (Aligned x y)).card≤d)→
    ∃ G:Curve,G.totalDegree≤d∧valAt x G≠0∧∀ y∈E,valAt y G=0:=by
  intro d
  induction d with
  | zero=>
    intro E _ c _
    have:E=∅:=card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih=>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y:Point):Aligned x y y:=by unfold Aligned; ring
    have ext (P:Curve) (E':Finset Point) (dp:P.totalDegree≤1) (xp:valAt x P≠0)
        (sub:E'⊆E) (rest:∀ y∈E,y∉E'→valAt y P=0) (c':E'.card≤2*d)
        (g':∀ y∈E',(E'.filter (Aligned x y)).card≤d) :
        ∃ G:Curve,G.totalDegree≤d+1∧valAt x G≠0∧∀ y∈E,valAt y G=0:=by
      obtain ⟨G,dg,xg,zg⟩:=ih E' (fun h=>xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m:y∈E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩:=exists_max_image E (fun y=>(E.filter (Aligned x y)).card) non
    have yx:y≠x:=fun e=>xE (e ▸ hy)
    by_cases all:∀ z∈E,Aligned x y z
    · have eq:E.filter (Aligned x y)=E:=filter_true_of_mem all
      have b:=g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩:=line_separates_two yx
      have k:(E.erase y).card≤d:=by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _=>(card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have:w=y:=by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩:=all
    obtain ⟨z,hz,mz⟩:=exists_max_image (E.filter fun z=>¬ Aligned x y z)
      (fun y=>(E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩:=mem_filter.mp hz
    have yz:y≠z:=fun e=>nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e=>nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q:w=y
      · exact q ▸ join_left y z
      · have:w=z:=by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE:w∈E:=mem_of_mem_erase (mem_of_mem_erase hw)
    have mono:((E.erase y).erase z).filter (Aligned x w)⊆E.filter (Aligned x w):=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v:Point) (hv:v∈E) (a:Aligned x w v)
        (out:v∉(E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card≤d:=by
      have lt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e=>by
        have m:v∈E.filter (Aligned x w):=mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have:=g w wE
      omega
    by_cases a:Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b:Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q:Point} (n:¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)):=by
      refine disjoint_left.mpr fun v hv hv'=>n ?_
      have a1:=(mem_filter.mp hv).2
      have a2:=(mem_filter.mp hv').2
      exact Aligned.trans (fun e=>xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three:=card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1:=my w wE
    have h2:=mz w (mem_filter.mpr ⟨wE,fun e=>a e.symm⟩)
    have h3:=my z zE
    have h4:=card_le_card mono
    have h5:0 < (E.filter (Aligned x w)).card:=card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega

theorem small_separator {x:Point} {d:ℕ} {E:Finset Point} (xE:x∉E) (c:E.card≤d) :
    ∃ G:Curve,G.totalDegree≤d∧valAt x G≠0∧∀ y∈E,valAt y G=0:=
  pairing_separator x d E xE (by omega) (fun _ _=>(card_le_card (filter_subset ..)).trans c)

theorem collinear_of_dependent {D:Finset Point} {d:ℕ} (non:D.Nonempty)
    (dep:∀ y∈D,¬ CanSep d D y)
    (few:∀ E⊆D,(∀ y∈E,CanSep d E y)→E.card≤2*d) :
    ∃ u:Equation,proper u∧(∀ y∈D,through u y)∧d+2≤D.card:=by
  have bad:(D.powerset.filter fun E=>∃ y∈E,¬ CanSep d E y).Nonempty:=by
    obtain ⟨y,hy⟩:=non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩:=exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩:=mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep:∀ y∈E.erase x,CanSep d (E.erase x) y:=by
    by_contra! h
    have:=least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have:=card_pos.mpr ⟨x,hx⟩
    omega
  have c:=few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩:∃ y∈E.erase x,d+1≤((E.erase x).filter (Aligned x y)).card:=by
    by_contra! h
    obtain ⟨G,a,b,z⟩:=pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy=>by have:=h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne=>z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy:x≠y:=(ne_of_mem_erase hy).symm
  let u:=join x y
  have pu:proper u:=join_proper xy
  let P:=D.filter (through u)
  have xP:x∈P:=mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v:Point} (a:Aligned x y v):through u v:=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP:d+1≤(P.erase x).card:=big.trans (card_le_card fun v hv=>by
    obtain ⟨m,a⟩:=mem_filter.mp hv
    obtain ⟨n,e⟩:=mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2≤P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩:=h
  let Q:=D.filter fun v=>¬ through u v
  have mQ {v:Point}:v∈Q↔v∈D∧¬ through u v:=mem_filter
  have off (B:Finset Point) (w:Point) (nw:¬ through u w) (wB:w∉B) (c:B.card+1≤d) :
      ∃ G:Curve,G.totalDegree≤d∧valAt w G≠0∧
        (∀ y∈B,valAt y G=0)∧∀ y,through u y→valAt y G=0:=by
    obtain ⟨G,dg,wg,zg⟩:=small_separator wB (le_refl B.card)
    refine ⟨form u * G,(totalDegree_mul ..).trans (by have:=form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e=>nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many:d≤Q.card
  · obtain ⟨T,TQ,Tc⟩:=exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩:=exists_subset_card_eq (show d+1≤P.card by omega)
    have dis:Disjoint T R:=disjoint_left.mpr fun v a b=>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have:=few (T∪R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩:=off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have:=card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne=>?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu:through u v:=(mem_filter.mp (RP vR)).2
        have vT:v∉T:=fun a=>disjoint_left.mp dis a vR
        have dis':Disjoint T (R.erase v):=dis.mono_right (erase_subset ..)
        have rc:(R.erase v).card=d:=by rw [card_erase_of_mem vR]; omega
        have col {p q:Point} (pv:p≠v) (hp:through u p) (hq:Aligned v p q) :
            through u q:=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩:=pairing_separator v d (T∪R.erase v)
          (fun e=>(mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq=>?_)).trans Tc.le
              obtain ⟨m,a⟩:=mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq=>?_)).trans rc.le
              obtain ⟨m,a⟩:=mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne=>z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ:w∈Q:=mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩:=off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have:=card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne=>?_⟩
    by_cases t:through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d:ℕ):ℕ:=(d+2)*(d+1)/2
def MaxUnion (A:Finset Point) (W:Finset (Finset Point)):Prop:=
  (∀ t∈W,IsLine A t)∧(W.biUnion id).card + tri (7-W.card)=36

theorem rest_separates {A:Finset Point} {x:Point} (hx:x∈A) {F W:Finset (Finset Point)}
    (cov:IsCover A x F) (sub:W⊆F) {u:Finset Point→Equation}
    (line:∀ t,IsLine A t→t=lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t∈F \ W,form (u t)):=by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b:=sum_le_sum (s:=F \ W) (fun t _=>form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e=>?_
    have k:=(mem_sdiff.mp ht).1
    have b:x∈F.biUnion id:=mem_biUnion.mpr ⟨t,k,by
      change x∈t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩:=mem_sdiff.mp hy
    have a:y∈F.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp a
    change y∈t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w=>out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2

theorem uses_of_separator {A:Finset Point} (h:IsGC 7 A) {x:Point}
    {F W:Finset (Finset Point)} (cov:IsCover A x F) (size:W.card≤7)
    (lines:∀ t∈W,IsLine A t∧t.Nonempty) (hx:x∈A \ W.biUnion id)
    (sep:CanSep (7-W.card) (A \ W.biUnion id) x):W⊆F:=by
  obtain ⟨xa,avoid⟩:=mem_sdiff.mp hx
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have lt (t) (ht:t∈W):=(hu t (lines t ht).1).2
  let e:=(Finset.equivFinOfCardEq cov.1).symm
  let L:Fin 7→Equation:=fun i=>u (e i).val
  have ls (i:Fin 7):(e i).val=lineSet A (L i):=(hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht:t∈W):¬ through (u t) x:=fun m=>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i:Fin 7):¬ through (L i) x:=by
    intro m
    have bad:x∈F.biUnion id:=mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩:=sep
  let B:=∏ t∈W,form (u t)
  have bn:valAt x B≠0:=by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he=>av t ht ((form_through _ _).mp he)
  have bd:(B*T).totalDegree≤7:=by
    have b:B.totalDegree≤W.card:=by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:=W) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz:∀ y∈A,y≠x→valAt y (B*T)=0:=by
    intro y hy ne
    rw [map_mul]
    by_cases hit:y∈W.biUnion id
    · obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
      change y∈t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd:(∏ i,form (L i)).totalDegree≤7:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin 7))) (fun i _=>form_degree (L i)))
  have pz:∀ y∈A,y≠x→valAt y (∏ i,form (L i))=0:=by
    intro y hy ne
    have hit:y∈F.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hit
    obtain ⟨i,hi⟩:=e.surjective ⟨t,ht⟩
    have m:y∈(e i).val:=by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv:=gc_separator_multiple h pd bd (fun e=>mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di:form (u t) ∣ B:=dvd_prod_of_mem (fun j=>form (u j)) ht
  have nt:(lineSet A (u t)).Nonempty:=by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩:=trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property

theorem union_lines_capacity {A:Finset Point} (h:IsGC 7 A) {W:Finset (Finset Point)}
    (size:W.card≤7) (lines:∀ t∈W,IsLine A t) :
    (W.biUnion id).card + tri (7-W.card)≤36:=by
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have e:W.biUnion id=W.biUnion (fun t=>lineSet A (u t)):=
    biUnion_congr rfl fun t ht=>(hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht=>(hu t (lines t ht)).1) size

theorem canSep_of_rest {Y Z:Finset Point} {d:ℕ} {y:Point} (hy:y∈Z)
    (rest:∀ z∈Z,z∉Y→CanSep d Z z) (sep:CanSep d Y y):CanSep d Z y:=by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩:=sep
  obtain ⟨z,hz,ne,nz,gn⟩:=second_nonuser hy no dg gy
  by_cases m:z∈Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)

theorem fixed_dichotomy {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (pos:1≤d)
    (size:W.card + d=7) (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri d < (A.filter fun x=>W⊆S x).card + 2*d + 1) :
    (MaxUnion A W∧(A.filter fun x=>W⊆S x).card=tri d)∨
    ∃ N,N∉W∧MaxUnion A (insert N W)∧(A.filter fun x=>W⊆S x).card + (d+1)=tri d:=by
  let U:=A.filter fun x=>W⊆S x
  let Z:=W.biUnion id
  let D:=A \ (Z∪U)
  obtain ⟨x₀,hx₀⟩:=non
  have ua {x} (hx:x∈U):x∈A:=(mem_filter.mp hx).1
  have common (x) (hx:x∈U):W⊆S x:=(mem_filter.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:=(cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:=⟨lines t ht,card_pos.mp (by
    have:=IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z⊆A:=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x∉Z:=by
    intro m
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp m
    have a:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card=d:=by omega
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x:=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht=>(hu t ht).2)⟩
  have DY:D⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z=>(mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY:U⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep:∀ y∈D,¬ CanSep d D y:=by
    intro y hy sep
    have rest (z) (hz:z∈A \ Z) (nd:z∉D):CanSep d (A \ Z) z:=by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e=>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s:=canSep_of_rest (DY hy) rest sep
    have ya:=(mem_sdiff.mp hy).1
    have use:=uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED:E⊆D) (sep:∀ y∈E,CanSep d E y):E.card + U.card≤tri d:=by
    have dis:Disjoint E U:=disjoint_left.mpr fun y a b=>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:=exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E∪U) z:=by
      obtain ⟨G,a,b,c⟩:=s
      exact ⟨G,a,b,fun y hy=>c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz=>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count:Z.card + U.card + D.card=36:=by
    have dis:Disjoint Z U:=disjoint_left.mpr fun y a b=>away b a
    have a:=card_sdiff_add_card_inter A (Z∪U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy=>ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _=36 at a
    omega
  have up:U.card≤tri d:=by simpa using indep ∅ (empty_subset _) (by simp)
  have capW:=union_lines_capacity h (by omega:W.card≤7) lines
  rw [ed] at capW
  change Z.card + tri d≤36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card + _=36; omega⟩,by change U.card=_; omega⟩
  right
  obtain ⟨v,pv,on,long⟩:=collinear_of_dependent nonD dep (fun E ED sep=>by
    have:=indep E ED sep
    change tri d < U.card + 2*d+1 at big
    omega)
  let N:=lineSet A v
  have DN:D⊆N:=fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW:N∉W:=by
    intro m
    obtain ⟨y,hy⟩:=nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN:∀ t∈insert N W,IsLine A t:=by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN:(insert N W).card=W.card + 1:=card_insert_of_notMem nW
  have capN:=union_lines_capacity h (by omega:(insert N W).card≤7) linesN
  have cover:Z.card + D.card≤((insert N W).biUnion id).card:=by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b=>(mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy=>?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩:=mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩:=exists_subset_card_eq (show d+1≤D.card by omega)
  have ind:=indep E ED (fun y hy=>by
    obtain ⟨G,a,b,c⟩:=small_separator (d:=d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne=>c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e:tri (7-(insert N W).card) + (d+1)=tri d:=by
    rw [szN,show 7-(W.card+1)=d-1 by omega]
    obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d-1,by omega⟩
    have a:(k+1+2)*(k+1+1)=(k+2)*(k+1) + 2*(k+2):=by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card + U.card + D.card=36 at count
    omega
  · change U.card + (d+1)=tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]

theorem seven_profile (V:ℕ→Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree≤ i) (up:∀ i,Up (V i)≤V (i+1))
    (top:finrank K (V 7)=7) (many:10≤∑ i∈Finset.range 7,finrank K (V i))
    (six:∃ p∈V 6,p.natDegree=6) :
    (∃ g:K[X],1≤g.natDegree∧∀ p∈V 6,g ∣ p)∨
    ((∑ i∈Finset.range 7,finrank K (V i))=11∧(∑ i∈Finset.range 4,finrank K (V i))=1∧
      (∑ i∈Finset.range 5,finrank K (V i))=3∧(∑ i∈Finset.range 6,finrank K (V i))=6)∨
    ((∑ i∈Finset.range 7,finrank K (V i))=10∧(∑ i∈Finset.range 4,finrank K (V i))=0∧
      (∑ i∈Finset.range 5,finrank K (V i))=2∧(∑ i∈Finset.range 6,finrank K (V i))=5):=by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1≤finrank K (V (i+1)):=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩:=six
  have h0:=step 0
  have h1:=step 1
  have h2:=step 2
  have h3:=step 3
  have h4:=step 4
  have h5:=step 5
  have h6:=step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos:0 < finrank K (V 6):=by by_contra! hn; omega
  have last:=h6 pos
  by_cases hi:finrank K (V 6)=6
  · have small:finrank K (Up (V 6))≤finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  by_cases five:0 < finrank K (V 5)∧finrank K (V 6)≤finrank K (V 5) + 1
  · have small:finrank K (Up (V 5))≤finrank K (V 6):=Submodule.finrank_mono (up 5)
    have eq:Up (V 5)=V 6:=Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:=growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩:=equality (V 5) five.1 (bd 5) (by omega)
    have aux (q:K[X]) (hq:q∈V 6):g ∣ q∧q.natDegree≤g.natDegree + finrank K (V 5):=by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hq
      change g ∣ a + X*c∧(a + X*c).natDegree≤_
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1:=(hg a ha).2
      have d2:=(hg c hc).2
      have:=natDegree_add_le a (X*c)
      have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have:=(aux p hp).2; omega,fun q hq=>(aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical

theorem users_growth {A:Finset Point} (h:IsGC 7 A)
    (S:Point→Finset (Finset Point)) (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (non:(users A S l).Nonempty) :
    let R:=A \ (l∪users A S l)
    ∃ m b:ℝ,(∀ i,∀ p∈V m b R i,p.natDegree≤ i)∧
      (∀ i,BinaryGrowth.Up (V m b R i)≤V m b R (i+1))∧finrank ℝ (V m b R 7)=l.card∧
      (∀ d,∑ i∈range (d+1),finrank ℝ (V m b R i)=finrank ℝ (I R d))∧
      finrank ℝ (I R 6)=(users A S l).card∧(∃ p∈V m b R 6,p.natDegree=6)∧
      ∀ g:ℝ[X],(∀ p∈V m b R 6,g ∣ p)→∃ W:Finset (Finset Point),
        g.natDegree + 1≤W.card∧l∈W∧∀ x∈users A S l,W⊆S x:=by
  let U:=users A S l
  obtain ⟨x,hx⟩:=non
  have base (y) (hy:y∈U):y∈A:=(mem_filter.mp hy).1
  have xl (y) (hy:y∈U):l∈S y:=(mem_filter.mp hy).2
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have line (t) (ht:IsLine A t):=(hu t ht).2
  have all (t) (ht:t∈U.biUnion S):IsLine A t:=by
    obtain ⟨y,hy,ht⟩:=mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩:=transverse_forms (A:=A) (U.biUnion S) u
    (fun t ht=>(hu t (all t ht)).1) (fun t ht=>line t (all t ht))
  let R:=A \ (l∪U)
  let f:=fun t=>restrictLine m b (form (u t))
  have px (y) (hy:y∈U):(∏ t∈(S y).erase l,f t)∈V m b R 6:=user_product cov m b line hy
  have av:∀ p∈R,p.2≠m*p.1+b:=fun p hp=>avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩:=all_slices m b R av
  have ranks:finrank ℝ (I R 6)=U.card∧finrank ℝ (I R 7)=l.card + U.card:=
    user_ranks_general h cov hl
  have top:finrank ℝ (V m b R 7)=l.card:=by
    have s:finrank ℝ (V m b R 7) + finrank ℝ (I R 6)=finrank ℝ (I R 7):=step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht:t∈(S x).erase l):(f t).natDegree=1:=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six:(∏ t∈(S x).erase l,f t).natDegree=6:=by
    have nz (t) (ht:t∈(S x).erase l):f t≠0:=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz,sum_congr rfl df,sum_const,smul_eq_mul,
      mul_one,card_erase_of_mem (xl x hx),(cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d=>slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd=>?_⟩
  obtain ⟨W,lW,lo,co⟩:=all_users_common (U:=U) ⟨x,hx⟩ S xl f deg sep (g:=g)
    (fun y hy=>dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩

theorem MaxUnion.off_users {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (m:MaxUnion A W)
    (size:W.card≤7):(A \ W.biUnion id).card=tri (7-W.card)∧
      ∀ x∈A \ W.biUnion id,W⊆S x:=by
  have sub:W.biUnion id⊆A:=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c:(A \ W.biUnion id).card=tri (7-W.card):=by
    have:=m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht=>⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e:W.biUnion id=(W.erase ∅).biUnion id:=by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩=>⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩=>⟨t,a.2,b⟩⟩
  have cap:=union_lines_capacity h (W:=W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht=>m.1 t (mem_of_mem_erase ht))
  have p:=card_pos.mpr ⟨_,ht⟩
  have q:=m.2
  rw [← e,card_erase_of_mem ht] at cap
  have:tri (7-W.card) < tri (7-(W.card-1)):=by
    generalize W.card=k at *
    interval_cases k <;> decide
  omega

theorem fixed_union {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} (size:W.card≤6)
    (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:tri (7-W.card) < (A.filter fun x=>W⊆S x).card + 2*(7-W.card) + 1) :
    ∃ E,W⊆E∧E.card≤W.card + 1∧MaxUnion A E∧
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id∧
      (A.filter fun x=>W⊆S x).card=tri (7-E.card):=by
  have finish {E:Finset (Finset Point)} (WE:W⊆E) (m:MaxUnion A E) (k:E.card≤7)
      (u:(A.filter fun x=>W⊆S x).card=tri (7-E.card)) :
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id:=by
    obtain ⟨c,use⟩:=m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx=>mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d:=7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN:=card_insert_of_notMem nW
    have e:(A.filter fun x=>W⊆S x).card=tri (7-(insert N W).card):=by
      rw [cN]
      generalize W.card=k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩

theorem excess_union {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (low:3≤l.card) (high:l.card≤7)
    {W:Finset (Finset Point)} (lW:l∈W) (size:9≤W.card + l.card)
    (common:∀ x∈users A S l,W⊆S x) (two:2≤(users A S l).card)
    (big:tri (l.card-2) < (users A S l).card + 2*(l.card-2) + 1) :
    ∃ W,l∈W∧MaxUnion A W∧(W.card + l.card=9∨W.card + l.card=10∧4≤l.card)∧
      users A S l=A \ W.biUnion id∧(users A S l).card=tri (7-W.card):=by
  obtain ⟨W',lW',W'W,sz⟩:=exists_subsuperset_card_eq (s:={l}) (t:=W) (n:=9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm:l∈W':=singleton_subset_iff.mp lW'
  have eq:users A S l=A.filter fun x=>W'⊆S x:=by
    ext x
    exact ⟨fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩:=fixed_union h cov (W:=W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card)=l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have:=card_le_card WE
  by_cases s:E.card + l.card=9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have:7-E.card=0:=by omega
  rw [u,this] at two
  exact absurd two (by decide)

theorem short_caps {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (hl:IsLine A l)
    (low:3≤l.card) (ex:BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W,l∈W∧MaxUnion A W∧(W.card + l.card=9∨W.card + l.card=10∧4≤l.card)∧
      users A S l=A \ W.biUnion id∧(users A S l).card=tri (7-W.card):=by
  obtain ⟨W,sz,lW,co⟩:=strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card=k at *
  have:k≤6:=by omega
  interval_cases k <;> simp only [tri] <;> omega

theorem seven_caps {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (many:10≤(users A S l).card) :
    let R:=A \ (l∪users A S l)
    (∃ W,l∈W∧W.card=3∧MaxUnion A W∧users A S l=A \ W.biUnion id∧
      (users A S l).card=15)∨
    ((users A S l).card=11∧finrank ℝ (I R 3)=1∧finrank ℝ (I R 4)=3∧
      finrank ℝ (I R 5)=6)∨
    ((users A S l).card=10∧(finrank ℝ (I R 3)=0∧finrank ℝ (I R 4)=2∧
      finrank ℝ (I R 5)=5∨∃ N≠l,∀ x∈users A S l,N∈S x)):=by
  intro R
  have non:(users A S l).Nonempty:=card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩:=users_growth h S cov hl non
  have s6:=sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩:=fac g dv
    by_cases ten:(users A S l).card=10
    · right; right
      obtain ⟨N,hN,ne⟩:=exists_mem_ne (show 1 < W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx=>co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩:=excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3:E.card=3:=by
      rcases cE with e | e
      · exfalso
        have k:E.card=2:=by omega
        have a:=mE.2
        have b:=(card_biUnion_le (s:=E) (t:=id)).trans
          (sum_le_sum fun t ht=>(mE.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,k] at b
        rw [k] at a
        simp [tri] at a
        omega
      · omega
    exact ⟨E,lE,c3,mE,eq,by rw [u,c3]⟩
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inl p)
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inr ⟨p.1,Or.inl p.2⟩)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem line_dvd_zeros {u:Equation} (hu:proper u) {d:ℕ} {F:Curve}
    (dF:F.totalDegree≤d) {R:Finset Point} (size:d < R.card) (on:∀ p∈R,through u p)
    (zero:∀ p∈R,valAt p F=0):form u ∣ F:=by
  obtain ⟨R',sub,size'⟩:=exists_subset_card_eq (show d+1≤R.card from size)
  replace on:∀ p∈R',through u p:=fun p hp=>on p (sub hp)
  replace zero:∀ p∈R',valAt p F=0:=fun p hp=>zero p (sub hp)
  clear sub size
  cases d with
  | zero=>
    have e:=(totalDegree_eq_zero_iff_eq_C (p:=F)).mp (by omega)
    obtain ⟨p,hp⟩:=card_pos.mp (show 0 < R'.card by omega)
    have z:=zero p hp
    rw [e] at z ⊢
    have:coeff 0 F=0:=by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d=>
  have sep (x) (hx:x∈R'):CanSep (d+1) R' x:=by
    choose! l dl zl nl using fun q (hq:q≠x)=>line_separates_two hq
    refine ⟨∏ q∈R'.erase x,l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a:=sum_le_sum (s:=R'.erase x) (fun q hq=>dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq=>nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur:Function.Surjective (samples R' (d+1)):=fun g=>interpolate_users g fun x _=>sep x x.2
  have rk:=LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g:DSpace d→ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))):=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v=>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v=>mem_I.mpr fun p hp=>by
        change valAt p (form u * v.val)=0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj:Function.Injective g:=fun a b e=>mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w:↥(LinearMap.ker (samples R' (d+1)))=>w.val.val) e)
  have dim:finrank ℝ (DSpace d)=finrank ℝ ↥(LinearMap.ker (samples R' (d+1))):=by
    rw [dim_space]
    have e:(d+1+2)*(d+1+1)=(d+2)*(d+1) + 2*(d+2):=by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z:↥(LinearMap.ker (samples R' (d+1))):=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w:↥(LinearMap.ker (samples R' (d+1)))=>w.val.val) hv).symm⟩
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem common_rest {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ}
    (size:W.card + d=7) (non:(A.filter fun x=>W⊆S x).Nonempty) :
    let U:=A.filter fun x=>W⊆S x
    let D:=A \ (W.biUnion id∪U)
    (∀ t∈W,IsLine A t)∧(∀ y∈D,¬ CanSep d D y)∧
    (∀ E⊆D,(∀ y∈E,CanSep d E y)→E.card + U.card≤tri d)∧
    (W.biUnion id).card + U.card + D.card=36:=by
  intro U D
  let Z:=W.biUnion id
  obtain ⟨x₀,hx₀⟩:=non
  have ua {x} (hx:x∈U):x∈A:=(mem_filter.mp hx).1
  have common (x) (hx:x∈U):W⊆S x:=(mem_filter.mp hx).2
  have lines (t) (ht:t∈W):IsLine A t:=(cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht:t∈W):IsLine A t∧t.Nonempty:=⟨lines t ht,card_pos.mp (by
    have:=IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA:Z⊆A:=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx:x∈U):x∉Z:=by
    intro m
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp m
    have a:x∈(S x).biUnion id:=mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed:7 - W.card=d:=by omega
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have us (x) (hx:x∈U):CanSep d (A \ Z) x:=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht=>(hu t ht).2)⟩
  have DY:D⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z=>(mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY:U⊆A \ Z:=fun y hy=>mem_sdiff.mpr ⟨ua hy,away hy⟩
  refine ⟨lines,fun y hy sep=>?_,fun E ED sep=>?_,?_⟩
  · have rest (z) (hz:z∈A \ Z) (nd:z∉D):CanSep d (A \ Z) z:=by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e=>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s:=canSep_of_rest (DY hy) rest sep
    have ya:=(mem_sdiff.mp hy).1
    have use:=uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  · have dis:Disjoint E U:=disjoint_left.mpr fun y a b=>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩:=exists_nonuser c
    have mono {z} (s:CanSep d (A \ Z) z):CanSep d (E∪U) z:=by
      obtain ⟨G,a,b,c⟩:=s
      exact ⟨G,a,b,fun y hy=>c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz=>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  · have dis:Disjoint Z U:=disjoint_left.mpr fun y a b=>away b a
    have a:=card_sdiff_add_card_inter A (Z∪U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy=>ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _=36 at a
    change Z.card + U.card + D.card=36
    omega

theorem peel_dep {D:Finset Point} {d:ℕ} (dep:∀ y∈D,¬ CanSep (d+1) D y) (v:Equation) :
    ∀ y∈D.filter (fun p=>¬ through v p),¬ CanSep d (D.filter fun p=>¬ through v p) y:=by
  rintro y hy ⟨G,dg,yg,zg⟩
  obtain ⟨yD,yv⟩:=mem_filter.mp hy
  refine dep y yD ⟨form v * G,(totalDegree_mul ..).trans (by have:=form_degree v; omega),?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero (fun e=>yv ((form_through ..).mp e)) yg
  · intro z hz ne
    rw [map_mul]
    by_cases t:through v z
    · rw [(form_through ..).mpr t,zero_mul]
    · rw [zg z (mem_filter.mpr ⟨hz,t⟩) ne,mul_zero]

theorem peel_sep {E T:Finset Point} {d:ℕ} {v:Equation} (off:∀ y∈E,¬ through v y)
    (on:∀ y∈T,through v y) (sep:∀ y∈E,CanSep d E y) (few:T.card≤d+2) :
    ∀ y∈E∪T,CanSep (d+1) (E∪T) y:=by
  have a (y) (hy:y∈E):CanSep (d+1) (E∪T) y:=by
    obtain ⟨G,dg,yg,zg⟩:=sep y hy
    refine ⟨form v * G,(totalDegree_mul ..).trans (by have:=form_degree v; omega),?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e=>off y hy ((form_through ..).mp e)) yg
    · intro z hz ne
      rw [map_mul]
      rcases mem_union.mp hz with t | t
      · rw [zg z t ne,mul_zero]
      · rw [(form_through ..).mpr (on z t),zero_mul]
  intro y hy
  rcases mem_union.mp hy with t | t
  · exact a y t
  refine canSep_of_rest hy (Y:=T) (fun z hz nz=>a z ((mem_union.mp hz).resolve_right nz)) ?_
  obtain ⟨G,p,q,r⟩:=small_separator (d:=d+1) (notMem_erase y T)
    (by rw [card_erase_of_mem t]; omega)
  exact ⟨G,p,q,fun z hz ne=>r z (mem_erase.mpr ⟨ne,hz⟩)⟩

theorem fixed_boundary {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {W:Finset (Finset Point)} {d:ℕ} (two:2≤d)
    (size:W.card + d=7) (non:(A.filter fun x=>W⊆S x).Nonempty)
    (big:(A.filter fun x=>W⊆S x).card + 2*d + 1=tri d) :
    ∃ E,W⊆E∧E.card=W.card + 2∧MaxUnion A E∧
      (A.filter fun x=>W⊆S x)=A \ E.biUnion id:=by
  obtain ⟨lines,dep,indep,count⟩:=common_rest h cov size non
  let U:=A.filter fun x=>W⊆S x
  let Z:=W.biUnion id
  let D:=A \ (Z∪U)
  change ∀ y∈D,¬ CanSep d D y at dep
  change ∀ E⊆D,(∀ y∈E,CanSep d E y)→E.card + U.card≤tri d at indep
  change Z.card + U.card + D.card=36 at count
  change U.card + 2*d + 1=tri d at big
  have capW:=union_lines_capacity h (by omega:W.card≤7) lines
  rw [show 7-W.card=d by omega] at capW
  change Z.card + tri d≤36 at capW
  obtain ⟨x,hx⟩:=non
  obtain ⟨xa,xW⟩:=mem_filter.mp hx
  obtain ⟨c7,ls,eq⟩:=cov x xa
  obtain ⟨t,ht,three⟩:∃ t∈S x \ W,3≤(t∩D).card:=by
    by_contra! few
    have sub:D⊆(S x \ W).biUnion fun t=>t∩D:=by
      intro y hy
      obtain ⟨ya,yn⟩:=mem_sdiff.mp hy
      have:y∈(S x).biUnion id:=by
        rw [eq]
        exact mem_erase.mpr ⟨fun e=>yn (mem_union_right _ (e ▸ hx)),ya⟩
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tW=>yn (mem_union_left _
        (mem_biUnion.mpr ⟨t,tW,yt⟩))⟩,mem_inter.mpr ⟨yt,hy⟩⟩
    have a:=(card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht=>by
      have:=few t ht; omega)
    rw [card_sdiff_of_subset xW,c7,show 7-W.card=d by omega] at a
    omega
  obtain ⟨tS,tW⟩:=mem_sdiff.mp ht
  obtain ⟨v,pv,tv⟩:=ls t tS
  obtain ⟨e,rfl⟩:∃ e,d=e+1:=⟨d-1,by omega⟩
  let D':=D.filter fun p=>¬ through v p
  have onv {p} (hp:p∈t):through v p:=by rw [tv] at hp; exact (mem_filter.mp hp).2
  obtain ⟨T,TD,Tc⟩:=exists_subset_card_eq three
  have few (E) (ED:E⊆D') (sep:∀ y∈E,CanSep e E y):E.card≤2*e:=by
    have off (y) (hy:y∈E):¬ through v y:=(mem_filter.mp (ED hy)).2
    have on (y) (hy:y∈T):through v y:=onv (mem_inter.mp (TD hy)).1
    have s:=indep (E∪T) (union_subset (ED.trans (filter_subset ..))
      (TD.trans inter_subset_right)) (peel_sep off on sep (by omega))
    rw [card_union_of_disjoint (disjoint_left.mpr fun y a b=>off y a (on y b))] at s
    omega
  have tl:IsLine A t:=ls t tS
  have step:tri e + (e+2)=tri (e+1):=by
    have a:(e+1+2)*(e+1+1)=(e+2)*(e+1) + 2*(e+2):=by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  have dZ:Disjoint Z D:=disjoint_left.mpr fun y a b=>
    (mem_sdiff.mp b).2 (mem_union_left _ a)
  rcases D'.eq_empty_or_nonempty with em | nonD
  · exfalso
    have cap:=union_lines_capacity h (W:=insert t W)
      (by rw [card_insert_of_notMem tW]; omega) (fun s hs=>by
        rcases mem_insert.mp hs with rfl | m
        exacts [tl,lines s m])
    rw [card_insert_of_notMem tW,show 7-(W.card+1)=e by omega] at cap
    have sub:Z∪D⊆(insert t W).biUnion id:=by
      intro y hy
      rw [biUnion_insert]
      rcases mem_union.mp hy with a | a
      · exact mem_union_right _ a
      · refine mem_union_left _ (?_:y∈t)
        rw [tv]
        refine mem_filter.mpr ⟨(mem_sdiff.mp a).1,?_⟩
        by_contra n
        exact notMem_empty y (em ▸ mem_filter.mpr ⟨a,n⟩)
    have:=card_le_card sub
    rw [card_union_of_disjoint dZ] at this
    omega
  obtain ⟨w,pw,on,_⟩:=collinear_of_dependent nonD (peel_dep dep v) few
  let N:=lineSet A w
  have DA:D⊆A:=sdiff_subset
  have DN:D'⊆N:=fun y hy=>mem_filter.mpr ⟨DA (mem_filter.mp hy).1,on y hy⟩
  obtain ⟨y,hy⟩:=nonD
  obtain ⟨yD,yv⟩:=mem_filter.mp hy
  have nt:N∉insert t W:=by
    intro m
    rcases mem_insert.mp m with e | m
    · exact yv (onv (e ▸ DN hy))
    · exact disjoint_left.mp dZ (mem_biUnion.mpr ⟨N,m,DN hy⟩) yD
  have cE:(insert N (insert t W)).card=W.card + 2:=by
    rw [card_insert_of_notMem nt,card_insert_of_notMem tW]
  have lE (s) (hs:s∈insert N (insert t W)):IsLine A s:=by
    rcases mem_insert.mp hs with rfl | m
    · exact ⟨w,pw,rfl⟩
    rcases mem_insert.mp m with rfl | m
    exacts [tl,lines s m]
  have cap:=union_lines_capacity h (by omega) lE
  have sub:Z∪D⊆(insert N (insert t W)).biUnion id:=by
    intro y hy
    rw [biUnion_insert,biUnion_insert]
    rcases mem_union.mp hy with a | a
    · exact mem_union_right _ (mem_union_right _ a)
    by_cases n:through v y
    · refine mem_union_right _ (mem_union_left _ (?_:y∈t))
      rw [tv]
      exact mem_filter.mpr ⟨DA a,n⟩
    · exact mem_union_left _ (DN (mem_filter.mpr ⟨a,n⟩))
  have low:=card_le_card sub
  rw [card_union_of_disjoint dZ] at low
  obtain ⟨f,rfl⟩:∃ f,e=f+1:=⟨e-1,by omega⟩
  have step':tri f + (f+2)=tri (f+1):=by
    have a:(f+1+2)*(f+1+1)=(f+2)*(f+1) + 2*(f+2):=by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  rw [cE,show 7-(W.card+2)=f by omega] at cap
  have m:MaxUnion A (insert N (insert t W)):=
    ⟨lE,by rw [cE,show 7-(W.card+2)=f by omega]; omega⟩
  have WE:W⊆insert N (insert t W):=(subset_insert ..).trans (subset_insert ..)
  refine ⟨_,WE,cE,m,?_⟩
  obtain ⟨c,use⟩:=m.off_users h cov (by omega)
  refine (eq_of_subset_of_card_le (fun x hx=>mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) ?_).symm
  rw [c,cE,show 7-(W.card+2)=f by omega]
  change U.card≤_
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem pairing_rank {D:Finset Point} {a b:ℕ} (dep:∀ y∈D,¬ CanSep (a+b) D y) :
    tri a + tri b≤D.card + finrank ℝ (I D a) + finrank ℝ (I D b):=by
  let M:=LinearMap.range (samples D (a+b))
  let e:↥D→(↥D→ℝ):=fun y=>Pi.single y 1
  have ne (y:↥D):M.mkQ (e y)≠0:=by
    intro z
    obtain ⟨G,hG⟩:=(Submodule.Quotient.mk_eq_zero M).mp z
    refine dep y.val y.property ⟨G.val,(mem_restrictTotalDegree _ _ _).mp G.property,?_,?_⟩
    · have:=congrFun hG y
      change valAt y.val G.val=_ at this
      rw [this]
      simp [e]
    · intro w hw nw
      have:=congrFun hG ⟨w,hw⟩
      change valAt w G.val=_ at this
      rw [this]
      exact Pi.single_eq_of_ne (fun q=>nw (congrArg Subtype.val q)) _
  obtain ⟨φ,hφ⟩:=Module.exists_dual_forall_apply_ne_zero (K:=ℝ) (fun y=>M.mkQ (e y)) ne
  let ψ:(↥D→ℝ)→ₗ[ℝ] ℝ:=φ.comp M.mkQ
  let B:(↥D→ℝ)→ₗ[ℝ] Module.Dual ℝ (↥D→ℝ):=(LinearMap.mul ℝ (↥D→ℝ)).compr₂ ψ
  have Bv (f g:↥D→ℝ):B f g=ψ (f*g):=rfl
  have inj:Function.Injective B:=by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext y
    have z:B f (e y)=0:=by rw [hf]; rfl
    have s:f * e y=f y • e y:=by
      ext w
      by_cases q:w=y
      · subst q; simp [e]
      · simp [e,q]
    rw [Bv,s,map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (hφ y)
  have sub:(LinearMap.range (samples D a)).map B≤
      (LinearMap.range (samples D b)).dualAnnihilator:=by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨q,rfl⟩
    rw [Bv]
    have m:samples D a p * samples D b q∈M:=
      ⟨⟨p.val*q.val,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul ..).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp p.property)
        ((mem_restrictTotalDegree _ _ _).mp q.property)))⟩,by
          ext w; exact map_mul (valAt w.val) p.val q.val⟩
    change φ (M.mkQ _)=0
    rw [show M.mkQ _=0 from (Submodule.Quotient.mk_eq_zero M).mpr m,map_zero]
  have r:=Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective B inj _).finrank_eq] at r
  have s:=Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (samples D b))
  rw [finrank_pi,Fintype.card_coe] at s
  have na:=(samples D a).finrank_range_add_finrank_ker
  have nb:=(samples D b).finrank_range_add_finrank_ker
  rw [dim_space] at na nb
  change _ + finrank ℝ (I D a)=tri a at na
  change _ + finrank ℝ (I D b)=tri b at nb
  omega

theorem users_single (A:Finset Point) (S:Point→Finset (Finset Point)) (l:Finset Point) :
    (A.filter fun x=>{l}⊆S x)=users A S l:=by
  ext x; simp [users]

theorem line_rest {A:Finset Point} (h:IsGC 7 A) {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} (non:(users A S l).Nonempty) :
    let D:=A \ (l∪users A S l)
    IsLine A l∧(∀ y∈D,¬ CanSep 6 D y)∧
    (∀ E⊆D,(∀ y∈E,CanSep 6 E y)→E.card + (users A S l).card≤28)∧
    l.card + (users A S l).card + D.card=36:=by
  have k:=common_rest h cov (W:={l}) (d:=6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩

theorem ten_users {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (ten:(users A S l).card=10) :
    ∃ E,l∈E∧E.card=4∧MaxUnion A E∧users A S l=A \ E.biUnion id:=by
  rcases seven_caps h cap cov hl sz ten.ge with ⟨_,_,_,_,_,p⟩ | p | ⟨_,p | ⟨N,ne,co⟩⟩
  · omega
  · omega
  · obtain ⟨_,dep,_,count⟩:=line_rest h cov (l:=l) (card_pos.mp (by omega))
    have:=pairing_rank (a:=3) (b:=3) dep
    rw [p.1] at this
    simp only [tri] at this
    omega
  · have eq:(A.filter fun x=>{l,N}⊆S x)=users A S l:=by
      ext x
      refine ⟨fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 (by simp)⟩,
        fun hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,fun t ht=>?_⟩⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (mem_filter.mp hx).2
      · rw [mem_singleton.mp ht]; exact co x hx
    have two:({l,N}:Finset (Finset Point)).card=2:=card_pair ne.symm
    obtain ⟨E,WE,c,m,off⟩:=fixed_boundary h cov (W:={l,N}) (d:=5) (by omega) (by omega)
      (by rw [eq]; exact card_pos.mp (by omega)) (by rw [eq,ten])
    exact ⟨E,WE (by simp),by omega,m,eq ▸ off⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem private_count {A D:Finset Point} {d:ℕ} (sub:D⊆A) (dep:∀ y∈D,¬ CanSep d D y)
    {G:Finset (Finset Point)} (lines:∀ t∈G,IsLine A t) (few:G.card≤d)
    (non:(D \ G.biUnion id).Nonempty):d + 2≤(D \ G.biUnion id).card + G.card:=by
  by_contra! small
  obtain ⟨y,hy⟩:=non
  obtain ⟨yD,yn⟩:=mem_sdiff.mp hy
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  have on (t) (ht:t∈G) {p:Point} (hp:p∈A):p∈t↔through (u t) p:=by
    conv_lhs=>rw [(hu t (lines t ht)).2]
    simp [lineSet,hp]
  obtain ⟨T,dT,yT,zT⟩:=small_separator (d:=d-G.card) (notMem_erase y (D \ G.biUnion id))
    (by rw [card_erase_of_mem hy]; omega)
  refine dep y yD ⟨(∏ t∈G,form (u t)) * T,?_,?_,?_⟩
  · have b:(∏ t∈G,form (u t)).totalDegree≤G.card:=by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s:=G) (fun t _=>form_degree (u t)))
    exact (totalDegree_mul ..).trans (by omega)
  · rw [map_mul,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun t ht e=>yn ?_) yT
    exact mem_biUnion.mpr ⟨t,ht,(on t ht (sub yD)).mpr ((form_through ..).mp e)⟩
  · intro z hz ne
    rw [map_mul]
    by_cases m:z∈G.biUnion id
    · obtain ⟨t,ht,zt⟩:=mem_biUnion.mp m
      rw [map_prod,prod_eq_zero ht ((form_through ..).mpr ((on t ht (sub hz)).mp zt)),zero_mul]
    · rw [zT z (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hz,m⟩⟩),mul_zero]

theorem least_cover {D:Finset Point} {F:Finset (Finset Point)} (cover:D⊆F.biUnion id) :
    ∃ G⊆F,D⊆G.biUnion id∧∀ t∈G,(D \ (G.erase t).biUnion id).Nonempty:=by
  obtain ⟨G,hG,least⟩:=exists_min_image (F.powerset.filter fun G=>D⊆G.biUnion id) card
    ⟨F,mem_filter.mpr ⟨mem_powerset_self F,cover⟩⟩
  obtain ⟨GF,GD⟩:=mem_filter.mp hG
  rw [mem_powerset] at GF
  refine ⟨G,GF,GD,fun t ht=>?_⟩
  by_contra em
  rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
  have:=least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t G).trans GF),em⟩)
  rw [card_erase_of_mem ht] at this
  have:=card_pos.mpr ⟨t,ht⟩
  omega

theorem private_sum {D:Finset Point} {G:Finset (Finset Point)} {c:ℕ}
    (cover:D⊆G.biUnion id) (big:∀ t∈G,c≤(D \ (G.erase t).biUnion id).card) :
    G.card*c≤D.card∧(G.card*c=D.card→∀ t∈G,(t∩D).card=c):=by
  let P:=fun t=>D \ (G.erase t).biUnion id
  have PD (t):P t⊆D:=sdiff_subset
  have own {t y} (ht:t∈G) (hy:y∈P t) {s} (hs:s∈G) (ys:y∈s):s=t:=by
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,ys⟩)
  have Pt {t} (ht:t∈G):P t⊆t:=fun y hy=>by
    obtain ⟨s,hs,ys⟩:=mem_biUnion.mp (cover (PD t hy))
    exact own ht hy hs ys ▸ ys
  have dis:(G:Set (Finset Point)).PairwiseDisjoint P:=fun s hs t ht ne=>
    disjoint_left.mpr fun y a b=>ne (own ht b hs (Pt hs a))
  have sum:=card_biUnion dis
  have sub:G.biUnion P⊆D:=biUnion_subset.mpr fun t _=>PD t
  have le:=card_le_card sub
  have low:=sum_le_sum big
  rw [sum_const,smul_eq_mul] at low
  change _≤∑ t∈G,(P t).card at low
  refine ⟨by omega,fun eq t ht=>?_⟩
  have all:=eq_of_subset_of_card_le sub (by omega)
  have e:t∩D=P t:=by
    ext y
    refine ⟨fun hy=>?_,fun hy=>mem_inter.mpr ⟨Pt ht hy,PD t hy⟩⟩
    obtain ⟨yt,yD⟩:=mem_inter.mp hy
    rw [← all] at yD
    obtain ⟨s,hs,ys⟩:=mem_biUnion.mp yD
    exact own hs ys ht yt ▸ ys
  rw [e]
  refine le_antisymm ?_ (big t ht)
  by_contra! gt
  have:=sum_lt_sum big ⟨t,ht,gt⟩
  rw [sum_const,smul_eq_mul] at this
  change _ < ∑ t∈G,(P t).card at this
  omega

theorem cover_rest {A:Finset Point} {S:Point→Finset (Finset Point)}
    (cov:∀ y∈A,IsCover A y (S y)) {l:Finset Point} {x:Point} (hx:x∈users A S l) :
    (∀ t∈(S x).erase l,IsLine A t)∧((S x).erase l).card=6∧
      A \ (l∪users A S l)⊆((S x).erase l).biUnion id:=by
  obtain ⟨xa,xl⟩:=mem_filter.mp hx
  obtain ⟨c,lines,eq⟩:=cov x xa
  refine ⟨fun t ht=>lines t (mem_of_mem_erase ht),by rw [card_erase_of_mem xl,c],fun y hy=>?_⟩
  obtain ⟨ya,yn⟩:=mem_sdiff.mp hy
  have:y∈(S x).biUnion id:=by
    rw [eq]; exact mem_erase.mpr ⟨fun e=>yn (mem_union_right _ (e ▸ hx)),ya⟩
  obtain ⟨t,ht,yt⟩:=mem_biUnion.mp this
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e=>yn (mem_union_left _ (e ▸ yt)),ht⟩,yt⟩

theorem eleven_cover {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (sz:l.card=7) (used:(users A S l).card=11) {x:Point}
    (hx:x∈users A S l) :
    let D:=A \ (l∪users A S l)
    (∀ t∈S x,t≠l→(t∩D).card=3)∨
    ∃ F⊆(S x).erase l,F.card=3∧D⊆F.biUnion id∧∀ t∈F,(t∩D).card=6:=by
  intro D
  obtain ⟨_,dep,_,count⟩:=line_rest h cov (l:=l) ⟨x,hx⟩
  have cD:D.card=18:=by change _ + _ + D.card=36 at count; omega
  obtain ⟨lines,six,cover⟩:=cover_rest cov hx
  obtain ⟨G,sub,GD,non⟩:=least_cover cover
  have le:=card_le_card sub
  have lG (t) (ht:t∈G):=lines t (sub ht)
  have big (t) (ht:t∈G):9 - G.card≤(D \ (G.erase t).biUnion id).card:=by
    have p:=card_pos.mpr ⟨t,ht⟩
    have:=private_count (A:=A) sdiff_subset dep (G:=G.erase t)
      (fun s hs=>lG s (mem_of_mem_erase hs)) (by rw [card_erase_of_mem ht]; omega) (non t ht)
    rw [card_erase_of_mem ht] at this
    change _≤(D \ _).card + _ at this
    omega
  obtain ⟨a,b⟩:=private_sum GD big
  have up:=(card_le_card GD).trans (card_biUnion_le.trans
    (sum_le_sum fun t ht=>(lG t ht).le cap))
  rw [sum_const,smul_eq_mul] at up
  rw [six] at le
  rw [cD] at a b up
  have:G.card=3∨G.card=6:=by
    generalize G.card=g at *
    interval_cases g <;> omega
  rcases this with g | g
  · rw [g] at b
    exact Or.inr ⟨G,sub,g,GD,b rfl⟩
  · rw [g] at b
    have e:=eq_of_subset_of_card_le sub (by omega)
    exact Or.inl fun t ht ne=>b rfl t (e ▸ mem_erase.mpr ⟨ne,ht⟩)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_rows {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:(users A S l).card=11) :
    ∃ F⊆R.erase l,F.card=3∧(insert l F).biUnion id=A \ users A S l∧
      ∀ t∈F,(t \ l).card=6:=by
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < (A \ R.biUnion id).card by omega)
  have hxA:=(mem_sdiff.mp hx).1
  have hxU:x∈users A S l:=mem_filter.mpr ⟨hxA,force x hx hl⟩
  let Z:=A \ (l∪users A S l)
  obtain ⟨_,_,_,tot⟩:=line_rest h cov (l:=l) ⟨x,hxU⟩
  have z:Z.card=18:=by change _ + _ + Z.card=36 at tot; omega
  have allZ:Z⊆(R.erase l).biUnion id:=by
    intro y hy
    obtain ⟨ya,off⟩:=mem_sdiff.mp hy
    have yr:y∈R.biUnion id:=by
      by_contra no
      exact off (mem_union_right _ (show y∈users A S l from
        mem_filter.mpr ⟨ya,force y (mem_sdiff.mpr ⟨ya,no⟩) hl⟩))
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp yr
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨by
      rintro rfl
      exact off (mem_union_left _ yt),ht⟩,yt⟩
  have re:(R.erase l).card=4:=by rw [card_erase_of_mem hl,count]
  have bound (B:Finset Point) (inc:B⊆Z) (n:ℕ)
      (small:∀ t∈R.erase l,(t∩B).card≤n):B.card≤4*n:=by
    have sub:B⊆(R.erase l).biUnion (fun t=>t∩B):=by
      intro y hy
      obtain ⟨t,ht,yt⟩:=mem_biUnion.mp (allZ (inc hy))
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yt,hy⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum small).trans (by simp [re])))
  rcases eleven_cover h cap cov sz used hxU with ordinary | ⟨F,sub,cF,cover,hits⟩
  · have bad:=bound Z (Subset.refl _) 3 (fun t ht=>
      (ordinary t (force x hx (mem_erase.mp ht).2) (mem_erase.mp ht).1).le)
    omega
  have subR:F⊆R.erase l:=by
    intro t ht
    by_contra no
    have tl:=(cov x hxA).2.1 t (mem_erase.mp (sub ht)).2
    have small:=bound (t∩Z) inter_subset_right 1 (fun r hr=>
      (card_le_card (inter_subset_inter (Subset.refl r) inter_subset_left)).trans
        ((lines r (mem_erase.mp hr).2).overlap tl (by rintro rfl; contradiction)))
    have six:(t∩Z).card=6:=hits t ht
    omega
  have nF:l∉F:=fun a=>notMem_erase _ _ (subR a)
  have top:=four (insert l F) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact lines t hl
    · exact lines t (mem_erase.mp (subR ht)).2) (by rw [card_insert_of_notMem nF,cF])
  have inc:l∪Z⊆(insert l F).biUnion id:=by
    rw [biUnion_insert]
    exact union_subset_union (Subset.refl _) cover
  have eq:l∪Z=(insert l F).biUnion id:=by
    apply eq_of_subset_of_card_le inc
    have dis:Disjoint l Z:=disjoint_left.mpr fun _ yl yz=>
      (mem_sdiff.mp yz).2 (mem_union_left _ yl)
    rw [card_union_of_disjoint dis,z,sz]
    exact top
  refine ⟨F,subR,cF,?_,?_⟩
  · rw [← eq]
    ext y
    simp only [mem_union,Z,mem_sdiff]
    have aux (yl:y∈l):y∈A∧y∉users A S l:=by
      refine ⟨(lines l hl).sub yl,fun hy=>?_⟩
      have a:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨l,(mem_filter.mp hy).2,yl⟩
      rw [(cov y (mem_filter.mp hy).1).2.2] at a
      exact notMem_erase _ _ a
    tauto
  · intro t ht
    have et:t \ l=t∩Z:=by
      ext y
      constructor
      · intro hy
        obtain ⟨yt,yn⟩:=mem_sdiff.mp hy
        have p:y∈(insert l F).biUnion id:=mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
        rw [← eq] at p
        exact mem_inter.mpr ⟨yt,(mem_union.mp p).resolve_left yn⟩
      · intro hy
        obtain ⟨yt,yz⟩:=mem_inter.mp hy
        exact mem_sdiff.mpr ⟨yt,fun a=>(mem_sdiff.mp yz).2 (mem_union_left _ a)⟩
    rw [et]
    exact hits t ht

theorem pencil_many {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=7) (used:10≤(users A S l).card) :
    (users A S l).card=11:=by
  rcases seven_caps h cap cov hl sz used with ⟨W,_,cW,m,_,_⟩ | p | ⟨ten,_⟩
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp cW
    have la:=m.1 a (by simp)
    have lb:=m.1 b (by simp)
    have lc:=m.1 c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have total:=m.2
    rw [cW] at total
    have eq:(a∪(b∪c)).card + 15=36:=by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:=card_union_add_card_inter a (b∪c)
    have y:=card_union_add_card_inter b c
    have dis:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩:=disjoint_union_right.mp dis
    exact (three a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))).elim
  · exact p.1
  · obtain ⟨E,_,size,m,_⟩:=ten_users h cap cov hl sz ten
    have low:=m.2
    rw [size] at low
    have bad:=four E m.1 size.le
    change _ + 10=36 at low
    omega

theorem pencil_exception {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7) (used:10≤(users A S l).card) :
    ∃ r∈R.erase l,r.card≤6∧users A S l=A \ (R.erase r).biUnion id∧
      ∀ t∈R.erase l,t≠r→(t \ l).card=6:=by
  have eleven:=pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨F,sub,cF,eq,six⟩:=pencil_rows h cap cov four lines count miss force hl sz eleven
  have diff:(R.erase l \ F).card=1:=by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,count,cF]
  obtain ⟨r,er⟩:=card_eq_one.mp diff
  have hr:r∈R.erase l \ F:=by rw [er]; exact mem_singleton_self _
  obtain ⟨hr',rn⟩:=mem_sdiff.mp hr
  obtain ⟨ne,hrR⟩:=mem_erase.mp hr'
  have rest (t) (ht:t∈R.erase l) (tr:t≠r):t∈F:=by
    by_contra no
    have p:=mem_sdiff.mpr ⟨ht,no⟩
    rw [er] at p
    exact tr (mem_singleton.mp p)
  have shape:R.erase r=insert l F:=by
    ext t
    constructor
    · intro ht
      obtain ⟨tr,tR⟩:=mem_erase.mp ht
      by_cases tl:t=l
      · exact mem_insert.mpr (.inl tl)
      exact mem_insert_of_mem (rest t (mem_erase.mpr ⟨tl,tR⟩) tr)
    · intro ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_erase.mpr ⟨ne.symm,hl⟩
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,(mem_erase.mp (sub ht)).2⟩
  have br:r.card≤6:=by
    have low:(A \ users A S l).card=25:=by
      rw [card_sdiff_of_subset (show users A S l⊆A from filter_subset _ _),eleven]
      have size:A.card=36:=h.1
      omega
    rw [← eq,← shape] at low
    have b:25≤∑ t∈R.erase r,t.card:=by
      rw [← low]
      exact card_biUnion_le (s:=R.erase r) (t:=id)
    have a:=sum_erase_add _ (fun t:Finset Point=>t.card) hrR
    omega
  refine ⟨r,hr',br,?_,fun t ht tr=>six t (rest t ht tr)⟩
  rw [shape,eq]
  ext x
  have subU:users A S l⊆A:=filter_subset _ _
  simp only [mem_sdiff]
  have sx:x∈users A S l→x∈A:=fun hx=>subU hx
  tauto

theorem pencil_pair_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {k:Finset Point} (hk:k∈R) (sk:k.card=7) (dis:Disjoint k l) :
    (users A S l).card≤9:=by
  by_contra! many
  obtain ⟨r,_,br,_,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz many
  have ne:k≠l:=by
    intro eq
    rw [eq] at dis
    have a:=card_union_of_disjoint dis
    rw [union_idempotent] at a
    omega
  have kr:k≠r:=by intro eq; rw [eq] at sk; omega
  have sixk:=six k (mem_erase.mpr ⟨ne,hk⟩) kr
  rw [sdiff_eq_self_of_disjoint dis] at sixk
  omega

theorem pencil_unique {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {k:Finset Point} (hk:k∈R) (sk:k.card=7)
    (reuse:∀ x∈R.biUnion id,(S x∩R).card≤2∧
      ((S x∩R).card=2→((S x∩R).biUnion id).card=14))
    (ul:10≤(users A S l).card) (uk:10≤(users A S k).card):k=l:=by
  by_contra ne
  obtain ⟨r,_,_,eq,six⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz ul
  obtain ⟨s,_,_,eq',six'⟩:=pencil_exception h cap cov four three lines count miss force budget hk sk uk
  have small:∃ t∈R,t.card < 6:=by
    by_contra! large
    have kr:=mem_erase.mpr ⟨ne,hk⟩
    have low:18≤∑ t∈(R.erase l).erase k,t.card:=by
      have a:=sum_le_sum (s:=(R.erase l).erase k) (f:=fun _=>6)
        (g:=fun t=>t.card) fun t ht=>large t (mem_erase.mp (mem_erase.mp ht).2).2
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem kr,card_erase_of_mem hl,count] at a
      exact a
    have a:=sum_erase_add _ (fun t:Finset Point=>t.card) kr
    have b:=sum_erase_add _ (fun t:Finset Point=>t.card) hl
    omega
  obtain ⟨t,ht,st⟩:=small
  have tr:t=r:=by
    by_contra no
    have tl:t≠l:=by intro eq; rw [eq] at st; omega
    have e:=six t (mem_erase.mpr ⟨tl,ht⟩) no
    have bnd:(t \ l).card≤t.card:=card_le_card sdiff_subset
    omega
  have ts:t=s:=by
    by_contra no
    have tk:t≠k:=by intro eq; rw [eq] at st; omega
    have e:=six' t (mem_erase.mpr ⟨tk,ht⟩) no
    have bnd:(t \ k).card≤t.card:=card_le_card sdiff_subset
    omega
  have same:users A S l=users A S k:=by rw [eq,eq',← tr,← ts]
  obtain ⟨x,hx,xR⟩:∃ x∈users A S l,x∈R.biUnion id:=by
    by_contra! off
    have b:=card_le_card (show users A S l⊆A \ R.biUnion id from
      fun x hx=>mem_sdiff.mpr ⟨(mem_filter.mp hx).1,off x hx⟩)
    omega
  have xl:=(mem_filter.mp hx).2
  rw [same] at hx
  have xk:=(mem_filter.mp hx).2
  have sub:({k,l}:Finset (Finset Point))⊆S x∩R:=by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_inter.mpr ⟨xk,hk⟩
    · rw [mem_singleton.mp hy]
      exact mem_inter.mpr ⟨xl,hl⟩
  have shape:=eq_of_subset_of_card_le sub ((reuse x xR).1.trans_eq (card_pair ne).symm)
  have big:=(reuse x xR).2 (by rw [← shape,card_pair ne])
  rw [← shape,biUnion_insert,singleton_biUnion] at big
  change (k∪l).card=14 at big
  have d:=card_union_add_card_inter k l
  have dis:Disjoint k l:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have bad:=pencil_pair_bound h cap cov four three lines count miss force budget hl sz hk sk dis
  omega

theorem pencil_cross_bound {A:Finset Point} {R Q:Finset (Finset Point)}
    (lines:∀ t∈R,IsLine A t) (lines':∀ t∈Q,IsLine A t)
    (apart:Disjoint R Q) :
    (R.biUnion id∩Q.biUnion id).card≤R.card * Q.card:=by
  let f:=fun p:Finset Point × Finset Point=>p.1∩p.2
  have sub:R.biUnion id∩Q.biUnion id⊆(R ×ˢ Q).biUnion f:=by
    intro x hx
    obtain ⟨xr,xq⟩:=mem_inter.mp hx
    obtain ⟨r,hr,xr⟩:=mem_biUnion.mp xr
    obtain ⟨q,hq,xq⟩:=mem_biUnion.mp xq
    exact mem_biUnion.mpr ⟨(r,q),mem_product.mpr ⟨hr,hq⟩,mem_inter.mpr ⟨xr,xq⟩⟩
  have one:∀ p∈R ×ˢ Q,(f p).card≤1:=by
    rintro ⟨r,q⟩ hp
    obtain ⟨hr,hq⟩:=mem_product.mp hp
    exact (lines _ hr).overlap (lines' _ hq)
      (fun e=>disjoint_left.mp apart hr (e.symm ▸ hq))
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum one).trans (by simp)))

theorem pencil_core {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀ Q∈G,Q≠R→Disjoint R Q) (used:10≤(users A S l).card) :
    let M:=fun Q:Finset (Finset Point)=>A \ Q.biUnion id
    2≤(users A S l \ G.biUnion M).card∧
      ∀ Q∈G.erase R,(users A S l∩M Q).card≤1:=by
  intro M
  have eleven:=pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨r,hr,_,eq,_⟩:=pencil_exception h cap cov four three lines count miss force budget hl sz used
  let U:=users A S l
  have size:U.card=11:=eleven
  have bound (Q) (hq:Q∈G.erase R):(U∩M Q).card≤1:=by
    obtain ⟨ne,q⟩:=mem_erase.mp hq
    obtain ⟨lq,cq,nq⟩:=families Q q
    have c:=pencil_cross_bound (R:=R.erase r) (fun t ht=>lines t (mem_erase.mp ht).2)
      lq (Disjoint.mono_left (erase_subset ..) (apart Q q ne))
    rw [card_erase_of_mem (mem_erase.mp hr).2,count,cq] at c
    have lo:Q.biUnion id⊆(R.erase r).biUnion id∩Q.biUnion id∪(U∩Q.biUnion id):=by
      intro x hx
      by_cases yes:x∈(R.erase r).biUnion id
      · exact mem_union_left _ (mem_inter.mpr ⟨yes,hx⟩)
      obtain ⟨t,ht,xt⟩:=mem_biUnion.mp hx
      have xu:x∈U:=by
        unfold U
        rw [eq]
        exact mem_sdiff.mpr ⟨(lq t ht).sub xt,yes⟩
      exact mem_union_right _ (mem_inter.mpr ⟨xu,hx⟩)
    have big:=(card_le_card lo).trans (card_union_le _ _)
    have e:U∩M Q⊆U \ Q.biUnion id:=fun _ hx=>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    have a:=card_le_card e
    have b:=card_sdiff_add_card_inter U (Q.biUnion id)
    omega
  refine ⟨?_,bound⟩
  have ub:(U∩G.biUnion M).card≤9:=by
    have sub:U∩G.biUnion M⊆M R∪(G.erase R).biUnion (fun Q=>U∩M Q):=by
      intro x hx
      obtain ⟨xu,xg⟩:=mem_inter.mp hx
      obtain ⟨q,hq,xq⟩:=mem_biUnion.mp xg
      by_cases e:q=R
      · subst q; exact mem_union_left _ xq
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨e,hq⟩,mem_inter.mpr ⟨xu,xq⟩⟩)
    have a:=(card_le_card sub).trans (card_union_le _ _)
    have b:((G.erase R).biUnion (fun Q=>U∩M Q)).card≤3:=by
      exact card_biUnion_le.trans ((sum_le_sum bound).trans (by simp [card_erase_of_mem rg,g]))
    change (M R).card=6 at miss
    omega
  change 2≤(U \ G.biUnion M).card
  have e:=card_sdiff_add_card_inter U (G.biUnion M)
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_triple {A:Finset Point}
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {Q:Finset (Finset Point)} (count:Q.card=5)
    (force:∀ y∈A \ Q.biUnion id,Q⊆S y)
    {l:Finset Point} (line:IsLine A l) (hits:3≤(l∩(A \ Q.biUnion id)).card) :
    (A \ Q.biUnion id) \ l⊆users A S l:=by
  intro y hy
  obtain ⟨ym,yl⟩:=mem_sdiff.mp hy
  have ya:=(mem_sdiff.mp ym).1
  have cy:=cov y ya
  refine mem_filter.mpr ⟨ya,?_⟩
  by_contra no
  have sub:l∩(A \ Q.biUnion id)⊆(S y \ Q).biUnion (fun t=>t∩l):=by
    intro x hx
    obtain ⟨xl,xm⟩:=mem_inter.mp hx
    obtain ⟨xa,xq⟩:=mem_sdiff.mp xm
    have xs:x∈(S y).biUnion id:=by
      rw [cy.2.2]
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,xa⟩
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp xs
    have off:t∉Q:=fun tq=>xq (mem_biUnion.mpr ⟨t,tq,xt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,off⟩,mem_inter.mpr ⟨xt,xl⟩⟩
  have small (t) (ht:t∈S y \ Q):(t∩l).card≤1:=
    (cy.2.1 t (mem_sdiff.mp ht).1).overlap line (by
      intro e
      exact no (e ▸ (mem_sdiff.mp ht).1))
  have bad:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum small))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (force y ym),count,cy.1] at bad
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_nine {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀ Q∈G,Q≠R→Disjoint R Q)
    (force':∀ Q∈G,∀ y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀ Q∈G,(l∩(A \ Q.biUnion id)).card≤3)
    {Q:Finset (Finset Point)} (q:Q∈G) (ne:Q≠R) (sep:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (hits:3≤(l∩(A \ Q.biUnion id)).card) :
    (users A S l).card=9∧users A S l=(A \ R.biUnion id)∪((A \ Q.biUnion id) \ l):=by
  let M:=A \ Q.biUnion id
  let B:=A \ R.biUnion id
  obtain ⟨lq,cq,uq⟩:=families Q q
  have n:M.card=6:=by
    have sub:Q.biUnion id⊆A:=by
      intro x hx
      obtain ⟨t,ht,xt⟩:=mem_biUnion.mp hx
      exact (lq t ht).sub xt
    unfold M
    rw [card_sdiff_of_subset sub,uq]
    have szA:A.card=36:=h.1
    omega
  have e:(M \ l).card=3:=by
    have d:=card_sdiff_add_card_inter M l
    rw [inter_comm M l] at d
    have a:=short Q q
    change 3≤(l∩M).card at hits
    change (l∩M).card≤3 at a
    omega
  have inc:=pencil_triple cov cq (force' Q q) (lines l hl) hits
  have good:B∪(M \ l)⊆users A S l:=by
    refine union_subset (fun y hy=>?_) inc
    exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy hl⟩
  have total:(B∪(M \ l)).card=9:=by
    have d:Disjoint B (M \ l):=Disjoint.mono_right sdiff_subset sep
    rw [card_union_of_disjoint d,e]
    change B.card=6 at miss
    omega
  have upper:(users A S l).card≤9:=by
    by_contra! many
    have few:=(pencil_core h cap cov four three lines count miss force budget hl sz g rg families
      apart many).2 Q (mem_erase.mpr ⟨ne,q⟩)
    have sub:M \ l⊆users A S l∩M:=fun _ hx=>
      mem_inter.mpr ⟨inc hx,(mem_sdiff.mp hx).1⟩
    have a:=(card_le_card sub).trans few
    omega
  have eq:=eq_of_subset_of_card_le good (upper.trans_eq total.symm)
  exact ⟨eq ▸ total,eq.symm⟩

theorem pencil_disjoint {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {R:Finset (Finset Point)} (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (sz:l.card=7)
    {G:Finset (Finset (Finset Point))} (g:G.card=4) (rg:R∈G)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀ Q∈G,Q≠R→Disjoint R Q)
    (force':∀ Q∈G,∀ y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀ Q∈G,(l∩(A \ Q.biUnion id)).card≤3)
    {Q:Finset (Finset Point)} (q:Q∈G) (ne:Q≠R) (sep:Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    {k:Finset Point} (hk:k∈Q) (dis:Disjoint k l) :
    (users A S l).card=9∧users A S l=(A \ R.biUnion id)∪((A \ Q.biUnion id) \ l):=by
  apply pencil_nine h cap cov four three lines count miss force budget hl sz g rg families apart force' short q ne sep
  obtain ⟨lq,cq,_⟩:=families Q q
  have out:l∉Q:=fun a=>disjoint_left.mp (apart Q q ne) hl a
  have sub:l∩Q.biUnion id⊆l∩(Q.erase k).biUnion id:=by
    intro x hx
    obtain ⟨xl,xq⟩:=mem_inter.mp hx
    obtain ⟨t,ht,xt⟩:=mem_biUnion.mp xq
    have tk:t≠k:=by
      intro e
      subst t
      exact disjoint_left.mp dis xt xl
    exact mem_inter.mpr ⟨xl,mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tk,ht⟩,xt⟩⟩
  have n:=pencil_cross_bound (R:={l}) (fun t ht=>by rw [mem_singleton.mp ht]; exact lines l hl)
    (Q:=Q.erase k) (fun t ht=>lq _ (mem_erase.mp ht).2)
    (disjoint_singleton_left.mpr (fun h=>out (mem_erase.mp h).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem hk,cq] at n
  have low:=(card_le_card sub).trans n
  have eq:l∩(A \ Q.biUnion id)=l \ Q.biUnion id:=by
    ext x
    simp only [mem_inter,mem_sdiff]
    have inc:x∈l→x∈A:=fun a=>(lines l hl).sub a
    tauto
  rw [eq]
  have z:=card_sdiff_add_card_inter l (Q.biUnion id)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {R W:Finset (Finset Point)}

theorem poly_ten (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (pair:W.card=2):(A.filter fun x=>W⊆S x).card≤10:=by
  by_contra! big
  obtain ⟨E,sub,sz,m,_⟩:=fixed_union h cov (W:=W) (by omega)
    (card_pos.mp (by omega)) (by rw [pair]; norm_num [tri]; omega)
  have lo:=card_le_card sub
  have total:=m.2
  by_cases eq:E.card=2
  · rw [eq] at total
    have le:=calc
      (E.biUnion id).card≤∑ t∈E,t.card:=card_biUnion_le
      _≤∑ _t∈E,7:=sum_le_sum fun t ht=>(m.1 t ht).le cap
      _=14:=by rw [sum_const,smul_eq_mul,eq]
    change _ + 21=36 at total
    omega
  have cW:E.card=3:=by omega
  obtain ⟨a,b,c,_,_,_,rfl⟩:=card_eq_three.mp cW
  have la:=m.1 a (by simp)
  have lb:=m.1 b (by simp)
  have lc:=m.1 c (by simp)
  have ca:=la.le cap
  have cb:=lb.le cap
  have cc:=lc.le cap
  rw [cW] at total
  have exactSize:(a∪(b∪c)).card + 15=36:=by
    simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
  have x:=card_union_add_card_inter a (b∪c)
  have y:=card_union_add_card_inter b c
  have dis:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨u,v⟩:=disjoint_union_right.mp dis
  exact three a b c la lb lc (by omega) (by omega) (by omega) u v
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))

theorem poly_pair_unique (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (priv:∀ t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (miss:(A \ R.biUnion id).card=6) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (inside:W⊆R) (pair:W.card=2) (large:(W.biUnion id).card=14) :
    ((A.filter fun x=>W⊆S x)∩R.biUnion id).card≤1:=by
  let U:=A.filter fun x=>W⊆S x
  let D:=A \ (W.biUnion id∪U)
  let F:=R \ W
  have mu:A \ R.biUnion id⊆U:=
    fun p hp=>mem_filter.mpr ⟨(mem_sdiff.mp hp).1,inside.trans (force p hp)⟩
  have low:=card_le_card mu
  have non:U.Nonempty:=card_pos.mp (by omega)
  have high:U.card≤10:=poly_ten h cap cov three pair
  obtain ⟨_,dep,_,size⟩:=common_rest h cov (W:=W) (d:=5) (by omega) non
  change (W.biUnion id).card + U.card + D.card=36 at size
  have f:F.card=3:=by unfold F; rw [card_sdiff_of_subset inside,count,pair]
  have dr:D⊆F.biUnion id:=by
    intro p hp
    obtain ⟨pa,pn⟩:=mem_sdiff.mp hp
    have pr:p∈R.biUnion id:=by
      by_contra no
      exact pn (mem_union_right _ (mu (mem_sdiff.mpr ⟨pa,no⟩)))
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tw=>
      pn (mem_union_left _ (mem_biUnion.mpr ⟨t,tw,pt⟩))⟩,pt⟩
  have big (t) (ht:t∈F):5≤(D \ (F.erase t).biUnion id).card:=by
    obtain ⟨tr,tw⟩:=mem_sdiff.mp ht
    have pnon:(D \ (F.erase t).biUnion id).Nonempty:=by
      by_contra no
      have psub:t \ (R.erase t).biUnion id⊆U \ (A \ R.biUnion id):=by
        intro p hp
        obtain ⟨pt,other⟩:=mem_sdiff.mp hp
        refine mem_sdiff.mpr ⟨?_,fun q=>(mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨t,tr,pt⟩)⟩
        by_contra pu
        apply no
        refine ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(lines _ tr).sub pt,?_⟩,?_⟩⟩
        · intro q
          obtain ⟨v,hv,pv⟩:=mem_biUnion.mp ((mem_union.mp q).resolve_right pu)
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨fun eq=>tw (eq ▸ hv),inside hv⟩,pv⟩)
        · intro q
          obtain ⟨v,hv,pv⟩:=mem_biUnion.mp q
          obtain ⟨ne,vf⟩:=mem_erase.mp hv
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,(mem_sdiff.mp vf).1⟩,pv⟩)
      have v:=(priv _ tr).trans (card_le_card psub)
      rw [card_sdiff_of_subset mu,miss] at v
      omega
    have sz:(F.erase t).card=2:=by rw [card_erase_of_mem ht,f]
    have v:=private_count (A:=A) (D:=D) sdiff_subset dep (G:=F.erase t)
      (fun v hv=>lines _ (mem_sdiff.mp (mem_erase.mp hv).2).1) (by omega) pnon
    omega
  have v:=(private_sum dr big).1
  have rest:U \ R.biUnion id=A \ R.biUnion id:=by
    apply Subset.antisymm
    · exact sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
    · exact fun p hp=>mem_sdiff.mpr ⟨mu hp,(mem_sdiff.mp hp).2⟩
  have cc:=card_sdiff_add_card_inter U (R.biUnion id)
  rw [rest,miss] at cc
  change (U∩R.biUnion id).card≤1
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)}
    {D:Finset (Finset Point)}

theorem grid_short (gc:IsGC 7 X) (cap:Capped X 7)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t)→W.card≤4→
      (W.biUnion id).card≤25)
    (cov:∀ x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card=5∨l.card=6) :
    (users X S l).card≤l.card + 1:=by
  by_contra! big
  obtain ⟨W,lw,m,sz,_,u⟩:=short_caps gc cov hl (by omega) (by
    unfold BinaryGrowth.Excess
    omega)
  have count:=m.2
  by_cases k:W.card=3
  · have all:=calc
      (W.biUnion id).card≤∑ t∈W,t.card:=card_biUnion_le
      _=l.card + ∑ t∈W.erase l,t.card:=(add_sum_erase W (fun t=>t.card) lw).symm
      _≤l.card + ∑ _t∈W.erase l,7:=Nat.add_le_add_left
        (sum_le_sum fun t ht=>(m.1 t (mem_erase.mp ht).2).le cap) _
      _=l.card + 14:=by rw [sum_const,smul_eq_mul,card_erase_of_mem lw,k]
    rw [k] at count
    change (W.biUnion id).card + 15=36 at count
    omega
  by_cases k':W.card=4
  · have t:=low W m.1 k'.le
    rw [k'] at count
    change (W.biUnion id).card + 10=36 at count
    omega
  rw [show W.card=5 by omega] at u
  change (users X S l).card=6 at u
  omega

theorem grid_seven (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (cov:∀ x∈X,IsCover X x (S x))
    {l:Finset Point} (hl:IsLine X l) (len:l.card=7) :
    (users X S l).card≤11:=by
  by_contra! big
  rcases seven_caps gc cap cov hl len (by omega) with ⟨W,_,s,m,_⟩|⟨h,_⟩|⟨h,_⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩:=card_eq_three.mp s
    have la:=m.1 a (by simp)
    have lb:=m.1 b (by simp)
    have lc:=m.1 c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have total:=m.2
    rw [s] at total
    have exactSize:(a∪(b∪c)).card + 15=36:=by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x:=card_union_add_card_inter a (b∪c)
    have y:=card_union_add_card_inter b c
    have dis:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩:=disjoint_union_right.mp dis
    exact flat a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  · omega
  · omega

theorem grid_cap (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t)→W.card≤4→
      (W.biUnion id).card≤25)
    (cov:∀ x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (miss:(X \ D.biUnion id).card=6) (force:∀ y∈X \ D.biUnion id,D⊆S y)
    {l:Finset Point} (hl:IsLine X l) (ld:l∈D) (min:5≤l.card) :
    let f:=(Z.filter fun x=>l∈S x).card
    (l.card=5→f=0)∧(l.card=6→f≤1)∧(l.card=7→f≤5):=by
  intro f
  have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l:=by
    refine union_subset ?_ ?_
    · exact fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩
    · exact fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have n:=card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr
    (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
  change 6 + f≤(users X S l).card at n
  by_cases seven:l.card=7
  · have:=grid_seven gc cap flat cov hl seven
    omega
  have lim:=hl.le cap
  have:=grid_short gc cap low cov hl (by omega)
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end

section
namespace FourGrid
open Finset
open scoped Classical
variable {α:Type} [DecidableEq α]
def FullRow (Z:Finset α) (D:Finset (Finset α)):Prop:=
  ∃ l∈D,(l∩Z).card=5
def Fork (Z:Finset α) (D:Finset (Finset α)):Prop:=
  ∃ a∈D,∃ b∈D,a≠b∧a.card=7∧b.card=7∧
    ∃ p∈Z,p∈a∧p∈b

theorem fork_forbids {D:Finset (Finset α)} {Z c:Finset α}
    (size:D.card=5) (cover:Z⊆D.biUnion id)
    (small:∀ a∈D,a.card=7→(Z∩a).card≤1)
    (double:Fork Z D)
    (meet:∀ a∈D,(c∩a).card≤1) (five:(c∩Z).card=5):False:=by
  obtain ⟨a,ad,b,bd,ne,sa,sb,p,pz,pa,pb⟩:=double
  let J:Finset (Finset α):={a,b}
  have jd:J⊆D:=insert_subset ad (singleton_subset_iff.mpr bd)
  have two:J.card=2:=by simp [J,ne]
  have sm (l) (hl:l∈J):(Z∩l).card≤1:=by
    rcases mem_insert.mp hl with rfl|h
    · exact small _ ad sa
    obtain rfl:=mem_singleton.mp h
    exact small _ bd sb
  have one:Z∩J.biUnion id⊆({p}:Finset α):=by
    intro x hx
    obtain ⟨xz,xj⟩:=mem_inter.mp hx
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp xj
    have pl:p∈l:=by
      rcases mem_insert.mp hl with rfl|h
      · exact pa
      exact (mem_singleton.mp h).symm ▸ pb
    exact mem_singleton.mpr (card_le_one.mp (sm l hl) x (mem_inter.mpr ⟨xz,xl⟩)
      p (mem_inter.mpr ⟨pz,pl⟩))
  have lo:=(forced size cover jd sm).2 c meet
  have hi:=card_le_card (show c∩(Z∩J.biUnion id)⊆{p} from inter_subset_right.trans one)
  rw [card_singleton] at hi
  omega

theorem fork_charge {D E:Finset (Finset α)} {Z:Finset α}
    (zd:Z⊆D.biUnion id) (hd:Fork Z E) :
    1≤∑ x∈D.biUnion id,((E.filter fun l=>x∈l).card - 1):=by
  obtain ⟨a,ae,b,be,ne,_,_,p,pz,pa,pb⟩:=hd
  have two:1 < (E.filter fun l=>p∈l).card:=one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ae,pa⟩,b,mem_filter.mpr ⟨be,pb⟩,ne⟩
  exact le_trans (show 1≤(E.filter fun l=>p∈l).card - 1 by omega)
    (single_le_sum (f:=fun x=>(E.filter fun l=>x∈l).card - 1)
      (fun _ _=>Nat.zero_le _) (zd pz))

theorem no_sevens {D U:Finset (Finset α)} {Z:Finset α}
    (size:D.card=5) (full:(D.biUnion id).card=30)
    (cover:Z⊆D.biUnion id) (zs:Z.card=12)
    (cap:∀ l∈D,l.card≤6)
    (ud:U⊆D) (active:∀ l∈U,(l∩Z).card=3) :
    U.card≤4∧
    (∀ c:Finset α,(∀ a∈D,(c∩a).card≤1)→(c∩Z).card=5→U.card≤3):=by
  have tot:(∑ l∈D,l.card)≤30:=by
    have s:=sum_le_sum cap
    rw [sum_const,smul_eq_mul,size] at s
    exact s
  have dis:(D:Set (Finset α)).PairwiseDisjoint id:=by
    intro a ha b hb ne
    by_contra n
    have h:=charges (singleton_subset_iff.mpr ha) (by
      intro t ht
      obtain rfl:=mem_singleton.mp ht
      exact ⟨b,hb,by simp [Ne.symm ne],n⟩)
    rw [card_singleton] at h
    omega
  have sum:(∑ l∈D,(l∩Z).card)=12:=by
    have eq:D.biUnion (fun l=>l∩Z)=Z:=by
      ext x
      constructor
      · intro hx
        obtain ⟨l,_,h⟩:=mem_biUnion.mp hx
        exact (mem_inter.mp h).2
      intro hx
      obtain ⟨l,hl,xl⟩:=mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨xl,hx⟩⟩
    rw [← card_biUnion (show (D:Set (Finset α)).PairwiseDisjoint
      (fun l=>l∩Z) from fun a ha b hb ne=>
        (dis ha hb ne).mono inter_subset_left inter_subset_left),eq,zs]
  have val:(∑ l∈U,(l∩Z).card)=U.card * 3:=by
    rw [sum_congr rfl active,sum_const,smul_eq_mul]
  have le:=sum_le_sum_of_subset (f:=fun l=>(l∩Z).card) ud
  refine ⟨by omega,?_⟩
  intro c meet five
  have single (a) (ha:a∈D):1≤(a∩Z).card:=by
    by_contra! bad
    have alt:c∩Z⊆(D.erase a).biUnion id:=by
      intro p hp
      obtain ⟨_,pz⟩:=mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:=mem_biUnion.mp (cover pz)
      have n:l≠a:=by
        rintro rfl
        have pos:0 < (l∩Z).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pz⟩⟩
        omega
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨n,hl⟩,pl⟩
    have w:=bound_on_lines alt (by
      intro l hl
      exact (card_le_card (inter_subset_inter_right (show c∩Z⊆c from inter_subset_left))).trans
        (meet _ (mem_erase.mp hl).2))
    rw [card_erase_of_mem ha,size,five] at w
    omega
  have rem:=sum_le_sum (s:=D \ U) (fun l hl=>single l (mem_sdiff.mp hl).1)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset ud,size] at rem
  rw [← sum_sdiff ud,val] at sum
  omega
end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)} {D:Finset (Finset Point)}

theorem grid_cost_plus (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t)→W.card≤4→
      (W.biUnion id).card≤25)
    (cov:∀ x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀ l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀ t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀ y∈X \ D.biUnion id,D⊆S y)
    (small:∀ l∈D,l.card=7→(l∩Z).card≤1)
    (sixZ:∀ l∈D,l.card=6→(l∩Z).card≤3)
    (active:∀ l∈D,l.card=6→∀ x∈Z,l∈S x→(l∩Z).card=3)
    (zs:Z.card=12) (B:Prop) [Decidable B]
    (external:B→(D.filter fun l=>l.card=7).card=0→
      ∃ c:Finset Point,(∀ a∈D,(c∩a).card≤1)∧(c∩Z).card=5)
    (per:(∑ l∈D,l.card)≤31) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2→
    t + (if B∧k=0 then 1 else 0)≤4 + k + (if k=2 then 1 else 0) +
      (if FullRow Z D then 1 else 0) + (if Fork Z D then 1 else 0)∧
    (∑ l∈D.filter (fun l=>l.card=7),f l) + 2 * (∑ l∈D,l.card)≤5 * k + 60∧
    (∑ l∈D.filter (fun l=>l.card=7),f l) + (∑ l∈D,l.card)≤
      4 * k + (if FullRow Z D then 1 else 0) + 30:=by
  intro k f t k2
  let e:=(∑ l∈D,l.card) - 30
  have ds:D.biUnion id⊆X:=by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card=6:=by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id):=by
    obtain ⟨s,sl,sc⟩:=cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl=>(lines l hl).le cap)
      (fun W wd=>low W (fun l hl=>lines l (wd hl)))
      (fun a ha b hb c hc=>flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu=>(lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):=thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card=7):(Z∩l).card≤1:=by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):=And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x):=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):=(lines l hl).sub
  have qsmall:(if FullRow Z D then 1 else 0)≤1:=by split_ifs <;> omega
  have ne:e≤1:=by unfold e; omega
  have total:(∑ l∈D,l.card)≤(D.biUnion id).card + e:=by
    rw [full]; unfold e; omega
  let U:=D.filter fun a=>a.card=6∧∃ x∈Z,a∈S x
  let K:=D.filter fun b=>b.card=7
  have cost:(1≤k→U.card≤1 + e)∧(2≤k→U.card≤e)∧
      (3≤k→U.card=0):=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5→f l=0)∧(l.card=6→f l≤1)∧
      (l.card=7→f l≤5):=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K⊆D:=filter_subset _ _
  have ud:U⊆D:=filter_subset _ _
  have kc:K.card=k:=rfl
  have short (l) (hl:l∈D) :
      f l≤(if l∈U then 1 else 0) + (if l∈K then f l else 0):=by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:=(lines l hl).le cap
    have n:=min l hl
    have six:l.card≠7:=fun eq=>seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five:l.card=5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card=6:=by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx=>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses:t≤U.card + ∑ l∈K,f l:=by
    have s:=sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l)≤k * 5:=by
    have s:=sum_le_sum (s:=K) (g:=fun _=>5)
      (fun l hl=>(fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6 + f l≤(users X S l).card:=by
    have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l:=
      union_subset (fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n:=card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have row (l) (ld:l∈D) (seven:l.card=7) (many:4≤f l) :
      ∃ b∈D,b.card=5∧f l≤(b∩Z).card:=by
    have ll:=usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩:=pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x=>l∈S x)⊆b∩Z:=by
      intro x hx
      obtain ⟨xz,u⟩:=mem_filter.mp hx
      have xu:x∈users X S l:=mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:=mem_biUnion.mp (zd xz)
      have same:c=b:=by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    have sz:f l≤(b∩Z).card:=card_le_card incl
    have bd:=(mem_erase.mp hb).2
    have lo:=min b bd
    have no:b.card≠6:=fun h=>(show ¬ 4≤3 by decide)
      (many.trans (sz.trans (sixZ b bd h)))
    exact ⟨b,bd,by omega,sz⟩
  have top (l) (ld:l∈D) (seven:l.card=7) :
      f l≤4 + (if FullRow Z D then 1 else 0):=by
    have hi:=(fs l ld).2.2 seven
    by_cases h:FullRow Z D
    · rw [if_pos h]; exact hi
    rw [if_neg h]
    by_contra! big
    obtain ⟨b,bd,five,n⟩:=row l ld seven (by omega)
    have:=card_le_card (show b∩Z⊆b from inter_subset_left)
    exact h ⟨b,bd,by omega⟩
  by_cases zero:k=0
  · have upper (a) (ad:a∈D):a.card≤6:=by
      have hi:=(lines a ad).le cap
      by_contra! n
      have pos:0 < K.card:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
      omega
    have sm:=sum_le_sum upper
    rw [sum_const,smul_eq_mul,size] at sm
    have z:(∑ l∈D.filter (fun l=>l.card=7),f l)≤0:=by
      change (∑ l∈K,f l)≤0
      omega
    have use (l) (hl:l∈U):(l∩Z).card=3:=by
      obtain ⟨ld,six,x,xz,u⟩:=mem_filter.mp hl
      exact active l ld six x xz u
    obtain ⟨a,b⟩:=no_sevens size full zd zs upper ud use
    by_cases v:B
    · obtain ⟨c,hc,sc⟩:=external v zero
      have:=b c hc sc
      split_ifs <;> omega
    rw [if_neg (show ¬ (B∧k=0) from fun h=>v h.1)]
    omega
  rw [if_neg (show ¬ (B∧k=0) from fun h=>zero h.2),add_zero]
  by_cases one:k=1
  · obtain ⟨a,eq⟩:=card_eq_one.mp (kc.trans one)
    obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
    have fa:=top a ad sa
    have u:=cost.1 one.ge
    have ka:(∑ l∈D.filter (fun l=>l.card=7),f l)=f a:=by
      change (∑ l∈K,f l)=_
      rw [eq,sum_singleton]
    rw [ka]
    rw [eq,sum_singleton] at totalUses
    by_cases many:4≤f a
    · obtain ⟨b,bd,five,_⟩:=row a ad sa many
      have ba:b≠a:=by rintro rfl; omega
      have be:=mem_erase.mpr ⟨ba,bd⟩
      have rest (l) (hl:l∈(D.erase a).erase b):l.card≤6:=by
        obtain ⟨la,ld⟩:=mem_erase.mp (mem_erase.mp hl).2
        have c:=(lines l ld).le cap
        by_contra! high
        have lk:l∈K:=mem_filter.mpr ⟨ld,by omega⟩
        rw [eq] at lk
        exact la (mem_singleton.mp lk)
      have sz:=sum_le_sum rest
      rw [sum_const,smul_eq_mul,card_erase_of_mem be,card_erase_of_mem ad,size] at sz
      have p:=add_sum_erase D (fun l=>l.card) ad
      have q:=add_sum_erase (D.erase a) (fun l=>l.card) be
      unfold e at *
      omega
    omega
  have two:k=2:=by omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:=mem_filter.mp (show b∈K by rw [eq];simp)
  have aa:=usersLower a ad
  have bb:=usersLower b bd
  have fa:=top a ad sa
  have fb:=top b bd sb'
  have oneSmall:f a≤3∨f b≤3:=by
    by_contra! n
    exact ab (pencil_unique gc cap cov low flat lines size miss force per bd sb' ad sa
      thinAll (by omega) (by omega))
  have u:=cost.2.1 two.ge
  have kab:(∑ l∈D.filter (fun l=>l.card=7),f l)=f a + f b:=by
    change (∑ l∈K,f l)=_
    rw [eq,sum_insert (by simp [ab]),sum_singleton]
  rw [kab]
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  by_cases dj:Disjoint a b
  · have fa':f a≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb':f b≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    omega
  have fork:U.Nonempty→Fork Z D:=by
    rintro ⟨l,hl⟩
    obtain ⟨ld,six,x,xz,used⟩:=mem_filter.mp hl
    have al:a≠l:=by rintro rfl; omega
    have bl:b≠l:=by rintro rfl; omega
    have sub:=six_alone (fun l hl=>(lines l hl).le cap) (thin x xz) ld used six
    have upper:(∑ l∈D,l.card)≤(D.biUnion id).card + 1:=by omega
    have ap:=isolated upper ad bd ld ab al bl dj
    have bp:=isolated upper bd ad ld ab.symm bl al (fun h=>dj h.symm)
    have xa:=avoid_seven (sb a ad) sa (sc x xz).1 (sc x xz).2 used
      (fun l' hl'=>meet x xz a ad l' hl' (fun h=>sub a ad al (h.symm ▸ hl'))) ap.symm
    have xb:=avoid_seven (sb b bd) sb' (sc x xz).1 (sc x xz).2 used
      (fun l' hl'=>meet x xz b bd l' hl' (fun h=>sub b bd bl (h.symm ▸ hl'))) bp.symm
    exact ⟨a,ad,b,bd,ab,sa,sb',x,xz,xa,xb⟩
  rw [if_pos two]
  by_cases p:U.Nonempty
  · rw [if_pos (fork p)]
    omega
  have zz:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp p)
  omega
end OMA.S_g_gasca_maeztu_7
end

section
open Finset
open scoped Classical
namespace FourGrid

theorem card_indicator {α:Type} [DecidableEq α] {G A:Finset α} (sub:A⊆G) :
    (∑ i∈G,if i∈A then 1 else 0)=A.card:=by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one]

theorem global_budget {α:Type} [DecidableEq α] {G C R:Finset α} {k t:α→ℕ}
    (g:G.card=4) (few:(∑ D∈G,k D)≤5)
    (upper:∀ D∈G,k D≤2) (cs:C⊆G) (rs:R⊆G) (rc:R.card≤1)
    (r2:∀ D∈R,k D=2)
    (no:∀ D∈R,∀ E∈C,D=E)
    (one:∀ D∈G,k D=2→(C.erase D).card≤1)
    (weight:∀ D∈G,t D + (if C.Nonempty∧k D=0 then 1 else 0)≤
      4 + k D + (if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0) + (if D∈R then 1 else 0)) :
    (∑ D∈G,t D)≤24:=by
  let B:=G.filter fun D=>k D=2
  let A:=G.filter fun D=>C.Nonempty∧k D=0
  have f:=sum_le_sum weight
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    card_indicator cs,card_indicator rs,sum_const,smul_eq_mul,g,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D∈G,t D) + A.card≤4 * 4 + (∑ D∈G,k D) + B.card + C.card + R.card at f
  have two:2 * B.card≤∑ D∈G,k D:=by
    have lo:(∑ _D∈B,2)≤∑ D∈B,k D:=
      sum_le_sum fun _ hd=>(mem_filter.mp hd).2.ge
    rw [sum_const,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filter_subset _ _))
  by_cases has:B.Nonempty
  · obtain ⟨d,hd⟩:=has
    have bound:C.card + R.card≤2:=by
      by_cases r:R.Nonempty
      · obtain ⟨x,hx⟩:=r
        have c:C.card≤1:=card_le_one.mpr (fun e he j hj=>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z:=not_nonempty_iff_eq_empty.mp r
      have e:=one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
      have:=card_le_card (show C⊆insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hy⟩)))
      have:=card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz:C.Nonempty
    · have step (D) (_:D∈G) :
          1 + (if k D=2 then 1 else 0)≤k D + (if C.Nonempty∧k D=0 then 1 else 0):=by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more:=sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4 + B.card≤(∑ D∈G,k D) + A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z:=not_nonempty_iff_eq_empty.mp has
  have r:R=∅:=eq_empty_of_forall_notMem fun D hd=>
    has ⟨D,mem_filter.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small:(∑ D∈G,k D)≤G.card:=by
    have le (D) (hd:D∈G):k D≤1:=by
      have low:k D≠2:=fun e=>has ⟨D,mem_filter.mpr ⟨hd,e⟩⟩
      have:=upper D hd
      omega
    simpa using sum_le_sum le
  have:=card_le_card cs
  omega
end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def DenseFamily (A:Finset Point) (D:Finset (Finset Point)):Prop:=
  D.card=5∧(∀ l∈D,IsLine A l)∧(D.biUnion id).card=30

theorem DenseFamily.sub {A:Finset Point} {D:Finset (Finset Point)}
    (d:DenseFamily A D):D.biUnion id⊆A:=
  biUnion_subset.mpr fun l hl=>(d.2.1 l hl).sub

theorem rect_product {A:Finset Point} {F:Finset (Finset Point)}
    (lines:∀ l∈F,IsLine A l) :
    ∃ f:Curve,f≠0∧f.totalDegree≤F.card∧
        ∀ p∈A,valAt p f=0↔p∈F.biUnion id:=by
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  refine ⟨∏ t∈F,form (u t),
    prod_ne_zero_iff.mpr (fun t ht=>form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s:=F) (fun t _=>form_degree (u t)))
  intro p hp
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨t,ht,z⟩
    refine ⟨t,ht,?_⟩
    change p∈t
    rw [(hu t (lines t ht)).2]
    exact mem_filter.mpr ⟨hp,(form_through _ _).mp z⟩
  · rintro ⟨t,ht,z⟩
    change p∈t at z
    rw [(hu t (lines t ht)).2] at z
    exact ⟨t,ht,(form_through _ _).mpr (mem_filter.mp z).2⟩
def RectSep (Z:Finset Point) (x:Point):Prop:=
  ∃ q:DSpace 6,valAt x q.val=1∧∀ y∈Z,y≠x→valAt y q.val=0

theorem row_unique {A Z:Finset Point} {R C:Finset (Finset Point)}
    (rl:∀ a∈R,IsLine A a) (cl:∀ b∈C,IsLine A b)
    (se:Disjoint R C) (zr:Z⊆R.biUnion id) (zc:Z⊆C.biUnion id)
    (size:R.card * C.card≤Z.card) {y:Point} (hy:y∈Z)
    {r t:Finset Point} (hr:r∈R) (ht:t∈R) (yr:y∈r) (yt:y∈t) :
    r=t:=by
  by_contra ne
  obtain ⟨b,hb,yb⟩:=mem_biUnion.mp (zc hy)
  let V:=(R ×ˢ C).erase (r,b)
  let f:=fun z:Finset Point × Finset Point=>z.1∩z.2
  have uniq (a) (ha:a∈R) (c) (hc:c∈C):(a∩c).card≤1:=
    (rl a ha).overlap (cl c hc) (fun eq=>disjoint_left.mp se ha (eq.symm ▸ hc))
  have sub:Z⊆V.biUnion f:=by
    intro p hp
    by_cases eq:p=y
    · subst p
      exact mem_biUnion.mpr ⟨(t,b),mem_erase.mpr
        ⟨fun e=>ne (Prod.mk.inj e).1.symm,mem_product.mpr ⟨ht,hb⟩⟩,mem_inter.mpr ⟨yt,yb⟩⟩
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp (zr hp)
    obtain ⟨c,hc,pc⟩:=mem_biUnion.mp (zc hp)
    have diff:(a,c)≠(r,b):=by
      intro same
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
      exact eq (card_le_one.mp (uniq a ha c hc) p (mem_inter.mpr ⟨pa,pc⟩)
        y (mem_inter.mpr ⟨yr,yb⟩))
    exact mem_biUnion.mpr ⟨(a,c),mem_erase.mpr ⟨diff,mem_product.mpr ⟨ha,hc⟩⟩,
      mem_inter.mpr ⟨pa,pc⟩⟩
  have upper (p) (hp:p∈V):(f p).card≤1:=by
    obtain ⟨a,c⟩:=mem_product.mp (mem_erase.mp hp).2
    exact uniq _ a _ c
  have step:=((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s:=V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at step
  have pos:=card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,b),mem_product.mpr ⟨hr,hb⟩⟩)
  unfold V at step
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,hb⟩),card_product] at step
  rw [card_product] at pos
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private def rect_lin {Z:Finset Point} (F G:Curve)
    (f:F.totalDegree≤4) (g:G.totalDegree≤5)
    (fz:∀ p∈Z,valAt p F=0) (gz:∀ p∈Z,valAt p G=0) :
    (DSpace 2 × DSpace 1)→ₗ[ℝ] ↥(I Z 6) where
  toFun q:=⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1:=(mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2:=(mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val)=0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q:=by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val)=
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p:=by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val)=a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem rect_rank {A Z:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    (zd:Z⊆(D.erase l).biUnion id) (ze:Z⊆E.biUnion id)
    (all:∀ x∈Z,RectSep Z x):Z.card≤19:=by
  obtain ⟨F,nf,df,ef⟩:=rect_product (A:=A) (F:=D.erase l)
    (fun t ht=>(d.2.1 t (mem_erase.mp ht).2))
  obtain ⟨G,ng,dg,eg⟩:=rect_product (A:=A) (F:=E) (fun t ht=>(e.2.1 t ht))
  rw [card_erase_of_mem ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp:p∈Z):=(ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp:p∈Z):=(eg p (e.sub (ze hp))).mpr (ze hp)
  let M:=rect_lin F G df dg fz gz
  have inj:Function.Injective M:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z:F*q.1.val + G*q.2.val=0:=
      congrArg (fun z:↥(I Z 6)=>z.val.val) eq
    obtain ⟨T,nt,dt,et⟩:=rect_product (A:=A) (F:=D) (fun t ht=>(d.2.1 t ht))
    rw [d.1] at dt
    have zq:T*q.1.val=0:=by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd:p∈D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe:p∈E.biUnion id:=by
        by_contra pn
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
      have nz:valAt p F≠0:=by
        intro pf
        obtain ⟨t,ht,pt⟩:=mem_biUnion.mp ((ef p hp).mp pf)
        exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
      have zz:=congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a:=(mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur:Function.Surjective (samples Z 6):=by
    have sep:∀ x:↥Z,∃ q:DSpace 6,∀ y:↥Z,
        samples Z 6 q y=if y=x then 1 else 0:=by
      intro x
      obtain ⟨q,val,zero⟩:=all x.val x.property
      refine ⟨q,?_⟩
      intro y
      split_ifs with eq
      · subst y;exact val
      · exact zero y.val y.property (fun e=>eq (Subtype.ext e))
    choose q hq using sep
    intro f
    refine ⟨∑ x:↥Z,f x • q x,?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
    simp
  have r:=LinearMap.finrank_range_add_finrank_ker (samples Z 6)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem rect_nonempty {A:Finset Point} {D E R:Finset (Finset Point)}
    (d:DenseFamily A D) (e:DenseFamily A E) (se:Disjoint D E)
    (rd:R⊆D) (n:R.card=4)
    (size:20≤(R.biUnion id∩E.biUnion id).card)
    {r t:Finset Point} (hr:r∈R) (ht:t∈E):(r∩t).Nonempty:=by
  by_contra empty
  let V:=(R ×ˢ E).erase (r,t)
  let funs:=fun z:Finset Point × Finset Point=>z.1∩z.2
  have sub:R.biUnion id∩E.biUnion id⊆V.biUnion funs:=by
    intro p hp
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp (mem_inter.mp hp).1
    obtain ⟨b,hb,pb⟩:=mem_biUnion.mp (mem_inter.mp hp).2
    have ne:(a,b)≠(r,t):=by
      intro eq
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact empty ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mem_inter.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp:p∈V):(funs p).card≤1:=by
    obtain ⟨a,b⟩:=mem_product.mp (mem_erase.mp hp).2
    exact (d.2.1 _ (rd a)).overlap (e.2.1 _ b)
      (fun eq=>disjoint_left.mp se (rd a) (eq.symm ▸ b))
  have b:=((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s:=V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at b
  unfold V at b
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product,n,e.1] at b
  omega
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem rect_transfer {A Z:Finset Point} {D E R C:Finset (Finset Point)}
    (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) (rd:R⊆D) (ce:C⊆E)
    (size:R.card * C.card≤Z.card) (count:R.card+C.card=9) (zr:Z⊆R.biUnion id) (zc:Z⊆C.biUnion id)
    {x y:Point} (hx:x∈Z) (hy:y∈Z) (sx:RectSep Z x)
    {r:Finset Point} (hr:r∈R) (xr:x∈r) (yr:y∈r):RectSep Z y:=by
  by_cases xy:x=y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩:=mem_biUnion.mp (zc hx)
  obtain ⟨c,hc,yc⟩:=mem_biUnion.mp (zc hy)
  change x∈b at xb
  change y∈c at yc
  have uniq (t) (ht:t∈C):(r∩t).card≤1:=
    (d.2.1 r (rd hr)).overlap (e.2.1 t (ce ht))
      (fun eq=>disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc:c≠b:=by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let T:=R.erase r∪(C.erase b).erase c
  have bound:T.card≤6:=by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb]
    have h1:=card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2:=card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
    rw [card_erase_of_mem hb] at h2
    omega
  have lines (t) (ht:t∈T):IsLine A t:=by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mem_erase.mp a).2))
    · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2))
  obtain ⟨q,_,dq,eq⟩:=rect_product lines
  have az:Z⊆A:=by
    intro p hp
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp (zr hp)
    exact (d.2.1 t (rd ht)).sub pt
  have nz:valAt y q≠0:=by
    intro yy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · exact (mem_erase.mp a).1 (row_unique (fun i hi=>d.2.1 i (rd hi))
        (fun j hj=>e.2.1 j (ce hj)) (se.mono rd ce) zr zc size hy
        (mem_erase.mp a).2 hr yt yr)
    · rw [mul_comm] at size
      exact (mem_erase.mp a).1 (row_unique (fun i hi=>e.2.1 i (ce hi))
        (fun j hj=>d.2.1 j (rd hj)) (se.symm.mono ce rd) zc zr size hy
        (mem_erase.mp (mem_erase.mp a).2).2 hc yt yc)
  have zeros (p) (hp:p∈Z) (px:p≠x) (py:p≠y):valAt p q=0:=by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp (zr hp)
    by_cases ne:t≠r
    · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
    have eqtr:t=r:=not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩:=mem_biUnion.mp (zc hp)
    have nb:v≠b:=by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
        x (mem_inter.mpr ⟨xr,xb⟩))
    have nc:v≠c:=by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
  obtain ⟨p,px,others⟩:=sx
  let z:DSpace 6:=⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
  refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
  · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val))=1
    rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ nz]
  · intro t ht ne
    change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val))=0
    rw [map_smul,map_sub,map_smul]
    by_cases tx:t=x
    · subst t; simp [px]
    rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem grid_forbid {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) (apart:Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l:Finset Point} (ld:l∈D)
    {x:Point} (xd:x∈D.biUnion id) (xe:x∈E.biUnion id)
    {S:Finset (Finset Point)} (cov:IsCover A x S)
    (size:20≤((D.erase l).biUnion id∩E.biUnion id).card)
    (extra:∀ p∈(D.erase l).biUnion id∩E.biUnion id,p∈l→
      p∈(S.erase l).biUnion id):l∉S:=by
  intro use
  let R:=D.erase l
  let Z:=R.biUnion id∩E.biUnion id
  have n:R.card=4:=by unfold R;rw [card_erase_of_mem ld,d.1]
  have rd:R⊆D:=erase_subset ..
  have cnt:R.card + E.card=9:=by rw [n,e.1]
  have union:D.biUnion id=l∪R.biUnion id:=by
    conv_lhs=>rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have xa:=d.sub xd
  have xl:x∉l:=by
    intro px
    have b:x∈S.biUnion id:=mem_biUnion.mpr ⟨l,use,px⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  have prod:R.card * E.card≤Z.card:=by rw [n,e.1]; exact size
  rw [union] at xd
  have xr:x∈R.biUnion id:=(mem_union.mp xd).resolve_left xl
  have xz:x∈Z:=mem_inter.mpr ⟨xr,xe⟩
  have sx:RectSep Z x:=by
    obtain ⟨q,_,dq,eq⟩:=rect_product (A:=A) (F:=S.erase l)
      (fun t ht=>cov.2.1 _ (mem_erase.mp ht).2)
    rw [card_erase_of_mem use,cov.1] at dq
    have nz:valAt x q≠0:=by
      intro z
      obtain ⟨t,ht,tx⟩:=mem_biUnion.mp ((eq _ xa).mp z)
      have xx:x∈S.biUnion id:=mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,tx⟩
      rw [cov.2.2] at xx
      exact notMem_erase _ _ xx
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q)=1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have ta:=e.sub (mem_inter.mp ht).2
      have z:valAt t q=0:=by
        apply (eq _ ta).mpr
        by_cases onA:t∈l
        · exact extra t ht onA
        have tt:t∈S.biUnion id:=by rw [cov.2.2]; exact mem_erase.mpr ⟨neq,ta⟩
        obtain ⟨v,hv,tv⟩:=mem_biUnion.mp tt
        exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨by rintro rfl; exact onA tv,hv⟩,tv⟩
      change valAt t ((valAt x q)⁻¹ • q)=0
      rw [map_smul,z,smul_zero]
  have zr:Z⊆R.biUnion id:=inter_subset_left
  have ze:Z⊆E.biUnion id:=inter_subset_right
  have all:∀ y∈Z,RectSep Z y:=by
    intro y hy
    obtain ⟨r,hr,rx⟩:=mem_biUnion.mp xr
    obtain ⟨t,ht,ty⟩:=mem_biUnion.mp (ze hy)
    obtain ⟨p,hp⟩:=rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩:=mem_inter.mp hp
    have pz:p∈Z:=mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
    have sp:=rect_transfer d e se rd Subset.rfl prod cnt zr ze xz pz sx hr rx pr
    exact rect_transfer e d se.symm Subset.rfl rd (by rw [mul_comm]; exact prod) (by rw [add_comm];exact cnt)
      ze zr pz hy sp ht pt ty
  have bound:=rect_rank h d e apart ld zr ze all
  exact (not_le_of_gt (show 19 < Z.card from size)) bound
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem carrier_size {A:Finset Point} (h:IsGC 7 A)
    {D E:Finset (Finset Point)} (d:DenseFamily A D) (e:DenseFamily A E)
    (se:Disjoint D E) {a:Finset Point} (ad:a∈D) :
    let B:=a∩E.biUnion id
    let Z:=(D.erase a).biUnion id∩E.biUnion id
    B.card≤5∧Z.card≤20∧24 + (B∩Z).card≤B.card + Z.card:=by
  intro B Z
  have hit (l) (hl:l∈D):(l∩E.biUnion id).card≤5:=by
    have cover:l∩E.biUnion id⊆E.biUnion (fun t=>l∩t):=by
      intro p hp
      obtain ⟨pl,pe⟩:=mem_inter.mp hp
      obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pe
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
    calc
      _≤_:=card_le_card cover
      _≤∑ t∈E,(l∩t).card:=card_biUnion_le
      _≤∑ _t∈E,1:=sum_le_sum fun t ht=>
        (d.2.1 l hl).overlap (e.2.1 t ht) (fun eq=>disjoint_left.mp se hl (eq.symm ▸ ht))
      _=5:=by simp [e.1]
  refine ⟨hit a ad,?_,?_⟩
  · have cov:Z⊆(D.erase a).biUnion (fun l=>l∩E.biUnion id):=by
      intro p hp
      obtain ⟨pd,pe⟩:=mem_inter.mp hp
      obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pd
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pe⟩⟩
    calc
      _≤_:=card_le_card cov
      _≤∑ l∈D.erase a,(l∩E.biUnion id).card:=card_biUnion_le
      _≤∑ _l∈D.erase a,5:=sum_le_sum fun l hl=>hit _ (mem_erase.mp hl).2
      _=20:=by rw [sum_const,smul_eq_mul,card_erase_of_mem ad,d.1]
  · have dd:D.biUnion id=a∪(D.erase a).biUnion id:=by
      conv_lhs=>rw [← insert_erase ad]
      rw [biUnion_insert]
      rfl
    have eq:B∪Z=D.biUnion id∩E.biUnion id:=by
      rw [dd,union_inter_distrib_right]
    have q:=card_union_add_card_inter (D.biUnion id) (E.biUnion id)
    have n:=card_le_card (union_subset d.sub e.sub)
    rw [← eq,d.2.2,e.2.2] at q
    rw [h.1] at n
    have:=card_union_add_card_inter B Z
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X:Finset Point} {D E S:Finset (Finset Point)} {l m:Finset Point} {x:Point}

theorem poly_full_row (gc:IsGC 7 X) (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (apart:Disjoint (X \ D.biUnion id) (X \ E.biUnion id))
    (ld:l∈D) (xd:x∈D.biUnion id) (xe:x∈E.biUnion id)
    (cov:IsCover X x S) (used:l∈S) :
    (l∩E.biUnion id).card=5∧(l∩(X \ E.biUnion id)).card + 5=l.card:=by
  obtain ⟨small,z,all⟩:=carrier_size gc d e se ld
  have sz:(l∩E.biUnion id).card=5:=by
    by_contra bad
    refine grid_forbid gc d e se apart ld xd xe cov (by omega) ?_ used
    intro p hp pl
    have pos:=card_pos.mpr (show ((l∩E.biUnion id)∩
        ((D.erase l).biUnion id∩E.biUnion id)).Nonempty from
        ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pl,(mem_inter.mp hp).2⟩,hp⟩⟩)
    omega
  refine ⟨sz,?_⟩
  have eq:l∩(X \ E.biUnion id)=l \ E.biUnion id:=by
    ext p
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun hp=>⟨hp.1,hp.2.2⟩,fun hp=>⟨hp.1,(d.2.1 _ ld).sub hp.1,hp.2⟩⟩
  rw [eq,← sz,card_sdiff_add_card_inter]

theorem poly_row_meets (d:DenseFamily X D) (e:DenseFamily X E)
    (se:Disjoint D E) (ld:l∈D) (full:(l∩E.biUnion id).card=5)
    (me:m∈E):(l∩m).card=1:=by
  have hit (t) (ht:t∈E):(l∩t).card≤1:=
    (d.2.1 _ ld).overlap (e.2.1 _ ht) fun eq=>disjoint_left.mp se ld (eq.symm ▸ ht)
  have sub:l∩E.biUnion id⊆E.biUnion (fun t=>l∩t):=by
    intro p hp
    obtain ⟨pl,pe⟩:=mem_inter.mp hp
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pe
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
  have cnt:=(card_le_card sub).trans card_biUnion_le
  rw [← add_sum_erase _ _ me] at cnt
  have rem:=sum_le_sum (s:=E.erase m) (g:=fun _=>1)
    (fun t ht=>hit t (mem_erase.mp ht).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem me,e.1] at rem
  have:=hit _ me
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem repeat_weight (cap:Capped A 7)
    (sz:∀ l∈E,l.card=6)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cov:IsCover A x B) :
    (∑ l∈B,l.card)≤28 + 3 * (B∩C).card + 2 * (B∩(E \ C)).card:=by
  have each (l) (hl:l∈B) :
      l.card≤4 + 3 * (if l∈C then 1 else 0) + 2 * (if l∈E \ C then 1 else 0):=by
    have h:=(cov.2.1 l hl).le cap
    by_cases c:l∈C
    · simp only [if_pos c]
      omega
    by_cases e:l∈E
    · simp [c,e,sz l e]
    · simpa [c,e] using short l (cov.2.1 l hl) c e
  have agg:=sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1] at agg
  exact agg
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
namespace Demand
variable {A Z l:Finset Point} {S:Point→Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L:Finset (Finset Point)}

theorem five (gc:IsGC 7 A)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t)→D.card≤4→
      (D.biUnion id).card≤25)
    (fam:∀ R,R∈G↔(∀ t∈R,IsLine A t)∧R.card=5∧(R.biUnion id).card=30)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card=5)
    (out:l∉G.biUnion id):(users A S l).card≤4:=by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:=short_caps gc cov hl (by omega)
    (Or.inr (Or.inl ⟨sz.le,many⟩))
  have v:=full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=4:=by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=5:=by omega
    rw [c] at v
    unfold tri at v
    exact out (mem_biUnion.mpr ⟨W,(fam W).mpr ⟨full.1,c,by omega⟩,lw⟩)

theorem count {k:ℕ} (bound:∀ l∈B,(users A S l∩Z).card≤k)
    (sub:Z⊆A):(∑ x∈Z,(S x∩B).card)≤k * B.card:=by
  have eq (x):(S x∩B).card=∑ t∈B,if t∈S x then 1 else 0:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl (fun x _=>eq x),sum_comm]
  have e (t):Z.filter (fun x=>t∈S x)=users A S t∩Z:=by
    ext x
    simp only [mem_filter,mem_inter,users]
    exact ⟨fun h=>⟨⟨sub h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
  have inc (t) (ht:t∈B):(∑ x∈Z,if t∈S x then 1 else 0)≤k:=by
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
    exact bound t ht
  exact (sum_le_sum inc).trans (by rw [sum_const,smul_eq_mul,mul_comm])

theorem seven (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ x∈A,IsCover A x (S x))
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t)→D.card≤4→
      (D.biUnion id).card≤25)
    (flat:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (line:IsLine A l) (sz:l.card=7) {M:Finset Point} (m:M.card=6)
    (miss:M⊆users A S l) (off:Disjoint M Z):(users A S l∩Z).card≤5:=by
  have hi:(users A S l).card≤11:=by
    by_contra! many
    have:=pencil_many gc cap cov low flat line sz (by omega)
    omega
  have inc:M∪(users A S l∩Z)⊆users A S l:=union_subset miss inter_subset_left
  have h:=card_le_card inc
  rw [card_union_of_disjoint (off.mono_right inter_subset_right),m] at h
  omega
end Demand
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical

section
variable {A:Finset Point} {R:Finset (Finset Point)}

theorem reuse (cap:Capped A 7)
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (lines:∀ t∈R,IsLine A t) (count:R.card=5)
    (big:(R.biUnion id).card=30)
    {x:Point} (hx:x∈R.biUnion id)
    {F:Finset (Finset Point)} (cover:IsCover A x F) :
    (F∩R).card≤2∧((F∩R).card=2→((F∩R).biUnion id).card=14):=by
  let I:=F∩R
  have iR:I⊆R:=inter_subset_right
  have iF:I⊆F:=inter_subset_left
  have lt:I.card < 5:=by
    rw [← count]
    refine card_lt_card ⟨iR,?_⟩
    intro hi
    obtain ⟨l,hl,xl⟩:=mem_biUnion.mp hx
    have:x∈F.biUnion id:=mem_biUnion.mpr ⟨l,iF (hi hl),xl⟩
    rw [cover.2.2] at this
    exact notMem_erase _ _ this
  have dis:Disjoint (F \ I) (R \ I):=by
    apply disjoint_left.mpr
    intro t ht hr
    exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp hr).1⟩)
  have cross:=pencil_cross_bound (fun t ht=>cover.2.1 t (mem_sdiff.mp ht).1)
    (fun t ht=>lines t (mem_sdiff.mp ht).1) dis
  rw [card_sdiff_of_subset iF,card_sdiff_of_subset iR,cover.1,count] at cross
  have inc:(R.biUnion id).erase x⊆I.biUnion id∪
      ((F \ I).biUnion id∩(R \ I).biUnion id):=by
    intro p hp
    obtain ⟨ne,pr⟩:=mem_erase.mp hp
    by_cases pi:p∈I.biUnion id
    · exact mem_union_left _ pi
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pr
    have pf:p∈F.biUnion id:=by
      rw [cover.2.2]
      exact mem_erase.mpr ⟨ne,(lines l hl).sub pl⟩
    obtain ⟨t,ht,pt⟩:=mem_biUnion.mp pf
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun z=>pi (mem_biUnion.mpr ⟨t,z,pt⟩)⟩,pt⟩,
       mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun z=>pi (mem_biUnion.mpr ⟨l,z,pl⟩)⟩,pl⟩⟩)
  have low:=(card_le_card inc).trans (card_union_le ..)
  rw [card_erase_of_mem hx,big] at low
  have il:∀ t∈I,IsLine A t:=fun t ht=>lines t (iR ht)
  have max:=four I il (by omega)
  have upper:(I.biUnion id).card≤I.card * 7:=by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (s:=I) (f:=fun t=>t.card) (g:=fun _=>7)
      (fun t ht=>(il t ht).le cap))
  change I.card≤2∧(I.card=2→(I.biUnion id).card=14)
  have not3:I.card≠3:=by
    intro n
    have u:(I.biUnion id).card=21:=by rw [n] at cross upper; omega
    obtain ⟨a,b,c,ab,ac,bc,e⟩:=card_eq_three.mp n
    rw [e] at u il
    simp only [biUnion_insert,singleton_biUnion,id_eq] at u
    have la:=il a (by simp)
    have lb:=il b (by simp)
    have lc:=il c (by simp)
    have ca:=la.le cap
    have cb:=lb.le cap
    have cc:=lc.le cap
    have h1:=card_union_add_card_inter a (b∪c)
    have h2:=card_union_add_card_inter b c
    have split:Disjoint a (b∪c):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u1,u2⟩:=disjoint_union_right.mp split
    exact three a b c la lb lc (by omega) (by omega) (by omega) u1 u2
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have not4:I.card≠4:=by intro n; rw [n] at cross; omega
  refine ⟨by omega,?_⟩
  intro n
  rw [n] at cross upper
  omega
end

section
variable {A Z:Finset Point} {G:Finset (Finset (Finset Point))}
end
end OMA.S_g_gasca_maeztu_7.H1Cap
end

section
namespace OMA.S_g_gasca_maeztu_7.Demand
open Finset
open scoped Classical
variable {A Z a:Finset Point} {S:Point→Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {B C E F L R:Finset (Finset Point)}

theorem overlap (ab:a∈B) (ar:a∈R)
    (hit:∀ t∈B,t∈C→t∉R→(t∩a).Nonempty) :
    (B.biUnion id).card + (B∩C).card≤(∑ t∈B,t.card) + (B∩R).card:=by
  have sub:B.biUnion id⊆a∪B.biUnion (fun t=>t \ a):=by
    intro y hy
    obtain ⟨t,ht,yt⟩:=mem_biUnion.mp hy
    by_cases ya:y∈a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨yt,ya⟩⟩)
  have size:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have one (t) (ht:t∈B) :
      (t \ a).card + (if t∈C then 1 else 0) + (if t=a then a.card else 0)≤
        t.card + (if t∈R then 1 else 0):=by
    by_cases ta:t=a
    · subst t
      simp [ar]
      split <;> omega
    have eq:=card_sdiff_add_card_inter t a
    have pos (c:t∈C) (r:t∉R):=card_pos.mpr (hit t ht c r)
    split_ifs <;> grind
  have agg:=sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one] at agg
  omega
end OMA.S_g_gasca_maeztu_7.Demand
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem use_avoider {A a t:Finset Point} {B:Finset (Finset Point)} {x:Point}
    (al:IsLine A a) (sz:a.card=7) (dis:Disjoint a t)
    (tb:t∈B) (cov:IsCover A x B) (xa:x∉a):a∈B:=by
  by_contra no
  have sub:a⊆(B.erase t).biUnion (fun b=>a∩b):=by
    intro p hp
    have pb:p∈B.biUnion id:=by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨fun e=>xa (e ▸ hp),al.sub hp⟩
    obtain ⟨b,bb,pb⟩:=mem_biUnion.mp pb
    have bt:b≠t:=fun e=>disjoint_left.mp dis hp (e ▸ pb)
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨bt,bb⟩,mem_inter.mpr ⟨hp,pb⟩⟩
  have lim (b) (hb:b∈B.erase t):(a∩b).card≤1:=
    al.overlap (cov.2.1 b (mem_of_mem_erase hb)) (fun e=>no (e.symm ▸ mem_of_mem_erase hb))
  have h:=((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sz,sum_const,smul_eq_mul,card_erase_of_mem tb,cov.1] at h
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
noncomputable def holes (E:Finset (Finset Point)) (a:Finset Point):=
  (E.filter fun t=>Disjoint a t).card

theorem holes_ub (sz:∀ l∈E,l.card=6) (sub:F⊆E) (a:Finset Point) :
    (F.biUnion id \ a).card≤F.card * 5 + holes E a:=by
  have cover:F.biUnion id \ a⊆F.biUnion fun t=>t \ a:=by
    intro p hp
    obtain ⟨m,pa⟩:=mem_sdiff.mp hp
    obtain ⟨t,tf,pt⟩:=mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨t,tf,mem_sdiff.mpr ⟨pt,pa⟩⟩
  have bound (t) (ht:t∈F):(t \ a).card≤5 + (if Disjoint a t then 1 else 0):=by
    have h:=card_sdiff_add_card_inter t a
    rw [sz t (sub ht),inter_comm] at h
    split
    · omega
    · rename_i nd
      have i:(a∩t).card≠0:=fun e=>nd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      omega
  have b:=((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum bound)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at b
  exact b.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {A Z K:Finset Point} {E R Q:Finset (Finset Point)}
    {G:Finset (Finset (Finset Point))} {S:Point→Finset (Finset Point)}
namespace Residual

theorem row_bound {l:Finset Point} (hl:IsLine A l)
    (lines:∀ t∈R,IsLine A t) (outside:l∉R) :
    (l∩R.biUnion id).card≤R.card:=by
  have sub:l∩R.biUnion id⊆R.biUnion (fun t=>l∩t):=by
    intro p hp
    obtain ⟨pl,pr⟩:=mem_inter.mp hp
    obtain ⟨a,ha,pa⟩:=mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨pl,pa⟩⟩
  have le (a) (ha:a∈R):(l∩a).card≤1:=
    hl.overlap (lines a ha) (fun e=>outside (e.symm ▸ ha))
  simpa using ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum le)

theorem trans_count {Y:Finset Point} {k:ℕ} (sub:Y⊆E.biUnion id)
    (lim:∀ t∈E,(t∩Y).card≤k) :
    Y.card≤E.card * k:=by
  have hit:Y⊆E.biUnion (fun t=>t∩Y):=by
    intro p hp
    obtain ⟨t,te,pt⟩:=mem_biUnion.mp (sub hp)
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨pt,hp⟩⟩
  simpa [smul_eq_mul] using ((card_le_card hit).trans card_biUnion_le).trans (sum_le_sum lim)
end Residual
namespace Residual

theorem intersection_cost (gc:IsGC 7 A) {x y:Point} (xa:x∈A) (ya:y∈A)
    (xy:x≠y) (cx:IsCover A x R) (cy:IsCover A y Q) :
    34≤((R∩Q).biUnion id).card + (7 - (R∩Q).card) * (7 - (R∩Q).card):=by
  let T:=R∩Q
  let L:=R \ T
  let D:=Q \ T
  have nd:D.card=7 - T.card:=by
    unfold D
    rw [card_sdiff_of_subset (show T⊆Q from inter_subset_right),cy.1]
  have nl:L.card=7 - T.card:=by
    unfold L
    rw [card_sdiff_of_subset (show T⊆R from inter_subset_left),cx.1]
  have rem:(A.erase x).erase y⊆T.biUnion id∪(L.biUnion id∩D.biUnion id):=by
    intro p hp
    obtain ⟨py,px⟩:=mem_erase.mp hp
    by_cases h:p∈T.biUnion id
    · exact mem_union_left _ h
    have p1:p∈R.biUnion id:=by rw [cx.2.2]; exact px
    have p2:p∈Q.biUnion id:=by rw [cy.2.2]; exact mem_erase.mpr ⟨py,(mem_erase.mp px).2⟩
    obtain ⟨r,hr,pr⟩:=mem_biUnion.mp p1
    obtain ⟨q,hq,pq⟩:=mem_biUnion.mp p2
    have rn:r∉T:=fun rt=>h (mem_biUnion.mpr ⟨r,rt,pr⟩)
    have qn:q∉T:=fun qt=>h (mem_biUnion.mpr ⟨q,qt,pq⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hr,rn⟩,pr⟩,
      mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qn⟩,pq⟩⟩)
  have upper:(L.biUnion id∩D.biUnion id).card≤L.card * D.card:=by
    refine trans_count inter_subset_left ?_
    intro t ht
    have q:t∉D:=by
      intro td
      exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp td).1⟩)
    have u:=row_bound (cx.2.1 t (mem_sdiff.mp ht).1)
      (fun l hl=>cy.2.1 l (mem_sdiff.mp hl).1) q
    exact (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans u
  have a:=(card_le_card rem).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,ya⟩),card_erase_of_mem xa,gc.1] at a
  rw [nl,nd] at upper
  exact a.trans (Nat.add_le_add_left upper _)
end Residual
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem sparse_inter_bound (t:Finset Point) (B:Finset (Finset Point)) :
    (t∩B.biUnion id).card≤∑ l∈B,(l∩t).card:=by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=B) (t:=fun l=>l∩t))
  intro p hp
  obtain ⟨pt,pb⟩:=mem_inter.mp hp
  obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pb
  exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pt⟩⟩
end OMA.S_g_gasca_maeztu_7
end

section

section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point:=ℝ × ℝ
abbrev Equation:=ℝ × ℝ × ℝ
def through (u:Equation) (p:Point):=u.1 * p.1 + u.2.1 * p.2 + u.2.2=0
noncomputable def lineSet (X:Finset Point) (u:Equation):=X.filter (through u)
def proper (u:Equation):Prop:=u.1≠0∨u.2.1≠0
def IsLine (A S:Finset Point):Prop:=∃ u:Equation,proper u∧S=lineSet A u
def Capped (A:Finset Point) (k:ℕ):Prop:=
  ∀ u:Equation,proper u→(lineSet A u).card≤k

lemma IsLine.sub {A S:Finset Point} (h:IsLine A S):S⊆A:=by
  obtain ⟨u,_,rfl⟩:=h
  exact filter_subset _ _

lemma IsLine.le {A S:Finset Point} (h:IsLine A S) {k:ℕ} (cap:Capped A k) :
    S.card≤k:=by
  obtain ⟨u,g,rfl⟩:=h
  exact cap u g
private theorem same_direction {u v:Equation} {x y:Point} (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y) :
    u.1 * v.2.1 - u.2.1 * v.1=0:=by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1)=0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2)=0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd

theorem through_of_shared {u v:Equation} {x y z:Point} (g:proper u) (ne:x≠y)
    (hx:through u x) (hy:through u y) (gx:through v x) (gy:through v y)
    (hz:through u z):through v z:=by
  have d:=same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b

theorem IsLine.overlap {A S T:Finset Point} (h:IsLine A S) (g:IsLine A T)
    (ne:S≠T):(S∩T).card≤1:=by
  obtain ⟨u,hu,rfl⟩:=h
  obtain ⟨v,hv,rfl⟩:=g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _=>⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve:=MvPolynomial (Fin 2) ℝ
abbrev DSpace (d:ℕ):=MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p:Point):Curve→ₐ[ℝ] ℝ:=MvPolynomial.aeval ![p.1,p.2]
def form (u:Equation):Curve:=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2

theorem form_through (u:Equation) (p:Point) :
    valAt p (form u)=0↔through u p:=by
  simp [valAt,form,through]

theorem form_degree (u:Equation):(form u).totalDegree≤1:=by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d:ℕ):Set (Fin 2→₀ ℕ):=
  {m | m.sum (fun _ e=>e)≤d}
private theorem exps_iff (d:ℕ) (m:Fin 2→₀ ℕ) :
    m∈exps d↔m 0 + m 1≤d:=by
  simp only [exps,Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
private def expEquiv (d:ℕ):↥(exps d) ≃ (Σ i:Fin (d+1),Fin (i.val+1)) where
  toFun m:=⟨⟨m.1 0 + m.1 1,Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij:=⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,ij.1.val - ij.2.val],by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val)≤d
    have:=ij.2.isLt
    have:=ij.1.isLt
    omega⟩
  left_inv m:=by
    ext i
    fin_cases i <;> simp
  right_inv ij:=by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e:j + (i - j)=i:=by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d:ℕ):Module.finrank ℝ (DSpace d)=(d+2)*(d+1)/2:=by
  let E:=expEquiv d
  let:Fintype ↥(exps d):=Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d))=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i=>i),sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1)=(d+1)*d + 2*(d+1) by ring]
  omega
def samples (A:Finset Point) (d:ℕ):DSpace d→ₗ[ℝ] (↥A→ℝ) where
  toFun f p:=valAt p.val f.val
  map_add' f g:=by
    ext p
    change valAt p.val (f.val + g.val)=_
    exact map_add _ _ _
  map_smul' a f:=by
    ext p
    change valAt p.val (a • f.val)=a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n:ℕ} {A:Finset Point} (h:IsGC n A) (x:↥A) :
    ∃ q:DSpace n,∀ y:↥A,samples A n q y=if y=x then 1 else 0:=by
  obtain ⟨L,_,cov⟩:=h.2 x.val x.property
  let F:=∏ i:Fin n,form (L i)
  have degree:F.totalDegree≤n:=by
    refine (totalDegree_finsetProd univ (fun i=>form (L i))).trans ?_
    simpa using (sum_le_sum (s:=(univ:Finset (Fin n)))
      (fun i _=>form_degree (L i)))
  have hx:valAt x.val F≠0:=by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e=>(cov x.val x.property).mp ⟨i,(form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩,?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F)=_
  rw [map_smul,smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i,hi⟩:=(cov y.val y.property).mpr (fun he=>e (Subtype.ext he))
    have z:valAt y.val F=0:=by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]

theorem interpolation_onto {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Surjective (samples A n):=by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x:↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp

theorem form_ne_zero {u:Equation} (hu:u.1≠0∨u.2.1≠0):form u≠0:=by
  intro z
  have hv (p:Point):through u p:=(form_through u p).mp (by rw [z,map_zero])
  have c:=hv (0,0)
  have a:=hv (1,0)
  have b:=hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
def I (R:Finset Point) (d:ℕ):Submodule ℝ (DSpace d):=
  LinearMap.ker (samples R d)

theorem mem_I {R:Finset Point} {d:ℕ} {f:DSpace d} :
    f∈I R d↔∀ p∈R,valAt p f.val=0:=by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp=>congrFun h ⟨p,hp⟩,fun h=>funext fun p=>h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u:Equation} (hu:proper u):(form u).totalDegree=1:=by
  have d:=form_degree u
  by_contra no
  have e:=(totalDegree_eq_zero_iff_eq_C (p:=form u)).mp (by omega)
  have eq (p:Point):valAt p (form u)=valAt (0,0) (form u):=by
    rw [e]
    simp [valAt]
  have a:=eq (1,0)
  have b:=eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha=>ha a) (fun hb=>hb b)

theorem deg_prime {f:Curve} (deg:f.totalDegree=1):Prime f:=by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha=>isUnit_iff_ne_zero.mpr fun z=>?_).prime
  have hf:f=0:=by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u:Equation} (hu:proper u):Prime (form u):=deg_prime (form_deg hu)
def Eqs (A:Finset Point) (u:Finset Point→Equation):Prop:=
  ∀ t,IsLine A t→proper (u t)∧t=lineSet A (u t)

theorem eqs_exist (A:Finset Point):∃ u,Eqs A u:=by
  have ea:∀ t,IsLine A t→∃ u,proper u∧t=lineSet A u:=fun _ ht=>ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u:Finset Point→Equation) (T:Finset (Finset Point)):Curve:=∏ t∈T,form (u t)
variable {A:Finset Point} {S:Point→Finset (Finset Point)} {u:Finset Point→Equation}
  {T:Finset (Finset Point)} {L M:Finset Point}

theorem Eqs.mem (hu:Eqs A u) {t:Finset Point} (ht:IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (form (u t))=0↔p∈t:=by
  rw [form_through]
  conv_rhs=>rw [(hu t ht).2]
  simp [lineSet,hp]

theorem Eqs.zero (hu:Eqs A u) (lines:∀ t∈T,IsLine A t) {p:Point} (hp:p∈A) :
    valAt p (lp u T)=0↔p∈T.biUnion id:=by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t=>and_congr_right fun ht=>hu.mem (lines t ht) hp

theorem Eqs.same (hu:Eqs A u) (hl:IsLine A L) (hm:IsLine A M)
    (d:form (u L) ∣ form (u M)):L=M:=by
  have e:=(form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa:=hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩:=d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa:=hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩:=e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem cover_eq {X:Finset Point} {x:Point} {L:Fin 7→Equation}
    (cover:∀ p∈X,(∃ i,through (L i) p)↔p≠x) :
    (univ.biUnion fun i=>lineSet X (L i))=X.erase x:=by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
  constructor
  · rintro ⟨i,hp,hi⟩
    exact ⟨(cover p hp).mp ⟨i,hi⟩,hp⟩
  · rintro ⟨hne,hp⟩
    obtain ⟨i,hi⟩:=(cover p hp).mpr hne
    exact ⟨i,hp,hi⟩

theorem interpolation_inj {n:ℕ} {A:Finset Point} (h:IsGC n A) :
    Function.Injective (samples A n):=by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]

theorem vanishing_zero {n:ℕ} {A:Finset Point} (h:IsGC n A) (f:Curve)
    (hd:f.totalDegree≤n) (hv:∀ p∈A,valAt p f=0):f=0:=by
  let g:DSpace n:=⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z:g=0:=by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p=>hv p.val p.property
  exact congrArg Subtype.val z

theorem small_vanishing (d:ℕ) (A:Finset Point) (h:A.card < (d+2)*(d+1)/2) :
    ∃ f:Curve,f≠0∧f.totalDegree≤d∧∀ p∈A,valAt p f=0:=by
  by_contra hh
  have hinj:Function.Injective (samples A d):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val,fun e=>hn (Subtype.ext e),(mem_restrictTotalDegree _ _ _).mp
      f.property,?_⟩
    exact fun p hp=>congrFun hf ⟨p,hp⟩
  have m:=LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem off_curve {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤d) :
    (n-d+2)*(n-d+1)/2≤(A.filter fun p=>valAt p f≠0).card:=by
  by_contra! small
  obtain ⟨g,ng,dg,zeros⟩:=small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z:valAt p f=0
  · rw [z,zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩),mul_zero]

theorem curve_capacity {n d:ℕ} {A:Finset Point} (h:IsGC n A)
    (hd:d≤n) {f:Curve} (hf:f≠0) (deg:f.totalDegree≤d) :
    (A.filter fun p=>valAt p f=0).card + (n-d+2)*(n-d+1)/2≤(n+2)*(n+1)/2:=by
  rw [← h.1,← card_filter_add_card_filter_not (s:=A) (fun p=>valAt p f=0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _

theorem union_capacity {n:ℕ} {A:Finset Point} (h:IsGC n A)
    {ι:Type} (s:Finset ι) (L:ι→Equation)
    (good:∀ i∈s,(L i).1≠0∨(L i).2.1≠0) (e:s.card≤n) :
    (s.biUnion fun i=>lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2≤(n+2)*(n+1)/2:=by
  let f:=∏ i∈s,form (L i)
  have nn:f≠0:=prod_ne_zero_iff.mpr fun i hi=>form_ne_zero (good i hi)
  have degree:f.totalDegree≤ s.card:=by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s:=s) (fun i _=>form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i,hi,hpi⟩:=mem_biUnion.mp hp
  obtain ⟨ha,z⟩:=mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha,?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)

theorem exclusive_nodes {A:Finset Point} (h:IsGC 7 A)
    {x:Point} (hx:x∈A) {L:Fin 7→Equation}
    (good:∀ i,(L i).1≠0∨(L i).2.1≠0)
    (cov:∀ y∈A,(∃ i,through (L i) y)↔y≠x)
    (i:Fin 7) :
    2≤((lineSet A (L i)) \ ((univ.erase i).biUnion fun j=>lineSet A (L j))).card:=by
  let B:=(univ.erase i).biUnion fun j=>lineSet A (L j)
  have en:(univ.erase i).card=6:=by simp
  have p:=union_capacity h (univ.erase i) L (fun j _=>good j) (by omega)
  rw [en] at p
  have b:B.card≤33:=by unfold B; omega
  have ss:B⊆A.erase x:=by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q:(A.erase x) \ B⊆lineSet A (L i) \ B:=by
    intro y hy
    obtain ⟨he,no⟩:=mem_sdiff.mp hy
    obtain ⟨ne,ha⟩:=mem_erase.mp he
    obtain ⟨j,z⟩:=(cov y ha).mpr ne
    have ji:j=i:=by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨a,mem_univ _⟩,mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩,no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss,card_erase_of_mem hx,h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
def IsCover (A:Finset Point) (x:Point) (S:Finset (Finset Point)):Prop:=
  S.card=7∧(∀ l∈S,IsLine A l)∧S.biUnion id=A.erase x

theorem cover_as_sets {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A)
    {L:Fin 7→Equation} (good:∀ i,proper (L i))
    (cov:∀ p∈A,(∃ i,through (L i) p)↔p≠x) :
    IsCover A x (univ.image (fun i=>lineSet A (L i))):=by
  have inj:Function.Injective (fun i=>lineSet A (L i)):=by
    intro i j eq
    change lineSet A (L i)=lineSet A (L j) at eq
    by_contra diff
    have cap:=exclusive_nodes h hx good cov i
    have sub:lineSet A (L i)⊆((univ.erase i).biUnion fun k=>lineSet A (L k)):=by
      exact fun a ha=>mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩,eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩:=mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov

theorem obtain_cover {A:Finset Point} (h:IsGC 7 A) {x:Point} (hx:x∈A) :
    ∃ S,IsCover A x S:=by
  obtain ⟨L,good,cov⟩:=h.2 x hx
  exact ⟨_,cover_as_sets (L:=L) h hx good cov⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Residual
def Separates (d:ℕ) (Y:Finset Point) (x:Point) (G:Curve):Prop:=
  G.totalDegree≤d∧valAt x G≠0∧∀ y∈Y,y≠x→valAt y G=0
def CanSep (d:ℕ) (Y:Finset Point) (x:Point):Prop:=
  ∃ G,Separates d Y x G
end Residual
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem union_miss (g:G.card=4)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z⊆R.biUnion id)
    (ht:IsLine A t) (sz:t.card=6) (out:t∉G.biUnion id) :
    ((G.biUnion id).filter fun l=>Disjoint t l).card + (t∩Z).card≤2:=by
  let W:=fun R:Finset (Finset Point)=>t \ R.biUnion id
  have bound (R) (hr:R∈G) :
      1 + (R.filter fun l=>Disjoint t l).card≤(W R).card:=by
    have per (l) (hl:l∈R):(l∩t).card + (if Disjoint t l then 1 else 0)≤1:=by
      split
      · rename_i d
        rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty]
      · exact ((fam R hr).2.1 l hl).overlap ht (fun e=>out (mem_biUnion.mpr ⟨R,hr,e ▸ hl⟩))
    have k:=sum_le_sum per
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,(fam R hr).1] at k
    have v:=sparse_inter_bound t R
    have n:=card_sdiff_add_card_inter t (R.biUnion id)
    unfold W
    omega
  have pd:(G:Set _).PairwiseDisjoint W:=by
    intro R hr Q hq ne
    exact (sep R hr Q hq ne).2.mono (sdiff_subset_sdiff ht.sub Subset.rfl)
      (sdiff_subset_sdiff ht.sub Subset.rfl)
  have sub:G.biUnion W⊆t \ Z:=by
    intro y hy
    obtain ⟨Q,hq,yq⟩:=mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp yq).1,fun yz=>(mem_sdiff.mp yq).2 (core Q hq yz)⟩
  have ub:(G.biUnion W).card≤(t \ Z).card:=card_le_card sub
  have pd':(G:Set _).PairwiseDisjoint id:=fun R hr Q hq ne=>(sep R hr Q hq ne).1
  have mask:((G.biUnion id).filter fun l=>Disjoint t l).card=
      ∑ R∈G,(R.filter fun l=>Disjoint t l).card:=by
    simp_rw [card_filter]
    rw [sum_biUnion pd']
    rfl
  have low:=sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_biUnion pd,← mask] at low
  have n:=card_sdiff_add_card_inter t Z
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A B D M Y K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_add_row {d k:ℕ} (line:IsLine A t) (sub:B⊆A)
    (off:Disjoint B t) (sep:∀ x∈B,CanSep d B x)
    (on:Y⊆t) (few:Y.card≤d + 2) (n:Y.card=k) :
    (B∪Y).card=B.card + k∧∀ x∈B∪Y,CanSep (d + 1) (B∪Y) x:=by
  refine ⟨by rw [card_union_of_disjoint (off.mono_right on),n],?_⟩
  obtain ⟨v,_,rfl⟩:=line
  exact peel_sep (v:=v) (fun p hp h=>disjoint_left.mp off hp (mem_filter.mpr ⟨sub hp,h⟩))
    (fun p hp=>(mem_filter.mp (on hp)).2) sep few

theorem poly_miss_three (gc:IsGC 2 M) (ma:M⊆A) (tl:IsLine A t) (small:(M∩t).card≤3) :
    ∃ B⊆M \ t,B.card=3∧∀ p∈B,CanSep 1 B p:=by
  have cnt:M.card=6:=gc.1
  have n:=card_sdiff_add_card_inter M t
  obtain ⟨Y,sub,sz⟩:=exists_subset_card_eq (show 2≤(M \ t).card by omega)
  obtain ⟨y,z,ne,rfl⟩:=card_eq_two.mp sz
  let v:=join y z
  have pv:proper v:=join_proper ne
  have extra:∃ x∈M \ t,¬through v x:=by
    by_contra! no
    obtain ⟨w,pw,rfl⟩:=tl
    apply mul_ne_zero (form_ne_zero pv) (form_ne_zero pw)
    apply vanishing_zero gc
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _))
    intro p hp
    rw [map_mul]
    by_cases on:through w p
    · rw [(form_through ..).mpr on,mul_zero]
    · have off:=no p (mem_sdiff.mpr ⟨hp,fun q=>on (mem_filter.mp q).2⟩)
      rw [(form_through ..).mpr off,zero_mul]
  obtain ⟨x,hx,off⟩:=extra
  let T:=lineSet A v
  have on:({y,z}:Finset Point)⊆T:=by
    intro p hp
    refine mem_filter.mpr ⟨ma (mem_sdiff.mp (sub hp)).1,?_⟩
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact join_left _ _
    · exact join_right _ _
  have one:∀ p∈({x}:Finset Point),CanSep 0 {x} p:=by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact ⟨1,by simp,by simp,by simp⟩
  obtain ⟨st,sp⟩:=poly_add_row (t:=T) (B:={x}) ⟨v,pv,rfl⟩
    (singleton_subset_iff.mpr (ma (mem_sdiff.mp hx).1))
    (disjoint_singleton_left.mpr fun h=>off (mem_filter.mp h).2) one on sz.le sz
  exact ⟨_,union_subset (singleton_subset_iff.mpr hx) sub,by rw [st,card_singleton],sp⟩

theorem poly_rank_users (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (ne:l≠t) (sub:Y⊆A \ (l∪t)) (sep:∀ p∈Y,CanSep 5 Y p)
    (usersK:K⊆users A S l∩users A S t) (dis:Disjoint Y K) (non:K.Nonempty) :
    Y.card + K.card≤21:=by
  let W:Finset (Finset Point):={l,t}
  let U:=A.filter fun x=>W⊆S x
  have k:K⊆U:=by
    intro p hp
    obtain ⟨p1,p2⟩:=mem_inter.mp (usersK hp)
    exact mem_filter.mpr ⟨(mem_filter.mp p1).1,insert_subset (mem_filter.mp p1).2
      (singleton_subset_iff.mpr (mem_filter.mp p2).2)⟩
  obtain ⟨_,_,ind,_⟩:=common_rest h cov (W:=W) (d:=5)
    (by simp [W,ne]) (non.mono k)
  have q:Y \ U⊆A \ (W.biUnion id∪U):=by
    intro p hp
    obtain ⟨py,pu⟩:=mem_sdiff.mp hp
    obtain ⟨pa,pl⟩:=mem_sdiff.mp (sub py)
    exact mem_sdiff.mpr ⟨pa,fun e=>pl (by
      simpa only [W,biUnion_insert,singleton_biUnion,id_eq] using (mem_union.mp e).resolve_right pu)⟩
  have b:=ind _ q fun p hp=>by
    obtain ⟨G,d,n,z⟩:=sep p (mem_sdiff.mp hp).1
    exact ⟨G,d,n,fun w hw=>z w (mem_sdiff.mp hw).1⟩
  change (Y \ U).card + U.card≤21 at b
  have v:(Y∩U)∪K⊆U:=union_subset inter_subset_right k
  have w:=card_le_card v
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at w
  have:=card_sdiff_add_card_inter Y U
  omega

theorem poly_budget (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (ne:l≠t) (lines:∀ r∈F,IsLine A r) (sz:F.card=3)
    (large:∀ r∈F,5≤(r \ (l∪t)).card)
    (dis:∀ r∈F,∀ s∈F,r≠s→Disjoint (r \ (l∪t)) s)
    (sub:B⊆A \ (l∪t)) (sep:∀ p∈B,CanSep 2 B p)
    (off:Disjoint (B∪K) (F.biUnion id))
    (usersK:K⊆users A S l∩users A S t) (bk:Disjoint B K) (non:K.Nonempty) :
    B.card + K.card≤7:=by
  have ex (r) (hr:r∈F) (k:ℕ) (hk:k≤5) :
      ∃ T⊆r \ (l∪t),T.card=k:=exists_subset_card_eq (hk.trans (large r hr))
  have ofr (r) (hr:r∈F):Disjoint B r∧Disjoint K r:=by
    apply disjoint_union_left.mp
    exact off.mono_right (fun p hp=>mem_biUnion.mpr ⟨r,hr,hp⟩)
  have su (r) (hr:r∈F):r \ (l∪t)⊆A \ (l∪t):=
    sdiff_subset_sdiff (lines _ hr).sub (Subset.refl _)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp sz
  have ha:a∈({a,b,c}:Finset (Finset Point)):=by simp
  have hb:b∈({a,b,c}:Finset (Finset Point)):=by simp
  have hc:c∈({a,b,c}:Finset (Finset Point)):=by simp
  obtain ⟨P,pa,np⟩:=ex a ha 4 (by decide)
  obtain ⟨Q,qb,nq⟩:=ex b hb 5 (by decide)
  obtain ⟨R,rc,nr⟩:=ex c hc 5 (by decide)
  have ps:P⊆a:=pa.trans sdiff_subset
  have qs:Q⊆b:=qb.trans sdiff_subset
  have rs:R⊆c:=rc.trans sdiff_subset
  obtain ⟨n1,s1⟩:=poly_add_row (lines a ha) (sub.trans sdiff_subset) (ofr a ha).1 sep ps np.le np
  have sub1:=union_subset sub (pa.trans (su a ha))
  obtain ⟨n2,s2⟩:=poly_add_row (lines b hb) (sub1.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨(ofr b hb).1,(dis a ha b hb ab).mono_left pa⟩) s1 qs nq.le nq
  have sub2:=union_subset sub1 (qb.trans (su b hb))
  obtain ⟨n3,s3⟩:=poly_add_row (lines c hc) (sub2.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨(ofr c hc).1,(dis a ha c hc ac).mono_left pa⟩,
      (dis b hb c hc bc).mono_left qb⟩) s2 rs (by omega) nr
  have d:=disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨bk,(ofr a ha).2.symm.mono_left ps⟩,(ofr b hb).2.symm.mono_left qs⟩,
    (ofr c hc).2.symm.mono_left rs⟩
  have v:=poly_rank_users h cov ne (union_subset sub2 (rc.trans (su c hc))) s3 usersK d non
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A P M K l m t:Finset Point} {F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_gc_sep (gc:IsGC 2 M) (B:Finset Point) (sub:B⊆M) :
    ∀ p∈B,CanSep 2 B p:=by
  intro p hp
  obtain ⟨Q,eq⟩:=interpolation_sep gc ⟨p,sub hp⟩
  refine ⟨Q.val,deg_mem _,?_,?_⟩
  · have e:=eq ⟨p,sub hp⟩
    change valAt p Q.val=_ at e
    simp only [if_true] at e
    rw [e]
    exact one_ne_zero
  intro q hq ne
  have e:=eq ⟨q,sub hq⟩
  change valAt q Q.val=_ at e
  exact e.trans (if_neg (fun h=>ne (congrArg Subtype.val h)))

theorem poly_transversal (h:IsGC 7 A) (cov:∀ y∈A,IsCover A y (S y))
    (ne:l≠t) (lines:∀ r∈F,IsLine A r) (sz:F.card=3)
    (large:∀ r∈F,5≤(r \ (l∪t)).card)
    (dis:∀ r∈F,∀ s∈F,r≠s→Disjoint (r \ (l∪t)) s)
    (gc:IsGC 2 M) (sub:M∪P⊆A \ l) (off:Disjoint (M∪P) (F.biUnion id))
    (miss:Disjoint M m) (ml:IsLine A m) (pm:P⊆m) (five:P.card=5)
    (tl:IsLine A t) (small:(M∩t).card≤3)
    (usersK:K⊆users A S l∩users A S t) (kp:K⊆P) (many:2≤K.card) :
    K.card≤(M∩t).card + 1∧(P∩t).Nonempty:=by
  have ma:M⊆A:=(subset_union_left.trans sub).trans sdiff_subset
  have ms:M \ t⊆A \ (l∪t):=by
    intro p hp
    obtain ⟨q,r⟩:=mem_sdiff.mp hp
    obtain ⟨a,b⟩:=mem_sdiff.mp (sub (mem_union_left _ q))
    exact mem_sdiff.mpr ⟨a,fun e=>(mem_union.mp e).elim b r⟩
  have bk:Disjoint (M \ t) K:=(miss.mono_right (kp.trans pm)).mono_left sdiff_subset
  have boff:Disjoint ((M \ t)∪K) (F.biUnion id):=
    off.mono_left (union_subset_union sdiff_subset kp)
  constructor
  · have v:=poly_budget h cov ne lines sz large dis ms (poly_gc_sep gc _ sdiff_subset)
      boff usersK bk (card_pos.mp (by omega))
    have cnt:M.card=6:=gc.1
    have:=card_sdiff_add_card_inter M t
    omega
  by_contra no
  obtain ⟨J,jk,nj⟩:=exists_subset_card_eq many
  obtain ⟨B,bm,nb,sp⟩:=poly_miss_three gc ma tl small
  have jp:=jk.trans kp
  have nn:(P \ J).card=3:=by rw [card_sdiff_of_subset jp,five,nj]
  have ba:=bm.trans sdiff_subset
  obtain ⟨sum,sep⟩:=poly_add_row ml (ba.trans ma) (miss.mono_left ba) sp
    (sdiff_subset.trans pm:P \ J⊆m) nn.le nn
  have ss:P \ J⊆A \ (l∪t):=by
    intro p hp
    obtain ⟨q,_⟩:=mem_sdiff.mp hp
    obtain ⟨a,b⟩:=mem_sdiff.mp (sub (mem_union_right _ q))
    exact mem_sdiff.mpr ⟨a,fun e=>(mem_union.mp e).elim b
      (fun g=>no ⟨p,mem_inter.mpr ⟨q,g⟩⟩)⟩
  have os:Disjoint (B∪(P \ J)∪J) (F.biUnion id):=
    off.mono_left (union_subset (union_subset_union ba sdiff_subset) (jp.trans subset_union_right))
  have bj:Disjoint (B∪(P \ J)) J:=
    disjoint_union_left.mpr ⟨(bk.mono_left bm).mono_right jk,
      disjoint_left.mpr fun p hp q=>(mem_sdiff.mp hp).2 q⟩
  have v:=poly_budget h cov ne lines sz large dis (union_subset (bm.trans ms) ss)
    sep os (jk.trans usersK) bj (card_pos.mp (by omega))
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A l t:Finset Point} {R F:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem poly_rich_transversal (h:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (lines:∀ r∈R,IsLine A r) (sz:R.card=5)
    (gc:IsGC 2 (A \ R.biUnion id)) (force:∀ p∈A \ R.biUnion id,R⊆S p)
    (reuse:∀ x∈R.biUnion id,(S x∩R).card≤2∧
      ((S x∩R).card=2→((S x∩R).biUnion id).card=14))
    (hl:l∈R) (seven:l.card=7) (eleven:(users A S l).card=11)
    (sub:F⊆R.erase l) (szF:F.card=3)
    (eq:(insert l F).biUnion id=A \ users A S l)
    (rows:∀ r∈F,(r \ l).card=6)
    (out:t∉R) (small:(t∩(A \ R.biUnion id)).card≤3) :
    let P:=users A S l \ (A \ R.biUnion id)
    let K:=P∩users A S t
    2≤K.card→K.card + 3 + (l∩t).card≤t.card∧
      K.card≤(t∩(A \ R.biUnion id)).card + 1∧(P∩t).Nonempty:=by
  intro P K many
  let M:=A \ R.biUnion id
  let U:=users A S l
  let D:=A \ (l∪U)
  have mu:M⊆U:=fun p hp=>mem_filter.mpr ⟨(mem_sdiff.mp hp).1,force p hp hl⟩
  have mm:M.card=6:=gc.1
  have uu:U.card=11:=eleven
  have five:P.card=5:=by change (U \ M).card=5; rw [card_sdiff_of_subset mu,uu,mm]
  have kp:K⊆P:=inter_subset_left
  have ku:K⊆users A S l∩users A S t:=
    inter_subset_inter sdiff_subset (Subset.refl _)
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < K.card by omega)
  obtain ⟨xl,xt⟩:=mem_inter.mp (ku hx)
  obtain ⟨xa,lx⟩:=mem_filter.mp xl
  have tx:=(mem_filter.mp xt).2
  have tl:=(cov x xa).2.1 _ tx
  have ne:l≠t:=fun e=>out (e ▸ hl)
  have linesF (r) (hr:r∈F):=lines _ (mem_erase.mp (sub hr)).2
  have large (r) (hr:r∈F):5≤(r \ (l∪t)).card:=by
    have cross:=(linesF _ hr).overlap tl (fun e=>out (e ▸ (mem_erase.mp (sub hr)).2))
    have v:=card_sdiff_add_card_inter (r \ l) t
    have same:(r \ l) \ t=r \ (l∪t):=by
      ext p
      simp only [mem_sdiff,mem_union]
      tauto
    rw [same,rows _ hr] at v
    have q:=card_le_card (inter_subset_inter (sdiff_subset:r \ l⊆r) (Subset.refl t))
    omega
  have dcard:D.card=18:=by
    obtain ⟨_,_,_,e⟩:=line_rest h cov (l:=l) ⟨x,xl⟩
    change l.card + U.card + D.card=36 at e
    omega
  rw [biUnion_insert,id_eq] at eq
  have ds:D⊆F.biUnion id:=by
    intro p hp
    obtain ⟨pa,pn⟩:=mem_sdiff.mp hp
    have q:p∈l∪F.biUnion id:=by
      rw [eq]
      exact mem_sdiff.mpr ⟨pa,fun k=>pn (mem_union_right _ k)⟩
    exact (mem_union.mp q).resolve_left fun k=>pn (mem_union_left _ k)
  have dis (r) (hr:r∈F) (s) (hs:s∈F) (dif:r≠s) :
      Disjoint (r \ (l∪t)) s:=by
    let Q:=(F.erase r).biUnion fun v=>v \ l
    have smallQ:Q.card≤12:=calc
      Q.card≤∑ v∈F.erase r,(v \ l).card:=card_biUnion_le
      _≤∑ _v∈F.erase r,6:=sum_le_sum fun v hv=>(rows _ (mem_erase.mp hv).2).le
      _=12:=by rw [sum_const,smul_eq_mul,card_erase_of_mem hr,szF]
    have all:D⊆(r \ l)∪Q:=by
      intro p hp
      obtain ⟨v,hv,pv⟩:=mem_biUnion.mp (ds hp)
      have pl:p∉l:=fun q=>(mem_sdiff.mp hp).2 (mem_union_left _ q)
      by_cases vr:v=r
      · exact mem_union_left _ (mem_sdiff.mpr ⟨vr ▸ pv,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨vr,hv⟩,mem_sdiff.mpr ⟨pv,pl⟩⟩)
    have v:=card_le_card all
    have q:=card_union_add_card_inter (r \ l) Q
    rw [rows _ hr] at q
    refine disjoint_left.mpr fun p hp ps=>?_
    obtain ⟨pr,pn⟩:=mem_sdiff.mp hp
    have pl:p∉l:=fun e=>pn (mem_union_left _ e)
    have positive:0 < ((r \ l)∩Q).card:=card_pos.mpr ⟨p,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨pr,pl⟩,mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨dif.symm,hs⟩,
      mem_sdiff.mpr ⟨ps,pl⟩⟩⟩⟩
    omega
  have rem:(R.erase l \ F).card=1:=by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,sz,szF]
  obtain ⟨m,me⟩:=card_eq_one.mp rem
  have mr:m∈R:=(mem_erase.mp (mem_sdiff.mp (show m∈R.erase l \ F by
    rw [me]; exact mem_singleton_self _)).1).2
  have miss:Disjoint M m:=disjoint_left.mpr fun p hp pm=>
    (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨m,mr,pm⟩)
  have ua:U⊆A:=filter_subset _ _
  have avoid (p) (hp:p∈U):p∉l∪F.biUnion id:=by
    rw [eq]
    exact fun q=>(mem_sdiff.mp q).2 hp
  have prg (p) (hp:p∈P):p∈R.biUnion id:=by
    obtain ⟨pu,pn⟩:=mem_sdiff.mp hp
    by_contra q
    exact pn (mem_sdiff.mpr ⟨ua pu,q⟩)
  have pm:P⊆m:=by
    intro p hp
    obtain ⟨s,hs,ps⟩:=mem_biUnion.mp (prg p hp)
    have no:=avoid _ (mem_sdiff.mp hp).1
    have q:s∈R.erase l \ F:=mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun e=>no (mem_union_left _ (e ▸ ps)),hs⟩,
      fun e=>no (mem_union_right _ (mem_biUnion.mpr ⟨s,e,ps⟩))⟩
    rw [me,mem_singleton] at q
    exact q ▸ ps
  have up:M∪P⊆U:=union_subset mu sdiff_subset
  have sb:M∪P⊆A \ l:=fun p hp=>
    mem_sdiff.mpr ⟨ua (up hp),fun q=>avoid _ (up hp) (mem_union_left _ q)⟩
  have ofr:Disjoint (M∪P) (F.biUnion id):=disjoint_left.mpr
    fun p hp q=>avoid _ (up hp) (mem_union_right _ q)
  have sm:(M∩t).card≤3:=by rw [inter_comm]; exact small
  obtain ⟨num,hit⟩:=poly_transversal h cov ne linesF szF large dis gc sb ofr miss
    (lines _ mr) pm five tl sm ku kp many
  refine ⟨?_,by rw [inter_comm]; exact num,hit⟩
  have nf:∀ r∈S x,r∉F:=by
    intro r rs rf
    obtain ⟨rl,rr⟩:=mem_erase.mp (sub rf)
    have si:({r,l}:Finset (Finset Point))⊆S x∩R:=
      insert_subset (mem_inter.mpr ⟨rs,rr⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨lx,hl⟩))
    have e:=reuse x (prg _ (kp hx))
    have same:=eq_of_subset_of_card_le si (by rw [card_pair rl]; exact e.1)
    have cnt:=e.2 (by rw [← same,card_pair rl])
    rw [← same,biUnion_insert,id_eq,singleton_biUnion,id_eq] at cnt
    have q:=card_union_add_card_inter r l
    have v:=card_sdiff_add_card_inter r l
    rw [rows _ rf] at v
    omega
  have dt:(t∩D).card=3:=by
    rcases eleven_cover h cap cov seven eleven xl with a|⟨G,g,z,_,hits⟩
    · exact a _ tx ne.symm
    obtain ⟨r,hr⟩:=card_pos.mp (show 0 < G.card by omega)
    have rs:=(mem_erase.mp (g hr)).2
    have b:r∩D⊆F.biUnion (fun v=>r∩v):=by
      intro p hp
      obtain ⟨pr,pd⟩:=mem_inter.mp hp
      obtain ⟨v,hv,pv⟩:=mem_biUnion.mp (ds pd)
      exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨pr,pv⟩⟩
    have v:=(card_le_card b).trans (card_biUnion_le.trans
      (sum_le_sum (g:=fun _=>1) (fun v hv=>
        ((cov x xa).2.1 r rs).overlap (linesF v hv) (fun q=>nf r rs (q.symm ▸ hv)))))
    rw [sum_const,smul_eq_mul,szF] at v
    have bad:(r∩D).card=6:=hits r hr
    omega
  have cv:((M∩t)∪(P∩t))∪(l∩t)∪(t∩D)⊆t:=
    union_subset (union_subset (union_subset inter_subset_right inter_subset_right)
      inter_subset_right) inter_subset_left
  have dj1:Disjoint (M∩t) (P∩t):=((miss.mono_right pm).mono_left inter_subset_left).mono_right inter_subset_left
  have sp:(M∩t)∪(P∩t)⊆M∪P:=union_subset_union inter_subset_left inter_subset_left
  have dj2:Disjoint ((M∩t)∪(P∩t)) (l∩t):=
    disjoint_left.mpr fun p hp q=>(mem_sdiff.mp (sb (sp hp))).2 (mem_inter.mp q).1
  have dj3:Disjoint ((M∩t)∪(P∩t)∪(l∩t)) (t∩D):=by
    refine disjoint_left.mpr fun p hp q=>(mem_sdiff.mp (mem_inter.mp q).2).2 ?_
    exact (mem_union.mp hp).elim (fun a=>mem_union_right _ (up (sp a)))
      (fun a=>mem_union_left _ (mem_inter.mp a).1)
  have v:=card_le_card cv
  rw [card_union_of_disjoint dj3,card_union_of_disjoint dj2,card_union_of_disjoint dj1] at v
  change K.card≤(M∩t).card + 1 at num
  have:=card_pos.mpr hit
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem poly_joint_bound {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ Q∈G,∀ y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀ Q∈G,∀ v,IsLine A v→(v∩(A \ Q.biUnion id)).card≤3)
    (all:∀ v,IsLine A v→v.card=7→v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7) (eleven:(users A S l).card=11)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) :
    let P:=users A S l \ (A \ R.biUnion id)
    let K:=P∩users A S t
    K.card≤3∧(2≤K.card→
      K.card + 3 + (l∩t).card≤t.card∧
      K.card≤(t∩(A \ R.biUnion id)).card + 1∧(P∩t).Nonempty∧
      (t∈G.biUnion id→K.card + 4≤t.card)):=by
  intro P K
  by_cases many:2≤K.card
  · obtain ⟨lines,count,big⟩:=families _ rg
    have miss:(A \ R.biUnion id).card=6:=gc.1
    obtain ⟨F,sub,szF,eq,rows⟩:=pencil_rows h cap cov four lines count miss
      (force _ rg) hl seven eleven
    have reuse (x) (hx:x∈R.biUnion id):=H1Cap.reuse cap four three lines count big hx
      (cov x (by
        obtain ⟨v,hv,xv⟩:=mem_biUnion.mp hx
        exact (lines _ hv).sub xv))
    obtain ⟨limit,hits,meet⟩:=poly_rich_transversal h cap cov lines count gc
      (force _ rg) reuse hl seven eleven sub szF eq rows out (short _ rg _ tl) many
    change K.card + 3 + (l∩t).card≤t.card at limit
    have other (own:t∈G.biUnion id):K.card + 4≤t.card:=by
      obtain ⟨Q,qg,tq⟩:=mem_biUnion.mp own
      have qr:Q≠R:=fun e=>out (e ▸ tq)
      by_contra! bad
      have dis:Disjoint t l:=(disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (show (l∩t).card=0 by omega))).symm
      have v:=pencil_disjoint h cap cov four three lines count miss (force _ rg) budget hl
        seven g rg families (fun E eg er=>(apart _ rg _ eg er.symm).1)
        force (fun E eg=>short _ eg _ (lines _ hl)) qg qr (apart _ rg _ qg qr.symm).2 tq dis
      omega
    refine ⟨?_,fun _=>⟨limit,hits,meet,other⟩⟩
    by_cases top:t.card=7
    · have:=other (all t tl top)
      omega
    have:=tl.le cap
    omega
  · exact ⟨by omega,fun hm=>(many hm).elim⟩
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A l:Finset Point} {S:Point→Finset (Finset Point)}

theorem ext_share_except {t:Finset Point} (tl:IsLine A t) (ts:t.card=7)
    (cov:∀ x∈A,IsCover A x (S x))
    (dis:Disjoint t l):users A S l \ t⊆users A S t:=by
  intro x hx
  obtain ⟨xu,xt⟩:=mem_sdiff.mp hx
  obtain ⟨xa,xl⟩:=mem_filter.mp xu
  obtain ⟨size,ls,all⟩:=cov x xa
  refine mem_filter.mpr ⟨xa,?_⟩
  by_contra miss
  have bound:t⊆((S x).erase l).biUnion fun r=>t∩r:=by
    intro p hp
    have z:p∈(S x).biUnion id:=by
      rw [all]
      exact mem_erase.mpr ⟨fun e=>xt (e ▸ hp),tl.sub hp⟩
    obtain ⟨r,hr,pr⟩:=mem_biUnion.mp z
    have rl:r≠l:=by rintro rfl; exact disjoint_left.mp dis hp pr
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rl,hr⟩,mem_inter.mpr ⟨hp,pr⟩⟩
  have lim:∀ r∈(S x).erase l,(t∩r).card≤1:=by
    intro r hr
    have h:=mem_of_mem_erase hr
    exact tl.overlap (ls r h) (fun e=>miss (e ▸ h))
  have u:=((card_le_card bound).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,card_erase_of_mem xl,size] at u
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem disjoint_external {A:Finset Point} (h:IsGC 7 A) (cap:Capped A 7)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    {G:Finset (Finset (Finset Point))} (g:G.card=4)
    (families:∀ Q∈G,(∀ t∈Q,IsLine A t)∧Q.card=5∧(Q.biUnion id).card=30)
    (apart:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ Q∈G,∀ y∈A \ Q.biUnion id,Q⊆S y)
    (short:∀ Q∈G,∀ v,IsLine A v→(v∩(A \ Q.biUnion id)).card≤3)
    (all:∀ v,IsLine A v→v.card=7→v∈G.biUnion id)
    {R:Finset (Finset Point)} (rg:R∈G)
    (gc:IsGC 2 (A \ R.biUnion id)) (budget:∑ t∈R,t.card≤31)
    {l:Finset Point} (hl:l∈R) (seven:l.card=7)
    {Z:Finset Point} (core:Z⊆R.biUnion id) (rare:(l∩Z).card≤1)
    {t:Finset Point} (out:t∉R) (tl:IsLine A t) (dis:Disjoint l t) :
    let V:=users A S t∩Z
    V.card≤4∧(4≤V.card→
      (V∩l).card=1∧(V \ l).card=3∧
      (V \ l)⊆users A S l∧
      ((users A S l).card=9∨(users A S l).card=11∧6≤t.card)):=by
  intro V
  let K:=(users A S l \ (A \ R.biUnion id))∩users A S t
  let M:=A \ R.biUnion id
  obtain ⟨lines,count,_⟩:=families _ rg
  have miss:M.card=6:=gc.1
  have sub:V \ l⊆K:=by
    intro x hx
    obtain ⟨xv,xl⟩:=mem_sdiff.mp hx
    obtain ⟨xt,xz⟩:=mem_inter.mp xv
    have sh:=ext_share_except (lines _ hl) seven cov dis (mem_sdiff.mpr ⟨xt,xl⟩)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨sh,fun q=>(mem_sdiff.mp q).2 (core xz)⟩,xt⟩
  have su:K⊆users A S l \ M:=inter_subset_left
  have u:M⊆users A S l:=fun x hx=>
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force _ rg x hx hl⟩
  have high:=card_le_card su
  rw [card_sdiff_of_subset u,miss] at high
  have info:K.card≤3∧(3≤K.card→
      (users A S l).card=9∨(users A S l).card=11∧6≤t.card):=by
    by_cases big:10≤(users A S l).card
    · have eleven:=pencil_many h cap cov four three (lines _ hl) seven big
      obtain ⟨q,r⟩:=poly_joint_bound h cap cov four three g families apart force short all
        rg gc budget hl seven eleven out tl
      change K.card≤3 at q
      refine ⟨q,fun n=>Or.inr ⟨eleven,?_⟩⟩
      have two:2≤K.card:=by omega
      have v:=(r two).1
      change K.card + 3 + (l∩t).card≤t.card at v
      omega
    exact ⟨by omega,fun _=>Or.inl (by omega)⟩
  have v:=card_le_card sub
  have c:=card_sdiff_add_card_inter V l
  have b:(V∩l).card≤1:=by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)).trans rare
  refine ⟨by omega,fun highV=>⟨by omega,by omega,sub.trans (su.trans sdiff_subset),?_⟩⟩
  exact info.2 (by omega)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
variable {f:Finset Point}
def FewCharge (B C:Finset (Finset Point)) (f:Finset Point):Prop:=
  f∈B∧∃ a∈B∩C,a.card=7∧Disjoint a f
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem three_mass (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀ l∈E,l.card=6)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B) :
    7≤3 * (B∩C).card + 2 * (B∩E).card:=by
  have w:=repeat_weight cap sz short cov
  have full:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have lo:(B.biUnion id).card≤∑ l∈B,l.card:=card_biUnion_le
  have le:(B∩(E \ C)).card≤(B∩E).card:=
    card_le_card (inter_subset_inter Subset.rfl sdiff_subset)
  omega
end OMA.S_g_gasca_maeztu_7
end

section

section
namespace XMGascaFaces
open Finset
def indicator (i r:ℕ):ℕ:=if r=i then 1 else 0
def penalty (r:ℕ):ℕ:=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
variable {β:Type*} (X:Finset β) (r:β→ℕ)
end XMGascaFaces
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaArr
open Finset
open scoped Classical Matrix
abbrev Vec:=Fin 3→ℝ
noncomputable def pencil (L:Finset Vec) (x:Vec):Finset Vec:=
  L.filter fun l=>l ⬝ᵥ x=0
noncomputable def vertices (L:Finset Vec):Finset (Finset Vec):=
  L.powerset.filter fun S=>2≤S.card∧∃ x:Vec,x≠0∧S=pencil L x
structure Arrangement (L:Finset Vec):Prop where
  nonempty:L.Nonempty
  ne_zero:∀ l∈L,l≠0
  distinct:∀ l∈L,∀ m∈L,l≠m→LinearIndependent ℝ ![l,m]
  four:∀ l∈L,4≤((vertices L).filter fun S=>l∈S).card
end XMGascaArr
end

section
namespace XMGascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L:Finset Vec):Prop:=
  (∀ l∈L,l≠0)∧∀ l∈L,∀ m∈L,l≠m→LinearIndependent ℝ ![l,m]

lemma Good.mono {L M:Finset Vec} (h:Good M) (s:L⊆M):Good L:=
  ⟨fun l hl=>h.1 l (s hl),fun l hl m hm=>h.2 l (s hl) m (s hm)⟩
def K (l:Vec):Submodule ℝ Vec where
  carrier:={x | l ⬝ᵥ x=0}
  add_mem':=by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem':=by simp
  smul_mem':=by intro c x hx; simp_all [dotProduct_smul]
abbrev cr (l m:Vec):Vec:=crossProduct l m

lemma cr_ne {l m:Vec} (h:LinearIndependent ℝ ![l,m]):cr l m≠0:=
  crossProduct_ne_zero_iff_linearIndependent.2 h

lemma left_cr (l m:Vec):l ⬝ᵥ cr l m=0:=by
  simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]; ring

lemma right_cr (l m:Vec):m ⬝ᵥ cr l m=0:=dot_cross_self l m

lemma sq_pos {w:Vec} (h:w≠0):w ⬝ᵥ w≠0:=fun e=>h (dotProduct_self_eq_zero.1 e)

lemma para {l m x:Vec} (h:LinearIndependent ℝ ![l,m]) (hl:l ⬝ᵥ x=0) (hm:m ⬝ᵥ x=0) :
    ∃ c:ℝ,x=c • cr l m:=by
  have w:=sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m),?_⟩
  have key:(cr l m ⬝ᵥ cr l m) • x=(cr l m ⬝ᵥ x) • cr l m:=by
    simp only [dotProduct,Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul,mul_smul,← key,smul_smul,inv_mul_cancel₀ w,one_smul]

lemma solve {l m:Vec} (h:LinearIndependent ℝ ![l,m]) (a b:ℝ) :
    ∃ v:Vec,l ⬝ᵥ v=a∧m ⬝ᵥ v=b:=by
  have w:=sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l),?_,?_⟩ <;>
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ w]
    simp [cr,cross_apply,dotProduct,Fin.sum_univ_three]
    ring

lemma same {l m x y:Vec} (h:LinearIndependent ℝ ![l,m]) (hx:x≠0)
    (lx:l ⬝ᵥ x=0) (mx:m ⬝ᵥ x=0) (ly:l ⬝ᵥ y=0) (my:m ⬝ᵥ y=0) :
    ∃ c:ℝ,y=c • x:=by
  obtain ⟨a,rfl⟩:=para h lx mx
  obtain ⟨b,rfl⟩:=para h ly my
  have ha:a≠0:=by rintro rfl; simp at hx
  exact ⟨b / a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩

lemma nudge (L:Finset Vec) (p v:Vec) :
    ∃ e:ℝ,0 < e∧∀ l∈L,∀ s:ℝ,0 < s * (l ⬝ᵥ p)→0 < s * (l ⬝ᵥ (p + e • v)):=by
  have h:∀ l∈L,∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p≠0→0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)):=by
    intro l _
    by_cases z:l ⬝ᵥ p=0
    · simp [z]
    have c:Continuous fun e:ℝ=>(l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)):=by fun_prop
    have t:=(c.tendsto 0).eventually (lt_mem_nhds (a:=(0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _=>q
  obtain ⟨e,he,pos⟩:=(((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e,pos,fun l hl s hs=>?_⟩
  have z:l ⬝ᵥ p≠0:=by rintro z; simp [z] at hs
  have q:=mul_pos hs (he l hl z)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  have sq:0 < (l ⬝ᵥ p) * (l ⬝ᵥ p):=mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C:Finset Vec) (l:Vec):ℝ:=if l∈C then 1 else -1

lemma sg_congr {C D:Finset Vec} {l:Vec} (h:l∈C↔l∈D):sg C l=sg D l:=by
  simp [sg,h]

lemma sg_or (C:Finset Vec) (l:Vec):sg C l=1∨sg C l=-1:=by
  unfold sg; split <;> simp
noncomputable def topes (L:Finset Vec) (U:Submodule ℝ Vec):Finset (Finset Vec):=
  L.powerset.filter fun C=>∃ x∈U,∀ l∈L,0 < sg C l * (l ⬝ᵥ x)

lemma mem_topes {L:Finset Vec} {U:Submodule ℝ Vec} {C:Finset Vec} :
    C∈topes L U↔C⊆L∧∃ x∈U,∀ l∈L,0 < sg C l * (l ⬝ᵥ x):=by
  simp [topes]

lemma mem_pencil {L:Finset Vec} {x k:Vec}:k∈pencil L x↔k∈L∧k ⬝ᵥ x=0:=by
  simp [pencil]
noncomputable def pts (L:Finset Vec) (U:Submodule ℝ Vec) (c:ℕ):Finset (Finset Vec):=
  L.powerset.filter fun S=>c≤S.card∧∃ x∈U,x≠0∧S=pencil L x

lemma mem_pts {L:Finset Vec} {U:Submodule ℝ Vec} {c:ℕ} {S:Finset Vec} :
    S∈pts L U c↔c≤S.card∧∃ x∈U,x≠0∧S=pencil L x:=by
  simp only [pts,mem_filter,mem_powerset,and_iff_right_iff_imp]
  rintro ⟨_,x,_,_,rfl⟩
  exact filter_subset _ _

lemma vertices_eq (L:Finset Vec):vertices L=pts L ⊤ 2:=by
  ext S; simp [vertices,pts]

lemma mem_vertices {L S:Finset Vec} :
    S∈vertices L↔2≤S.card∧∃ x:Vec,x≠0∧S=pencil L x:=by
  simp [vertices_eq,mem_pts]

lemma pencil_eq {l k x y:Vec} (h:LinearIndependent ℝ ![l,k]) (hx:x≠0) (hy:y≠0)
    (lx:l ⬝ᵥ x=0) (kx:k ⬝ᵥ x=0) (ly:l ⬝ᵥ y=0) (ky:k ⬝ᵥ y=0) (M:Finset Vec) :
    pencil M x=pencil M y:=by
  obtain ⟨c,rfl⟩:=same h hx lx kx ly ky
  have hc:c≠0:=by rintro rfl; simp at hy
  ext j; simp [mem_pencil,hc]
noncomputable def fl (C:Finset Vec) (l:Vec):Finset Vec:=symmDiff C {l}

lemma mem_fl {C:Finset Vec} {l k:Vec}:k∈fl C l↔(k∈C∧k≠l)∨(k=l∧k∉C):=by
  simp [fl,mem_symmDiff]

lemma fl_fl (C:Finset Vec) (l:Vec):fl (fl C l) l=C:=by
  simp [fl]

lemma sg_fl (C:Finset Vec) (l:Vec):sg (fl C l) l=-sg C l:=by
  by_cases h:l∈C <;> simp [sg,mem_fl,h]

lemma sg_fl_ne (C:Finset Vec) {l k:Vec} (h:k≠l):sg (fl C l) k=sg C k:=
  sg_congr (by simp [mem_fl,h])

lemma sg_sq (C:Finset Vec) (l:Vec):sg C l * sg C l=1:=by
  rcases sg_or C l with h | h <;> simp [h]

lemma fl_sub {L C:Finset Vec} {l:Vec} (h:C⊆L) (hl:l∈L):fl C l⊆L:=by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L:Finset Vec):Finset (Finset Vec):=topes L ⊤

lemma mem_T {L C:Finset Vec}:C∈T L↔C⊆L∧∃ x:Vec,∀ l∈L,0 < sg C l * (l ⬝ᵥ x):=by
  simp [T,mem_topes]
noncomputable def walls (L C:Finset Vec):Finset Vec:=L.filter fun l=>fl C l∈T L

lemma mem_walls {L C:Finset Vec} {l:Vec}:l∈walls L C↔l∈L∧fl C l∈T L:=by
  simp [walls]

theorem walls_suffice {L C:Finset Vec} (good:Good L) (hC:C∈T L) {z:Vec}
    (hz:∀ l∈walls L C,0 < sg C l * (l ⬝ᵥ z)):∀ l∈L,0 < sg C l * (l ⬝ᵥ z):=by
  obtain ⟨sub,x,hx⟩:=mem_T.1 hC
  let P:Finset (Finset Vec):=L.powerset.filter fun W=>
    ∀ y:Vec,(∀ l∈W,0 < sg C l * (l ⬝ᵥ y))→∀ l∈L,0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W,hW,min⟩:=P.exists_min_image card ⟨L,by simp [P]⟩
  obtain ⟨WL,suff⟩:=mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn=>hz n (mem_walls.2 ⟨WL hn,?_⟩)
  have bad:W.erase n∉P:=fun h=>by
    have:=min _ h
    rw [card_erase_of_mem hn] at this
    have:=card_pos.2 ⟨n,hn⟩
    omega
  simp only [P,mem_filter,mem_powerset,(erase_subset n W).trans WL,true_and,not_forall] at bad
  obtain ⟨y,hy,k,hk,nk⟩:=bad
  have ny:sg C n * (n ⬝ᵥ y)≤0:=by
    by_contra q
    refine nk (suff y (fun l hl=>?_) k hk)
    by_cases e:l=n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e,hl⟩)
  have nx:=hx n (WL hn)
  have ns:=sg_sq C n
  set p:Vec:=(-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np:n ⬝ᵥ p=0:=by
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
  have wp:∀ l∈W,l≠n→0 < sg C l * (l ⬝ᵥ p):=by
    intro l hl e
    simp only [hp,dotProduct_add,dotProduct_smul,smul_eq_mul]
    have a:=mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b:=mul_pos nx (hy l (mem_erase.2 ⟨e,hl⟩))
    linarith
  have lp:∀ l∈L,l≠n→0 < sg C l * (l ⬝ᵥ p):=by
    intro l hl e
    by_contra q
    obtain ⟨v,v1,v2⟩:=solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t,pos,ht⟩:=nudge W p v
    have:=suff (p + t • v) (fun j hj=>?_) l hl
    · rw [dotProduct_add,dotProduct_smul,v2,smul_eq_mul] at this
      have:=sg_sq C l
      nlinarith
    · by_cases e:j=n
      · subst e
        rw [dotProduct_add,dotProduct_smul,v1,np,smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t,pos,ht⟩:=nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn),p + t • (-x),fun l hl=>?_⟩
  by_cases e:l=n
  · subst e
    rw [sg_fl,dotProduct_add,dotProduct_smul,dotProduct_neg,np,smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)

lemma common_zero {B:Finset Vec} (h:B.card≤2):∃ u:Vec,u≠0∧∀ b∈B,b ⬝ᵥ u=0:=by
  let f:Vec→ₗ[ℝ] (B→ℝ):=(Matrix.of fun b:B=>(b:Vec)).mulVecLin
  have:LinearMap.ker f≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u,hu,u0⟩:=(Submodule.ne_bot_iff _).1 this
  exact ⟨u,u0,fun b hb=>congrFun (LinearMap.mem_ker.1 hu) ⟨b,hb⟩⟩

lemma _root_.XMGascaArr.Arrangement.good {L:Finset Vec} (h:Arrangement L):Good L:=⟨h.ne_zero,h.distinct⟩

theorem blocked {L C A B:Finset Vec} (arr:Arrangement L) (hC:C∈T L)
    (cA:A.card≤2) (cB:B.card≤2) (hW:∀ l∈walls L C,l∈A∨l∈B)
    (hA:∀ a∈A,a∈walls L C∧∀ l∈walls L (fl C a),l=a∨l∈B):False:=by
  have good:=arr.good
  obtain ⟨sub,x,hx⟩:=mem_T.1 hC
  obtain ⟨u,u0,hu⟩:=common_zero cB
  have conc:∀ k∈L,k∉A→k ⬝ᵥ u=0:=by
    intro k hk kA
    by_contra ku
    obtain ⟨t,pos,ht⟩:=nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z:=(-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz:0 < -sg C k * (k ⬝ᵥ z):=by
      refine ht k hk _ ?_
      rw [dotProduct_smul,smul_eq_mul]
      nlinarith [sg_sq C k,mul_self_pos.2 ku]
    have van:∀ l∈L,l ⬝ᵥ u=0→0 < sg C l * (l ⬝ᵥ z):=by
      intro l hl e
      rw [hz,dotProduct_add,dotProduct_smul,dotProduct_smul,e,smul_zero,zero_add,smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz:∀ l∈L,l ⬝ᵥ z≠0:=by
      intro l hl e
      by_cases q:l ⬝ᵥ u=0
      · have:=van l hl q; simp [e] at this
      · have:=ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul,smul_eq_mul]
          have:sg C k≠0:=fun h=>by have:=sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all:∀ a∈A,0 < sg C a * (a ⬝ᵥ z)
    · have:=walls_suffice good hC (z:=z) (fun l hl=>(hW l hl).elim (all l)
        fun b=>van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a,ha,na⟩:=all
      obtain ⟨wa,h⟩:=hA a ha
      obtain ⟨aL,aT⟩:=mem_walls.1 wa
      have na':0 < sg (fl C a) a * (a ⬝ᵥ z):=by
        rw [sg_fl]
        have:sg C a * (a ⬝ᵥ z)≠0:=mul_ne_zero
          (fun h=>by have:=sg_sq C a; simp [h] at this) (nz a aL)
        have:=lt_of_le_of_ne na this
        linarith
      have:=walls_suffice good aT (z:=z) (fun l hl=>?_) k hk
      · rw [sg_fl_ne C (fun e:k=a=>kA (e.symm ▸ ha))] at this; linarith
      · by_cases e:l=a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m,hm,mA⟩:∃ m∈L,m∈A→L⊆A:=by
    by_cases h:L⊆A
    · obtain ⟨m,hm⟩:=arr.nonempty; exact ⟨m,hm,fun _=>h⟩
    · obtain ⟨m,hm,n⟩:=not_subset.1 h; exact ⟨m,hm,fun q=>absurd q n⟩
  have cover:(vertices L).filter (m∈·)⊆
      insert (pencil L u) (A.image fun k=>pencil L (cr m k)):=by
    intro S hS
    obtain ⟨hS,mS⟩:=mem_filter.1 hS
    obtain ⟨n,y,y0,rfl⟩:=mem_vertices.1 hS
    obtain ⟨k,kS,km⟩:=exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind:=good.2 m hm k kS.1 km.symm
    by_cases kA:k∈A
    · exact mem_insert_of_mem (mem_image.2 ⟨k,kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h=>kA (mA h kS.1)) (conc k kS.1 kA) _
  have:=arr.four m hm
  have:=card_le_card cover
  have:=card_insert_le (pencil L u) (A.image fun k=>pencil L (cr m k))
  have:=card_image_le (s:=A) (f:=fun k=>pencil L (cr m k))
  omega
noncomputable def dbl (L C:Finset Vec):Finset (Finset Vec):=
  (vertices L).filter fun S=>S.card=2∧
    ∃ x:Vec,x≠0∧S=pencil L x∧∀ k∈L,0≤ sg C k * (k ⬝ᵥ x)

lemma mem_dbl {L C S:Finset Vec}:S∈dbl L C↔S.card=2∧
    ∃ x:Vec,x≠0∧S=pencil L x∧∀ k∈L,0≤ sg C k * (k ⬝ᵥ x):=by
  simp only [dbl,mem_filter,mem_vertices,and_iff_right_iff_imp]
  rintro ⟨h,x,x0,e,_⟩
  exact ⟨h.ge,x,x0,e⟩

lemma dbl_tope {L C S:Finset Vec} (good:Good L) (sub:C⊆L) (h:S∈dbl L C):C∈T L:=by
  obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
  obtain ⟨l,m,lm,e⟩:=card_eq_two.1 c
  have hl:l∈pencil L x:=by simp [e]
  have hm:m∈pencil L x:=by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v,v1,v2⟩:=solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t,pos,ht⟩:=nudge L x v
  refine mem_T.2 ⟨sub,x + t • v,fun k hk=>?_⟩
  by_cases z:k ⬝ᵥ x=0
  · have:k∈({l,m}:Finset Vec):=e ▸ mem_pencil.2 ⟨hk,z⟩
    rw [mem_insert,mem_singleton] at this
    rw [dotProduct_add,dotProduct_smul,z,smul_eq_mul]
    have:=sg_sq C k
    rcases this with _
    rcases ‹k=l∨k=m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have:=sg_sq C k; simp [h] at this

lemma dbl_fl {L C S:Finset Vec} {l:Vec} (h:S∈dbl L C) (hl:l∈S):S∈dbl L (fl C l):=by
  obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
  refine mem_dbl.2 ⟨c,x,x0,rfl,fun k hk=>?_⟩
  by_cases e:k=l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk

lemma dbl_sub {L C S:Finset Vec} (h:S∈dbl L C):S⊆L:=by
  obtain ⟨_,x,_,rfl,_⟩:=mem_dbl.1 h
  exact filter_subset _ _

lemma dbl_walls {L C S:Finset Vec} (good:Good L) (hC:C∈T L) (h:S∈dbl L C) :
    S⊆walls L C:=fun _ hl=>mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C:Finset Vec) (l:Vec):ℕ:=((dbl L C).filter (l∈·)).card

lemma deg_fl (L C:Finset Vec) (l:Vec):deg L (fl C l) l=deg L C l:=by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter,and_congr_left_iff]
  exact fun hl=>⟨fun h=>fl_fl C l ▸ dbl_fl h hl,fun h=>dbl_fl h hl⟩

lemma dep {l x y z:Vec} (l0:l≠0) (hx:l ⬝ᵥ x=0) (hy:l ⬝ᵥ y=0) (hz:l ⬝ᵥ z=0) :
    ∃ a b c:ℝ,(a≠0∨b≠0∨c≠0)∧∀ m:Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z)=0:=by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of ![x,y,z]
  have d:M.det=0:=Matrix.exists_mulVec_eq_zero_iff.1 ⟨l,l0,by
    ext i; fin_cases i <;> simpa [M,Matrix.mulVec,dotProduct_comm] using by assumption⟩
  obtain ⟨v,v0,hv⟩:=Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0,v 1,v 2,?_,fun m=>?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i:=congrFun hv i
    simp only [M,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.of_apply,Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct,Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2

lemma deg_le {L:Finset Vec} (good:Good L) (C:Finset Vec) {l:Vec} (hl:l∈L) :
    deg L C l≤2:=by
  by_contra n
  obtain ⟨S₁,h₁,S₂,h₂,S₃,h₃,n₁₂,n₁₃,n₂₃⟩:=two_lt_card.1 (not_le.1 n)
  have get:∀ S∈(dbl L C).filter (l∈·),∃ (m x:Vec),m∈L∧l ⬝ᵥ x=0∧m ⬝ᵥ x=0∧
      (∀ k∈L,0≤ sg C k * (k ⬝ᵥ x))∧S=pencil L x∧S={l,m}:=by
    intro S h
    obtain ⟨h,lS⟩:=mem_filter.1 h
    obtain ⟨c,x,x0,rfl,w⟩:=mem_dbl.1 h
    obtain ⟨m,hm⟩:=card_eq_one.1 (by rw [card_erase_of_mem lS,c]:((pencil L x).erase l).card=1)
    have mS:=mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m,x,mS.1,(mem_pencil.1 lS).2,mS.2,w,rfl,by rw [← hm,insert_erase lS]⟩
  obtain ⟨a,x,aL,lx,ax,wx,ex,e₁⟩:=get _ h₁
  obtain ⟨b,y,bL,ly,hby,wy,ey,e₂⟩:=get _ h₂
  obtain ⟨c,z,cL,lz,cz,wz,ez,e₃⟩:=get _ h₃
  have str:∀ {S R:Finset Vec} {m w:Vec},S≠R→S={l,m}→R.card=2→S.card=2→
      l∈R→R=pencil L w→m∈L→(∀ k∈L,0≤ sg C k * (k ⬝ᵥ w))→
      0 < sg C m * (m ⬝ᵥ w):=by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q=>ne ?_))
    · intro h; have:=sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e,insert_subset_iff,singleton_subset_iff]
      exact ⟨lR,eR ▸ mem_pencil.2 ⟨mL,q⟩⟩
  have c₁:=(mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂:=(mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃:=(mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁:=(mem_filter.1 h₁).2
  have l₂:=(mem_filter.1 h₂).2
  have l₃:=(mem_filter.1 h₃).2
  have ay:=str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az:=str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx:=str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz:=str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx:=str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy:=str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p,q,r,nz,rel⟩:=dep (good.1 l hl) lx ly lz
  have ra:q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z))=0:=by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb:p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z))=0:=by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc:p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y))=0:=by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two:∀ {s t u v:ℝ},0 < u→0 < v→s * u + t * v=0→
      (0 < s→t < 0)∧(s < 0→0 < t)∧(s=0→t=0):=by
    intro s t u v hu hv h
    refine ⟨fun hs=>?_,fun hs=>?_,fun hs=>?_⟩
    · by_contra n; nlinarith [mul_pos hs hu,mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu,mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A:=two ay az ra
  have B:=two bx bz rb
  have D:=two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h,A.1 (D.2.1 h)]
  · simp [h,D.2.2 h,B.2.2 h] at nz
  · linarith [B.1 h,A.2.1 (D.1 h)]
noncomputable def send (L C:Finset Vec) (l:Vec):ℕ:=
  if (walls L C).card=3∧deg L C l=2 then 1 else 0

lemma handshake {L C:Finset Vec} (good:Good L) (hC:C∈T L) :
    ∑ l∈walls L C,deg L C l=2 * (dbl L C).card:=by
  simp only [deg,card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hS=>?_
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1

lemma nbrs {L C:Finset Vec} {l:Vec} (h:deg L C l=2) :
    ∃ m n,l≠m∧l≠n∧m≠n∧{l,m}∈dbl L C∧{l,n}∈dbl L C:=by
  obtain ⟨S,R,ne,e⟩:=card_eq_two.1 h
  have get:∀ S∈(dbl L C).filter (l∈·),∃ m,l≠m∧S={l,m}∧{l,m}∈dbl L C:=by
    intro S h
    obtain ⟨h,lS⟩:=mem_filter.1 h
    obtain ⟨m,hm⟩:=card_eq_one.1
      (by rw [card_erase_of_mem lS,(mem_dbl.1 h).1]:(S.erase l).card=1)
    have eS:S={l,m}:=by rw [← hm,insert_erase lS]
    exact ⟨m,(mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm,eS,eS ▸ h⟩
  obtain ⟨m,lm,eS,hm⟩:=get S (by rw [e]; simp)
  obtain ⟨n,ln,eR,hn⟩:=get R (by rw [e]; simp)
  exact ⟨m,n,lm,ln,fun q=>ne (by rw [eS,eR,q]),hm,hn⟩

lemma across {L C:Finset Vec} (good:Good L) (hC:C∈T L) {l:Vec} (hl:l∈walls L C)
    (h:send L (fl C l) l=1) :
    ∃ m n,l≠m∧l≠n∧m≠n∧{l,m}∈dbl L C∧{l,n}∈dbl L C∧
      m∈walls L C∧n∈walls L C∧walls L (fl C l)={l,m,n}:=by
  have q:(walls L (fl C l)).card=3∧deg L (fl C l) l=2:=by
    by_contra n; simp [send,n] at h
  obtain ⟨m,n,lm,ln,mn,hm,hn⟩:=nbrs (deg_fl L C l ▸ q.2)
  have hD:=(mem_walls.1 hl).2
  refine ⟨m,n,lm,ln,mn,hm,hn,dbl_walls good hC hm (by simp),dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a:=dbl_walls good hD (dbl_fl hm (by simp:l∈({l,m}:Finset Vec)))
    have b:=dbl_walls good hD (dbl_fl hn (by simp:l∈({l,n}:Finset Vec)))
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1,card_eq_three.2 ⟨l,m,n,lm,ln,mn,rfl⟩]

lemma adjacent {L C:Finset Vec} (arr:Arrangement L) (hC:C∈T L) (four:(walls L C).card=4)
    {a c:Vec} (ha:a∈walls L C) (hc:c∈walls L C) (ac:a≠c)
    (sa:send L (fl C a) a=1) (sc:send L (fl C c) c=1):{a,c}∈dbl L C:=by
  by_contra no
  have cB:(((walls L C).erase a).erase c).card=2:=by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm,hc⟩),card_erase_of_mem ha,four]
  refine blocked (A:={a,c}) (B:=((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl=>?_) fun b hb=>?_
  · simp only [mem_insert,mem_singleton,mem_erase]; tauto
  · have go:∀ {a c:Vec},a∈walls L C→send L (fl C a) a=1→{a,c}∉dbl L C→
        ∀ l∈walls L (fl C a),l=a∨(l≠a∧l≠c∧l∈walls L C):=by
      intro a c ha sa no l hl
      obtain ⟨m,n,am,an,_,hm,hn,wm,wn,e⟩:=across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm,fun q=>no (q ▸ hm),wm⟩
      · exact Or.inr ⟨an.symm,fun q=>no (q ▸ hn),wn⟩
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha,fun l hl=>(go ha sa no l hl).imp_right fun h=>?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc,fun l hl=>(go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h=>?_⟩
      simp only [mem_erase]; tauto
end Face
open Finset Face
open scoped Classical Matrix
end XMGascaArr
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def weight (r:ℕ):=penalty r + 74 * indicator 8 r
end XMGascaBudget
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem four_unique (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (fx:F⊆B) (fy:F⊆D) (nf:F.card=4)
    (ub:(F.biUnion id).card≤23)
    (lim:(F.biUnion id).card≤22∨((B \ F)∩M).card≤1)
    (shortx:∀ l∈B,l∉F→(l \ F.biUnion id).card≤4 + (if l∈M then 1 else 0)):x=y:=by
  by_contra xy
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  let J:=B∩D
  have fj:F⊆J:=subset_inter fx fy
  have ge:4≤J.card:=by rw [← nf]; exact card_le_card fj
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨Ne.symm xy,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  have bound (l) (hl:l∈J \ F) :
      (l \ F.biUnion id).card≤4 + (if l∈M then 1 else 0):=by
    obtain ⟨lj,lf⟩:=mem_sdiff.mp hl
    exact shortx l (mem_inter.mp lj).1 lf
  have sub:J.biUnion id⊆F.biUnion id∪(J \ F).biUnion (fun l=>l \ F.biUnion id):=by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mem_biUnion.mp hp
    by_cases h:p∈F.biUnion id
    · exact mem_union_left _ h
    have lf:l∉F:=fun v=>h (mem_biUnion.mpr ⟨l,v,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lj,lf⟩,mem_sdiff.mpr ⟨pl,h⟩⟩)
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum bound))))
  have small:((J \ F)∩M).card≤(J \ F).card:=card_le_card inter_subset_left
  have step:((J \ F)∩M).card≤((B \ F)∩M).card:=
    card_le_card (inter_subset_inter (sdiff_subset_sdiff inter_subset_left Subset.rfl) Subset.rfl)
  have diff:(J \ F).card=J.card - 4:=by rw [card_sdiff_of_subset fj,nf]
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one] at cost
  have cost':(J.biUnion id).card≤24 + (J.card - 4)*4:=by omega
  clear cost
  change 34≤(J.biUnion id).card + (7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m cost' ge hi
  interval_cases k <;> norm_num at m cost' <;> omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
def FourBad (E C:Finset (Finset Point)) (S:Point→Finset (Finset Point)) (x:Point):Prop:=
  ∃ t∈E,FewCharge (S x) C t
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}

theorem solo_short (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cx:IsCover A x B) (ac:a∈C) (ax:a∈B) (one:(B∩C).card=1)
    (l) (lb:l∈B) (lo:l∉insert a (B∩E)):l.card≤4:=by
  apply short l (cx.2.1 l lb)
  · intro lc
    have:l=a:=card_le_one.mp one.le l (mem_inter.mpr ⟨lb,lc⟩) a (mem_inter.mpr ⟨ax,ac⟩)
    exact lo (mem_insert.mpr (Or.inl this))
  · intro le
    exact lo (mem_insert_of_mem (mem_inter.mpr ⟨lb,le⟩))

theorem solo_cost (gc:IsGC 7 A) (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C) (ax:a∈B)
    (one:(B∩C).card=1) :
    35≤((insert a (B∩E)).biUnion id).card + (6-(B∩E).card)*4:=by
  let K:=insert a (B∩E)
  have na:a∉B∩E:=fun m=>out a (mem_inter.mp m).2 ac
  have kb:K⊆B:=insert_subset ax inter_subset_left
  have nk:K.card=(B∩E).card + 1:=card_insert_of_notMem na
  have sub:B.biUnion id⊆K.biUnion id∪(B \ K).biUnion id:=by
    intro p hp
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
    by_cases lk:l∈K
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lk,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lk⟩,pl⟩)
  have bound (l) (hl:l∈B \ K):(id l).card≤4:=
    solo_short short cx ac ax one l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum bound))))
  rw [cx.2.2,card_erase_of_mem xa,gc.1,sum_const,smul_eq_mul,
    card_sdiff_of_subset kb,cx.1,nk] at cost
  change 35≤(K.biUnion id).card + (6-(B∩E).card)*4
  omega
end OMA.S_g_gasca_maeztu_7
end

section

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
noncomputable def busy (L C:Finset Vec):=
  (walls L C).filter fun a=>send L (fl C a) a=1

theorem busy_sum (L C:Finset Vec) :
    ∑ l∈walls L C,send L (fl C l) l=(busy L C).card:=by
  unfold busy
  rw [card_filter]
  refine sum_congr rfl fun l _=>?_
  unfold send
  split <;> simp

theorem no_three_receivers (arr:Arrangement L) (hc:C∈T L)
    (four:(walls L C).card=4):(busy L C).card≤2:=by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hcc,ab,ac,bc⟩:=two_lt_card.mp big
  obtain ⟨ha,sa⟩:=mem_filter.mp ha
  obtain ⟨hb,sb⟩:=mem_filter.mp hb
  obtain ⟨hc',sc⟩:=mem_filter.mp hcc
  have mab:=adjacent arr hc four ha hb ab sa sb
  have mac:=adjacent arr hc four ha hc' ac sa sc
  have mbc:=adjacent arr hc four hb hc' bc sb sc
  have less:({a,b,c}:Finset Vec).card < (walls L C).card:=by
    rw [four]
    exact lt_of_le_of_lt (card_le_three ..) (by decide)
  obtain ⟨k,hk,miss⟩:=exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at miss
  obtain ⟨ka,kb,kc⟩:=miss
  change k≠a at ka
  change k≠b at kb
  change k≠c at kc
  have ga:=(mem_walls.mp ha).2
  have al:=(mem_walls.mp ha).1
  have bl:=(mem_walls.mp hb).1
  have cl:=(mem_walls.mp hc').1
  obtain ⟨kl,gk⟩:=mem_walls.mp hk
  obtain ⟨_,z,hz⟩:=mem_T.mp gk
  obtain ⟨_,y,_,ey,hy⟩:=mem_dbl.mp mbc
  have by0:b ⬝ᵥ y=0:=(mem_pencil.mp (ey ▸ (show b∈({b,c}:Finset Vec) by simp))).2
  have cy0:c ⬝ᵥ y=0:=(mem_pencil.mp (ey ▸ (show c∈({b,c}:Finset Vec) by simp))).2
  have az:=hz a al
  rw [sg_fl_ne C ka.symm] at az
  have ay:0 < sg C a * (a ⬝ᵥ y):=by
    refine lt_of_le_of_ne (hy a al) (Ne.symm (mul_ne_zero ?_ ?_))
    · intro n
      have:=sg_sq C a
      simp [n] at this
    intro n
    have m:a∈pencil L y:=mem_pencil.mpr ⟨al,n⟩
    simp [← ey,ab,ac] at m
  have cab:=dbl_walls arr.good ga (dbl_fl mab (by simp:a∈({a,b}:Finset Vec)))
  have cac:=dbl_walls arr.good ga (dbl_fl mac (by simp:a∈({a,c}:Finset Vec)))
  have eq:walls L (fl C a)={a,b,c}:=by
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨cab (by simp),cab (by simp),cac (by simp)⟩
    · unfold send at sa
      split at sa
      · rename_i tmp
        rw [tmp.1,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]
      contradiction
  let t:=(sg C a * (a ⬝ᵥ z) + 1) / (sg C a * (a ⬝ᵥ y))
  have pos:0 < t:=div_pos (by linarith) ay
  have s:t * (sg C a * (a ⬝ᵥ y))=sg C a * (a ⬝ᵥ z) + 1:=
    div_mul_cancel₀ _ ay.ne'
  have w:=walls_suffice arr.good ga (z:=z - t • y) (by
    intro l hl
    rw [eq] at hl
    simp only [mem_insert,mem_singleton] at hl
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases hl with rfl|rfl|rfl
    · rw [sg_fl]; linarith
    · rw [sg_fl_ne C ab.symm,by0,mul_zero,sub_zero,← sg_fl_ne C kb.symm]
      exact hz _ bl
    · rw [sg_fl_ne C ac.symm,cy0,mul_zero,sub_zero,← sg_fl_ne C kc.symm]
      exact hz _ cl) k kl
  rw [sg_fl_ne C ka,dotProduct_sub,dotProduct_smul,smul_eq_mul] at w
  have kz:=hz k kl
  rw [sg_fl] at kz
  linarith [mul_nonneg pos.le (hy k kl)]
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
def tight (L C:Finset Vec):Prop:=
  (dbl L C).card + ∑ l∈walls L C,send L (fl C l) l + 14=
    5 * (walls L C).card + ∑ l∈walls L C,send L C l

theorem shape (arr:Arrangement L) (hC:C∈T L) (eq:tight L C) :
    ((walls L C).card=3∧(∑ l∈walls L C,send L C l)≤1)∨
    ((walls L C).card=4∧(busy L C).card=2∧
      ∀ l∈walls L C,deg L C l=2):=by
  unfold tight at eq
  have good:=arr.good
  have three:3≤(walls L C).card:=by
    by_contra n
    exact blocked (A:=∅) (B:=walls L C) arr hC (by simp) (by omega) (fun _ h=>Or.inr h)
      (by simp)
  have H:=handshake good hC
  have dl:∀ l∈walls L C,deg L C l≤2:=fun l hl=>deg_le good C (mem_walls.1 hl).1
  have recv:∀ l,send L (fl C l) l≤ if deg L C l=2 then 1 else 0:=by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R:=sum_le_sum (s:=walls L C) fun l _=>recv l
  have E₁:∑ l∈walls L C,deg L C l≤
      ∑ l∈walls L C,(1 + if deg L C l=2 then 1 else 0):=
    sum_le_sum fun l hl=>by have:=dl l hl; split_ifs <;> omega
  have E₂:∑ l∈walls L C,2 * (if deg L C l=2 then 1 else 0)≤∑ l∈walls L C,deg L C l:=
    sum_le_sum fun l _=>by split_ifs <;> omega
  have E₃:∑ l∈walls L C,(if deg L C l=2 then 1 else 0)≤∑ _l∈walls L C,1:=
    sum_le_sum fun l _=>by split_ifs <;> omega
  rw [sum_add_distrib,← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄:=sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri:(walls L C).card=3
  · have s:∑ l∈walls L C,send L C l=∑ l∈walls L C,if deg L C l=2 then 1 else 0:=
      sum_congr rfl fun l _=>by simp [send,tri]
    have r:∑ l∈walls L C,send L (fl C l) l=0:=by
      refine sum_eq_zero fun l hl=>?_
      by_contra n
      have one:send L (fl C l) l=1:=by
        have:=recv l; split_ifs at this <;> omega
      obtain ⟨m,k,lm,lk,mk,_,_,wm,wk,e⟩:=across good hC hl one
      refine blocked (A:={l}) (B:=(walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl,tri]) (fun j hj=>?_) fun a ha=>?_
      · simp only [mem_singleton,mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl,fun j hj=>?_⟩
        rw [e] at hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm,wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm,wk⟩)
    exact Or.inl ⟨tri,by omega⟩
  right
  have four:(walls L C).card=4:=by omega
  have lim:=no_three_receivers arr hC four
  rw [busy_sum] at eq
  refine ⟨four,by omega,?_⟩
  intro l hl
  by_contra ne
  have s:=sum_lt_sum dl ⟨l,hl,lt_of_le_of_ne (dl l hl) ne⟩
  rw [sum_const,smul_eq_mul] at s
  omega
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C:Finset Vec}

theorem diff (C:Finset Vec) {a b:Vec} (ne:a≠b):fl C a≠fl C b:=by
  intro eq
  have t:=congrArg (a∈·) eq
  simp [mem_fl,ne] at t
end XMGascaArr.Face
end
end

section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}
noncomputable def gap (E:Finset (Finset Point)) (a:Finset Point):ℕ:=
  (E.filter fun t=>Disjoint a t).card

theorem weight (gc:IsGC 7 A) (cap:Capped A 7)
    (sev:∀ t,IsLine A t→t.card=7→t∈L)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cov:IsCover A x B)
    (dis:Disjoint C E)
    (meet:∀ a∈B∩C,∀ b∈B∩C,a≠b→(b∩a).Nonempty) :
    let d:=(B∩C).card + (B∩E).card
    let r:=(B∩L).card
    7≤2*d+r∧∀ a∈B∩C,6≤d+r+gap (B∩E) a:=by
  intro d r
  have mass (t) (ht:t∈B):t.card≤4 + 2 * (if t∈C then 1 else 0) +
      2 * (if t∈E then 1 else 0) + (if t∈L then 1 else 0):=by
    have h:=cov.2.1 t ht
    have:=h.le cap
    have:=sev t h
    have:=short t h
    split_ifs <;> grind
  have agg:=sum_le_sum mass
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have n:(B.biUnion id).card=35:=by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have total:(B.biUnion id).card≤∑ t∈B,t.card:=card_biUnion_le
  constructor
  · unfold d r
    omega
  intro a ha
  let D:=(B∩E).filter fun t=>Disjoint a t
  have hit (t) (tb:t∈B) (tc:t∈C∪E) (out:t∉insert a D):(t∩a).Nonempty:=by
    rcases mem_union.mp tc with c|e
    · exact meet a ha t (mem_inter.mpr ⟨tb,c⟩) (fun eq=>out (mem_insert.mpr (Or.inl eq.symm)))
    rw [← not_disjoint_iff_nonempty_inter,disjoint_comm]
    exact fun h=>out (mem_insert_of_mem (mem_filter.mpr ⟨mem_inter.mpr ⟨tb,e⟩,h⟩))
  have p:=Demand.overlap (mem_inter.mp ha).1 (mem_insert_self _ _) hit
  rw [inter_union_distrib_left,card_union_of_disjoint
    ((dis.mono_left inter_subset_right).mono_right inter_subset_right)] at p
  have le:(B∩insert a D).card≤gap (B∩E) a + 1:=
    (card_le_card inter_subset_right).trans (card_insert_le ..)
  unfold d r
  omega

theorem pay (sub:Z⊆A) (bound:∀ a∈C,(users A S a∩Z).card≤1) :
    (∑ x∈Z,∑ a∈S x∩C,gap E a)≤∑ a∈C,gap E a:=by
  have eq (x):(∑ a∈S x∩C,gap E a)=∑ a∈C,if a∈S x then gap E a else 0:=by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  rw [sum_congr rfl (fun x _=>eq x),sum_comm]
  refine sum_le_sum fun a ha=>?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  have inc:Z.filter (fun x=>a∈S x)⊆users A S a∩Z:=by
    intro x hx
    obtain ⟨xz,xt⟩:=mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card inc).trans (bound a ha))).trans (by rw [one_mul])

theorem charge
    (big:7≤2*((B∩C).card+(B∩E).card))
    (miss:∀ a∈B∩C,6≤(B∩C).card+(B∩E).card+gap (B∩E) a) :
    2*(B∩C).card+24≤6*((B∩C).card+(B∩E).card) + ∑ a∈B∩C,gap E a:=by
  have h (a) (ha:a∈B∩C):6≤(B∩C).card+(B∩E).card+gap E a:=
    (miss a ha).trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ inter_subset_right)) _)
  have p:=sum_le_sum h
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at p
  by_cases u:(B∩C).card + (B∩E).card=4
  · rw [u] at p; omega
  by_cases v:(B∩C).card + (B∩E).card=5
  · rw [v] at p; omega
  omega
end OMA.S_g_gasca_maeztu_7.LowFive
end

section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t:Finset Point} {S:Point→Finset (Finset Point)} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F L R Q:Finset (Finset Point)}

theorem normal {l:Finset Point} (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t)→D.card≤4→
      (D.biUnion id).card≤25)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (lo:5≤l.card) (sz:l.card≤6) :
    (users A S l).card≤7:=by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,n⟩:=short_caps gc cov hl (by omega) (Or.inl ⟨sz,many⟩)
  have v:=full.2
  have size:l.card=6:=by
    by_contra k
    have two:W.card=4∨W.card=5:=by omega
    rcases two with c|c
    · have z:=low W full.1 c.le
      rw [c] at v
      unfold tri at v
      omega
    · rw [c] at n
      unfold tri at n
      omega
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=3:=by omega
    have n:=sum_le_sum (s:=W.erase l) (g:=fun _=>7)
      (fun a ha=>(full.1 a (mem_erase.mp ha).2).le cap)
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,c] at n
    have u:(W.biUnion id).card≤∑ t∈W,t.card:=card_biUnion_le
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=4:=by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega

theorem geometry (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t)→D.card≤4→
      (D.biUnion id).card≤25)
    (flat:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (fam:∀ R∈G,DenseFamily A R)
    (sep:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core:∀ R∈G,Z⊆R.biUnion id)
    (sev:∀ t,IsLine A t→t.card=7→t∈L)
    (one:L.card≤1) (xz:x∈Z) (cov:IsCover A x B) :
    ∀ a∈B∩G.biUnion id,∀ b∈B∩G.biUnion id,a≠b→(b∩a).Nonempty:=by
  intro a ha b hb ab
  obtain ⟨R,hr,ar⟩:=mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩:=mem_biUnion.mp (mem_inter.mp hb).2
  by_cases same:R=Q
  · subst Q
    have d:=fam R hr
    have p:=H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (core R hr xz) cov
    have aa:=mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩
    have bb:=mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩
    have hi:1 < (B∩R).card:=one_lt_card.mpr ⟨a,aa,b,bb,ab⟩
    have two:=le_antisymm p.1 hi
    have eq:({a,b}:Finset (Finset Point))=B∩R:=eq_of_subset_of_card_le
      (insert_subset aa (singleton_subset_iff.mpr bb)) (by rw [two,card_pair ab])
    have big:=p.2 two
    rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
    have al:=(d.2.1 a ar).le cap
    have bl:=(d.2.1 b bq).le cap
    have u:=card_union_le a b
    exact False.elim (ab (card_le_one.mp one _ (sev _ (d.2.1 a ar) (by omega))
      _ (sev _ (d.2.1 b bq) (by omega))))
  obtain ⟨dis,off⟩:=sep R hr Q hq same
  have full:=poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
    cov (mem_inter.mp ha).1
  exact card_pos.mp (by rw [inter_comm,poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide)
end OMA.S_g_gasca_maeztu_7.LowFive
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem solo_on_partner (cx:IsCover A x B)
    (ac:a∈C) (ax:a∈B) (one:(B∩C).card=1)
    (bc:b∈C) (bl:IsLine A b) (sb:b.card=7) (ab:a≠b)
    (tx:t∈B) (d:Disjoint b t):x∈b:=by
  by_contra xb
  have miss:b∉B:=fun h=>ab (card_le_one.mp one.le a
    (mem_inter.mpr ⟨ax,ac⟩) b (mem_inter.mpr ⟨h,bc⟩))
  have bound:b⊆(B.erase t).biUnion fun l=>b∩l:=by
    intro p hp
    have z:p∈B.biUnion id:=by
      rw [cx.2.2]
      exact mem_erase.mpr ⟨fun e=>xb (e ▸ hp),bl.sub hp⟩
    obtain ⟨r,hr,pr⟩:=mem_biUnion.mp z
    have rt:r≠t:=by rintro rfl; exact disjoint_left.mp d hp pr
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rt,hr⟩,mem_inter.mpr ⟨hp,pr⟩⟩
  have lim:∀ r∈B.erase t,(b∩r).card≤1:=by
    intro r hr
    have h:=mem_of_mem_erase hr
    exact bl.overlap (cx.2.1 r h) (fun e=>miss (e ▸ h))
  have u:=((card_le_card bound).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,card_erase_of_mem tx,cx.1] at u
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem solo_swap (D:Finset (Finset Point)) (Z:Finset Point) (S:Point→Finset (Finset Point)) :
    (∑ x∈Z,(S x∩D).card)=∑ l∈D,(Z.filter fun x=>l∈S x).card:=by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _=>?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem w13_cover (gc:IsGC 7 A)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) :
    35≤((B∩C).biUnion id∪(B∩E).biUnion id).card +
      (7 - ((B∩C).card + (B∩E).card)) * 4:=by
  let K:=(B∩C)∪(B∩E)
  have kb:K⊆B:=union_subset inter_subset_left inter_subset_left
  have dj:Disjoint (B∩C) (B∩E):=
    disjoint_left.mpr fun t h k=>out t (mem_inter.mp k).2 (mem_inter.mp h).2
  have nk:K.card=(B∩C).card + (B∩E).card:=card_union_of_disjoint dj
  have row (l) (hl:l∈B \ K):(id l).card≤4:=by
    obtain ⟨lb,lk⟩:=mem_sdiff.mp hl
    exact short l (cx.2.1 l lb) (fun lc=>lk (mem_union_left _ (mem_inter.mpr ⟨lb,lc⟩)))
      (fun le=>lk (mem_union_right _ (mem_inter.mpr ⟨lb,le⟩)))
  have sub:B.biUnion id⊆((B∩C).biUnion id∪(B∩E).biUnion id)∪(B \ K).biUnion id:=by
    intro p hp
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
    by_cases lk:l∈K
    · apply mem_union_left
      rcases mem_union.mp lk with lc|le
      · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lc,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,le,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lk⟩,pl⟩)
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum row))))
  rw [cx.2.2,card_erase_of_mem xa,gc.1,sum_const,smul_eq_mul,card_sdiff_of_subset kb,cx.1,nk] at cost
  exact cost

theorem w13_pair (gc:IsGC 7 A) (cap:Capped A 7)
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B)
    (two:(B∩C).card=2) (only:(B∩E).card=1)
    (unit:∀ t∈B∩E,((B∩C).filter fun l=>Disjoint t l).card≤1) :
    ∃ a∈B∩C,∃ b∈B∩C,a.card=7∧b.card=7∧Disjoint a b:=by
  obtain ⟨a,b,_,ab⟩:=card_eq_two.mp two
  have ha:a∈B∩C:=by rw [ab]; simp
  have hb:b∈B∩C:=by rw [ab]; simp
  obtain ⟨t,et⟩:=card_eq_one.mp only
  have ht:t∈B∩E:=by rw [et]; exact mem_singleton_self _
  have pos:0 < ((a∪b)∩t).card:=by
    by_contra! zero
    have d:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero zero))
    have same:(B∩C).filter (fun l=>Disjoint t l)=B∩C:=by
      refine filter_eq_self.mpr ?_
      intro l hl
      rw [ab] at hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact (disjoint_union_left.mp d).1.symm
      exact (disjoint_union_left.mp d).2.symm
    have u:=unit t ht
    rw [same,two] at u
    omega
  have cost:=w13_cover gc out short xa cx
  rw [two,only,ab,et,biUnion_insert,singleton_biUnion,singleton_biUnion,id_eq,id_eq,id_eq] at cost
  have:=card_union_add_card_inter (a∪b) t
  have:=card_union_add_card_inter a b
  have:=sz t (mem_inter.mp ht).2
  have:=(cx.2.1 a (mem_inter.mp ha).1).le cap
  have:=(cx.2.1 b (mem_inter.mp hb).1).le cap
  exact ⟨a,ha,b,hb,by omega,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace BinaryGrowth
open Polynomial Module
variable {K:Type*} [Field K]

theorem six_seven_profile (V:ℕ→Space K) [∀ i,FiniteDimensional K (V i)]
    (bd:∀ i,∀ p∈V i,p.natDegree≤ i) (up:∀ i,Up (V i)≤V (i+1))
    (top:finrank K (V 7)=6) (many:7=∑ i∈Finset.range 7,finrank K (V i))
    (six:∃ p∈V 6,p.natDegree=6) :
    (∃ g:K[X],2≤g.natDegree∧∀ p∈V 6,g ∣ p)∨
    0 < ∑ i∈Finset.range 5,finrank K (V i):=by
  have step (i:ℕ) (h:0 < finrank K (V i)) :
      finrank K (V i) + 1≤finrank K (V (i+1)):=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩:=six
  have h0:=step 0
  have h1:=step 1
  have h2:=step 2
  have h3:=step 3
  have h4:=step 4
  have h5:=step 5
  have h6:=step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos:0 < finrank K (V 6):=by by_contra! hn; omega
  have last:=h6 pos
  by_cases hi:finrank K (V 6)=5
  · have small:finrank K (Up (V 6))≤finrank K (V 7):=Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩:=equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have:=(hg p hp).2; omega,fun q hq=>(hg q hq).1⟩
  by_cases five:0 < finrank K (V 5)∧finrank K (V 6)≤finrank K (V 5) + 1
  · have small:finrank K (Up (V 5))≤finrank K (V 6):=Submodule.finrank_mono (up 5)
    have eq:Up (V 5)=V 6:=Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have:=growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩:=equality (V 5) five.1 (bd 5) (by omega)
    have aux (q:K[X]) (hq:q∈V 6):g ∣ q∧q.natDegree≤g.natDegree + finrank K (V 5):=by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hq
      change g ∣ a + X*c∧(a + X*c).natDegree≤_
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1:=(hg a ha).2
      have d2:=(hg c hc).2
      have:=natDegree_add_le a (X*c)
      have hm:=natDegree_mul_le (p:=(X:K[X])) (q:=c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have:=(aux p hp).2; omega,fun q hq=>(aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical

theorem six_seven_quartic {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=6) (many:(users A S l).card=7) :
    ∃ F:Curve,F≠0∧F.totalDegree≤4∧
    ∀ p∈A \ (l∪users A S l),valAt p F=0:=by
  have non:(users A S l).Nonempty:=card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩:=users_growth h S cov hl non
  have s6:=sum 6
  rcases BinaryGrowth.six_seven_profile _ bd up (top.trans sz)
      (by rw [s6,six,many]) poly with ⟨g,dg,dv⟩ | p
  · obtain ⟨W,c,lW,co⟩:=fac g dv
    obtain ⟨E,_,_,size,_,u⟩:=excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz,many]; decide)
    have:E.card=3∨E.card=4:=by omega
    rcases this with e|e <;> rw [many,e] at u <;> contradiction
  · rw [sum 4] at p
    have:Nontrivial (I (A \ (l∪users A S l)) 4):=Module.finrank_pos_iff.mp p
    obtain ⟨v,nz⟩:=exists_ne (0:I (A \ (l∪users A S l)) 4)
    refine ⟨v.val.val,?_,deg_mem v.val,mem_I.mp v.property⟩
    exact fun e=>nz (Subtype.ext (Subtype.ext e))
end
end OMA.S_g_gasca_maeztu_7

section
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical

theorem distinct_dvd {A:Finset Point} {u:Finset Point→Equation} (hu:Eqs A u)
    {T:Finset (Finset Point)} (lines:∀ t∈T,IsLine A t)
    {F:Curve} (factors:∀ t∈T,form (u t) ∣ F):lp u T ∣ F:=by
  induction T using Finset.induction_on generalizing F with
  | empty=>simp [lp]
  | @insert a s ha ih=>
    have aLine:=lines a (mem_insert_self a s)
    obtain ⟨P,rfl⟩:=factors a (mem_insert_self a s)
    unfold lp
    rw [prod_insert ha]
    apply mul_dvd_mul_left
    refine ih (fun t ht=>lines t (mem_insert_of_mem ht)) ?_
    intro t ht
    have h:t∈insert a s:=mem_insert_of_mem ht
    exact ((form_prime (hu t (lines t h)).1).dvd_or_dvd (factors t h)).resolve_left
      fun d=>ha ((hu.same (lines t h) aLine d) ▸ ht)

theorem quartic_bound {A:Finset Point} {T:Finset (Finset Point)}
    (lines:∀ t∈T,IsLine A t)
    {R:Finset Point} (hits:∀ t∈T,5≤(t∩R).card)
    {F:Curve} (nz:F≠0) (deg:F.totalDegree≤4)
    (zero:∀ p∈R,valAt p F=0) :
    T.card≤4∧(T.card=4→R⊆A→R⊆T.biUnion id):=by
  obtain ⟨u,hu⟩:=eqs_exist A
  have factors (t) (ht:t∈T):form (u t) ∣ F:=by
    obtain ⟨good,e⟩:=hu t (lines t ht)
    apply line_dvd_zeros good deg (hits t ht)
    · intro p hp
      have hp':=(mem_inter.mp hp).1
      rw [e] at hp'
      exact (mem_filter.mp hp').2
    · exact fun p hp=>zero p (mem_inter.mp hp).2
  obtain ⟨P,e⟩:=distinct_dvd hu lines factors
  rw [e] at deg nz
  have n1:lp u T≠0:=left_ne_zero_of_mul nz
  have n2:P≠0:=right_ne_zero_of_mul nz
  rw [totalDegree_mul_of_isDomain n1 n2,lp,
    partner_product (fun t ht=>(hu t (lines t ht)).1)] at deg
  refine ⟨by omega,?_⟩
  intro four sub p hp
  apply (hu.zero lines (sub hp)).mp
  have z:=zero p hp
  rw [e,map_mul] at z
  apply (mul_eq_zero.mp z).resolve_right
  intro bad
  have c:=(totalDegree_eq_zero_iff_eq_C (p:=P)).mp (by omega)
  rw [c] at bad
  simp only [valAt,aeval_C] at bad
  change coeff 0 P=0 at bad
  exact n2 (c.trans (by rw [bad,map_zero]))

theorem six_seven_bound {A:Finset Point} (h:IsGC 7 A)
    {S:Point→Finset (Finset Point)} (cov:∀ y∈A,IsCover A y (S y))
    {l:Finset Point} (hl:IsLine A l) (sz:l.card=6) (many:(users A S l).card=7)
    {T:Finset (Finset Point)} (lines:∀ t∈T,IsLine A t∧t.card=7)
    (rare:∀ t∈T,(t∩users A S l).card≤1) :
    T.card≤4∧(T.card=4→A \ (l∪users A S l)⊆T.biUnion id):=by
  obtain ⟨F,nz,dF,zero⟩:=six_seven_quartic h cov hl sz many
  suffices hits:∀ t∈T,5≤(t∩(A \ (l∪users A S l))).card by
    obtain ⟨a,b⟩:=quartic_bound (fun t ht=>(lines t ht).1) hits nz dF zero
    exact ⟨a,fun k=>b k sdiff_subset⟩
  intro t ht
  obtain ⟨tLine,ts⟩:=lines t ht
  have cross:=tLine.overlap hl (by intro e; rw [e,sz] at ts; contradiction)
  have sub:t⊆(t∩(A \ (l∪users A S l)))∪(t∩l∪t∩users A S l):=by
    intro p hp
    simp only [mem_union,mem_inter,mem_sdiff,hp,tLine.sub hp,true_and]
    tauto
  have total:=(card_le_card sub).trans (card_union_le _ _)
  have parts:=card_union_le (t∩l) (t∩users A S l)
  have:=rare t ht
  omega
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem w13_six_cap {l:Finset Point} (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t)→D.card≤4→
      (D.biUnion id).card≤25)
    (cov:∀ x∈A,IsCover A x (S x)) (hl:IsLine A l) (sz:l.card=6) :
    (users A S l).card≤7:=by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩:=short_caps gc cov hl (by omega) (Or.inl ⟨sz.le,many⟩)
  have v:=full.2
  rcases sizes with w | ⟨w,_⟩
  · have c:W.card=3:=by omega
    have n:=sum_le_sum (s:=W.erase l) (g:=fun _=>7)
      (fun a ha=>(full.1 a (mem_erase.mp ha).2).le cap)
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,c] at n
    have u:(W.biUnion id).card≤∑ t∈W,t.card:=card_biUnion_le
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c:W.card=4:=by omega
    have n:=low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega

theorem w13_six_core (gc:IsGC 7 A) (cap:Capped A 7)
    (low:∀ D:Finset (Finset Point),(∀ t∈D,IsLine A t)→D.card≤4→
      (D.biUnion id).card≤25)
    (cov:∀ x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (cl:∀ l∈C,IsLine A l) (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (hl:IsLine A t) (sz:t.card=6) :
    (Z.filter fun x=>t∈S x).card≤7∧
    (5≤(C.filter fun l=>l.card=7).card→(Z.filter fun x=>t∈S x).card≤6):=by
  have hi:=w13_six_cap gc cap low cov hl sz
  have sub:Z.filter (fun x=>t∈S x)⊆users A S t:=by
    intro x hx
    obtain ⟨xz,tx⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨zx xz,tx⟩
  have le:=card_le_card sub
  refine ⟨le.trans hi,?_⟩
  intro many
  by_contra! big
  have eq:=eq_of_subset_of_card_le sub (by omega)
  have uz:users A S t⊆Z:=by rw [← eq]; exact filter_subset ..
  have h:=six_seven_bound gc cov hl sz (by omega) (T:=C.filter fun l=>l.card=7)
    (fun l h=>⟨cl l (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    (fun l h=>(card_le_card (inter_subset_inter Subset.rfl uz)).trans
      (rare l (mem_filter.mp h).1 (mem_filter.mp h).2))
  exact Nat.not_le_of_lt many h.1
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}

theorem w13_anchor {k:ℕ} (hl:∀ l∈B,(l \ a).card≤k) :
    (B.biUnion id \ a).card≤B.card * k:=by
  have sub:B.biUnion id \ a⊆B.biUnion fun l=>l \ a:=by
    intro p hp
    obtain ⟨pu,pa⟩:=mem_sdiff.mp hp
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp pu
    exact mem_biUnion.mpr ⟨l,lb,mem_sdiff.mpr ⟨pl,pa⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ k hl)

theorem w13_six_union (cap:∀ l∈B,l.card≤7)
    (active:∀ l∈B,l.card=7→∀ a∈B,a.card≠7→¬ Disjoint l a)
    (ns:∃ a∈B,a.card≠7):(B.biUnion id).card≤B.card * 6:=by
  obtain ⟨a,ab,sa⟩:=ns
  have row (l) (hl:l∈B.erase a):(l \ a).card≤6:=by
    have lb:=mem_of_mem_erase hl
    have h:=card_sdiff_add_card_inter l a
    have:=cap l lb
    by_cases sl:l.card=7
    · have:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (active l lb sl a ab sa))
      omega
    omega
  have v:(B.biUnion id \ a)⊆((B.erase a).biUnion id \ a):=by
    intro p hp
    obtain ⟨pu,pa⟩:=mem_sdiff.mp hp
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp pu
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e=>pa (e ▸ pl),lb⟩,pl⟩,pa⟩
  have lo:=(card_le_card v).trans (w13_anchor row)
  rw [card_erase_of_mem ab] at lo
  have:=cap a ab
  have:=card_sdiff_add_card_inter (B.biUnion id) a
  have:=card_le_card (show B.biUnion id∩a⊆a from inter_subset_right)
  have:=card_pos.mpr ⟨a,ab⟩
  omega

theorem w13_holes (sz:∀ t∈F,t.card=6) (ab:a∈B) :
    (B.biUnion id∪F.biUnion id).card≤
    (B.biUnion id).card + F.card * 5 + holes F a:=by
  have sub:a⊆B.biUnion id:=fun _ h=>mem_biUnion.mpr ⟨a,ab,h⟩
  have v:=(card_le_card (sdiff_subset_sdiff (Subset.refl (F.biUnion id)) sub)).trans
    (holes_ub sz (Subset.refl F) a)
  have h:=card_sdiff_add_card_inter (F.biUnion id) (B.biUnion id)
  rw [inter_comm] at h
  have:=card_union_add_card_inter (B.biUnion id) (F.biUnion id)
  omega

theorem w13_single {k:ℕ} (sz:∀ t∈F,t.card=6) (only:F.card=1)
    (cap:∀ l∈B,l.card≤k+1)
    (meet:∀ l∈B,∀ t∈F,¬ Disjoint l t) :
    (B.biUnion id∪F.biUnion id).card≤6 + B.card * k:=by
  obtain ⟨t,e⟩:=card_eq_one.mp only
  have tf:t∈F:=by rw [e]; exact mem_singleton_self _
  have row (l) (lb:l∈B):(l \ t).card≤k:=by
    have:=cap l lb
    have:=card_sdiff_add_card_inter l t
    have:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (meet l lb t tf))
    omega
  rw [e,singleton_biUnion,id_eq]
  have:=w13_anchor row
  have:=card_sdiff_add_card_inter (B.biUnion id) t
  have:=card_union_add_card_inter (B.biUnion id) t
  have:=sz t tf
  omega
noncomputable def W13Pen (B F:Finset (Finset Point)):Finset (Finset Point):=
  F.filter fun t=>(B.card=1∨B.card=2∧F.card=1)∧
    ∃ l∈B,l.card=7∧Disjoint l t
set_option maxHeartbeats 1500000 in

theorem w13_packet (sz:∀ t∈F,t.card=6) (nf:F.card≤4)
    (nu:(F.biUnion id).card≤21)
    (cap:∀ l∈B,l.card≤7)
    (active:∀ l∈B,l.card=7→∀ a∈B,a.card≠7→¬ Disjoint l a)
    (cost:35≤(B.biUnion id∪F.biUnion id).card + (7 - (B.card + F.card))*4) :
    24≤6*B.card + 2*(B.filter fun l=>l.card=7).card + 4*F.card +
      3*(∑ l∈B.filter (fun l=>l.card≠7),holes F l) + 4*(W13Pen B F).card:=by
  let N:=B.filter fun l=>l.card≠7
  let V:=B.filter fun l=>l.card=7
  have split:V.card + N.card=B.card:=card_filter_add_card_filter_not (s:=B) (fun l=>l.card=7)
  change 24≤6*B.card + 2*V.card + 4*F.card + 3*(∑ l∈N,holes F l) + 4*(W13Pen B F).card
  by_cases many:4≤B.card
  · omega
  have big:(B.biUnion id).card≤B.card * 7:=card_biUnion_le_card_mul _ _ _ (fun l hl=>cap l hl)
  have fl:(F.biUnion id).card≤F.card * 6:=card_biUnion_le_card_mul _ _ _ (fun t ht=>(sz t ht).le)
  have both:=card_union_le (B.biUnion id) (F.biUnion id)
  by_cases existsN:N.Nonempty
  · obtain ⟨a,ha⟩:=existsN
    obtain ⟨ab,sa⟩:=mem_filter.mp ha
    have slim:=w13_six_union cap active ⟨a,ab,sa⟩
    have h:=w13_holes sz ab
    have hp:holes F a≤∑ l∈N,holes F l:=single_le_sum (fun _ _=>Nat.zero_le _) ha
    have hn:holes F a≤F.card:=card_le_card (filter_subset ..)
    have:=card_pos.mpr ⟨a,ha⟩
    by_cases few:B.card≤1
    · omega
    by_cases two:B.card=2
    · by_cases ext:F.card≤2
      · have lower (l) (hl:l∈N):1≤holes F l:=by
          have:=w13_holes sz (mem_filter.mp hl).1
          omega
        have count:=sum_le_sum lower
        rw [sum_const,smul_eq_mul,mul_one] at count
        omega
      omega
    by_contra! bad
    have all:∀ l∈B,l.card≠7:=by
      intro l hl sl
      have pos:0 < V.card:=card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,sl⟩⟩
      omega
    have meet (l) (hl:l∈B) (t) (ht:t∈F):¬ Disjoint l t:=by
      intro d
      have pos:0 < holes F l:=card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,d⟩⟩
      have v:holes F l≤∑ j∈N,holes F j:=
        single_le_sum (fun _ _=>Nat.zero_le _) (mem_filter.mpr ⟨hl,all l hl⟩)
      omega
    have v:=w13_single (k:=5) sz (by omega) (fun l hl=>by
      have:=cap l hl; have:=all l hl; omega) meet
    omega
  have no:N.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp existsN)
  have all (l) (hl:l∈B):l.card=7:=by
    by_contra n
    exact existsN ⟨l,mem_filter.mpr ⟨hl,n⟩⟩
  by_cases one:B.card=1
  · obtain ⟨a,ab⟩:=card_pos.mp (show 0 < B.card by omega)
    have h:=w13_holes sz ab
    have sub:F.filter (fun t=>Disjoint a t)⊆W13Pen B F:=by
      intro t ht
      obtain ⟨tf,d⟩:=mem_filter.mp ht
      exact mem_filter.mpr ⟨tf,Or.inl one,a,ab,all a ab,d⟩
    have hh:holes F a≤(W13Pen B F).card:=card_le_card sub
    omega
  by_contra! bad
  have meet (l) (hl:l∈B) (t) (ht:t∈F):¬ Disjoint l t:=by
    intro d
    have pos:0 < (W13Pen B F).card:=
      card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,Or.inr ⟨by omega,by omega⟩,l,hl,all l hl,d⟩⟩
    omega
  have:=w13_single (k:=6) sz (by omega) cap meet
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}
variable {G:Finset (Finset (Finset Point))}
set_option maxHeartbeats 1200000 in

theorem w13_active (gc:IsGC 7 A) (cap:Capped A 7)
    (flat:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine A t)→W.card≤4→
      (W.biUnion id).card≤25)
    (cov:∀ x∈A,IsCover A x (S x)) (zx:Z⊆A)
    (g:G.card=4)
    (fam:∀ R∈G,(∀ l∈R,IsLine A l)∧R.card=5∧(R.biUnion id).card=30)
    (sep:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q)
    (apart:∀ R∈G,∀ Q∈G,R≠Q→Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force:∀ R∈G,∀ y∈A \ R.biUnion id,R⊆S y)
    (core:∀ R∈G,Z⊆R.biUnion id)
    (small:∀ R∈G,∀ t,IsLine A t→(t∩(A \ R.biUnion id)).card≤3)
    (per:∀ R∈G,(∑ l∈R,l.card)≤31) (xz:x∈Z) :
    ∀ l∈S x∩G.biUnion id,l.card=7→
      ∀ a∈S x∩G.biUnion id,a.card≠7→¬ Disjoint l a:=by
  intro l hl sl a ha sa dis
  obtain ⟨lx,lc⟩:=mem_inter.mp hl
  obtain ⟨ax,ac⟩:=mem_inter.mp ha
  obtain ⟨R,rg,lr⟩:=mem_biUnion.mp lc
  obtain ⟨Q,qg,aq⟩:=mem_biUnion.mp ac
  obtain ⟨lines,nr,ur⟩:=fam R rg
  have rs:R.biUnion id⊆A:=biUnion_subset.mpr fun t tr=>(lines t tr).sub
  have xa:=zx xz
  have cx:=cov x xa
  by_cases eq:Q=R
  · subst Q
    have thin:=OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction nr ur (core R rg xz)
      cx.1 cx.2.2 (fun t tr=>(lines t tr).le cap)
      (fun W wd=>low W (fun t tw=>lines t (wd tw)))
      (fun u hu v hv w hw=>flat u v w (lines u hu) (lines v hv) (lines w hw))
      (fun t tr u ux=>(lines t tr).overlap (cx.2.1 u ux)) rs
    have ne:l≠a:=fun e=>sa (e ▸ sl)
    have eq':({l,a}:Finset (Finset Point))=S x∩R:=
      eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨lx,lr⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨ax,aq⟩))) (thin.1.trans (by simp [ne]))
    have u:=thin.2 (by rw [← eq']; simp [ne])
    rw [← eq',biUnion_insert,singleton_biUnion,id_eq,id_eq] at u
    have:=(lines a aq).le cap
    have:=card_union_le l a
    omega
  have miss:(A \ R.biUnion id).card=6:=by rw [card_sdiff_of_subset rs,gc.1,ur]
  have p:=pencil_disjoint gc cap cov low flat lines nr miss (force R rg) (per R rg) lr sl
    g rg fam (fun D dg dr=>sep R rg D dg dr.symm) force
    (fun D dg=>small D dg l (lines l lr)) qg eq (apart R rg Q qg (Ne.symm eq)) aq dis.symm
  have xu:x∈users A S l:=mem_filter.mpr ⟨xa,lx⟩
  rw [p.2] at xu
  rcases mem_union.mp xu with m|m
  · exact (mem_sdiff.mp m).2 (core R rg xz)
  exact (mem_sdiff.mp (mem_sdiff.mp m).1).2 (core Q qg xz)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem double_shared_three (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (fx:F⊆B) (fy:F⊆D) (nf:F.card=3)
    (ub:(F.biUnion id).card≤17)
    (shortx:∀ l∈B∩D,l∉F→l.card≤4):x=y:=by
  by_contra xy
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  let J:=B∩D
  have fj:F⊆J:=subset_inter fx fy
  have ge:3≤J.card:=by rw [← nf]; exact card_le_card fj
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨Ne.symm xy,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  have bound (l) (hl:l∈J \ F) :
      l.card≤4:=by
    obtain ⟨lj,lf⟩:=mem_sdiff.mp hl
    exact shortx l lj lf
  have sub:J.biUnion id⊆F.biUnion id∪(J \ F).biUnion id:=by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mem_biUnion.mp hp
    by_cases h:p∈F.biUnion id
    · exact mem_union_left _ h
    have lf:l∉F:=fun v=>h (mem_biUnion.mpr ⟨l,v,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lj,lf⟩,pl⟩)
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum bound))))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset fj,nf] at cost
  have cost':(J.biUnion id).card≤17 + (J.card - 3)*4:=by omega
  clear cost
  change 34≤(J.biUnion id).card + (7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m cost' ge hi
  interval_cases k <;> norm_num at m cost' <;> omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem exterior_count (gc:IsGC 7 A)
    (ne:E.card=4)
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C)
    (sa:a.card=7) (ax:a∈B) (one:(B∩C).card=1) :
    4≤(B∩E).card + holes (B∩E) a∧
    (holes (B∩E) a=1→¬ E⊆B→
      (B∩E).card=3∧((B∩E).biUnion id \ a).card=16):=by
  let F:=B∩E
  have cost:=solo_cost gc out short xa cx ac ax one
  change 35≤((insert a F).biUnion id).card + (6-F.card)*4 at cost
  rw [biUnion_insert,id_eq,union_comm] at cost
  have upper:=holes_ub (E:=F) (fun t ht=>sz t (mem_inter.mp ht).2) (Subset.refl _) a
  have c:=card_union_add_card_inter (F.biUnion id) a
  have s:=card_sdiff_add_card_inter (F.biUnion id) a
  have u:F.card≤4:=(card_le_card inter_subset_right).trans ne.le
  change 4≤F.card + holes F a∧
    (holes F a=1→¬ E⊆B→F.card=3∧(F.biUnion id \ a).card=16)
  refine ⟨by omega,?_⟩
  intro gap part
  have h:F.card < E.card:=
    card_lt_card ⟨inter_subset_right,fun v=>part (v.trans inter_subset_left)⟩
  omega

theorem single_partial (gc:IsGC 7 A)
    (ne:E.card=4)
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C)
    (sa:a.card=7) (ax:a∈B) (one:(B∩C).card=1)
    (ga:holes E a=1) (part:¬ E⊆B) :
    ∃ t∈E,¬ Disjoint a t∧B∩E=E.erase t∧((E.erase t).biUnion id \ a).card=16:=by
  have low:=exterior_count gc ne sz out short xa cx ac sa ax one
  have sub:holes (B∩E) a≤holes E a:=card_le_card (filter_subset_filter _ inter_subset_right)
  have lt:(B∩E).card < E.card:=
    card_lt_card ⟨inter_subset_right,fun h=>part (h.trans inter_subset_left)⟩
  have eq:holes (B∩E) a=1:=by omega
  obtain ⟨nf,off⟩:=low.2 eq part
  obtain ⟨t,te,tb⟩:=not_subset.mp part
  have e:B∩E=E.erase t:=by
    refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem te,ne,nf])
    intro r hr
    exact mem_erase.mpr ⟨fun h=>tb (h ▸ (mem_inter.mp hr).1),(mem_inter.mp hr).2⟩
  refine ⟨t,te,?_,e,e ▸ off⟩
  intro d
  obtain ⟨s,hs⟩:=card_pos.mp (show 0 < ((B∩E).filter fun s=>Disjoint a s).card from eq.ge)
  obtain ⟨m,ds⟩:=mem_filter.mp hs
  have st:=card_le_one.mp (show (E.filter fun u=>Disjoint a u).card≤1 from ga.le) s
    (mem_filter.mpr ⟨(mem_inter.mp m).2,ds⟩) t (mem_filter.mpr ⟨te,d⟩)
  exact tb (st ▸ (mem_inter.mp m).1)

theorem single_coincide (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (ga:holes E a=1)
    (te:t∈E) (re:r∈E) (ta:¬ Disjoint a t) (ra:¬ Disjoint a r)
    (ft:((E.erase t).biUnion id \ a).card=16)
    (fr:((E.erase r).biUnion id \ a).card=16):t=r:=by
  by_contra n
  let F:=E.erase t
  let G:=E.erase r
  let U:=E.biUnion id
  have ntr:t≠r:=n
  have two:(F∩G).card=2:=by
    have eq:F∩G=F.erase r:=by
      ext p
      simp only [F,G,mem_inter,mem_erase]
      tauto
    rw [eq,card_erase_of_mem (show r∈F from mem_erase.mpr ⟨ntr.symm,re⟩)]
    unfold F
    rw [card_erase_of_mem te,ne]
  have both:=holes_ub sz (show F∩G⊆E from inter_subset_left.trans (erase_subset ..)) a
  have cross:(F.biUnion id \ a)∩(G.biUnion id \ a)⊆
      ((F∩G).biUnion id \ a)∪((t∩r) \ a):=by
    intro p hp
    obtain ⟨lf,lg⟩:=mem_inter.mp hp
    obtain ⟨pf,pa⟩:=mem_sdiff.mp lf
    obtain ⟨l,le,pl⟩:=mem_biUnion.mp pf
    obtain ⟨m,me,pm⟩:=mem_biUnion.mp (mem_sdiff.mp lg).1
    by_cases lr:l=r
    · by_cases mt:m=t
      · subst r; subst t
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨pm,pl⟩,pa⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨m,
        mem_inter.mpr ⟨mem_erase.mpr ⟨mt,mem_of_mem_erase me⟩,me⟩,pm⟩,pa⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,
      mem_inter.mpr ⟨le,mem_erase.mpr ⟨lr,mem_of_mem_erase le⟩⟩,pl⟩,pa⟩)
  have sub (s):(E.erase s).biUnion id \ a⊆U \ a:=by
    intro p hp
    obtain ⟨h,pa⟩:=mem_sdiff.mp hp
    obtain ⟨l,m,pl⟩:=mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,mem_of_mem_erase m,pl⟩,pa⟩
  have u:=card_le_card (union_subset (sub t) (sub r))
  have v:=(card_le_card cross).trans (card_union_le ..)
  have add:=card_union_add_card_inter (F.biUnion id \ a) (G.biUnion id \ a)
  change (F.biUnion id \ a∪(G.biUnion id \ a)).card≤(U \ a).card at u
  change (F.biUnion id \ a).card=16 at ft
  change (G.biUnion id \ a).card=16 at fr
  have ov:=(el t te).overlap (el r re) ntr
  have k:((t∩r) \ a).card≤(t∩r).card:=card_le_card sdiff_subset
  have diff:=card_sdiff_add_card_inter U a
  change U.card≤21 at nu
  obtain ⟨x,xa,xt⟩:=not_disjoint_iff.mp ta
  obtain ⟨y,ya,yr⟩:=not_disjoint_iff.mp ra
  have xa':x∈U∩a:=mem_inter.mpr ⟨mem_biUnion.mpr ⟨t,te,xt⟩,xa⟩
  have ya':y∈U∩a:=mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,re,yr⟩,ya⟩
  have xy:=card_le_one.mp (show (U∩a).card≤1 by omega) x xa' y ya'
  subst y
  have pos:0 < ((t∩r)∩a).card:=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xt,yr⟩,xa⟩⟩
  have:=card_sdiff_add_card_inter (t∩r) a
  have:=card_pos.mpr (show (U∩a).Nonempty from ⟨x,xa'⟩)
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem single_user_bound (gc:IsGC 7 A) (_cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (ac:a∈C) (sa:a.card=7) (gap:holes E a=1)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>a∈S x∧(S x∩C).card=1).card≤1:=by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xz,ax,one⟩:=mem_filter.mp hx
  obtain ⟨yz,ay,two⟩:=mem_filter.mp hy
  have cx:=cov x xz
  have cy:=cov y yz
  obtain ⟨t,te,ta,fx,fy⟩:∃ t∈E,¬ Disjoint a t∧E.erase t⊆S x∧E.erase t⊆S y:=by
    by_cases ex:E⊆S x
    · by_cases ey:E⊆S y
      · have h:=card_filter_add_card_filter_not (s:=E) (fun t=>Disjoint a t)
        unfold holes at gap
        obtain ⟨t,m⟩:=card_pos.mp (show 0 < (E.filter fun t=>¬ Disjoint a t).card by omega)
        exact ⟨t,(mem_filter.mp m).1,(mem_filter.mp m).2,(erase_subset ..).trans ex,(erase_subset ..).trans ey⟩
      obtain ⟨t,te,ta,eq,_⟩:=single_partial gc ne sz out short (zx yz) cy ac sa ay two gap ey
      exact ⟨t,te,ta,(erase_subset ..).trans ex,by rw [← eq]; exact inter_subset_left⟩
    obtain ⟨t,te,ta,eq,ft⟩:=single_partial gc ne sz out short (zx xz) cx ac sa ax one gap ex
    refine ⟨t,te,ta,by rw [← eq]; exact inter_subset_left,?_⟩
    by_cases ey:E⊆S y
    · exact (erase_subset ..).trans ey
    obtain ⟨r,re,ra,eq',fr⟩:=single_partial gc ne sz out short (zx yz) cy ac sa ay two gap ey
    rw [single_coincide ne nu el sz gap te re ta ra ft fr,← eq']
    exact inter_subset_left
  let F:=E.erase t
  let K:=insert a F
  have nf:F.card=3:=by unfold F; rw [card_erase_of_mem te,ne]
  have nk:K.card=4:=by
    have na:a∉F:=fun m=>out a (mem_of_mem_erase m) ac
    unfold K
    rw [card_insert_of_notMem na,nf]
  have ub:(K.biUnion id).card≤23:=by
    unfold K
    rw [biUnion_insert,id_eq,union_comm]
    have k:=holes_ub sz (show F⊆E from erase_subset ..) a
    have:=card_union_add_card_inter (F.biUnion id) a
    have:=card_sdiff_add_card_inter (F.biUnion id) a
    omega
  refine four_unique (M:={t}) gc (zx xz) (zx yz) cx cy (insert_subset ax fx)
    (insert_subset ay fy) nk ub (Or.inr ((card_le_card inter_subset_right).trans (card_singleton t).le)) ?_
  intro l lb lk
  by_cases lt:l=t
  · subst l
    rw [if_pos (mem_singleton_self _)]
    have sub:t \ K.biUnion id⊆t \ a:=
      sdiff_subset_sdiff (Subset.refl _) (fun p hp=>mem_biUnion.mpr ⟨a,mem_insert_self ..,hp⟩)
    have h:=card_sdiff_add_card_inter t a
    obtain ⟨p,pa,pt⟩:=not_disjoint_iff.mp ta
    have:=card_pos.mpr (show (t∩a).Nonempty from ⟨p,mem_inter.mpr ⟨pt,pa⟩⟩)
    have:=sz t te
    exact (card_le_card sub).trans (by omega)
  have v:l∉insert a (S x∩E):=by
    intro m
    rcases mem_insert.mp m with h|h
    · exact lk (mem_insert.mpr (Or.inl h))
    exact lk (mem_insert_of_mem (mem_erase.mpr ⟨lt,(mem_inter.mp h).2⟩))
  exact (card_le_card sdiff_subset).trans ((solo_short short cx ac ax one l lb v).trans
    (Nat.le_add_right _ _))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem w13_pair_sparse {X Z:Finset Point} {G:Finset (Finset (Finset Point))}
    {S:Point→Finset (Finset Point)}
    (gc:IsGC 7 X) (cc:Capped X 7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (cov:∀ x∈X,IsCover X x (S x)) (zx:Z⊆X)
    (fam:∀ R∈G,DenseFamily X R)
    (priv:∀ R∈G,∀ t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (apart:∀ R∈G,∀ Q∈G,R≠Q→Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (force:∀ R∈G,∀ y∈X \ R.biUnion id,R⊆S y)
    (core:∀ R∈G,Z⊆R.biUnion id)
    (small:∀ R∈G,∀ t,IsLine X t→(t∩(X \ R.biUnion id)).card≤3)
    (rare:∀ l∈G.biUnion id,l.card=7→(l∩Z).card≤1)
    (a) (ac:a∈G.biUnion id) (sa:a.card=7)
    (b) (bc:b∈G.biUnion id) (sb:b.card=7) (dis:Disjoint a b) :
    (Z.filter fun x=>a∈S x).card≤2:=by
  by_contra! hi
  obtain ⟨D,dg,ad⟩:=mem_biUnion.mp ac
  obtain ⟨Q,qg,bq⟩:=mem_biUnion.mp bc
  let M:=fun R:Finset (Finset Point)=>X \ R.biUnion id
  have ms (R) (rg:R∈G):(M R).card=6:=by
    unfold M
    rw [card_sdiff_of_subset (fam R rg).sub,gc.1,(fam R rg).2.2]
  have al:=(fam D dg).2.1 a ad
  by_cases same:Q=D
  · subst Q
    have lines:=(fam D dg).2.1
    have r:=FourGrid.seven_pair zx (core D dg) (fun l hl=>(lines l hl).sub)
      (fun l hl sl=>by rw [inter_comm]; exact rare l (mem_biUnion.mpr ⟨D,dg,hl⟩) sl)
      (fun x hx=>And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2)
      (fun x hx l hl u hu=>(lines l hl).overlap ((cov x (zx hx)).2.1 u hu))
      (fun _=>poly_pair_unique gc cc cov flat lines (fam D dg).1 (priv D dg) (ms D dg) (force D dg))
      ad bq sa sb dis
    exact Nat.not_le_of_lt hi r.2.2
  let V:=Z.filter fun x=>a∈S x
  have vd (R) (rg:R∈G):Disjoint (M R) V:=disjoint_left.mpr
    fun _ hm hv=>(mem_sdiff.mp hm).2 (core R rg (mem_filter.mp hv).1)
  have inc:(M D∪(M Q \ a))∪V⊆users X S a:=by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact fun _ h=>mem_filter.mpr ⟨(mem_sdiff.mp h).1,force D dg _ h ad⟩
    · intro x hx
      obtain ⟨m,n⟩:=mem_sdiff.mp hx
      exact ext_share_except al sa cov dis (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp m).1,force Q qg x m bq⟩,n⟩)
    · exact fun _ h=>mem_filter.mpr ⟨zx (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have cost:=(card_le_card inc).trans (grid_seven gc cc flat cov al sa)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨vd D dg,(vd Q qg).mono_left sdiff_subset⟩),
    card_union_of_disjoint ((apart D dg Q qg (Ne.symm same)).mono_right sdiff_subset),ms D dg] at cost
  have h:=card_sdiff_add_card_inter (M Q) a
  rw [inter_comm,ms Q qg] at h
  have z:(a∩M Q).card≤3:=small Q qg a al
  change 3≤V.card at hi
  change 6 + (M Q \ a).card + V.card≤11 at cost
  have n:=ms Q qg
  have eq:(M Q \ a).card + (a∩M Q).card=6:=by rw [inter_comm]; exact (card_sdiff_add_card_inter ..).trans n
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem add_exterior (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (sub:F⊆E) (te:t∈E) (tf:t∉F) :
    (F.biUnion id).card + 6≤((insert t F).biUnion id).card + F.card:=by
  rw [biUnion_insert,id_eq]
  have:=Residual.row_bound (el t te) (R:=F) (fun r hr=>el r (sub hr)) tf
  have:=card_union_add_card_inter t (F.biUnion id)
  have:=sz t te
  omega

theorem three_exterior (ne:E.card=4)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (sub:F⊆E) (nf:F.card=3) :
    (F.biUnion id).card + 3≤(E.biUnion id).card:=by
  obtain ⟨t,te,tf⟩:=not_subset.mp (show ¬ E⊆F from fun s=>by have:=card_le_card s; omega)
  have eq:insert t F=E:=eq_of_subset_of_card_le (insert_subset te sub)
    (by rw [card_insert_of_notMem tf,nf,ne])
  have h:=add_exterior el sz sub te tf
  rw [eq] at h
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem solo_forced_seven (cx:IsCover A x B)
    (bl:IsLine A b) (sb:b.card=7)
    (fb:F⊆B) (nf:2≤F.card)
    (miss:∀ t∈F,Disjoint b t):b∈B:=by
  by_contra nb
  have sub:b⊆insert x (b∩(B \ F).biUnion id):=by
    intro p pb
    by_cases px:p=x
    · exact mem_insert.mpr (Or.inl px)
    have h:p∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨px,bl.sub pb⟩
    obtain ⟨l,lb,pl⟩:=mem_biUnion.mp h
    exact mem_insert_of_mem (mem_inter.mpr ⟨pb,mem_biUnion.mpr ⟨l,
      mem_sdiff.mpr ⟨lb,fun lf=>disjoint_left.mp (miss l lf) pb pl⟩,pl⟩⟩)
  have hi:=(card_le_card sub).trans (card_insert_le ..)
  have bound:=Residual.row_bound bl (R:=B \ F)
    (fun l hl=>cx.2.1 l (mem_sdiff.mp hl).1) (fun h=>nb (mem_sdiff.mp h).1)
  rw [card_sdiff_of_subset fb,cx.1] at bound
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem strict_four (ne:E.card=4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (cov:∀ x∈Z,IsCover A x (S x))
    (info:∀ t∈E,∀ a∈C,a.card=7→Disjoint a t→
      (Z.filter fun x=>t∈S x).card≤4∧
      (4≤(Z.filter fun x=>t∈S x).card→∃ x∈Z,t∈S x∧x∈a))
    (ac:a∈C) (sa:a.card=7) (many:2≤holes E a)
    (N:ℕ) (hi:4≤N) (maxu:∀ t∈E,(Z.filter fun x=>t∈S x).card≤N) :
    let M:=E.filter fun t=>∃ a∈C,a.card=7∧Disjoint a t
    (∑ x∈Z,(S x∩E).card) + (N-4)*M.card < 4*N:=by
  intro M
  let f:=fun t:Finset Point=>(Z.filter fun x=>t∈S x).card
  have row (t) (te:t∈E):f t + (N-4)*(if t∈M then 1 else 0)≤N:=by
    split_ifs with h
    · obtain ⟨_,a,ac,sa,d⟩:=mem_filter.mp h
      have u:f t≤4:=(info t te a ac sa d).1
      omega
    simpa [f] using maxu t te
  let F:=E.filter fun t=>Disjoint a t
  have fe:F⊆E:=filter_subset ..
  have gap (r) (hr:r∈F):Disjoint a r:=(mem_filter.mp hr).2
  have tiny:∃ t∈F,f t < 4:=by
    by_contra! bad
    change 2≤F.card at many
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < (F).card by omega)
    obtain ⟨p,pz,tp,pa⟩:=(info t (fe ht) a ac sa (gap t ht)).2 (bad t ht)
    have fs:F⊆S p:=by
      intro r hr
      obtain ⟨y,yz,ry,ya⟩:=(info r (fe hr) a ac sa (gap r hr)).2 (bad r hr)
      have eq:=card_le_one.mp (rare a ac sa) y (mem_inter.mpr ⟨ya,yz⟩) p (mem_inter.mpr ⟨pa,pz⟩)
      exact eq ▸ ry
    have ax:=solo_forced_seven (cov p pz) (cl a ac) sa fs many gap
    have h:p∈(S p).biUnion id:=mem_biUnion.mpr ⟨a,ax,pa⟩
    rw [(cov p pz).2.2] at h
    exact notMem_erase _ _ h
  obtain ⟨t,ht,low⟩:=tiny
  have mt:t∈M:=mem_filter.mpr ⟨(fe ht),a,ac,sa,gap t ht⟩
  have u:=sum_lt_sum row ⟨t,(fe ht),by rw [if_pos mt]; omega⟩
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show M⊆E from filter_subset _ _),sum_const,smul_eq_mul,mul_one,
    sum_const,smul_eq_mul,ne] at u
  rw [solo_swap]
  exact u

theorem partition_four
    (row:∀ t∈E,(C.filter fun l=>Disjoint t l).card + (t∩Z).card≤2) :
    let L:=C.filter fun l=>l.card=7
    let k:=((L ×ˢ E).filter fun p=>Disjoint p.1 p.2).card
    let M:=E.filter fun t=>∃ a∈C,a.card=7∧Disjoint a t
    let I:=E.filter fun t=>2≤(L.filter fun l=>Disjoint l t).card
    M.card + I.card=k:=by
  intro L k M I
  have amount (t) (te:t∈E) :
      (if ∃ a∈C,a.card=7∧Disjoint a t then 1 else 0) +
      (if 2≤(L.filter fun l=>Disjoint l t).card then 1 else 0)=
      (L.filter fun l=>Disjoint l t).card:=by
    have eq:(∃ a∈C,a.card=7∧Disjoint a t)↔0 < (L.filter fun l=>Disjoint l t).card:=by
      rw [card_pos]
      simp [Finset.Nonempty,L,and_assoc]
    have ub:=card_le_card (filter_subset_filter (fun l=>Disjoint l t) (show L⊆C from filter_subset ..))
    have e:C.filter (fun l=>Disjoint l t)=C.filter (fun l=>Disjoint t l):=
      filter_congr fun _ _=>disjoint_comm
    rw [e] at ub
    have r:=row t te
    rw [if_congr eq rfl rfl]
    split_ifs <;> omega
  have c:=sum_congr (s₁:=E) rfl amount
  rw [sum_add_distrib,← card_filter,← card_filter] at c
  refine c.trans ?_
  unfold k
  rw [card_filter,sum_product,sum_comm]
  simp_rw [card_filter]
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
variable {Y P K:Finset Point} {d k n:ℕ}

theorem take_row (nf:F.card=n) (size:n*k < Y.card)
    (cover:Y⊆F.biUnion id) :
    ∃ l∈F,k+1≤(Y∩l).card:=by
  by_contra! no
  have sub:Y⊆F.biUnion (fun l=>Y∩l):=by
    intro p hp
    obtain ⟨l,lf,pl⟩:=mem_biUnion.mp (cover hp)
    exact mem_biUnion.mpr ⟨l,lf,mem_inter.mpr ⟨hp,pl⟩⟩
  have lim:(F.biUnion fun l=>Y∩l).card≤F.card*k:=
    card_biUnion_le_card_mul _ _ _ fun l lf=>Nat.le_of_lt_succ (no l lf)
  exact size.not_ge (nf ▸ (card_le_card sub).trans lim)

theorem remove_row (cover:Y⊆F.biUnion id) (l:Finset Point) :
    Y \ l⊆(F.erase l).biUnion id:=by
  intro p hp
  obtain ⟨py,pl⟩:=mem_sdiff.mp hp
  obtain ⟨r,rf,pr⟩:=mem_biUnion.mp (cover py)
  exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨fun h=>pl (h ▸ pr),rf⟩,pr⟩

theorem rank_grow (sub:Y⊆A) (al:IsLine A a)
    (havek:k≤(Y∩a).card) (lim:k≤d+2)
    (ex:∃ P⊆Y \ a,P.card=n∧∀ p∈P,CanSep d P p) :
    ∃ P⊆Y,P.card=n + k∧∀ p∈P,CanSep (d+1) P p:=by
  obtain ⟨P,hp,np,sp⟩:=ex
  obtain ⟨T,ht,nt⟩:=exists_subset_card_eq havek
  have dis:Disjoint P a:=disjoint_left.mpr fun p pp=>(mem_sdiff.mp (hp pp)).2
  have h:=poly_add_row al (hp.trans (sdiff_subset.trans sub)) dis sp
    (ht.trans inter_subset_right) (nt.le.trans lim) nt
  exact ⟨P∪T,union_subset (hp.trans sdiff_subset) (ht.trans inter_subset_left),by rw [h.1,np],h.2⟩

theorem rank_thirteen (sub:Y⊆A) (nf:F.card=4)
    (lines:∀ l∈F,IsLine A l)
    (cover:Y⊆F.biUnion id)
    (size:14≤Y.card)
    (one:∀ l∈F,10≤(Y \ l).card)
    (two:∀ l∈F,∀ r∈F,l≠r→(Y∩l).card≤4∨(Y∩r).card≤4) :
    ∃ P⊆Y,P.card=13∧∀ p∈P,CanSep 4 P p:=by
  obtain ⟨l,lf,lg⟩:=take_row (k:=3) nf (by omega) cover
  have cn:=remove_row cover l
  have sn:=one l lf
  have nf':(F.erase l).card=3:=by rw [card_erase_of_mem lf,nf]
  obtain ⟨r,rl,rg⟩:=take_row (k:=3) nf' (by omega) cn
  obtain ⟨nr,rf⟩:=mem_erase.mp rl
  have dn:=remove_row cn r
  have six (l) (lf:l∈F) (r) (rf:r∈F) (lr:r≠l) :
      6≤((Y \ l) \ r).card:=by
    rcases two r rf l lf lr with h|h
    · have q:((Y \ l)∩r).card≤4:=
        (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans h
      have:=card_sdiff_add_card_inter (Y \ l) r
      have:=one l lf
      omega
    rw [show (Y \ l) \ r=(Y \ r) \ l by ext; simp only [mem_sdiff]; tauto]
    have q:((Y \ r)∩l).card≤4:=
      (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans h
    have:=card_sdiff_add_card_inter (Y \ r) l
    have:=one r rf
    omega
  have s6:=six l lf r rf nr
  have nf'':((F.erase l).erase r).card=2:=by rw [card_erase_of_mem rl,nf']
  obtain ⟨t,tr,tg⟩:=take_row (k:=2) nf'' (by omega) dn
  obtain ⟨nt,tl⟩:=mem_erase.mp tr
  obtain ⟨nt',tf⟩:=mem_erase.mp tl
  have s2:2≤(((Y \ l) \ r) \ t).card:=by
    rcases two t tf r rf nt with h|h
    · have q:(((Y \ l) \ r)∩t).card≤4:=
        (card_le_card (inter_subset_inter (sdiff_subset.trans sdiff_subset) Subset.rfl)).trans h
      have:=card_sdiff_add_card_inter ((Y \ l) \ r) t
      omega
    rw [show ((Y \ l) \ r) \ t=((Y \ l) \ t) \ r by ext; simp only [mem_sdiff]; tauto]
    have q:(((Y \ l) \ t)∩r).card≤4:=
      (card_le_card (inter_subset_inter (sdiff_subset.trans sdiff_subset) Subset.rfl)).trans h
    have:=card_sdiff_add_card_inter ((Y \ l) \ t) r
    have:=six l lf t tf nt'
    omega
  refine rank_grow (n:=9) (d:=3) sub (lines l lf) lg (by decide) ?_
  refine rank_grow (n:=5) (d:=2) (sdiff_subset.trans sub) (lines r rf) rg (by decide) ?_
  refine rank_grow (n:=2) (d:=1) (sdiff_subset.trans (sdiff_subset.trans sub))
    (lines t tf) tg (by decide) ?_
  obtain ⟨P,ps,np⟩:=exists_subset_card_eq s2
  refine ⟨P,ps,np,?_⟩
  intro x hx
  obtain ⟨G,d,n,z⟩:=small_separator (d:=1) (notMem_erase x P)
    (by rw [card_erase_of_mem hx,np])
  exact ⟨G,d,n,fun p hp px=>z p (mem_erase.mpr ⟨px,hp⟩)⟩

theorem double_rank_limit (gc:IsGC 7 A)
    (cov:∀ x∈A,IsCover A x (S x))
    (nw:F.card=3) (uw:(F.biUnion id).card≤19)
    (ka:K⊆A) (nk:K.card=3)
    (shared:∀ x∈K,F⊆S x)
    (xk:x∈K)
    (top:∀ l∈S x \ F,(F.biUnion id∪l).card≤23)
    (pair:∀ l∈S x \ F,∀ r∈S x \ F,l≠r→l.card≤4∨r.card≤4) :
    False:=by
  let W:=F.biUnion id
  let B:=S x \ F
  let Y:=A \ (W∪K)
  have cx:=cov x (ka xk)
  have sub:Y⊆A:=sdiff_subset
  have nf:B.card=4:=by unfold B; rw [card_sdiff_of_subset (shared x xk),cx.1,nw]
  have lines (l) (hl:l∈B):=cx.2.1 l (mem_sdiff.mp hl).1
  have cover:Y⊆B.biUnion id:=by
    intro p hp
    obtain ⟨pa,n⟩:=mem_sdiff.mp hp
    have m:p∈(S x).biUnion id:=by
      rw [cx.2.2]
      exact mem_erase.mpr ⟨fun h=>n (mem_union_right _ (h.symm ▸ xk)),pa⟩
    obtain ⟨l,ls,pl⟩:=mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨ls,fun lf=>n (mem_union_left _
      (mem_biUnion.mpr ⟨l,lf,pl⟩))⟩,pl⟩
  have size:14≤Y.card:=by
    have:=card_sdiff_add_card_inter A (W∪K)
    have:=(card_le_card (show A∩(W∪K)⊆W∪K from inter_subset_right)).trans (card_union_le ..)
    change W.card≤19 at uw
    have:=gc.1
    unfold Y
    omega
  have one (l) (hl:l∈B):10≤(Y \ l).card:=by
    have eq:Y \ l=A \ ((W∪l)∪K):=by
      ext z
      simp only [Y,mem_sdiff,mem_union]
      tauto
    rw [eq]
    have:=card_sdiff_add_card_inter A ((W∪l)∪K)
    have:=(card_le_card (show A∩((W∪l)∪K)⊆(W∪l)∪K from inter_subset_right)).trans (card_union_le ..)
    have u:(W∪l).card≤23:=top l hl
    have:=gc.1
    omega
  have two (l) (hl:l∈B) (r) (hr:r∈B) (n:l≠r) :
      (Y∩l).card≤4∨(Y∩r).card≤4:=
    (pair l hl r hr n).imp (fun h=>(card_le_card inter_subset_right).trans h)
      (fun h=>(card_le_card inter_subset_right).trans h)
  obtain ⟨P,ps,np,sep⟩:=rank_thirteen sub nf lines cover size one two
  let U:=A.filter fun p=>F⊆S p
  have k:K⊆U:=fun p hp=>mem_filter.mpr ⟨ka hp,shared p hp⟩
  obtain ⟨_,_,ind,_⟩:=common_rest gc cov (W:=F) (d:=4)
    (by omega) ⟨x,k xk⟩
  have q:P \ U⊆A \ (F.biUnion id∪U):=by
    intro p hp
    obtain ⟨py,pu⟩:=mem_sdiff.mp hp
    obtain ⟨pa,pl⟩:=mem_sdiff.mp (ps py)
    exact mem_sdiff.mpr ⟨pa,fun e=>pl (mem_union_left _ ((mem_union.mp e).resolve_right pu))⟩
  have b:=ind _ q fun p hp=>by
    obtain ⟨G,d,n,z⟩:=sep p (mem_sdiff.mp hp).1
    exact ⟨G,d,n,fun w hw=>z w (mem_sdiff.mp hw).1⟩
  change (P \ U).card + U.card≤15 at b
  have v:(P∩U)∪K⊆U:=union_subset inter_subset_right k
  have w:=card_le_card v
  have dis:Disjoint P K:=disjoint_left.mpr fun p hp pk=>
    (mem_sdiff.mp (ps hp)).2 (mem_union_right _ pk)
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at w
  have:=card_sdiff_add_card_inter P U
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
variable {Y P K:Finset Point} {d k n:ℕ}

theorem rank_thirteen_five (sub:Y⊆A) (nf:F.card=4)
    (lines:∀ l∈F,IsLine A l)
    (cover:Y⊆F.biUnion id)
    (size:14≤Y.card)
    (one:∀ l∈F,9≤(Y \ l).card)
    (two:∀ l∈F,∀ r∈F,l≠r→(Y∩l).card≤4∨(Y∩r).card≤4) :
    ∃ P⊆Y,P.card=13∧∀ p∈P,CanSep 4 P p:=by
  by_cases ok:∀ l∈F,10≤(Y \ l).card
  · exact rank_thirteen sub nf lines cover size ok two
  push Not at ok
  obtain ⟨l,lf,small⟩:=ok
  have first:=one l lf
  have h:=card_sdiff_add_card_inter Y l
  have lg:5≤(Y∩l).card:=by omega
  have cn:=remove_row cover l
  have nf':(F.erase l).card=3:=by rw [card_erase_of_mem lf,nf]
  obtain ⟨r,rl,rg⟩:=take_row (k:=2) nf' (by omega) cn
  obtain ⟨nr,rf⟩:=mem_erase.mp rl
  have dn:=remove_row cn r
  have ru:((Y \ l)∩r).card≤4:=(card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans
    ((two r rf l lf nr).resolve_right (by omega))
  have cr:=card_sdiff_add_card_inter (Y \ l) r
  have nf'':((F.erase l).erase r).card=2:=by rw [card_erase_of_mem rl,nf']
  obtain ⟨t,tr,tg⟩:=take_row (k:=2) nf'' (by omega) dn
  obtain ⟨_,tl⟩:=mem_erase.mp tr
  obtain ⟨nt',tf⟩:=mem_erase.mp tl
  have tu:(((Y \ l) \ r)∩t).card≤4:=
    (card_le_card (inter_subset_inter (sdiff_subset.trans sdiff_subset) Subset.rfl)).trans
      ((two t tf l lf nt').resolve_right (by omega))
  have ct:=card_sdiff_add_card_inter ((Y \ l) \ r) t
  let m:=((Y \ l)∩r).card
  have eq:5 - m + 3 + m=8:=by unfold m; omega
  have sz:5 - m≤(((Y \ l) \ r) \ t).card:=by unfold m; omega
  refine rank_grow (n:=8) (d:=3) sub (lines l lf) lg (by decide) ?_
  rw [← eq]
  refine rank_grow (n:=5-m+3) (d:=2) (sdiff_subset.trans sub) (lines r rf)
    (le_refl m) ru ?_
  refine rank_grow (n:=5-m) (d:=1) (sdiff_subset.trans (sdiff_subset.trans sub))
    (lines t tf) tg (by decide) ?_
  obtain ⟨P,ps,np⟩:=exists_subset_card_eq sz
  refine ⟨P,ps,np,?_⟩
  intro x hx
  obtain ⟨G,d,n,z⟩:=small_separator (d:=1) (notMem_erase x P)
    (by rw [card_erase_of_mem hx,np]; unfold m; omega)
  exact ⟨G,d,n,fun p hp px=>z p (mem_erase.mpr ⟨px,hp⟩)⟩

theorem double_rank_limit24 (gc:IsGC 7 A)
    (cov:∀ x∈A,IsCover A x (S x))
    (nw:F.card=3) (uw:(F.biUnion id).card≤19)
    (ka:K⊆A) (nk:K.card=3)
    (shared:∀ x∈K,F⊆S x)
    (xk:x∈K)
    (top:∀ l∈S x \ F,(F.biUnion id∪l).card≤24)
    (pair:∀ l∈S x \ F,∀ r∈S x \ F,l≠r→l.card≤4∨r.card≤4) :
    False:=by
  let W:=F.biUnion id
  let B:=S x \ F
  let Y:=A \ (W∪K)
  have cx:=cov x (ka xk)
  have sub:Y⊆A:=sdiff_subset
  have nf:B.card=4:=by unfold B; rw [card_sdiff_of_subset (shared x xk),cx.1,nw]
  have lines (l) (hl:l∈B):=cx.2.1 l (mem_sdiff.mp hl).1
  have cover:Y⊆B.biUnion id:=by
    intro p hp
    obtain ⟨pa,n⟩:=mem_sdiff.mp hp
    have m:p∈(S x).biUnion id:=by
      rw [cx.2.2]
      exact mem_erase.mpr ⟨fun h=>n (mem_union_right _ (h.symm ▸ xk)),pa⟩
    obtain ⟨l,ls,pl⟩:=mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨ls,fun lf=>n (mem_union_left _
      (mem_biUnion.mpr ⟨l,lf,pl⟩))⟩,pl⟩
  have size:14≤Y.card:=by
    have:=card_sdiff_add_card_inter A (W∪K)
    have:=(card_le_card (show A∩(W∪K)⊆W∪K from inter_subset_right)).trans (card_union_le ..)
    change W.card≤19 at uw
    have:=gc.1
    unfold Y
    omega
  have one (l) (hl:l∈B):9≤(Y \ l).card:=by
    have eq:Y \ l=A \ ((W∪l)∪K):=by
      ext z
      simp only [Y,mem_sdiff,mem_union]
      tauto
    rw [eq]
    have:=card_sdiff_add_card_inter A ((W∪l)∪K)
    have:=(card_le_card (show A∩((W∪l)∪K)⊆(W∪l)∪K from inter_subset_right)).trans (card_union_le ..)
    have u:(W∪l).card≤24:=top l hl
    have:=gc.1
    omega
  have two (l) (hl:l∈B) (r) (hr:r∈B) (n:l≠r) :
      (Y∩l).card≤4∨(Y∩r).card≤4:=
    (pair l hl r hr n).imp (fun h=>(card_le_card inter_subset_right).trans h)
      (fun h=>(card_le_card inter_subset_right).trans h)
  obtain ⟨P,ps,np,sep⟩:=rank_thirteen_five sub nf lines cover size one two
  let U:=A.filter fun p=>F⊆S p
  have k:K⊆U:=fun p hp=>mem_filter.mpr ⟨ka hp,shared p hp⟩
  obtain ⟨_,_,ind,_⟩:=common_rest gc cov (W:=F) (d:=4)
    (by omega) ⟨x,k xk⟩
  have q:P \ U⊆A \ (F.biUnion id∪U):=by
    intro p hp
    obtain ⟨py,pu⟩:=mem_sdiff.mp hp
    obtain ⟨pa,pl⟩:=mem_sdiff.mp (ps py)
    exact mem_sdiff.mpr ⟨pa,fun e=>pl (mem_union_left _ ((mem_union.mp e).resolve_right pu))⟩
  have b:=ind _ q fun p hp=>by
    obtain ⟨G,d,n,z⟩:=sep p (mem_sdiff.mp hp).1
    exact ⟨G,d,n,fun w hw=>z w (mem_sdiff.mp hw).1⟩
  change (P \ U).card + U.card≤15 at b
  have v:(P∩U)∪K⊆U:=union_subset inter_subset_right k
  have w:=card_le_card v
  have dis:Disjoint P K:=disjoint_left.mpr fun p hp pk=>
    (mem_sdiff.mp (ps hp)).2 (mem_union_right _ pk)
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at w
  have:=card_sdiff_add_card_inter P U
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem double_shared_five28 (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (fx:F⊆B) (fy:F⊆D) (nf:F.card=5)
    (ub:(F.biUnion id).card≤28)
    (shortx:∀ l∈B∩D,l∉F→l.card≤4):x=y:=by
  by_contra xy
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  let J:=B∩D
  have fj:F⊆J:=subset_inter fx fy
  have ge:5≤J.card:=by rw [← nf]; exact card_le_card fj
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨Ne.symm xy,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  have bound (l) (hl:l∈J \ F) :
      l.card≤4:=by
    obtain ⟨lj,lf⟩:=mem_sdiff.mp hl
    exact shortx l lj lf
  have sub:J.biUnion id⊆F.biUnion id∪(J \ F).biUnion id:=by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mem_biUnion.mp hp
    by_cases h:p∈F.biUnion id
    · exact mem_union_left _ h
    have lf:l∉F:=fun v=>h (mem_biUnion.mpr ⟨l,v,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lj,lf⟩,pl⟩)
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum bound))))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset fj,nf] at cost
  have cost':(J.biUnion id).card≤28 + (J.card - 5)*4:=by omega
  clear cost
  change 34≤(J.biUnion id).card + (7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m cost' ge hi
  interval_cases k <;> norm_num at m cost' <;> omega

theorem solo_pair_count21 (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (_el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) (gap:holes E a≤2) (de:D⊆E) (nd:D.card=2) :
    (Z.filter fun x=>(S x∩C).card=1∧a∈S x∧D⊆S x).card≤2:=by
  let R:=Z.filter fun x=>(S x∩C).card=1∧a∈S x∧D⊆S x
  change R.card≤2
  by_contra! big
  obtain ⟨K,kr,nk⟩:=exists_subset_card_eq (show 3≤R.card by omega)
  have ka:K⊆A:=fun y hy=>zx (mem_filter.mp (kr hy)).1
  have hit (y) (yk:y∈K):(S y∩C).card=1∧a∈S y∧D⊆S y:=
    (mem_filter.mp (kr yk)).2
  obtain ⟨x,xk,part⟩:∃ x∈K,¬ E⊆S x:=by
    by_contra! all
    obtain ⟨x,xk,y,yk,xy⟩:=one_lt_card.mp (show 1 < K.card by omega)
    have na:a∉E:=fun m=>out a m ac
    have ub:((insert a E).biUnion id).card≤28:=by
      rw [biUnion_insert,id_eq]
      have:=card_union_le a (E.biUnion id)
      omega
    obtain ⟨one,ax,_⟩:=hit x xk
    apply xy
    refine double_shared_five28 gc (ka xk) (ka yk) (cov x (ka xk)) (cov y (ka yk))
      (insert_subset ax (all x xk)) (insert_subset (hit y yk).2.1 (all y yk))
      (by rw [card_insert_of_notMem na,ne]) ub ?_
    intro l hl lo
    exact solo_short short (cov x (ka xk)) ac ax one l (mem_inter.mp hl).1
      (by rw [inter_eq_right.mpr (all x xk)]; exact lo)
  have cx:=cov x (ka xk)
  obtain ⟨one,ax,dx⟩:=hit x xk
  have split:(S x∩E).card < E.card:=
    card_lt_card ⟨inter_subset_right,fun u=>part (u.trans inter_subset_left)⟩
  let F:=insert a D
  have ad:a∉D:=fun m=>out a (de m) ac
  have nf:F.card=3:=by unfold F; rw [card_insert_of_notMem ad,nd]
  have shared (y) (yk:y∈K):F⊆S y:=insert_subset (hit y yk).2.1 (hit y yk).2.2
  have du:(D.biUnion id).card≤12:=by
    have v:=card_biUnion_le_card_mul D id 6 (fun l hl=>(sz l (de hl)).le)
    rw [nd] at v
    exact v
  have uf:(F.biUnion id).card≤19:=by
    unfold F
    rw [biUnion_insert,id_eq]
    have:=card_union_le a (D.biUnion id)
    omega
  have sh (l) (hl:l∈S x \ F) (le:l∉E):l.card≤4:=by
    obtain ⟨ls,lf⟩:=mem_sdiff.mp hl
    refine solo_short short cx ac ax one l ls ?_
    intro h
    rcases mem_insert.mp h with la|m
    · exact lf (mem_insert.mpr (Or.inl la))
    exact le (mem_inter.mp m).2
  refine double_rank_limit24 gc cov nf uf ka nk shared xk ?_ ?_
  · intro l hl
    by_cases le:l∈E
    · have ld:l∉D:=fun m=>(mem_sdiff.mp hl).2 (mem_insert_of_mem m)
      have v:=holes_ub sz (insert_subset le de) a
      rw [card_insert_of_notMem ld,nd,biUnion_insert,id_eq] at v
      unfold F
      rw [biUnion_insert,id_eq,union_assoc,union_comm _ l]
      have:=card_union_add_card_inter a (l∪D.biUnion id)
      have h:=card_sdiff_add_card_inter (l∪D.biUnion id) a
      rw [inter_comm _ a] at h
      omega
    have:=card_union_le (F.biUnion id) l
    have:=sh l hl le
    omega
  intro l hl m hm lm
  by_cases le:l∈E
  · right
    apply sh m hm
    intro me
    have md:m∉D:=fun h=>(mem_sdiff.mp hm).2 (mem_insert_of_mem h)
    have ld:l∉D:=fun h=>(mem_sdiff.mp hl).2 (mem_insert_of_mem h)
    have sub:insert l (insert m D)⊆S x∩E:=
      insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hl).1,le⟩)
        (insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hm).1,me⟩) (subset_inter dx de))
    have v:=card_le_card sub
    rw [card_insert_of_notMem (show l∉insert m D by simp [lm,ld]),card_insert_of_notMem md,nd] at v
    omega
  exact Or.inl (sh l hl le)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem single_pair_away (gc:IsGC 7 A)
    (ne:E.card=4) (_nu:(E.biUnion id).card≤21)
    (_el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) (te:t∈E) (gap:holes (E.erase t) a≤2) (de:D⊆E) (nd:D.card=2) :
    (Z.filter fun x=>(S x∩C).card=1∧a∈S x∧D⊆S x∧t∉S x).card≤2:=by
  let R:=Z.filter fun x=>(S x∩C).card=1∧a∈S x∧D⊆S x∧t∉S x
  change R.card≤2
  by_contra! big
  obtain ⟨K,kr,nk⟩:=exists_subset_card_eq (show 3≤R.card by omega)
  have ka:K⊆A:=fun y hy=>zx (mem_filter.mp (kr hy)).1
  have hit (y) (yk:y∈K):(S y∩C).card=1∧a∈S y∧D⊆S y∧t∉S y:=
    (mem_filter.mp (kr yk)).2
  obtain ⟨x,xk,part⟩:∃ x∈K,¬ E⊆S x:=by
    obtain ⟨x,xk⟩:=card_pos.mp (show 0 < K.card by omega)
    exact ⟨x,xk,fun es=>(hit x xk).2.2.2 (es te)⟩
  have cx:=cov x (ka xk)
  obtain ⟨one,ax,dx,tx⟩:=hit x xk
  have split:(S x∩E).card < E.card:=
    card_lt_card ⟨inter_subset_right,fun u=>part (u.trans inter_subset_left)⟩
  let F:=insert a D
  have ad:a∉D:=fun m=>out a (de m) ac
  have nf:F.card=3:=by unfold F; rw [card_insert_of_notMem ad,nd]
  have shared (y) (yk:y∈K):F⊆S y:=insert_subset (hit y yk).2.1 (hit y yk).2.2.1
  have du:(D.biUnion id).card≤12:=by
    have v:=card_biUnion_le_card_mul D id 6 (fun l hl=>(sz l (de hl)).le)
    rw [nd] at v
    exact v
  have uf:(F.biUnion id).card≤19:=by
    unfold F
    rw [biUnion_insert,id_eq]
    have:=card_union_le a (D.biUnion id)
    omega
  have sh (l) (hl:l∈S x \ F) (le:l∉E):l.card≤4:=by
    obtain ⟨ls,lf⟩:=mem_sdiff.mp hl
    refine solo_short short cx ac ax one l ls ?_
    intro h
    rcases mem_insert.mp h with la|m
    · exact lf (mem_insert.mpr (Or.inl la))
    exact le (mem_inter.mp m).2
  refine double_rank_limit24 gc cov nf uf ka nk shared xk ?_ ?_
  · intro l hl
    by_cases le:l∈E
    · have ld:l∉D:=fun m=>(mem_sdiff.mp hl).2 (mem_insert_of_mem m)
      have sub:insert l D⊆E.erase t:=by
        intro r hr
        have rs:=insert_subset (mem_sdiff.mp hl).1 dx hr
        exact mem_erase.mpr ⟨fun e=>tx (e ▸ rs),insert_subset le de hr⟩
      have v:=holes_ub (fun m h=>sz m (mem_of_mem_erase h)) sub a
      rw [card_insert_of_notMem ld,nd,biUnion_insert,id_eq] at v
      unfold F
      rw [biUnion_insert,id_eq,union_assoc,union_comm _ l]
      have:=card_union_add_card_inter a (l∪D.biUnion id)
      have h:=card_sdiff_add_card_inter (l∪D.biUnion id) a
      rw [inter_comm _ a] at h
      omega
    have:=card_union_le (F.biUnion id) l
    have:=sh l hl le
    omega
  intro l hl m hm lm
  by_cases le:l∈E
  · right
    apply sh m hm
    intro me
    have md:m∉D:=fun h=>(mem_sdiff.mp hm).2 (mem_insert_of_mem h)
    have ld:l∉D:=fun h=>(mem_sdiff.mp hl).2 (mem_insert_of_mem h)
    have sub:insert l (insert m D)⊆S x∩E:=
      insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hl).1,le⟩)
        (insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hm).1,me⟩) (subset_inter dx de))
    have v:=card_le_card sub
    rw [card_insert_of_notMem (show l∉insert m D by simp [lm,ld]),card_insert_of_notMem md,nd] at v
    omega
  exact Or.inl (sh l hl le)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem short_double_solo (gc:IsGC 7 A) (_cap:Capped A 7)
    (ne:E.card=4) (_nu:(E.biUnion id).card≤21)
    (sz:∀ t∈E,t.card=6)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (out:∀ t∈E,t∉C)
    (xa:x∈A) (cx:IsCover A x B)
    (ac:a∈C) (ax:a∈B) (one:(B∩C).card=1)
    (gap:holes (B∩E) a=1)
    (two:holes E a=2) (sa:a.card=7) :
    ∃ t∈E.filter (fun t=>Disjoint a t),B∩E=E.erase t∧(B∩E).card=3∧
    ((insert a (B∩E)).biUnion id).card≤23:=by
  have small:¬ E⊆B:=by
    intro h
    rw [inter_eq_right.mpr h] at gap
    omega
  have trip:=((exterior_count gc ne sz out short xa cx ac sa ax one).2 gap small).1
  obtain ⟨t,ht,nt⟩:=not_subset.mp (show ¬ E.filter (fun t=>Disjoint a t)⊆
      (B∩E).filter (fun t=>Disjoint a t) by
    intro h
    have:=card_le_card h
    unfold holes at two gap
    omega)
  have te:=(mem_filter.mp ht).1
  have eq':B∩E=E.erase t:=by
    refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem te,ne,trip])
    intro r hr
    exact mem_erase.mpr ⟨fun e=>nt (mem_filter.mpr ⟨e ▸ hr,(mem_filter.mp ht).2⟩),(mem_inter.mp hr).2⟩
  refine ⟨t,ht,eq',trip,?_⟩
  rw [biUnion_insert,id_eq,union_comm]
  have k:=holes_ub (E:=B∩E) (fun l hl=>sz l (mem_inter.mp hl).2) (Subset.refl _) a
  have:=card_union_add_card_inter ((B∩E).biUnion id) a
  have:=card_sdiff_add_card_inter ((B∩E).biUnion id) a
  omega

theorem marked_solo_one (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (out:∀ t∈E,t∉C)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) :
    (Z.filter fun x=>a∈S x∧(S x∩C).card=1∧holes (S x∩E) a=1).card≤1:=by
  by_cases g:holes E a=1
  · refine (card_le_card ?_).trans (single_user_bound gc cap ne nu el sz out short ac sa g zx cov)
    intro x hx
    obtain ⟨xz,ax,one,_⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨xz,ax,one⟩
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xz,ax,one,gap⟩:=mem_filter.mp hx
  obtain ⟨yz,ay,one',gap'⟩:=mem_filter.mp hy
  have cx:=cov x xz
  have cy:=cov y yz
  have two:holes E a=2:=by
    have part:¬ E⊆S x:=by
      intro h
      rw [inter_eq_right.mpr h] at gap
      contradiction
    have nf:=((exterior_count gc ne sz out short (zx xz) cx ac sa ax one).2 gap part).1
    have u:=card_le_card (filter_subset_filter (fun t=>¬ Disjoint a t)
      (show S x∩E⊆E from inter_subset_right))
    have v:holes (S x∩E) a≤holes E a:=card_le_card (filter_subset_filter _ inter_subset_right)
    have:=card_filter_add_card_filter_not (s:=S x∩E) (fun t=>Disjoint a t)
    have:=card_filter_add_card_filter_not (s:=E) (fun t=>Disjoint a t)
    unfold holes at gap g v ⊢
    omega
  obtain ⟨t,ht,ex,fx,bx⟩:=short_double_solo gc cap ne nu sz short out (zx xz) cx ac ax one gap two sa
  obtain ⟨r,hr,ey,_,_⟩:=short_double_solo gc cap ne nu sz short out (zx yz) cy ac ay one' gap' two sa
  by_cases tr:t=r
  · have eq:S x∩E=S y∩E:=by rw [ex,ey,tr]
    have incl:insert a (S x∩E)⊆S y:=by rw [eq]; exact insert_subset ay inter_subset_left
    refine four_unique (M:=∅) gc (zx xz) (zx yz) cx cy
      (insert_subset ax inter_subset_left) incl ?_ bx (Or.inr (by simp)) ?_
    · have no:a∉S x∩E:=fun h=>out a (mem_inter.mp h).2 ac
      rw [card_insert_of_notMem no,fx]
    intro l lb lf
    exact (card_le_card sdiff_subset).trans ((solo_short short cx ac ax one l lb lf).trans
      (Nat.le_add_right _ _))
  let M:=E.filter fun l=>¬Disjoint a l
  have nm:M.card=2:=by
    have:=card_filter_add_card_filter_not (s:=E) (fun l=>Disjoint a l)
    unfold holes at two
    unfold M
    omega
  have nt:t∉M:=fun h=>(mem_filter.mp h).2 (mem_filter.mp ht).2
  have nr:r∉M:=fun h=>(mem_filter.mp h).2 (mem_filter.mp hr).2
  have na:a∉M:=fun h=>out a (mem_filter.mp h).1 ac
  have mx:M⊆S x:=by
    have n:M⊆S x∩E:=by
      rw [ex]; exact fun l hl=>mem_erase.mpr ⟨fun h=>nt (h ▸ hl),(mem_filter.mp hl).1⟩
    exact n.trans inter_subset_left
  have my:M⊆S y:=by
    have n:M⊆S y∩E:=by
      rw [ey]; exact fun l hl=>mem_erase.mpr ⟨fun h=>nr (h ▸ hl),(mem_filter.mp hl).1⟩
    exact n.trans inter_subset_left
  have miss:holes M a=0:=by
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hl=>(mem_filter.mp hl).2)
  have ub:((insert a M).biUnion id).card≤17:=by
    rw [biUnion_insert,id_eq,union_comm]
    have k:=holes_ub (E:=M) (fun l hl=>sz l (mem_filter.mp hl).1) (Subset.refl _) a
    have:=card_union_add_card_inter (M.biUnion id) a
    have:=card_sdiff_add_card_inter (M.biUnion id) a
    omega
  have all:insert t (insert r M)=E:=by
    apply eq_of_subset_of_card_le (insert_subset (mem_filter.mp ht).1
      (insert_subset (mem_filter.mp hr).1 (filter_subset ..)))
    rw [card_insert_of_notMem (show t∉insert r M by simp [tr,nt]),card_insert_of_notMem nr,nm,ne]
  refine double_shared_three gc (zx xz) (zx yz) cx cy (insert_subset ax mx)
    (insert_subset ay my) (by rw [card_insert_of_notMem na,nm]) ub ?_
  intro l hl lf
  obtain ⟨lx,ly⟩:=mem_inter.mp hl
  apply solo_short short cx ac ax one l lx
  intro h
  rcases mem_insert.mp h with la|m
  · exact lf (mem_insert.mpr (Or.inl la))
  have n:=mem_inter.mpr ⟨ly,(mem_inter.mp m).2⟩
  have le:=(mem_inter.mp m).2
  rw [ex] at m
  rw [ey] at n
  rw [← all] at le
  exact lf (mem_insert_of_mem ((mem_insert.mp ((mem_insert.mp le).resolve_left
    (mem_erase.mp m).1)).resolve_left (mem_erase.mp n).1))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem gap_small_union (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C)
    (sa:a.card=7) (ax:a∈B) (one:(B∩C).card=1)
    (gap:holes (B∩E) a=1) (tf:t∈B∩E) (dt:Disjoint a t) :
    ((E.erase t).biUnion id).card≤16:=by
  let F:=B∩E
  let T:=(F.erase t).biUnion id
  have te:=(mem_inter.mp tf).2
  have se:F⊆E:=inter_subset_right
  have h0:holes (F.erase t) a=0:=by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro l hl d
    have eq:=card_le_one.mp (show (F.filter fun u=>Disjoint a u).card≤1 from gap.le)
      l (mem_filter.mpr ⟨mem_of_mem_erase hl,d⟩) t (mem_filter.mpr ⟨tf,dt⟩)
    exact (mem_erase.mp hl).1 eq
  have lim:=holes_ub (E:=F.erase t) (fun l hl=>sz l (se (mem_of_mem_erase hl))) (Subset.refl _) a
  change (T \ a).card≤(F.erase t).card * 5 + holes (F.erase t) a at lim
  rw [card_erase_of_mem (show t∈F from tf),h0] at lim
  have eq:F.biUnion id=t∪T:=by
    unfold T
    exact (by rw [← show (insert t (F.erase t)).biUnion id=t∪(F.erase t).biUnion id by
      rw [biUnion_insert]; rfl,insert_erase (show t∈F from tf)])
  by_cases full:E⊆B
  · have fe:F=E:=inter_eq_right.mpr full
    have cost:=solo_cost gc out short xa cx ac ax one
    change 35≤((insert a F).biUnion id).card + (6-F.card)*4 at cost
    rw [biUnion_insert,id_eq,fe,ne] at cost
    have sub:T⊆E.biUnion id:=by rw [← fe,eq]; exact subset_union_right
    have:=card_le_card (inter_subset_inter (Subset.refl a) sub)
    have:=card_union_add_card_inter a (E.biUnion id)
    have v:=card_sdiff_add_card_inter T a
    rw [inter_comm] at v
    have fs:F.card=4:=fe ▸ ne
    suffices T.card≤16 from (by unfold T at this; rwa [fe] at this)
    omega
  have q:=(exterior_count gc ne sz out short xa cx ac sa ax one).2 gap full
  have nf:F.card=3:=q.1
  have off:(F.biUnion id \ a).card=16:=q.2
  have rewriteU:F.biUnion id \ a=t∪(T \ a):=by
    rw [eq]
    ext p
    simp only [mem_sdiff,mem_union]
    have h (pt:p∈t):p∉a:=fun pa=>disjoint_left.mp dt pa pt
    tauto
  rw [rewriteU] at off
  have avoid:Disjoint t T:=by
    have:=card_union_add_card_inter t (T \ a)
    have:=sz t te
    have d:Disjoint t (T \ a):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    exact disjoint_left.mpr fun p pt pv=>disjoint_left.mp d pt
      (mem_sdiff.mpr ⟨pv,fun pa=>disjoint_left.mp dt pa pt⟩)
  obtain ⟨r,re,rf⟩:=not_subset.mp (show ¬ E⊆F from fun h=>full (h.trans inter_subset_left))
  have all:insert r F=E:=eq_of_subset_of_card_le (insert_subset re se)
    (by rw [card_insert_of_notMem rf,nf,ne])
  have tr:t≠r:=fun h=>rf (h ▸ tf)
  let V:=(E.erase t).biUnion id
  have sub:t∩V⊆t∩r:=by
    intro p hp
    obtain ⟨pt,pv⟩:=mem_inter.mp hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp pv
    obtain ⟨lt,le⟩:=mem_erase.mp hl
    rw [← all] at le
    rcases mem_insert.mp le with h|lf
    · subst l; exact mem_inter.mpr ⟨pt,pl⟩
    exact (disjoint_left.mp avoid pt (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨lt,lf⟩,pl⟩)).elim
  have ov:=(card_le_card sub).trans ((el t te).overlap (el r re) tr)
  have add:=card_union_add_card_inter t V
  have eqU:t∪V=E.biUnion id:=by
    rw [← show (insert t (E.erase t)).biUnion id=t∪V by rw [biUnion_insert]; rfl,insert_erase te]
  rw [eqU,sz t te] at add
  change V.card≤16
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem gap_forced (gc:IsGC 7 A)
    (ne:E.card=4)
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C)
    (sa:a.card=7) (ax:a∈B) (one:(B∩C).card=1)
    (gap:holes (B∩E) a=1)
    (te:t∈E) (small:((E.erase t).biUnion id).card≤16):t∈B:=by
  by_contra nt
  have part:¬ E⊆B:=fun h=>nt (h te)
  obtain ⟨nf,off⟩:=(exterior_count gc ne sz out short xa cx ac sa ax one).2 gap part
  have eq:B∩E=E.erase t:=by
    refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem te,ne,nf])
    intro r hr
    exact mem_erase.mpr ⟨fun h=>nt (h ▸ (mem_inter.mp hr).1),(mem_inter.mp hr).2⟩
  rw [← eq] at small
  have eq':Disjoint a ((B∩E).biUnion id):=by
    have k:=card_sdiff_add_card_inter ((B∩E).biUnion id) a
    rw [inter_comm _ a] at k
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have all:B∩E⊆(B∩E).filter fun r=>Disjoint a r:=by
    intro r hr
    exact mem_filter.mpr ⟨hr,disjoint_left.mpr fun p pa pr=>
      disjoint_left.mp eq' pa (mem_biUnion.mpr ⟨r,hr,pr⟩)⟩
  have:=card_le_card all
  unfold holes at gap
  omega

theorem gap_user_count (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1).card≤2:=by
  let R:=Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  change R.card≤2
  by_cases pos:R.Nonempty
  · obtain ⟨x,hx⟩:=pos
    obtain ⟨xz,one,a,ha,sa,ga⟩:=mem_filter.mp hx
    obtain ⟨ax,ac⟩:=mem_inter.mp ha
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < ((S x∩E).filter fun t=>Disjoint a t).card from ga.ge)
    obtain ⟨tf,dt⟩:=mem_filter.mp ht
    have small:=gap_small_union gc ne nu el sz out short (zx xz) (cov x xz) ac sa ax one ga tf dt
    have bound:=marked_solo_one gc cap ne nu el sz short out zx cov ac sa
    have sub:R⊆insert x (a∩Z):=by
      intro y hy
      obtain ⟨yz,two,b,hb,sb,gb⟩:=mem_filter.mp hy
      obtain ⟨by',bc⟩:=mem_inter.mp hb
      by_cases ba:b=a
      · subst b
        exact mem_insert.mpr (Or.inl (card_le_one.mp bound y (mem_filter.mpr ⟨yz,by',two,gb⟩)
          x (mem_filter.mpr ⟨xz,ax,one,ga⟩)))
      have ty:=gap_forced gc ne sz out short (zx yz) (cov y yz) bc sb by' two gb
        (mem_inter.mp tf).2 small
      have ya:=solo_on_partner (cov y yz) bc by' two ac (cl a ac) sa ba ty dt
      exact mem_insert_of_mem (mem_inter.mpr ⟨ya,yz⟩)
    have:=(card_le_card sub).trans (card_insert_le ..)
    have:=rare a ac sa
    omega
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
  decide
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem twenty_partial (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (ac:a∈C)
    (sa:a.card=7) (ax:a∈B) (one:(B∩C).card=1)
    (gap:holes (B∩E) a=1) :
    (E.biUnion id).card=20∧(B∩E).card=3∧((B∩E).biUnion id).card=17∧
    ∀ t∈B∩E,Disjoint a t→∀ r∈B∩E,t≠r→Disjoint t r:=by
  let F:=B∩E
  have fe:F⊆E:=inter_subset_right
  have hit:∃ p∈F.biUnion id,p∈a:=by
    by_contra! n
    have sub:F⊆F.filter fun t=>Disjoint a t:=by
      intro t tf
      exact mem_filter.mpr ⟨tf,disjoint_left.mpr fun p pa pt=>n p (mem_biUnion.mpr ⟨t,tf,pt⟩) pa⟩
    have u:F.card≤holes (B∩E) a:=card_le_card sub
    have lo:=(exterior_count gc ne sz out short xa cx ac sa ax one).1
    unfold F at u
    omega
  obtain ⟨p,pf,pa⟩:=hit
  have pos:0 < (F.biUnion id∩a).card:=card_pos.mpr ⟨p,mem_inter.mpr ⟨pf,pa⟩⟩
  have part:¬ E⊆B:=by
    intro h
    have eq:F=E:=inter_eq_right.mpr h
    have cost:=solo_cost gc out short xa cx ac ax one
    change 35≤((insert a F).biUnion id).card + (6-F.card)*4 at cost
    rw [biUnion_insert,id_eq,union_comm,eq,ne] at cost
    rw [eq] at pos
    have:=card_union_add_card_inter (E.biUnion id) a
    omega
  obtain ⟨nf,off⟩:=(exterior_count gc ne sz out short xa cx ac sa ax one).2 gap part
  have hi:=three_exterior ne el sz fe nf
  have eq':=card_sdiff_add_card_inter (F.biUnion id) a
  change F.card=3 at nf
  change (F.biUnion id \ a).card=16 at off
  change _∧F.card=3∧(F.biUnion id).card=17∧_
  refine ⟨by omega,nf,by omega,?_⟩
  intro t tf dt r rf tr
  let T:=(F.erase t).biUnion id
  have te:=(mem_inter.mp tf).2
  have se:=fe
  have h0:holes (F.erase t) a=0:=by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro l hl d
    have eq:=card_le_one.mp (show (F.filter fun u=>Disjoint a u).card≤1 from gap.le)
      l (mem_filter.mpr ⟨mem_of_mem_erase hl,d⟩) t (mem_filter.mpr ⟨tf,dt⟩)
    exact (mem_erase.mp hl).1 eq
  have lim:=holes_ub (E:=F.erase t) (fun l hl=>sz l (se (mem_of_mem_erase hl))) (Subset.refl _) a
  change (T \ a).card≤(F.erase t).card * 5 + holes (F.erase t) a at lim
  rw [card_erase_of_mem (show t∈F from tf),h0] at lim
  have eq:F.biUnion id=t∪T:=by
    unfold T
    exact (by rw [← show (insert t (F.erase t)).biUnion id=t∪(F.erase t).biUnion id by
      rw [biUnion_insert]; rfl,insert_erase (show t∈F from tf)])
  have rewriteU:F.biUnion id \ a=t∪(T \ a):=by
    rw [eq]
    ext p
    simp only [mem_sdiff,mem_union]
    have h (pt:p∈t):p∉a:=fun pa=>disjoint_left.mp dt pa pt
    tauto
  rw [rewriteU] at off
  have avoid:Disjoint t T:=by
    have:=card_union_add_card_inter t (T \ a)
    have:=sz t te
    have d:Disjoint t (T \ a):=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    exact disjoint_left.mpr fun p pt pv=>disjoint_left.mp d pt
      (mem_sdiff.mpr ⟨pv,fun pa=>disjoint_left.mp dt pa pt⟩)
  exact disjoint_left.mpr fun x xt xr=>disjoint_left.mp avoid xt
    (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨tr.symm,rf⟩,xr⟩)

theorem omitted_meets (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (fe:F⊆E) (nf:F.card=3) (uf:(F.biUnion id).card=17)
    (te:t∈E) (tf:t∉F) (rf:r∈F):¬ Disjoint t r:=by
  intro dis
  have sub:t∩F.biUnion id⊆t∩(F.erase r).biUnion id:=by
    intro p hp
    obtain ⟨pt,pf⟩:=mem_inter.mp hp
    obtain ⟨l,lf,pl⟩:=mem_biUnion.mp pf
    exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨l,mem_erase.mpr
      ⟨fun h=>disjoint_left.mp dis pt (h ▸ pl),lf⟩,pl⟩⟩
  have ov:=(card_le_card sub).trans (Residual.row_bound (el t te)
    (fun l hl=>el l (fe (mem_of_mem_erase hl))) (fun h=>tf (mem_of_mem_erase h)))
  rw [card_erase_of_mem rf,nf] at ov
  have eq:insert t F=E:=eq_of_subset_of_card_le (insert_subset te fe)
    (by rw [card_insert_of_notMem tf,nf,ne])
  have c:=card_union_add_card_inter t (F.biUnion id)
  rw [← show (insert t F).biUnion id=t∪F.biUnion id by rw [biUnion_insert]; rfl,
    eq,sz t te,uf] at c
  omega

theorem gap_twenty (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (_cl:∀ l∈C,IsLine A l)
    (_rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x)) :
    (Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1).card≤(E.biUnion id).card - 19:=by
  let R:=Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  change R.card≤_
  by_cases pos:R.Nonempty
  · obtain ⟨u,hu⟩:=pos
    obtain ⟨uz,o,l,m,sl,gl⟩:=mem_filter.mp hu
    obtain ⟨lu,lc⟩:=mem_inter.mp m
    have e:=(twenty_partial gc ne nu el sz out short (zx uz) (cov u uz) lc sl lu o gl).1
    rw [e]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xz,one,a,ha,sa,ga⟩:=mem_filter.mp hx
    obtain ⟨ax,ac⟩:=mem_inter.mp ha
    obtain ⟨yz,two,b,hb,sb,gb⟩:=mem_filter.mp hy
    obtain ⟨by',bc⟩:=mem_inter.mp hb
    by_cases ab:a=b
    · subst b
      have bound:=marked_solo_one gc cap ne (by omega) el sz short out zx cov ac sa
      exact card_le_one.mp bound x (mem_filter.mpr ⟨xz,ax,one,ga⟩)
        y (mem_filter.mpr ⟨yz,by',two,gb⟩)
    have cx:=cov x xz
    have cy:=cov y yz
    obtain ⟨_,nf,uf,dis⟩:=twenty_partial gc ne nu el sz out short (zx xz) cx ac sa ax one ga
    obtain ⟨_,ng,ug,_⟩:=twenty_partial gc ne nu el sz out short (zx yz) cy bc sb by' two gb
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < ((S x∩E).filter fun t=>Disjoint a t).card from ga.ge)
    obtain ⟨tf,dt⟩:=mem_filter.mp ht
    have te:=(mem_inter.mp tf).2
    have small:=gap_small_union gc ne (by omega) el sz out short (zx xz) cx ac sa ax one ga tf dt
    have ty:=gap_forced gc ne sz out short (zx yz) cy bc sb by' two gb te small
    have sub:S x∩E⊆S y:=by
      intro r rf
      by_contra n
      have re:=(mem_inter.mp rf).2
      have tr:t≠r:=fun h=>n (h ▸ ty)
      exact omitted_meets ne nu el sz inter_subset_right ng ug re (fun h=>n (mem_inter.mp h).1)
        (mem_inter.mpr ⟨ty,te⟩) (dis t tf dt r rf tr).symm
    refine double_shared_three gc (zx xz) (zx yz) cx cy inter_subset_left sub nf uf.le ?_
    intro r hr nr
    obtain ⟨rx,ry⟩:=mem_inter.mp hr
    refine solo_short short cx ac ax one r rx ?_
    intro h
    have eq:=(mem_insert.mp h).resolve_right nr
    subst r
    exact ab (card_le_one.mp two.le a (mem_inter.mpr ⟨ry,ac⟩) b (mem_inter.mpr ⟨by',bc⟩))
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
  exact Nat.zero_le _
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem geo_solo_twenty (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (few:(B∩C).card≤1) :
    (B∩C).card=1∧(∀ a∈B∩C,(a.card=7∧1≤holes (B∩E) a)∨
      (a.card≠7∧3≤holes E a)):=by
  let F:=B∩E
  have sub:F⊆E:=inter_subset_right
  have upper:=card_le_card sub
  have mass:=three_mass gc cap sz short xa cx
  change 7≤3 * (B∩C).card + 2 * F.card at mass
  by_cases z:(B∩C).card=0
  · have full:F=E:=eq_of_subset_of_card_le sub (by omega)
    have uk:(F.biUnion id).card≤20:=by rw [full]; exact nu
    have sh (l) (hl:l∈B \ F):(id l).card≤4:=by
      obtain ⟨lb,lf⟩:=mem_sdiff.mp hl
      apply short l (cx.2.1 l lb)
      · intro lc
        have:=card_pos.mpr (show (B∩C).Nonempty from ⟨l,mem_inter.mpr ⟨lb,lc⟩⟩)
        omega
      exact fun le=>lf (mem_inter.mpr ⟨lb,le⟩)
    have incl:B.biUnion id⊆F.biUnion id∪(B \ F).biUnion id:=by
      intro p hp
      obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
      by_cases lf:l∈F
      · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lf,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,pl⟩)
    have k:=(card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum sh))))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show F⊆B from inter_subset_left),
      cx.1,cx.2.2,card_erase_of_mem xa,gc.1] at k
    omega
  have one:(B∩C).card=1:=by omega
  refine ⟨one,?_⟩
  intro a h
  obtain ⟨ax,ac⟩:=mem_inter.mp h
  have cost:=solo_cost gc out short xa cx ac ax one
  change 35≤((insert a F).biUnion id).card + (6-F.card)*4 at cost
  rw [biUnion_insert,id_eq] at cost
  have add:=card_union_add_card_inter a (F.biUnion id)
  have top:=(cx.2.1 a ax).le cap
  have zero (n:(a∩F.biUnion id).card=0):F⊆E.filter (fun l=>Disjoint a l):=by
    intro l lf
    refine mem_filter.mpr ⟨sub lf,disjoint_left.mpr ?_⟩
    intro p pa pl
    exact Nat.not_lt.mpr n.le (card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,mem_biUnion.mpr ⟨l,lf,pl⟩⟩⟩)
  by_cases big:a.card=7
  · refine .inl ⟨big,?_⟩
    have lo:=(exterior_count gc ne sz out short xa cx ac big ax one).1
    by_contra! no
    change 4≤F.card + holes (B∩E) a at lo
    have eq:=eq_of_subset_of_card_le sub (by omega)
    have z:(F.biUnion id).card≤20:=by rw [eq]; exact nu
    have n:=card_le_card (zero (by omega))
    rw [eq] at n
    unfold holes at no
    rw [show B∩E=E from eq] at no
    omega
  refine .inr ⟨big,?_⟩
  have h:(F.biUnion id).card≤F.card * 6:=
    card_biUnion_le_card_mul _ _ _ (fun l hl=>(sz l (sub hl)).le)
  have u:(F.biUnion id).card≤20:=(card_le_card
    (show F.biUnion id⊆E.biUnion id by
      intro p hp
      obtain ⟨t,tf,pt⟩:=mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨t,sub tf,pt⟩)).trans nu
  have n:F.card=3:=by omega
  have:=three_exterior ne el sz sub n
  exact n.ge.trans (card_le_card (zero (by omega)))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1200000 in

theorem geo_solo_sub (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ l∈E,l.card=6)
    (out:∀ l∈E,l∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A)
    (cov:∀ x∈Z,IsCover A x (S x))
    (w0:(∑ x∈Z,∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l)≤2) :
    (Z.filter fun x=>(S x∩C).card≤1)⊆
      ((Z.filter (FourBad E C S)).filter fun x=>(S x∩C).card=1):=by
  intro x hx
  obtain ⟨xz,few⟩:=mem_filter.mp hx
  obtain ⟨one,marked⟩:=geo_solo_twenty gc cap ne nu el sz out short (zx xz) (cov x xz) few
  obtain ⟨a,ha⟩:=card_pos.mp (show 0 < (S x∩C).card from one.ge)
  rcases marked a ha with ⟨sa,gap⟩|⟨sa,gap⟩
  · obtain ⟨t,ht⟩:=card_pos.mp (show 0 < ((S x∩E).filter fun l=>Disjoint a l).card from gap)
    obtain ⟨m,d⟩:=mem_filter.mp ht
    obtain ⟨tx,te⟩:=mem_inter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xz,t,te,tx,a,ha,sa,d⟩,one⟩
  let N:=C.filter fun l=>l.card≠7
  have an:a∈S x∩N:=mem_inter.mpr ⟨(mem_inter.mp ha).1,mem_filter.mpr ⟨(mem_inter.mp ha).2,sa⟩⟩
  have hi:holes E a≤∑ l∈S x∩N,holes E l:=
    single_le_sum (f:=holes E) (fun _ _=>Nat.zero_le _) an
  have outer:=single_le_sum (s:=Z) (f:=fun y=>∑ l∈S y∩N,holes E l) (fun _ _=>Nat.zero_le _) xz
  have:=hi.trans (outer.trans w0)
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem double_shared_five (gc:IsGC 7 A) (xa:x∈A) (ya:y∈A)
    (cx:IsCover A x B) (cy:IsCover A y D)
    (fx:F⊆B) (fy:F⊆D) (nf:F.card=5)
    (ub:(F.biUnion id).card≤27)
    (shortx:∀ l∈B∩D,l∉F→l.card≤4):x=y:=by
  by_contra xy
  have m:=Residual.intersection_cost gc xa ya xy cx cy
  let J:=B∩D
  have fj:F⊆J:=subset_inter fx fy
  have ge:5≤J.card:=by rw [← nf]; exact card_le_card fj
  have hi:J.card≤6:=by
    by_contra! big
    have e:J=B:=eq_of_subset_of_card_le inter_subset_left (by rw [cx.1]; omega)
    have sub:B⊆D:=e ▸ (show J⊆D from inter_subset_right)
    have k:y∈B.biUnion id:=by rw [cx.2.2]; exact mem_erase.mpr ⟨Ne.symm xy,ya⟩
    obtain ⟨l,lb,yl⟩:=mem_biUnion.mp k
    have bad:y∈D.biUnion id:=mem_biUnion.mpr ⟨l,sub lb,yl⟩
    rw [cy.2.2] at bad
    exact (mem_erase.mp bad).1 rfl
  have bound (l) (hl:l∈J \ F) :
      l.card≤4:=by
    obtain ⟨lj,lf⟩:=mem_sdiff.mp hl
    exact shortx l lj lf
  have sub:J.biUnion id⊆F.biUnion id∪(J \ F).biUnion id:=by
    intro p hp
    obtain ⟨l,lj,pl⟩:=mem_biUnion.mp hp
    by_cases h:p∈F.biUnion id
    · exact mem_union_left _ h
    have lf:l∉F:=fun v=>h (mem_biUnion.mpr ⟨l,v,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lj,lf⟩,pl⟩)
  have cost:=(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum bound))))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset fj,nf] at cost
  have cost':(J.biUnion id).card≤27 + (J.card - 5)*4:=by omega
  clear cost
  change 34≤(J.biUnion id).card + (7 - J.card)*(7 - J.card) at m
  generalize J.card=k at m cost' ge hi
  interval_cases k <;> norm_num at m cost' <;> omega

theorem solo_pair_count (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) (de:D⊆E) (nd:D.card=2) :
    (Z.filter fun x=>(S x∩C).card=1∧a∈S x∧D⊆S x).card≤2:=by
  let R:=Z.filter fun x=>(S x∩C).card=1∧a∈S x∧D⊆S x
  change R.card≤2
  by_contra! big
  obtain ⟨K,kr,nk⟩:=exists_subset_card_eq (show 3≤R.card by omega)
  have ka:K⊆A:=fun y hy=>zx (mem_filter.mp (kr hy)).1
  have hit (y) (yk:y∈K):(S y∩C).card=1∧a∈S y∧D⊆S y:=
    (mem_filter.mp (kr yk)).2
  obtain ⟨x,xk,part⟩:∃ x∈K,¬ E⊆S x:=by
    by_contra! all
    obtain ⟨x,xk,y,yk,xy⟩:=one_lt_card.mp (show 1 < K.card by omega)
    have na:a∉E:=fun m=>out a m ac
    have ub:((insert a E).biUnion id).card≤27:=by
      rw [biUnion_insert,id_eq]
      have:=card_union_le a (E.biUnion id)
      omega
    obtain ⟨one,ax,_⟩:=hit x xk
    apply xy
    refine double_shared_five gc (ka xk) (ka yk) (cov x (ka xk)) (cov y (ka yk))
      (insert_subset ax (all x xk)) (insert_subset (hit y yk).2.1 (all y yk))
      (by rw [card_insert_of_notMem na,ne]) ub ?_
    intro l hl lo
    exact solo_short short (cov x (ka xk)) ac ax one l (mem_inter.mp hl).1
      (by rw [inter_eq_right.mpr (all x xk)]; exact lo)
  have cx:=cov x (ka xk)
  obtain ⟨one,ax,dx⟩:=hit x xk
  have split:(S x∩E).card < E.card:=
    card_lt_card ⟨inter_subset_right,fun u=>part (u.trans inter_subset_left)⟩
  let F:=insert a D
  have ad:a∉D:=fun m=>out a (de m) ac
  have nf:F.card=3:=by unfold F; rw [card_insert_of_notMem ad,nd]
  have shared (y) (yk:y∈K):F⊆S y:=insert_subset (hit y yk).2.1 (hit y yk).2.2
  have du:(D.biUnion id).card≤12:=by
    have v:=card_biUnion_le_card_mul D id 6 (fun l hl=>(sz l (de hl)).le)
    rw [nd] at v
    exact v
  have uf:(F.biUnion id).card≤19:=by
    unfold F
    rw [biUnion_insert,id_eq]
    have:=card_union_le a (D.biUnion id)
    omega
  have sh (l) (hl:l∈S x \ F) (le:l∉E):l.card≤4:=by
    obtain ⟨ls,lf⟩:=mem_sdiff.mp hl
    refine solo_short short cx ac ax one l ls ?_
    intro h
    rcases mem_insert.mp h with la|m
    · exact lf (mem_insert.mpr (Or.inl la))
    exact le (mem_inter.mp m).2
  refine double_rank_limit24 gc cov nf uf ka nk shared xk ?_ ?_
  · intro l hl
    by_cases le:l∈E
    · have ld:l∉D:=fun m=>(mem_sdiff.mp hl).2 (mem_insert_of_mem m)
      have v:=three_exterior ne el sz (insert_subset le de) (by rw [card_insert_of_notMem ld,nd])
      rw [biUnion_insert,id_eq] at v
      unfold F
      rw [biUnion_insert,id_eq,union_assoc,union_comm _ l]
      have:=card_union_le a (l∪D.biUnion id)
      omega
    have:=card_union_le (F.biUnion id) l
    have:=sh l hl le
    omega
  intro l hl m hm lm
  by_cases le:l∈E
  · right
    apply sh m hm
    intro me
    have md:m∉D:=fun h=>(mem_sdiff.mp hm).2 (mem_insert_of_mem h)
    have ld:l∉D:=fun h=>(mem_sdiff.mp hl).2 (mem_insert_of_mem h)
    have sub:insert l (insert m D)⊆S x∩E:=
      insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hl).1,le⟩)
        (insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hm).1,me⟩) (subset_inter dx de))
    have v:=card_le_card sub
    rw [card_insert_of_notMem (show l∉insert m D by simp [lm,ld]),card_insert_of_notMem md,nd] at v
    omega
  exact Or.inl (sh l hl le)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem single_matrix
    (k4:((L ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (te:t∈E) (dt:2≤(L.filter fun l=>Disjoint t l).card)
    (al:a∈L) (fe:F⊆E) (tf:t∉F) (nf:2≤F.card)
    (miss:∀ l∈F,Disjoint a l) :
    F.card=2∧
    ∀ b∈L,∀ Y:Finset (Finset Point),Y⊆E→2≤Y.card→(∀ l∈Y,Disjoint b l)→
      b=a∧(t∉Y→F⊆Y):=by
  let P:=(L ×ˢ E).filter fun p=>Disjoint p.1 p.2
  let K:=L.filter fun l=>Disjoint t l
  let T:=K ×ˢ ({t}:Finset (Finset Point))
  let H:=({a}:Finset (Finset Point)) ×ˢ F
  have sub:T⊆P:=by
    rintro ⟨b,u⟩ h
    obtain ⟨bk,hu⟩:=mem_product.mp h
    obtain ⟨bl,dj⟩:=mem_filter.mp bk
    rw [mem_singleton] at hu
    change u=t at hu
    subst u
    exact mem_filter.mpr ⟨mem_product.mpr ⟨bl,te⟩,dj.symm⟩
  have fs:H⊆P \ T:=by
    rintro ⟨b,u⟩ h
    obtain ⟨ba,uf⟩:=mem_product.mp h
    rw [mem_singleton] at ba
    change b=a at ba
    change u∈F at uf
    subst b
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨al,fe uf⟩,miss u uf⟩,?_⟩
    intro m
    have eq:u=t:=mem_singleton.mp (mem_product.mp m).2
    exact tf (eq ▸ uf)
  have nt:2≤T.card:=by
    unfold T
    rw [card_product,card_singleton,mul_one]
    exact dt
  have nh:H.card=F.card:=by unfold H; rw [card_product,card_singleton,one_mul]
  have lim:(P \ T).card≤2:=by
    rw [card_sdiff_of_subset sub]
    change P.card≤4 at k4
    omega
  have v:=(card_le_card fs).trans lim
  have eq:=eq_of_subset_of_card_le fs (by omega)
  have two:F.card=2:=by omega
  refine ⟨two,?_⟩
  intro b bl Y ye ny dis
  have on (u) (uy:u∈Y) (ut:u≠t):b=a∧u∈F:=by
    have h:(b,u)∈P \ T:=mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨bl,ye uy⟩,dis u uy⟩,
       fun m=>ut (mem_singleton.mp (mem_product.mp m).2)⟩
    rw [← eq] at h
    exact ⟨mem_singleton.mp (mem_product.mp h).1,(mem_product.mp h).2⟩
  have ne:¬ Y⊆({t}:Finset (Finset Point)):=by
    intro h
    have z:=card_le_card h
    rw [card_singleton] at z
    omega
  obtain ⟨u,uy,ut⟩:=not_subset.mp ne
  refine ⟨(on u uy (fun e=>ut (mem_singleton.mpr e))).1,?_⟩
  intro ty
  have ys:Y⊆F:=fun l ly=>(on l ly (fun e=>ty (e ▸ ly))).2
  exact (eq_of_subset_of_card_le ys (by omega)).ge
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1500000 in

theorem single_multi21 (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (k4:(((C.filter fun a=>a.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (te:t∈E) (dt:2≤((C.filter fun a=>a.card=7).filter fun l=>Disjoint t l).card) :
    (Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a).card≤3:=by
  let L:=C.filter fun a=>a.card=7
  let R:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  change R.card≤3
  have zcov (x) (xz:x∈Z):=cov x (zx xz)
  obtain ⟨b,hb,c,hc,bc⟩:=one_lt_card.mp dt
  obtain ⟨bl,db⟩:=mem_filter.mp hb
  obtain ⟨cl',dc⟩:=mem_filter.mp hc
  obtain ⟨bC,sb⟩:=mem_filter.mp bl
  obtain ⟨cC,sc⟩:=mem_filter.mp cl'
  by_cases all:∀ x∈R,t∈S x
  · have sub:R⊆(b∩Z)∪(c∩Z):=by
      intro x hx
      obtain ⟨xz,one,a,ha,_,_⟩:=mem_filter.mp hx
      obtain ⟨ax,ac⟩:=mem_inter.mp ha
      by_cases ab:a=b
      · subst a
        have xc:=solo_on_partner (zcov x xz) bC ax one cC (cl c cC) sc bc (all x hx) dc.symm
        exact mem_union_right _ (mem_inter.mpr ⟨xc,xz⟩)
      have xb:=solo_on_partner (zcov x xz) ac ax one bC (cl b bC) sb ab (all x hx) db.symm
      exact mem_union_left _ (mem_inter.mpr ⟨xb,xz⟩)
    have hi:=(card_le_card sub).trans (card_union_le ..)
    have:=rare b bC sb
    have:=rare c cC sc
    omega
  push Not at all
  obtain ⟨x,hx,tx⟩:=all
  obtain ⟨_,_,a,ha,sa,hi⟩:=mem_filter.mp hx
  have ac:=(mem_inter.mp ha).2
  have al:a∈L:=mem_filter.mpr ⟨ac,sa⟩
  let F:=(S x∩E).filter fun l=>Disjoint a l
  have fe:F⊆E:=(filter_subset ..).trans inter_subset_right
  have tf:t∉F:=fun h=>tx (mem_inter.mp (mem_filter.mp h).1).1
  obtain ⟨nf,closed⟩:=single_matrix k4 te dt al fe tf hi (fun _ h=>(mem_filter.mp h).2)
  obtain ⟨p,hp,sp,ap,pd⟩:∃ p∈C,p.card=7∧a≠p∧Disjoint p t:=by
    by_cases ab:a=b
    · exact ⟨c,cC,sc,ab.symm ▸ bc,dc.symm⟩
    exact ⟨b,bC,sb,ab,db.symm⟩
  let V:=Z.filter fun y=>(S y∩C).card=1∧a∈S y∧F⊆S y∧t∉S y
  have gap:holes (E.erase t) a≤2:=by
    let Q:=(E.erase t).filter fun l=>Disjoint a l
    have qn:t∉Q:=fun m=>(mem_erase.mp (mem_filter.mp m).1).1 rfl
    have qe:Q⊆E:=fun l h=>mem_of_mem_erase (mem_filter.mp h).1
    have fa:F⊆Q:=by
      intro l h
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e=>tf (e ▸ h),fe h⟩,(mem_filter.mp h).2⟩
    have nq:2≤Q.card:=nf.ge.trans (card_le_card fa)
    have h:=single_matrix k4 te dt al qe qn nq (fun _ m=>(mem_filter.mp m).2)
    exact h.1.le
  have lim:V.card≤2:=single_pair_away gc ne nu el sz out short zx cov ac sa te gap fe nf
  have sub:R⊆V∪(p∩Z):=by
    intro y hy
    obtain ⟨yz,one,l,hl,sl,dl⟩:=mem_filter.mp hy
    have ll:l∈L:=mem_filter.mpr ⟨(mem_inter.mp hl).2,sl⟩
    let D:=(S y∩E).filter fun u=>Disjoint l u
    have de:D⊆E:=(filter_subset ..).trans inter_subset_right
    have dy:D⊆S y:=(filter_subset ..).trans inter_subset_left
    obtain ⟨la,fs⟩:=closed l ll D de dl (fun _ h=>(mem_filter.mp h).2)
    have ay:a∈S y:=la ▸ (mem_inter.mp hl).1
    by_cases ty:t∈S y
    · have yp:=solo_on_partner (zcov y yz) ac ay one hp (cl p hp) sp ap ty pd
      exact mem_union_right _ (mem_inter.mpr ⟨yp,yz⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨yz,one,ay,(fs (fun h=>ty (dy h))).trans dy,ty⟩)
  have hi':=(card_le_card sub).trans (card_union_le ..)
  have:=rare p hp sp
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem single_solo21 (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (_el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (xa:x∈A) (cx:IsCover A x B) (few:(B∩C).card≤1) :
    (B∩C).card=1∧(∀ a∈B∩C,(a.card=7)∨
      (a.card≠7∧2≤holes E a)):=by
  let F:=B∩E
  have sub:F⊆E:=inter_subset_right
  have upper:=card_le_card sub
  have mass:=three_mass gc cap sz short xa cx
  change 7≤3 * (B∩C).card + 2 * F.card at mass
  by_cases z:(B∩C).card=0
  · have full:F=E:=eq_of_subset_of_card_le sub (by omega)
    have uk:(F.biUnion id).card≤21:=by rw [full]; exact nu
    have sh (l) (hl:l∈B \ F):(id l).card≤4:=by
      obtain ⟨lb,lf⟩:=mem_sdiff.mp hl
      apply short l (cx.2.1 l lb)
      · intro lc
        have:=card_pos.mpr (show (B∩C).Nonempty from ⟨l,mem_inter.mpr ⟨lb,lc⟩⟩)
        omega
      exact fun le=>lf (mem_inter.mpr ⟨lb,le⟩)
    have incl:B.biUnion id⊆F.biUnion id∪(B \ F).biUnion id:=by
      intro p hp
      obtain ⟨l,lb,pl⟩:=mem_biUnion.mp hp
      by_cases lf:l∈F
      · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lf,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,pl⟩)
    have k:=(card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add (le_refl _) (card_biUnion_le.trans (sum_le_sum sh))))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show F⊆B from inter_subset_left),
      cx.1,cx.2.2,card_erase_of_mem xa,gc.1] at k
    omega
  have one:(B∩C).card=1:=by omega
  refine ⟨one,?_⟩
  intro a h
  obtain ⟨ax,ac⟩:=mem_inter.mp h
  have cost:=solo_cost gc out short xa cx ac ax one
  change 35≤((insert a F).biUnion id).card + (6-F.card)*4 at cost
  rw [biUnion_insert,id_eq] at cost
  have add:=card_union_add_card_inter a (F.biUnion id)
  have top:=(cx.2.1 a ax).le cap
  have zero (n:(a∩F.biUnion id).card=0):F⊆E.filter (fun l=>Disjoint a l):=by
    intro l lf
    refine mem_filter.mpr ⟨sub lf,disjoint_left.mpr ?_⟩
    intro p pa pl
    exact Nat.not_lt.mpr n.le (card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,mem_biUnion.mpr ⟨l,lf,pl⟩⟩⟩)
  by_cases big:a.card=7
  · exact .inl big
  refine .inr ⟨big,?_⟩
  have h:(F.biUnion id).card≤F.card * 6:=
    card_biUnion_le_card_mul _ _ _ (fun l hl=>(sz l (sub hl)).le)
  have u:(F.biUnion id).card≤21:=(card_le_card
    (show F.biUnion id⊆E.biUnion id by
      intro p hp
      obtain ⟨t,tf,pt⟩:=mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨t,sub tf,pt⟩)).trans nu
  have n:3≤F.card:=by omega
  by_cases h3:F.card=3
  · have bill:=holes_ub sz sub a
    have c:=card_sdiff_add_card_inter (F.biUnion id) a
    rw [inter_comm _ a] at c
    omega
  have cut:(a∩F.biUnion id).card=0:=by omega
  have:=n.trans (card_le_card (zero cut))
  unfold holes
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1200000 in

theorem single_bonus21 (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (w1:(∑ x∈Z,∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l)≤1)
    (k4:(((C.filter fun a=>a.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (te:t∈E) (dt:2≤((C.filter fun a=>a.card=7).filter fun l=>Disjoint t l).card) :
    (∑ x∈Z.filter (fun x=>(S x∩C).card≤1),(4 - (S x∩E).card))≤8:=by
  let R:=Z.filter fun x=>(S x∩C).card≤1
  let U:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  let V:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  have zcov (x) (xz:x∈Z):=cov x (zx xz)
  have low:U.card≤2:=
    gap_user_count gc cap ne nu el sz out short cl rare zx zcov
  have high:V.card≤3:=single_multi21 gc ne nu el sz out short cl rare zx cov k4 te dt
  have per (x) (hx:x∈R):4 - (S x∩E).card≤
      (if x∈U then 1 else 0) + 2 * (if x∈V then 1 else 0):=by
    obtain ⟨xz,few⟩:=mem_filter.mp hx
    obtain ⟨one,main⟩:=single_solo21 gc cap ne nu el sz out short (zx xz) (zcov x xz) few
    obtain ⟨a,ha⟩:=card_pos.mp (show 0 < (S x∩C).card from one.ge)
    obtain ⟨ax,ac⟩:=mem_inter.mp ha
    have sa:a.card=7:=by
      refine (main a ha).resolve_right ?_
      rintro ⟨ns,large⟩
      let N:=C.filter fun l=>l.card≠7
      have an:a∈S x∩N:=mem_inter.mpr ⟨ax,mem_filter.mpr ⟨ac,ns⟩⟩
      have hi:holes E a≤∑ l∈S x∩N,holes E l:=
        single_le_sum (f:=holes E) (fun _ _=>Nat.zero_le _) an
      have outer:=single_le_sum (s:=Z) (f:=fun y=>∑ l∈S y∩N,holes E l) (fun _ _=>Nat.zero_le _) xz
      have:=hi.trans (outer.trans w1)
      omega
    have h:=(exterior_count gc ne sz out short (zx xz) (zcov x xz) ac sa ax one).1
    have bound:holes (S x∩E) a≤(S x∩E).card:=card_le_card (filter_subset ..)
    by_cases zero:holes (S x∩E) a=0
    · omega
    by_cases gap:holes (S x∩E) a=1
    · have xu:x∈U:=mem_filter.mpr ⟨xz,one,a,ha,sa,gap⟩
      rw [if_pos xu]
      omega
    have xv:x∈V:=mem_filter.mpr ⟨xz,one,a,ha,sa,by omega⟩
    rw [if_pos xv]
    omega
  have total:=sum_le_sum per
  rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter,
    filter_mem_eq_inter,filter_mem_eq_inter] at total
  have hu:(R∩U).card≤U.card:=card_le_card inter_subset_right
  have hv:(R∩V).card≤V.card:=card_le_card inter_subset_right
  change (∑ x∈R,(4 - (S x∩E).card))≤8
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
variable {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 2500000 in

theorem weighted_general (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (inc:(Z.filter fun x=>(S x∩C).card≤1)⊆
      ((Z.filter (FourBad E C S)).filter fun x=>(S x∩C).card=1))
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x))
    (active:∀ x∈Z,∀ l∈S x∩C,l.card=7→∀ a∈S x∩C,a.card≠7→¬ Disjoint l a)
    (sparse:∀ a∈C.filter fun a=>a.card=7,∀ b∈C.filter fun b=>b.card=7,
      Disjoint a b→(Z.filter fun x=>a∈S x).card≤2)
    (zs:Z.card=12)
    (M:Finset (Finset Point))
    (md:∀ t∈E,1 < ((C.filter fun a=>a.card=7).filter fun l=>Disjoint t l).card→t∈M)
    (row:∀ t∈E,(C.filter fun l=>Disjoint t l).card + (t∩Z).card≤2) :
    let L:=C.filter fun l=>l.card=7
    let D:=L.filter fun l=>(Z.filter fun x=>l∈S x).card≤2
    let T:=∑ x∈Z,(S x∩C).card
    let W:=∑ x∈Z,(S x∩E).card
    let R:=∑ x∈Z.filter (fun x=>(S x∩C).card≤1),(4 - (S x∩E).card)
    let V:=∑ x∈Z,(S x∩L).card
    let H:=∑ x∈Z,∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l
    288≤6*T+2*V+4*W+3*H+4*R+4*D.card+4*
        (∑ t∈M,(Z.filter fun x=>t∈S x∧(S x∩C).card=2∧(S x∩E).card=1∧∀ a∈C.filter (fun a=>a.card=7),Disjoint t a→a∈S x).card):=by
  intro L D T W R V H
  let J:=if D.card≤1 then (∅:Finset (Finset Point)) else D
  let P:=fun x=>(S x).filter fun t=>(S x∩C).card=2∧(S x∩E).card=1∧∀ a∈L,Disjoint t a→a∈S x
  have per (x) (xz:x∈Z) :
      24≤6*(S x∩C).card + 2*(S x∩L).card + 4*(S x∩E).card +
        3*(∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l) +
        4*(if (S x∩C).card≤1 then 4 - (S x∩E).card else 0) + 2*(S x∩J).card + 4*(P x∩M).card:=by
    have cx:=cov x xz
    by_cases sm:(S x∩C).card≤1
    · rw [if_pos sm]
      obtain ⟨hx,one⟩:=mem_filter.mp (inc (mem_filter.mpr ⟨xz,sm⟩))
      obtain ⟨_,_,_,_,l,hl,sl,_⟩:=mem_filter.mp hx
      have pos:0 < (S x∩L).card:=card_pos.mpr ⟨l,mem_inter.mpr ⟨(mem_inter.mp hl).1,
        mem_filter.mpr ⟨(mem_inter.mp hl).2,sl⟩⟩⟩
      omega
    rw [if_neg sm]
    have sub:(S x∩E).biUnion id⊆E.biUnion id:=by
      intro p hp
      obtain ⟨t,ht,pt⟩:=mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨t,(mem_inter.mp ht).2,pt⟩
    have h:=w13_packet (F:=S x∩E) (fun t ht=>sz t (mem_inter.mp ht).2)
      ((card_le_card inter_subset_right).trans ne.le) ((card_le_card sub).trans (nu.trans (by decide)))
      (fun l hl=>(cx.2.1 l (mem_inter.mp hl).1).le cap) (active x xz)
      (w13_cover gc out short (zx xz) cx)
    have eq (p:Finset Point→Prop) [DecidablePred p]:(S x∩C).filter p=S x∩C.filter p:=by
      ext l; simp [and_assoc]
    rw [eq,eq] at h
    have m:(∑ l∈S x∩C.filter (fun l=>l.card≠7),holes (S x∩E) l)≤
        ∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l:=
      sum_le_sum fun _ _=>card_le_card (filter_subset_filter _ inter_subset_right)
    by_contra! bad
    change 24≤6*(S x∩C).card + 2*(S x∩L).card + 4*(S x∩E).card + _ + _ at h
    have pen:0 < (W13Pen (S x∩C) (S x∩E)).card:=by omega
    obtain ⟨t,ht⟩:=card_pos.mp pen
    obtain ⟨_,shape,_⟩:=mem_filter.mp ht
    obtain ⟨two,one⟩:=shape.resolve_left (by omega)
    have high:S x∩C⊆L:=by
      intro l hl
      refine mem_filter.mpr ⟨(mem_inter.mp hl).2,?_⟩
      by_contra ns
      have k:=w13_six_union (fun a ha=>(cx.2.1 a (mem_inter.mp ha).1).le cap) (active x xz) ⟨l,hl,ns⟩
      have u:((S x∩E).biUnion id).card≤(S x∩E).card * 6:=
        card_biUnion_le_card_mul _ _ _ (fun t ht=>(sz _ (mem_inter.mp ht).2).le)
      have:=card_union_le ((S x∩C).biUnion id) ((S x∩E).biUnion id)
      have:=w13_cover gc out short (zx xz) cx
      omega
    have both:2≤(S x∩L).card:=two.ge.trans (card_le_card (fun l hl=>mem_inter.mpr ⟨(mem_inter.mp hl).1,high hl⟩))
    have unit (t) (ht:t∈S x∩E):((S x∩C).filter fun l=>Disjoint t l).card≤1:=by
      by_contra! large
      have te:=(mem_inter.mp ht).2
      have tm:=md t te (lt_of_lt_of_le large (card_le_card (filter_subset_filter _ high)))
      have eq:=eq_of_subset_of_card_le
        (filter_subset_filter (fun l=>Disjoint t l) (show S x∩C⊆C from inter_subset_right))
        (by have:=row t te; omega)
      have tx:t∈P x:=by
        refine mem_filter.mpr ⟨(mem_inter.mp ht).1,by omega,by omega,?_⟩
        intro a al da
        have h:a∈C.filter fun l=>Disjoint t l:=mem_filter.mpr ⟨(mem_filter.mp al).1,da⟩
        rw [←eq] at h
        exact (mem_inter.mp (mem_filter.mp h).1).1
      have pos:0 < (P x∩M).card:=card_pos.mpr ⟨t,mem_inter.mpr ⟨tx,tm⟩⟩
      omega
    obtain ⟨a,ha,b,hb,sa,sb,d⟩:=w13_pair gc cap sz out short (zx xz) cx
      (by omega) (by omega) unit
    have al:a∈L:=mem_filter.mpr ⟨(mem_inter.mp ha).2,sa⟩
    have bl:b∈L:=mem_filter.mpr ⟨(mem_inter.mp hb).2,sb⟩
    have ad:a∈D:=mem_filter.mpr ⟨al,sparse a al b bl d⟩
    have bd:b∈D:=mem_filter.mpr ⟨bl,sparse b bl a al d.symm⟩
    have ab:a≠b:=by
      rintro rfl
      rw [show a=∅ from disjoint_self.mp d,card_empty] at sa
      omega
    have big:1 < D.card:=one_lt_card.mpr ⟨a,ad,b,bd,ab⟩
    have jd:J=D:=if_neg (by omega)
    have hi:1 < (S x∩J).card:=by
      rw [jd]
      exact one_lt_card.mpr ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,ad⟩,
        b,mem_inter.mpr ⟨(mem_inter.mp hb).1,bd⟩,ab⟩
    omega
  have cost:=sum_le_sum per
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,zs] at cost
  rw [← sum_filter] at cost
  have capJ:(∑ x∈Z,(S x∩J).card)≤J.card * 2:=by
    rw [solo_swap]
    have jd:J⊆D:=by unfold J; split <;> simp
    have h:=sum_le_sum (s:=J) (fun l hl=>(mem_filter.mp (jd hl)).2)
    rw [sum_const,smul_eq_mul] at h
    exact h
  have n:J.card=if D.card≤1 then 0 else D.card:=by unfold J; split <;> simp
  rw [n] at capJ
  have eq:(∑ x∈Z,(P x∩M).card)=
      ∑ t∈M,(Z.filter fun x=>t∈S x∧(S x∩C).card=2∧(S x∩E).card=1∧∀ a∈C.filter (fun a=>a.card=7),Disjoint t a→a∈S x).card:=by
    rw [solo_swap]
    refine sum_congr rfl fun t _=>congrArg Finset.card ?_
    ext x
    unfold P
    simp only [mem_filter,L]
  rw [eq] at cost
  unfold T W R V H
  split at capJ <;> omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
set_option maxHeartbeats 1200000 in

theorem general_arithmetic (T W R D A I V H N m:ℕ)
    (bill:288≤6*T+2*V+4*W+3*H+4*R+4*D+4*A)
    (sparse:T+D≤24) (high:V≤T)
    (tax:H≤1)
    (extra:1≤I→2*(T+D)≤32+3*N∧V≤N*4)
    (fee:A≤I*2) (ilim:I≤2) (few:N≤5)
    (whole:m + I=4)
    (seven:W + (7-4)*m < 4*7)
    (six:5≤N→W + (6-4)*m < 4*6) :
    (I=0∧9≤R)∨(I=1∧8≤R∧(H=0→9≤R))∨(I=2∧4≤R∧(H=0→5≤R)):=by
  interval_cases I <;> omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem extra (sub:F⊆B) (s:∀ l∈B,l∉F→(l \ F.biUnion id).card≤4) :
    (B.biUnion id).card≤(F.biUnion id).card + (B.card - F.card)*4:=by
  have h:B.biUnion id⊆F.biUnion id∪(B \ F).biUnion fun l=>l \ F.biUnion id:=by
    intro z hz
    by_cases k:z∈F.biUnion id
    · exact mem_union_left _ k
    obtain ⟨l,lb,zl⟩:=mem_biUnion.mp hz
    have lf:l∉F:=fun m=>k (mem_biUnion.mpr ⟨l,m,zl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,lf⟩,mem_sdiff.mpr ⟨zl,k⟩⟩)
  have ub (l) (hl:l∈B \ F):=s l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  have w:=(card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ub)) _))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at w
  exact w
end OMA.S_g_gasca_maeztu_7.Smaller
end

section
namespace OMA.S_g_gasca_maeztu_7.Smaller
open Finset
open scoped Classical
variable {A Z a b t r Y:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D K L:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem charge (cap:Capped A 7)
    (car:∀ l∈C,IsLine A l∧5≤l.card)
    (pay:(B∩C).card≤1→(∀ l∈B∩C,l.card + holes E l≤7)→
      25≤(E.biUnion id).card + 2*(B∩C).card) :
    let u:=(E.biUnion id).card
    let b:=if 25≤u then 3 else if 23≤u then 2 else 0
    let D:=C.filter fun l=>l.card≠7
    3≤(B∩C).card + (∑ l∈B∩D,holes E l) +
      (if (B∩C).card=2∧(∑ l∈B∩C,holes E l)=0 then 1 else 0) +
      b * (if (B∩C).card≤1∧(∀ l∈B∩C,l.card + holes E l≤7) then 1 else 0) +
      2 * (if ∃ l∈B∩C,l.card=7∧0 < holes E l then 1 else 0):=by
  intro u b D
  by_cases mark:∃ l∈B∩C,l.card=7∧0 < holes E l
  · rw [if_pos mark]
    obtain ⟨l,hl,_⟩:=mark
    have h:0 < (B∩C).card:=card_pos.mpr ⟨l,hl⟩
    omega
  rw [if_neg mark]
  have eq:(∑ l∈B∩D,holes E l)=∑ l∈B∩C,holes E l:=by
    apply sum_subset (inter_subset_inter Subset.rfl (filter_subset ..))
    intro l hl no
    have sev:l.card=7:=by
      by_contra n
      exact no (mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_filter.mpr ⟨(mem_inter.mp hl).2,n⟩⟩)
    exact Nat.eq_zero_of_not_pos (fun h=>mark ⟨l,hl,sev,h⟩)
  rw [eq]
  by_cases early:3≤(B∩C).card + (∑ l∈B∩C,holes E l)
  · omega
  by_cases two:(B∩C).card=2
  · rw [if_pos (show (B∩C).card=2∧(∑ l∈B∩C,holes E l)=0 from ⟨two,by omega⟩)]
    omega
  have low:(B∩C).card≤1:=by omega
  have pay1 (l) (hl:l∈B∩C):l.card + holes E l≤7:=by
    have le:=(car l (mem_inter.mp hl).2).1.le cap
    have p:0 < (B∩C).card:=card_pos.mpr ⟨l,hl⟩
    have h:holes E l≤∑ k∈B∩C,holes E k:=
      single_le_sum (fun k _=>Nat.zero_le (holes E k)) hl
    by_cases sev:l.card=7
    · have n:¬ 0 < holes E l:=fun y=>mark ⟨l,hl,sev,y⟩
      omega
    omega
  have pay2:25≤u + 2*(B∩C).card:=pay low pay1
  rw [if_neg (fun h=>two h.1),if_pos ⟨low,pay1⟩,mul_one]
  unfold b
  split_ifs <;> omega
end OMA.S_g_gasca_maeztu_7.Smaller
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem just_one (lB:l∈B) (lC:l∈C)
    (alone:B∩L={l})
    (meet:∀ a∈B∩C,∀ b∈B∩C,a≠b→
      (b∩a).Nonempty∨a∈L∧b∈L)
    (row:∀ a∈B∩C,(∀ t∈B∩C,a≠t→(t∩a).Nonempty)→
      6≤(B∩C).card + (B∩E).card + (B∩L).card + holes (B∩E) a) :
    5≤(B∩C).card + (B∩E).card + (B∩E.filter (fun t=>Disjoint l t)).card:=by
  have h:=row l (mem_inter.mpr ⟨lB,lC⟩) (by
    intro t ht n
    rcases meet l (mem_inter.mpr ⟨lB,lC⟩) t ht n with m|⟨_,h⟩
    · exact m
    have k:t∈B∩L:=mem_inter.mpr ⟨(mem_inter.mp ht).1,h⟩
    rw [alone,mem_singleton] at k
    exact (n k.symm).elim)
  have e:(B∩E).filter (fun t=>Disjoint l t)=B∩E.filter (fun t=>Disjoint l t):=by
    ext t
    simp [and_assoc]
  unfold holes at h
  rw [alone,card_singleton,e] at h
  omega

theorem charge {k:ℕ} (ac:a∈C) (bc:b∈C) (ab:a≠b) (pair:L={a,b})
    (fk:1≤k)
    (fa:F=E.filter (fun t=>Disjoint a t)) (hb:H=E.filter (fun t=>Disjoint b t))
    (normal:∀ l∈C,l∉({a,b}:Finset _)→holes E l≤1)
    (meet:∀ a∈B∩C,∀ b∈B∩C,a≠b→
      (b∩a).Nonempty∨a∈L∧b∈L)
    (mass:7≤2*((B∩C).card + (B∩E).card) + (B∩L).card)
    (row:∀ a∈B∩C,(∀ t∈B∩C,a≠t→(t∩a).Nonempty)→
      6≤(B∩C).card + (B∩E).card + (B∩L).card + holes (B∩E) a)
    (sibling:a∈B→b∈B→(B∩E).card≤1→(B∩C).card=2→2≤k) :
    5≤(B∩C).card + (B∩E).card +
      (if (B∩C).card=0 then 1 else 0) +
      (if a∈B∧b∈B then k else 0) +
      (if a∈B∧b∉B then (B∩F).card else 0) +
      (if b∈B∧a∉B then (B∩H).card else 0):=by
  by_cases ax:a∈B
  · by_cases bx:b∈B
    · rw [if_pos (show a∈B∧b∈B from ⟨ax,bx⟩)]
      have full:B∩L=L:=inter_eq_right.mpr
        (by rw [pair]; exact insert_subset ax (singleton_subset_iff.mpr bx))
      have s:(B∩L).card=2:=by rw [full,pair,card_pair ab]
      have sub:B∩L⊆B∩C:=inter_subset_inter Subset.rfl
        (by rw [pair]; exact insert_subset ac (singleton_subset_iff.mpr bc))
      have big:=card_le_card sub
      by_cases high:4≤(B∩C).card + (B∩E).card
      · omega
      by_cases two:(B∩C).card=2
      · have:=sibling ax bx (by omega) two
        omega
      have zero:B∩E=∅:=card_eq_zero.mp (by omega)
      obtain ⟨l,lc,nl⟩:=not_subset.mp (show ¬B∩C⊆B∩L from
        fun h=>by have:=card_le_card h; omega)
      have no:l∉L:=fun h=>nl (mem_inter.mpr ⟨(mem_inter.mp lc).1,h⟩)
      have m:=row l lc (fun t ht d=>(meet l lc t ht d).resolve_right (fun h=>no h.1))
      have e:holes (B∩E) l=0:=by simp [holes,zero]
      omega
    · rw [if_pos (show a∈B∧b∉B from ⟨ax,bx⟩),fa]
      have m:=just_one ax ac (L:=L) (by rw [pair]; ext t; simp; grind) meet row
      omega
  by_cases bx:b∈B
  · rw [if_pos (show b∈B∧a∉B from ⟨bx,ax⟩),hb]
    have m:=just_one bx bc (L:=L) (by rw [pair]; ext t; simp; grind) meet row
    omega
  have z:B∩L=∅:=by rw [pair]; ext t; simp; grind
  rw [z,card_empty] at mass
  by_cases zero:(B∩C).card=0
  · rw [if_pos zero]
    omega
  obtain ⟨l,hl⟩:=card_pos.mp (Nat.pos_of_ne_zero zero)
  have no:l∉L:=by
    intro ll
    have m:l∈B∩L:=mem_inter.mpr ⟨(mem_inter.mp hl).1,ll⟩
    rw [z] at m
    exact notMem_empty l m
  have m:=row l hl (fun t ht d=>(meet l hl t ht d).resolve_right (fun h=>no h.1))
  rw [z,card_empty] at m
  rw [pair] at no
  have le:holes (B∩E) l≤holes E l:=card_le_card (filter_subset_filter _ inter_subset_right)
  have:=normal l (mem_inter.mp hl).2 no
  omega
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
def shape (B C E L:Finset (Finset Point)) (sib:Prop):=
  let d:=(B∩C).card + (B∩E).card
  let r:=(B∩L).card
  3≤d∧
  (d≤3→sib∨r=1)∧
  (d≤4→ r = 0→(B∩C).card=0)∧
  (d≤4→ r = 1→(B∩C).card=1∧
    ∀ a∈B∩L,5≤d + holes (B∩E) a)
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem seven_pair (gc:IsGC 7 A) (cap:Capped A 7)
    (cov:∀ y∈A,IsCover A y (S y))
    (four:∀ D:Finset (Finset Point),(∀ l∈D,IsLine A l)→D.card≤4→(D.biUnion id).card≤25)
    (three:∀ a b c,IsLine A a→IsLine A b→IsLine A c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (fam:DenseFamily A R) (force:∀ y∈A \ R.biUnion id,R⊆S y)
    (budget:∑ t∈R,t.card≤31) (core:Z⊆R.biUnion id)
    (ar:a∈R) (sa:a.card=7) (br:b∈R) (sb:b.card=7) (dis:Disjoint a b) :
    (Z.filter fun x=>a∈S x).card≤3:=by
  have sub:R.biUnion id⊆A:=biUnion_subset.mpr fun t hr=>(fam.2.1 t hr).sub
  have six:(A \ R.biUnion id).card=6:=by rw [card_sdiff_of_subset sub,gc.1,fam.2.2]
  have h:=pencil_pair_bound gc cap cov four three fam.2.1 fam.1 six force budget ar sa br sb dis.symm
  have both:A \ R.biUnion id∪(Z.filter fun x=>a∈S x)⊆users A S a:=by
    refine union_subset (fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ar⟩) ?_
    exact fun y hy=>mem_filter.mpr ⟨sub (core (mem_filter.mp hy).1),(mem_filter.mp hy).2⟩
  have d:Disjoint (A \ R.biUnion id) (Z.filter fun x=>a∈S x):=
    disjoint_left.mpr fun _ h k=>(mem_sdiff.mp h).2 (core (mem_filter.mp k).1)
  have w:=(card_le_card both).trans h
  rw [card_union_of_disjoint d,six] at w
  omega
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem shared_pay {J:Finset Point}
    (sh:shape B C E L (x∈J)) (cx:IsCover A x B) (acase:L⊆C) (la:IsLine A a) (sa:a.card=7) (lb:IsLine A b) (sb:b.card=7)
    (ab:a≠b) (ac:a∈C) (bc:b∈C) (te:t∈E)
    (at':Disjoint a t) (bt:Disjoint b t)
    (hb:holes E b=1)
    (only:∀ l∈L,0 < holes E l→l=a∨l=b)
    (small:F.card≤1) (df:F=(E.filter fun t=>Disjoint a t).erase t)
    (pure:(B∩C).card=0→4≤(B∩E).card∧x∈a) :
    10≤2 * (B∩C).card + 2 * (B∩E).card + (B∩L).card +
      2 * (if x∈J then 1 else 0) +
      2 * (if x∈a then 1 else 0) +
      (if x∉a then (B∩F).card else 0) +
      3 * (if x∈b then 1 else 0):=by
  rcases sh with ⟨m,p,n,k⟩
  by_cases high:5≤(B∩C).card + (B∩E).card
  · omega
  by_cases zero:(B∩L).card=0
  · have z:=n (by omega) zero
    have:=pure z
    rw [if_pos this.2]
    omega
  by_cases one:(B∩L).card=1
  · obtain ⟨c,hc⟩:=card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨l,fn⟩:=k (by omega) one
    have v:=fn c hc
    have tiny:holes (B∩E) c≤holes E c:=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have uniq (m) (mc:m∈C) (mb:m∈B):c=m:=
      card_le_one.mp l.le _ (mem_inter.mpr ⟨(mem_inter.mp hc).1,acase (mem_inter.mp hc).2⟩)
        _ (mem_inter.mpr ⟨mb,mc⟩)
    rcases only _ (mem_inter.mp hc).2 (by omega) with ca|cb
    · subst c
      by_cases xb:x∈b
      · rw [if_pos xb]
        omega
      have no:t∉B:=fun h=>ab (uniq b bc (use_avoider lb sb bt h cx xb))
      have xa:x∉a:=by
        intro h
        have m':x∈B.biUnion id:=mem_biUnion.mpr ⟨a,(mem_inter.mp hc).1,h⟩
        rw [cx.2.2] at m'
        exact notMem_erase _ _ m'
      have le:holes (B∩E) a≤(B∩F).card:=by
        refine card_le_card ?_
        intro u hu
        obtain ⟨ue,d⟩:=mem_filter.mp hu
        obtain ⟨ub,ue'⟩:=mem_inter.mp ue
        rw [df]
        exact mem_inter.mpr ⟨ub,mem_erase.mpr ⟨fun eq=>no (eq ▸ ub),mem_filter.mpr ⟨ue',d⟩⟩⟩
      have bound:(B∩F).card≤1:=(card_le_card inter_subset_right).trans small
      rw [if_pos xa]
      omega
    subst c
    have yes:t∈B:=by
      obtain ⟨u,hu⟩:=card_pos.mp (show 0 < holes (B∩E) b by omega)
      obtain ⟨ue,d⟩:=mem_filter.mp hu
      obtain ⟨ub,ue'⟩:=mem_inter.mp ue
      have eq:u=t:=card_le_one.mp (show (E.filter fun t=>Disjoint b t).card≤1 from hb.le)
        _ (mem_filter.mpr ⟨ue',d⟩) _ (mem_filter.mpr ⟨te,bt⟩)
      exact eq ▸ ub
    have xa:x∈a:=by
      by_contra no
      exact ab (uniq a ac (use_avoider la sa at' yes cx no)).symm
    have xb:x∉b:=by
      intro h
      have m':x∈B.biUnion id:=mem_biUnion.mpr ⟨b,(mem_inter.mp hc).1,h⟩
      rw [cx.2.2] at m'
      exact notMem_erase _ _ m'
    rw [if_pos xa]
    omega
  by_cases low:(B∩C).card + (B∩E).card≤3
  · have js:=(p low).resolve_right one
    rw [if_pos js]
    omega
  omega
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem overlap {J:Finset Point}
    (_gc:IsGC 7 A) (ne:E.card=5) (_el:∀ l∈E,IsLine A l)
    (_sz:∀ l∈E,l.card=6) (_nu:(E.biUnion id).card=27)
    (zx:Z⊆A) (zs:Z.card=12) (_q:(∑ t∈E,(t∩Z).card)=7)
    (cov:∀ x∈Z,IsCover A x (S x))
    (_short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:L⊆C)
    (info:∀ a∈L,IsLine A a∧a.card=7∧(a∩Z).card≤1)
    (_sj:J.card≤1)
    (s:(∑ x∈Z,(S x∩L).card) + 2 * J.card≤15)
    (cost:(∑ x∈Z,(S x∩C).card)≤21)
    (ext:(∑ x∈Z,(S x∩E).card)≤27)
    (sh:∀ x∈Z,shape (S x) C E L (x∈J))
    (off:∀ l∈L,∀ t∈E,Disjoint l t→(users A S t∩(Z \ l)).card≤3)
    (pure:∀ x∈Z,(S x∩C).card=0→4≤(S x∩E).card)
    (al:a∈L) (bl:b∈L) (ab:a≠b) (ha:holes E a=2) (hb:holes E b=1)
    (only:∀ l∈L,0 < holes E l→l=a∨l=b)
    (te:t∈E) (at':Disjoint a t) (bt:Disjoint b t):False:=by
  have ub (W:Finset Point):(Z∩W).card≤W.card:=card_le_card inter_subset_right
  have j:=ub J
  obtain ⟨la,sa,ra⟩:=info a al
  obtain ⟨lb,sb,rb⟩:=info b bl
  let F:=E.filter fun t=>Disjoint a t
  have lim (s) (hs:s∈F.erase t):=off a al s (mem_filter.mp (mem_of_mem_erase hs)).1
      (mem_filter.mp (mem_of_mem_erase hs)).2
  have pay:=Demand.count lim (show Z \ a⊆A from sdiff_subset.trans zx)
  have tf:t∈F:=mem_filter.mpr ⟨te,at'⟩
  rw [card_erase_of_mem tf,show F.card=2 from ha] at pay
  have cheap (x) (xz:x∈Z) (z:(S x∩C).card=0):4≤(S x∩E).card∧x∈a:=by
    have ua:=pure x xz z
    refine ⟨ua,?_⟩
    by_contra no
    have sub:F⊆E \ S x:=by
      intro t ht
      obtain ⟨te,d⟩:=mem_filter.mp ht
      refine mem_sdiff.mpr ⟨te,?_⟩
      intro tx
      have ax:=use_avoider la sa d tx (cov x xz) no
      have pos:0 < (S x∩C).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨ax,cl al⟩⟩
      omega
    have h:holes E a≤(E \ S x).card:=card_le_card sub
    have e:=card_sdiff_add_card_inter E (S x)
    rw [ne,inter_comm] at e
    omega
  have bound:(F.erase t).card≤1:=by rw [card_erase_of_mem tf,show F.card=2 from ha]
  have agg:=sum_le_sum fun x (hx:x∈Z)=>
    shared_pay (sh x hx) (cov x hx) cl la sa lb sb ab (cl al) (cl bl) te at' bt hb only bound
      (show F.erase t=_ from rfl) (cheap x hx)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    zs,mul_one,← sdiff_eq_filter] at agg
  rw [inter_comm a] at ra
  rw [inter_comm b] at rb
  omega
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Z a b l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R P Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
noncomputable def active (C:Finset (Finset Point)) (Z:Finset Point)
    (S:Point→Finset (Finset Point)):=C.filter fun l=>∃ x∈Z,l∈S x
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7.Mark
open Finset
open scoped Classical
variable {A Y Z a b c d l t:Finset Point} {x:Point}
    {G:Finset (Finset (Finset Point))} {B C E F H L R P Q:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
noncomputable def fee (E:Finset (Finset Point)) (Z:Finset Point)
    (S:Point→Finset (Finset Point)) (l:Finset Point):=
  ((E.filter fun r=>Disjoint l r).biUnion fun r=>
    Z.filter fun x=>l∈S x∧r∈S x).card
end OMA.S_g_gasca_maeztu_7.Mark
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical
variable {X Z:Finset Point} {S:Point→Finset (Finset Point)} {D:Finset (Finset Point)}

theorem grid_cost_debit (gc:IsGC 7 X) (cap:Capped X 7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t)→W.card≤4→
      (W.biUnion id).card≤25)
    (cov:∀ x∈X,IsCover X x (S x)) (zx:Z⊆X) (zd:Z⊆D.biUnion id)
    (lines:∀ l∈D,IsLine X l) (size:D.card=5) (full:(D.biUnion id).card=30)
    (priv:∀ t∈D,5≤(t \ (D.erase t).biUnion id).card)
    (force:∀ y∈X \ D.biUnion id,D⊆S y)
    (small:∀ l∈D,l.card=7→(l∩Z).card≤1)
    (sixZ:∀ l∈D,l.card=6→(l∩Z).card≤3)
    (_active:∀ l∈D,l.card=6→∀ x∈Z,l∈S x→(l∩Z).card=3)
    (_zs:Z.card=12) (B:Prop) [Decidable B]
    (_external:B→(D.filter fun l=>l.card=7).card=0→
      ∃ c:Finset Point,(∀ a∈D,(c∩a).card≤1)∧(c∩Z).card=5)
    (per:(∑ l∈D,l.card)≤31) :
    let k:=(D.filter fun l=>l.card=7).card
    let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
    let t:=∑ l∈D,f l
    k≤2→
    (∃ l∈D,l.card=7∧f l≤2)→
    t + (∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0) + (if B∧k=0 then 1 else 0)≤4 + k + (if k=2 then 1 else 0) +
      (if FullRow Z D then 1 else 0) + (if Fork Z D then 1 else 0):=by
  intro k f t k2
  rintro ⟨l0,h0,s0,f0⟩
  let e:=(∑ l∈D,l.card) - 30
  have ds:D.biUnion id⊆X:=by
    intro p hp
    obtain ⟨l,hl,pl⟩:=mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss:(X \ D.biUnion id).card=6:=by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx:x∈D.biUnion id):=by
    obtain ⟨s,sl,sc⟩:=cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl=>(lines l hl).le cap)
      (fun W wd=>low W (fun l hl=>lines l (wd hl)))
      (fun a ha b hb c hc=>flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu=>(lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx:x∈Z):=thinAll x (zd hx)
  have small' (l) (hl:l∈D) (n:l.card=7):(Z∩l).card≤1:=by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx:x∈Z):=And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx:x∈Z) (l) (hl:l∈D) (u) (hu:u∈S x):=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl:l∈D):=(lines l hl).sub
  have qsmall:(if FullRow Z D then 1 else 0)≤1:=by split_ifs <;> omega
  have ne:e≤1:=by unfold e; omega
  have total:(∑ l∈D,l.card)≤(D.biUnion id).card + e:=by
    rw [full]; unfold e; omega
  let U:=D.filter fun a=>a.card=6∧∃ x∈Z,a∈S x
  let K:=D.filter fun b=>b.card=7
  have cost:(1≤k→U.card≤1 + e)∧(2≤k→U.card≤e)∧
      (3≤k→U.card=0):=
    FourGrid.used_sixes sb (fun l hl=>(lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl:l∈D):5≤l.card:=(priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl:l∈D):(l.card=5→f l=0)∧(l.card=6→f l≤1)∧
      (l.card=7→f l≤5):=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd:K⊆D:=filter_subset _ _
  have ud:U⊆D:=filter_subset _ _
  have kc:K.card=k:=rfl
  have short (l) (hl:l∈D) :
      f l≤(if l∈U then 1 else 0) + (if l∈K then f l else 0):=by
    by_cases seven:l∈K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c:=(lines l hl).le cap
    have n:=min l hl
    have six:l.card≠7:=fun eq=>seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five:l.card=5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s:l.card=6:=by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx=>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses:t≤U.card + ∑ l∈K,f l:=by
    have s:=sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound:(∑ l∈K,f l)≤k * 5:=by
    have s:=sum_le_sum (s:=K) (g:=fun _=>5)
      (fun l hl=>(fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  have usersLower (l) (ld:l∈D):6 + f l≤(users X S l).card:=by
    have sub:(X \ D.biUnion id)∪(Z.filter fun x=>l∈S x)⊆users X S l:=
      union_subset (fun y hy=>mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy=>mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n:=card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz=>(mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have row (l) (ld:l∈D) (seven:l.card=7) (many:4≤f l) :
      ∃ b∈D,b.card=5∧f l≤(b∩Z).card:=by
    have ll:=usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩:=pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl:(Z.filter fun x=>l∈S x)⊆b∩Z:=by
      intro x hx
      obtain ⟨xz,u⟩:=mem_filter.mp hx
      have xu:x∈users X S l:=mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩:=mem_biUnion.mp (zd xz)
      have same:c=b:=by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    have sz:f l≤(b∩Z).card:=card_le_card incl
    have bd:=(mem_erase.mp hb).2
    have lo:=min b bd
    have no:b.card≠6:=fun h=>(show ¬ 4≤3 by decide)
      (many.trans (sz.trans (sixZ b bd h)))
    exact ⟨b,bd,by omega,sz⟩
  have top (l) (ld:l∈D) (seven:l.card=7) :
      f l≤4 + (if FullRow Z D then 1 else 0):=by
    have hi:=(fs l ld).2.2 seven
    by_cases h:FullRow Z D
    · rw [if_pos h]; exact hi
    rw [if_neg h]
    by_contra! big
    obtain ⟨b,bd,five,n⟩:=row l ld seven (by omega)
    have:=card_le_card (show b∩Z⊆b from inter_subset_left)
    exact h ⟨b,bd,by omega⟩
  have l0k:l0∈K:=mem_filter.mpr ⟨h0,s0⟩
  have pos:0 < k:=card_pos.mpr ⟨l0,l0k⟩
  rw [if_neg (show ¬ (B∧k=0) from fun h=>(Nat.ne_of_gt pos) h.2),add_zero]
  change t + (∑ l∈K,if f l≤2 then 1 else 0)≤_
  by_cases one:k=1
  · obtain ⟨a,eq⟩:=card_eq_one.mp (kc.trans one)
    rw [eq,mem_singleton] at l0k
    subst a
    have u:=cost.1 one.ge
    rw [eq,sum_singleton] at totalUses
    rw [eq,sum_singleton]
    split <;> omega
  have two:k=2:=by omega
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩:=mem_filter.mp (show a∈K by rw [eq];simp)
  obtain ⟨bd,sb'⟩:=mem_filter.mp (show b∈K by rw [eq];simp)
  have aa:=usersLower a ad
  have bb:=usersLower b bd
  have fa:=top a ad sa
  have fb:=top b bd sb'
  have oneSmall:f a≤2∨f b≤2:=by
    rw [eq,mem_insert,mem_singleton] at l0k
    rcases l0k with e|e
    · exact Or.inl (e ▸ f0)
    exact Or.inr (e ▸ f0)
  have u:=cost.2.1 two.ge
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  rw [eq,sum_insert (by simp [ab]),sum_singleton]
  have ua:=(fs a ad).2.2 sa
  have ub:=(fs b bd).2.2 sb'
  by_cases dj:Disjoint a b
  · have fa':f a≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb':f b≤2:=(seven_pair zx zd sb small' sc meet
      (fun _=>poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    split_ifs <;> omega
  have fork:U.Nonempty→Fork Z D:=by
    rintro ⟨l,hl⟩
    obtain ⟨ld,six,x,xz,used⟩:=mem_filter.mp hl
    have al:a≠l:=by rintro rfl; omega
    have bl:b≠l:=by rintro rfl; omega
    have sub:=six_alone (fun l hl=>(lines l hl).le cap) (thin x xz) ld used six
    have upper:(∑ l∈D,l.card)≤(D.biUnion id).card + 1:=by omega
    have ap:=isolated upper ad bd ld ab al bl dj
    have bp:=isolated upper bd ad ld ab.symm bl al (fun h=>dj h.symm)
    have xa:=avoid_seven (sb a ad) sa (sc x xz).1 (sc x xz).2 used
      (fun l' hl'=>meet x xz a ad l' hl' (fun h=>sub a ad al (h.symm ▸ hl'))) ap.symm
    have xb:=avoid_seven (sb b bd) sb' (sc x xz).1 (sc x xz).2 used
      (fun l' hl'=>meet x xz b bd l' hl' (fun h=>sub b bd bl (h.symm ▸ hl'))) bp.symm
    exact ⟨a,ad,b,bd,ab,sa,sb',x,xz,xa,xb⟩
  rw [if_pos two]
  by_cases p:U.Nonempty
  · rw [if_pos (fork p)]
    split_ifs at fa fb ⊢ <;> omega
  have zz:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp p)
  split_ifs at fa fb ⊢ <;> omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical

theorem grid_sparse_budget (X:Finset Point) (gc:IsGC 7 X)
    (cap:∀ l,IsLine X l→l.card≤7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t)→W.card≤4→
      (W.biUnion id).card≤25)
    (G:Finset (Finset (Finset Point))) (g:G.card=4)
    (fam:∀ R∈G,(∀ l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀ R∈G,∀ t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (sep:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q)
    (apart:∀ R∈G,∀ Q∈G,R≠Q→Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (pair:∀ R∈G,∀ Q∈G,R≠Q→
      (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1)) +
      (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)
    (S:Point→Finset (Finset Point)) (cov:∀ x∈X,IsCover X x (S x))
    (force:∀ R∈G,∀ y∈X \ R.biUnion id,R⊆S y)
    (per:∀ R∈G,(∑ l∈R,l.card)≤31) :
    let Z:=X \ G.biUnion fun R=>X \ R.biUnion id
    let F:=G.biUnion id
    let L:=F.filter fun l=>l.card=7
    Z.card=12→
    (∀ l,IsLine X l→(l∩Z).card + (G.filter fun R=>l∉R).card * (l.card - 5)≤l.card)→
    L.card≤5→(∀ D∈G,(L∩D).card≤2)→
    (∑ x∈Z,(S x∩F).card) + (L.filter fun l=>(Z.filter fun x=>l∈S x).card≤2).card≤24:=by
  intro Z F L zs lim lm upper
  let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
  let k:=fun D:Finset (Finset Point)=>(D.filter fun l=>l.card=7).card
  let t:=fun D:Finset (Finset Point)=>∑ l∈D,f l
  let C:=G.filter (FullRow Z)
  let R:=G.filter (Fork Z)
  have zx:Z⊆X:=sdiff_subset
  have zd (D) (hd:D∈G):Z⊆D.biUnion id:=by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨D,hd,mem_sdiff.mpr ⟨zx hx,no⟩⟩)
  have small (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=7):(l∩Z).card≤1:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card + (G.filter fun R=>l∉R).card * 2≤7 at b
    omega
  have capped:Capped X 7:=fun u hu=>cap _ ⟨u,hu,rfl⟩
  have sixZ (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=6):(l∩Z).card≤3:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card + (G.filter fun R=>l∉R).card * 1≤6 at b
    omega
  have active (D) (hd:D∈G) (l) (hl:l∈D) (six:l.card=6)
      (x) (hx:x∈Z) (used:l∈S x):(l∩Z).card=3:=by
    have dense (Q) (hq:Q∈G):DenseFamily X Q:=
      ⟨(fam Q hq).2.1,(fam Q hq).1,(fam Q hq).2.2⟩
    let M:=fun Q:Finset (Finset Point)=>X \ Q.biUnion id
    have each (Q) (hq:Q∈G.erase D):(l∩M Q).card≤1:=by
      obtain ⟨ne,qg⟩:=mem_erase.mp hq
      have pay:=(poly_full_row gc (dense D hd) (dense Q qg)
        (sep D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (zd D hd hx) (zd Q qg hx) (cov x (zx hx)) used).2
      change (l∩M Q).card + 5=l.card at pay
      omega
    have sub:l \ Z⊆(G.erase D).biUnion fun Q=>l∩M Q:=by
      intro y hy
      obtain ⟨yl,no⟩:=mem_sdiff.mp hy
      have mx:y∈G.biUnion M:=by
        by_contra n
        exact no (mem_sdiff.mpr ⟨((fam D hd).1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩:=mem_biUnion.mp mx
      have ne:Q≠D:=by
        rintro rfl
        exact (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨l,hl,yl⟩)
      exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,qg⟩,mem_inter.mpr ⟨yl,yq⟩⟩
    have h:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hd,g] at h
    have:=card_sdiff_add_card_inter l Z
    have:=sixZ D hd l hl six
    omega
  have dis:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have kl:(∑ D∈G,k D)=L.card:=by
    unfold L F
    rw [card_filter,sum_biUnion dis]
    exact sum_congr rfl fun D _=>card_filter ..
  have smallK (D) (hd:D∈G):k D≤2:=by
    have sub:D.filter (fun l=>l.card=7)⊆L∩D:=by
      intro l h
      obtain ⟨hl,s⟩:=mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hl⟩,s⟩,hl⟩
    exact (card_le_card sub).trans (upper D hd)
  have other (E) (he:E∈C) (D) (hd:D∈G) (ne:E≠D) :
      ∃ c∈E,(∀ a∈D,(c∩a).card≤1)∧(c∩Z).card=5:=by
    obtain ⟨eg,c,ce,five⟩:=mem_filter.mp he
    exact ⟨c,ce,fun a ad=>((fam E eg).1 c ce).overlap ((fam D hd).1 a ad)
      (fun e=>disjoint_left.mp (sep E eg D hd ne) ce (e.symm ▸ ad)),five⟩
  have no (D) (hd:D∈R) (E) (he:E∈C):D=E:=by
    by_contra ne
    obtain ⟨dg,fork⟩:=mem_filter.mp hd
    obtain ⟨c,_,meet,five⟩:=other E he D dg (Ne.symm ne)
    exact fork_forbids (fam D dg).2.1 (zd D dg)
      (fun a ha sa=>by rw [inter_comm];exact small D dg a ha sa) fork meet five
  have unique:R.card≤1:=by
    apply card_le_one.mpr
    intro D hd E he
    obtain ⟨dg,fd⟩:=mem_filter.mp hd
    obtain ⟨eg,fe⟩:=mem_filter.mp he
    by_contra ne
    have p:=pair D dg E eg ne
    have:=fork_charge (zd D dg) fe
    have:=fork_charge (zd E eg) fd
    omega
  have r2 (D) (hd:D∈R):k D=2:=by
    obtain ⟨dg,a,ad,b,bd,ab,sa,sb,_⟩:=mem_filter.mp hd
    have two:1 < k D:=one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨ad,sa⟩,b,mem_filter.mpr ⟨bd,sb⟩,ab⟩
    have:=smallK D dg
    omega
  have one (D) (hd:D∈G) (two:k D=2):(C.erase D).card≤1:=by
    apply card_le_one.mpr
    intro E he Q hq
    obtain ⟨ed,ec⟩:=mem_erase.mp he
    obtain ⟨qd,qc⟩:=mem_erase.mp hq
    obtain ⟨a,ae,ma,sa⟩:=other E ec D hd ed
    obtain ⟨b,bq,mb,sb⟩:=other Q qc D hd qd
    have eg:=(mem_filter.mp ec).1
    have qg:=(mem_filter.mp qc).1
    by_contra ne
    have ab:=((fam E eg).1 a ae).overlap ((fam Q qg).1 b bq)
      (fun e=>disjoint_left.mp (sep E eg Q qg ne) ae (e.symm ▸ bq))
    have h:=FourGrid.pair (fam D hd).2.1 (zd D hd)
      (filter_subset (fun l:Finset Point=>l.card=7) D)
      (fun l hl=>by rw [inter_comm];exact small D hd l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
      ma mb ab
    change (a∩Z).card + (b∩Z).card + k D≤11 at h
    omega
  have weight (D) (hd:D∈G) :
      (t D + (∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0)) + (if C.Nonempty∧k D=0 then 1 else 0)≤
      4 + k D + (if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0) + (if D∈R then 1 else 0):=by
    obtain ⟨lines,size,full⟩:=fam D hd
    have ext (yes:C.Nonempty) (zero:k D=0) :
        ∃ c:Finset Point,(∀ a∈D,(c∩a).card≤1)∧(c∩Z).card=5:=by
      obtain ⟨E,he⟩:=yes
      have ne:E≠D:=by
        rintro rfl
        obtain ⟨_,a,ad,five⟩:=mem_filter.mp he
        have cap6 (b) (bd:b∈E):b.card≤6:=by
          have:=cap b (lines b bd)
          by_contra! n
          have pos:0 < k E:=card_pos.mpr ⟨b,mem_filter.mpr ⟨bd,by omega⟩⟩
          omega
        have siz:a.card=5:=by
          have hi:=cap6 a ad
          have lo:=card_le_card (show a∩Z⊆a from inter_subset_left)
          have no6:=sixZ E hd a ad
          omega
        have rest:=sum_le_sum (s:=E.erase a) (fun b hb=>cap6 b (mem_erase.mp hb).2)
        rw [sum_const,smul_eq_mul,card_erase_of_mem ad,size] at rest
        have w:=add_sum_erase E (fun b=>b.card) ad
        have le:(E.biUnion id).card≤∑ l∈E,l.card:=card_biUnion_le
        omega
      obtain ⟨c,_,m,n⟩:=other E he D hd ne
      exact ⟨c,m,n⟩
    by_cases p:∃ a∈D,a.card=7∧f a≤2
    · have h:=grid_cost_debit gc capped flat low cov zx (zd D hd) lines size full
        (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
        C.Nonempty ext (per D hd) (smallK D hd) p
      simp only [C,R,mem_filter,hd,true_and] at h ⊢
      exact h
    have zero:(∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0)=0:=
      sum_eq_zero fun a ha=>if_neg fun small'=>p ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,small'⟩
    rw [zero,add_zero]
    have h:=grid_cost_plus gc capped flat low cov zx (zd D hd) lines size full
      (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      C.Nonempty ext (per D hd) (smallK D hd)
    simp only [C,R,mem_filter,hd,true_and] at h ⊢
    exact h.1
  have budget:=global_budget (t:=fun D=>t D + (∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0)) g (kl.le.trans lm) smallK
    (show C⊆G from filter_subset _ _) (show R⊆G from filter_subset _ _)
    unique r2 no one weight
  have eq:(∑ D∈G,t D)=∑ x∈Z,(S x∩F).card:=by
    change (∑ D∈G,∑ l∈id D,f l)=_
    rw [← sum_biUnion dis]
    change (∑ l∈F,f l)=_
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _=>?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  rw [sum_add_distrib,eq] at budget
  unfold L F
  rw [card_filter,sum_filter]
  unfold F at budget
  rw [sum_biUnion dis]
  simp_rw [sum_filter] at budget
  exact budget
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical

theorem grid_sparse_full (X:Finset Point) (gc:IsGC 7 X)
    (cap:∀ l,IsLine X l→l.card≤7)
    (flat:∀ a b c,IsLine X a→IsLine X b→IsLine X c→
      a.card=7→b.card=7→c.card=7→Disjoint a b→Disjoint a c→¬ Disjoint b c)
    (low:∀ W:Finset (Finset Point),(∀ t∈W,IsLine X t)→W.card≤4→
      (W.biUnion id).card≤25)
    (G:Finset (Finset (Finset Point))) (g:G.card=4)
    (fam:∀ R∈G,(∀ l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30)
    (priv:∀ R∈G,∀ t∈R,5≤(t \ (R.erase t).biUnion id).card)
    (sep:∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q)
    (apart:∀ R∈G,∀ Q∈G,R≠Q→Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (pair:∀ R∈G,∀ Q∈G,R≠Q→
      (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1)) +
      (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)
    (S:Point→Finset (Finset Point)) (cov:∀ x∈X,IsCover X x (S x))
    (force:∀ R∈G,∀ y∈X \ R.biUnion id,R⊆S y)
    (per:∀ R∈G,(∑ l∈R,l.card)≤31) :
    let Z:=X \ G.biUnion fun R=>X \ R.biUnion id
    let F:=G.biUnion id
    let L:=F.filter fun l=>l.card=7
    Z.card=12→
    (∀ l,IsLine X l→(l∩Z).card + (G.filter fun R=>l∉R).card * (l.card - 5)≤l.card)→
    L.card≤5→(∀ D∈G,(L∩D).card≤2)→
    (∑ x∈Z,(S x∩F).card) + (L.filter fun l=>(Z.filter fun x=>l∈S x).card≤2).card≤23∧2 * ((∑ x∈Z,(S x∩F).card) + (L.filter fun l=>(Z.filter fun x=>l∈S x).card≤2).card)≤32 + 3*L.card∨∃ l∈F,l.card=5∧(l∩Z).card=5:=by
  intro Z F L zs lim lm upper
  let f:=fun l:Finset Point=>(Z.filter fun x=>l∈S x).card
  let k:=fun D:Finset (Finset Point)=>(D.filter fun l=>l.card=7).card
  let t:=fun D:Finset (Finset Point)=>∑ l∈D,f l
  let C:=G.filter (FullRow Z)
  let R:=G.filter (Fork Z)
  have zx:Z⊆X:=sdiff_subset
  have zd (D) (hd:D∈G):Z⊆D.biUnion id:=by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨D,hd,mem_sdiff.mpr ⟨zx hx,no⟩⟩)
  have small (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=7):(l∩Z).card≤1:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card + (G.filter fun R=>l∉R).card * 2≤7 at b
    omega
  have capped:Capped X 7:=fun u hu=>cap _ ⟨u,hu,rfl⟩
  have sixZ (D) (hd:D∈G) (l) (hl:l∈D) (s:l.card=6):(l∩Z).card≤3:=by
    have sub:G.erase D⊆G.filter fun Q=>l∉Q:=by
      intro Q hq
      obtain ⟨ne,m⟩:=mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h=>disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r:=card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b:=lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l∩Z).card + (G.filter fun R=>l∉R).card * 1≤6 at b
    omega
  have active (D) (hd:D∈G) (l) (hl:l∈D) (six:l.card=6)
      (x) (hx:x∈Z) (used:l∈S x):(l∩Z).card=3:=by
    have dense (Q) (hq:Q∈G):DenseFamily X Q:=
      ⟨(fam Q hq).2.1,(fam Q hq).1,(fam Q hq).2.2⟩
    let M:=fun Q:Finset (Finset Point)=>X \ Q.biUnion id
    have each (Q) (hq:Q∈G.erase D):(l∩M Q).card≤1:=by
      obtain ⟨ne,qg⟩:=mem_erase.mp hq
      have pay:=(poly_full_row gc (dense D hd) (dense Q qg)
        (sep D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (zd D hd hx) (zd Q qg hx) (cov x (zx hx)) used).2
      change (l∩M Q).card + 5=l.card at pay
      omega
    have sub:l \ Z⊆(G.erase D).biUnion fun Q=>l∩M Q:=by
      intro y hy
      obtain ⟨yl,no⟩:=mem_sdiff.mp hy
      have mx:y∈G.biUnion M:=by
        by_contra n
        exact no (mem_sdiff.mpr ⟨((fam D hd).1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩:=mem_biUnion.mp mx
      have ne:Q≠D:=by
        rintro rfl
        exact (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨l,hl,yl⟩)
      exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,qg⟩,mem_inter.mpr ⟨yl,yq⟩⟩
    have h:=(card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hd,g] at h
    have:=card_sdiff_add_card_inter l Z
    have:=sixZ D hd l hl six
    omega
  have dis:(G:Set (Finset (Finset Point))).PairwiseDisjoint id:=sep
  have kl:(∑ D∈G,k D)=L.card:=by
    unfold L F
    rw [card_filter,sum_biUnion dis]
    exact sum_congr rfl fun D _=>card_filter ..
  have smallK (D) (hd:D∈G):k D≤2:=by
    have sub:D.filter (fun l=>l.card=7)⊆L∩D:=by
      intro l h
      obtain ⟨hl,s⟩:=mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hl⟩,s⟩,hl⟩
    exact (card_le_card sub).trans (upper D hd)
  have other (E) (he:E∈C) (D) (hd:D∈G) (ne:E≠D) :
      ∃ c∈E,(∀ a∈D,(c∩a).card≤1)∧(c∩Z).card=5:=by
    obtain ⟨eg,c,ce,five⟩:=mem_filter.mp he
    exact ⟨c,ce,fun a ad=>((fam E eg).1 c ce).overlap ((fam D hd).1 a ad)
      (fun e=>disjoint_left.mp (sep E eg D hd ne) ce (e.symm ▸ ad)),five⟩
  have no (D) (hd:D∈R) (E) (he:E∈C):D=E:=by
    by_contra ne
    obtain ⟨dg,fork⟩:=mem_filter.mp hd
    obtain ⟨c,_,meet,five⟩:=other E he D dg (Ne.symm ne)
    exact fork_forbids (fam D dg).2.1 (zd D dg)
      (fun a ha sa=>by rw [inter_comm];exact small D dg a ha sa) fork meet five
  have unique:R.card≤1:=by
    apply card_le_one.mpr
    intro D hd E he
    obtain ⟨dg,fd⟩:=mem_filter.mp hd
    obtain ⟨eg,fe⟩:=mem_filter.mp he
    by_contra ne
    have p:=pair D dg E eg ne
    have:=fork_charge (zd D dg) fe
    have:=fork_charge (zd E eg) fd
    omega
  have r2 (D) (hd:D∈R):k D=2:=by
    obtain ⟨dg,a,ad,b,bd,ab,sa,sb,_⟩:=mem_filter.mp hd
    have two:1 < k D:=one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨ad,sa⟩,b,mem_filter.mpr ⟨bd,sb⟩,ab⟩
    have:=smallK D dg
    omega
  have one (D) (hd:D∈G) (two:k D=2):(C.erase D).card≤1:=by
    apply card_le_one.mpr
    intro E he Q hq
    obtain ⟨ed,ec⟩:=mem_erase.mp he
    obtain ⟨qd,qc⟩:=mem_erase.mp hq
    obtain ⟨a,ae,ma,sa⟩:=other E ec D hd ed
    obtain ⟨b,bq,mb,sb⟩:=other Q qc D hd qd
    have eg:=(mem_filter.mp ec).1
    have qg:=(mem_filter.mp qc).1
    by_contra ne
    have ab:=((fam E eg).1 a ae).overlap ((fam Q qg).1 b bq)
      (fun e=>disjoint_left.mp (sep E eg Q qg ne) ae (e.symm ▸ bq))
    have h:=FourGrid.pair (fam D hd).2.1 (zd D hd)
      (filter_subset (fun l:Finset Point=>l.card=7) D)
      (fun l hl=>by rw [inter_comm];exact small D hd l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
      ma mb ab
    change (a∩Z).card + (b∩Z).card + k D≤11 at h
    omega
  have weight (D) (hd:D∈G) :
      (t D + (∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0)) + (if C.Nonempty∧k D=0 then 1 else 0)≤
      4 + k D + (if k D=2 then 1 else 0) +
      (if D∈C then 1 else 0) + (if D∈R then 1 else 0):=by
    obtain ⟨lines,size,full⟩:=fam D hd
    have ext (yes:C.Nonempty) (zero:k D=0) :
        ∃ c:Finset Point,(∀ a∈D,(c∩a).card≤1)∧(c∩Z).card=5:=by
      obtain ⟨E,he⟩:=yes
      have ne:E≠D:=by
        rintro rfl
        obtain ⟨_,a,ad,five⟩:=mem_filter.mp he
        have cap6 (b) (bd:b∈E):b.card≤6:=by
          have:=cap b (lines b bd)
          by_contra! n
          have pos:0 < k E:=card_pos.mpr ⟨b,mem_filter.mpr ⟨bd,by omega⟩⟩
          omega
        have siz:a.card=5:=by
          have hi:=cap6 a ad
          have lo:=card_le_card (show a∩Z⊆a from inter_subset_left)
          have no6:=sixZ E hd a ad
          omega
        have rest:=sum_le_sum (s:=E.erase a) (fun b hb=>cap6 b (mem_erase.mp hb).2)
        rw [sum_const,smul_eq_mul,card_erase_of_mem ad,size] at rest
        have w:=add_sum_erase E (fun b=>b.card) ad
        have le:(E.biUnion id).card≤∑ l∈E,l.card:=card_biUnion_le
        omega
      obtain ⟨c,_,m,n⟩:=other E he D hd ne
      exact ⟨c,m,n⟩
    by_cases p:∃ a∈D,a.card=7∧f a≤2
    · have h:=grid_cost_debit gc capped flat low cov zx (zd D hd) lines size full
        (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
        C.Nonempty ext (per D hd) (smallK D hd) p
      simp only [C,R,mem_filter,hd,true_and] at h ⊢
      exact h
    have zero:(∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0)=0:=
      sum_eq_zero fun a ha=>if_neg fun small'=>p ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,small'⟩
    rw [zero,add_zero]
    have h:=grid_cost_plus gc capped flat low cov zx (zd D hd) lines size full
      (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      C.Nonempty ext (per D hd) (smallK D hd)
    simp only [C,R,mem_filter,hd,true_and] at h ⊢
    exact h.1
  by_cases yes:C.Nonempty
  · obtain ⟨D,hd⟩:=yes
    obtain ⟨dg,l,ld,ll⟩:=mem_filter.mp hd
    have:=small D dg l ld
    have:=sixZ D dg l ld
    have:=cap l ((fam D dg).1 l ld)
    have:=card_le_card (show l∩Z⊆l from inter_subset_left)
    exact Or.inr ⟨l,mem_biUnion.mpr ⟨D,dg,ld⟩,by omega,ll⟩
  left
  have bound (D) (hd:D∈G):2*(t D + (∑ l∈D.filter (fun a=>a.card=7),if f l≤2 then 1 else 0))≤8 + 3*k D:=by
    have dc:D∉C:=fun h=>yes ⟨D,h⟩
    have dr:D∉R:=by
      intro hr
      obtain ⟨_,a,ad,b,bd,ab,sa,sb,p,pz,pa,pb⟩:=mem_filter.mp hr
      have extra (W:Finset Point) (pw:p∈W) (sub:W⊆D.biUnion id) :
          W.card + 1≤∑ l∈D,(l∩W).card:=by
        have eq:(∑ l∈D,(l∩W).card)=∑ x∈W,(D.filter fun l=>x∈l).card:=by
          simp_rw [inter_comm _ W,← filter_mem_eq_inter,card_filter]
          rw [sum_comm]
        rw [eq]
        have two:1 < (D.filter fun l=>p∈l).card:=one_lt_card.mpr
          ⟨a,mem_filter.mpr ⟨ad,pa⟩,b,mem_filter.mpr ⟨bd,pb⟩,ab⟩
        have lo (x) (hx:x∈W.erase p):1≤(D.filter fun l=>x∈l).card:=by
          obtain ⟨l,ld,xl⟩:=mem_biUnion.mp (sub (mem_erase.mp hx).2)
          exact card_pos.mpr ⟨l,mem_filter.mpr ⟨ld,xl⟩⟩
        have h:=sum_le_sum lo
        rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem pw] at h
        rw [← add_sum_erase _ _ pw]
        omega
      have ez:=extra Z pz (zd D hd)
      have ed:=extra (D.biUnion id) (zd D hd pz) (Subset.refl _)
      have eq (l) (ld:l∈D):(l∩D.biUnion id).card=l.card:=by
        rw [inter_eq_left.mpr (show l⊆D.biUnion id from fun _ h=>mem_biUnion.mpr ⟨l,ld,h⟩)]
      rw [sum_congr rfl eq,(fam D hd).2.2] at ed
      have localBound (l) (ld:l∈D) :
          (l∩Z).card + l.card + (if l.card=7 then 1 else 0)≤9:=by
        have ne:(l∩Z).card≠5:=fun e=>dc (mem_filter.mpr ⟨hd,l,ld,e⟩)
        have:=small D hd l ld
        have:=sixZ D hd l ld
        have:=cap l ((fam D hd).1 l ld)
        have:=card_le_card (show l∩Z⊆l from inter_subset_left)
        split <;> omega
      have h:=sum_le_sum localBound
      rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,(fam D hd).2.1] at h
      have two:=r2 D hr
      change 31≤∑ l∈D,l.card at ed
      unfold k at two
      omega
    have w:=weight D hd
    simp only [dc,dr,if_false] at w
    have:=smallK D hd
    split_ifs at w <;> omega
  have h:=sum_le_sum bound
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,← mul_sum,kl] at h
  have eq:(∑ D∈G,t D)=∑ x∈Z,(S x∩F).card:=by
    change (∑ D∈G,∑ l∈id D,f l)=_
    rw [← sum_biUnion dis]
    change (∑ l∈F,f l)=_
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _=>?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  rw [eq] at h
  unfold L F
  rw [card_filter,sum_filter,sum_biUnion dis]
  unfold F L at h
  simp_rw [sum_filter] at h
  have arithmetic (T N:ℕ) (p:2*T≤32 + 3*N) (q:N≤5):T≤23:=by omega
  exact ⟨arithmetic _ _ h lm,h⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem short_triple_count (gc:IsGC 7 A)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (nf:F.card=3) (uf:(F.biUnion id).card≤19)
    (shared:∀ x∈Z,F⊆S x)
    (short:∀ x∈Z,∀ l∈S x \ F,l.card≤4):Z.card≤2:=by
  by_contra! big
  obtain ⟨K,kz,nk⟩:=exists_subset_card_eq (show 3≤Z.card by omega)
  obtain ⟨x,xk⟩:=card_pos.mp (show 0 < K.card by omega)
  have sh:=short x (kz xk)
  refine double_rank_limit gc cov nf uf (kz.trans zx) nk (fun y hy=>shared y (kz hy)) xk
    ?_ (fun l hl _ _ _=>Or.inl (sh l hl))
  intro l hl
  have:=sh l hl
  have:=card_union_le (F.biUnion id) l
  omega

theorem two_carrier_rank (gc:IsGC 7 A) (_cap:Capped A 7)
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (ac:a∈C) (sa:a.card=7) (bc:b∈C) (sb:b.card=7)
    (ab:a≠b) (meet:¬ Disjoint a b) (te:t∈E) :
    (Z.filter fun x=>(S x∩C).card=2∧(S x∩E).card=1∧
      a∈S x∧b∈S x∧t∈S x).card≤2:=by
  let F:Finset (Finset Point):=insert t {a,b}
  have nf:F.card=3:=by
    have nt:t∉({a,b}:Finset (Finset Point)):=
      fun h=>out t te ((insert_subset ac (singleton_subset_iff.mpr bc)) h)
    unfold F
    rw [card_insert_of_notMem nt,card_pair ab]
  have uf:(F.biUnion id).card≤19:=by
    unfold F
    simp only [biUnion_insert,singleton_biUnion,id_eq]
    have:=card_pos.mpr (not_disjoint_iff_nonempty_inter.mp meet)
    have:=card_union_add_card_inter a b
    have:=card_union_le t (a∪b)
    have:=sz t te
    omega
  refine short_triple_count gc ((filter_subset ..).trans zx) cov nf uf ?_ ?_
  · intro x hx
    obtain ⟨_,_,_,ax,bx,tx⟩:=mem_filter.mp hx
    exact insert_subset tx (insert_subset ax (singleton_subset_iff.mpr bx))
  intro x hx l hl
  obtain ⟨xz,nc,ne,ax,bx,tx⟩:=mem_filter.mp hx
  obtain ⟨lx,lf⟩:=mem_sdiff.mp hl
  have eq:({a,b}:Finset (Finset Point))=S x∩C:=eq_of_subset_of_card_le
    (insert_subset (mem_inter.mpr ⟨ax,ac⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨bx,bc⟩)))
    (by rw [card_pair ab,nc])
  refine short l ((cov x (zx xz)).2.1 l lx) ?_ ?_
  · intro lc
    exact lf (mem_insert_of_mem (eq.symm ▸ mem_inter.mpr ⟨lx,lc⟩))
  intro le
  have lt:=card_le_one.mp ne.le l (mem_inter.mpr ⟨lx,le⟩) t (mem_inter.mpr ⟨tx,te⟩)
  exact lf (mem_insert.mpr (Or.inl lt))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1200000 in

theorem bonus_multi_carrier (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (info:∀ t∈E,∀ a∈C,a.card=7→Disjoint a t→
      (Z.filter fun x=>t∈S x).card≤4∧
      (4≤(Z.filter fun x=>t∈S x).card→∃ x∈Z,t∈S x∧x∈a))
    (ac:a∈C) (sa:a.card=7) (pos:1≤holes E a) :
    (Z.filter fun x=>(S x∩C).card=1∧a∈S x∧2≤holes (S x∩E) a).card + 2≤
      2 * holes E a:=by
  let D:=E.filter fun t=>Disjoint a t
  let R:=Z.filter fun x=>(S x∩C).card=1∧a∈S x∧2≤holes (S x∩E) a
  change R.card + 2≤2*D.card
  change 1≤D.card at pos
  have hit (x) (xr:x∈R):2≤(S x∩D).card:=by
    have eq:S x∩D=(S x∩E).filter fun t=>Disjoint a t:=by
      ext t
      simp [D,and_assoc]
    rw [eq]
    exact (mem_filter.mp xr).2.2.2
  by_cases p:R.Nonempty
  · obtain ⟨x,xr⟩:=p
    have lo:=(hit x xr).trans (card_le_card (show S x∩D⊆D from inter_subset_right))
    by_cases nd:D.card=2
    · have sub:R⊆Z.filter fun y=>(S y∩C).card=1∧a∈S y∧D⊆S y:=by
        intro y hy
        obtain ⟨yz,one,ay,_⟩:=mem_filter.mp hy
        have eq:=eq_of_subset_of_card_le (show S y∩D⊆D from inter_subset_right)
          (nd.le.trans (hit y hy))
        exact mem_filter.mpr ⟨yz,one,ay,eq ▸ (show S y∩D⊆S y from inter_subset_left)⟩
      have hi:=(card_le_card sub).trans (solo_pair_count21 gc ne nu el sz out short zx cov ac sa
        nd.le (show D⊆E from filter_subset ..) nd)
      omega
    have count (t) (td:t∈D):(R.filter fun x=>t∈S x).card≤3:=by
      obtain ⟨te,da⟩:=mem_filter.mp td
      have sub:=filter_subset_filter (fun x=>t∈S x) (show R⊆Z from filter_subset ..)
      obtain ⟨hi,eq⟩:=info t te a ac sa da
      by_contra! big
      obtain ⟨y,yz,ty,ya⟩:=eq ((show 4≤(R.filter fun x=>t∈S x).card from big).trans (card_le_card sub))
      have same:=eq_of_subset_of_card_le sub (hi.trans big)
      have r:y∈R.filter fun x=>t∈S x:=by rw [same]; exact mem_filter.mpr ⟨yz,ty⟩
      have ay:=(mem_filter.mp (mem_filter.mp r).1).2.2.1
      have m:y∈(S y).biUnion id:=mem_biUnion.mpr ⟨a,ay,ya⟩
      rw [(cov y (zx yz)).2.2] at m
      exact (mem_erase.mp m).1 rfl
    have lower:=sum_le_sum hit
    rw [sum_const,smul_eq_mul,solo_swap] at lower
    have upper:=sum_le_sum count
    rw [sum_const,smul_eq_mul] at upper
    omega
  have eq:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp p)
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1600000 in

theorem bonus_multi_total (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (info:∀ t∈E,∀ a∈C,a.card=7→Disjoint a t→
      (Z.filter fun x=>t∈S x).card≤4∧
      (4≤(Z.filter fun x=>t∈S x).card→∃ x∈Z,t∈S x∧x∈a)) :
    let L:=C.filter fun a=>a.card=7
    let M:=L.filter fun a=>1≤holes E a
    let k:=((L ×ˢ E).filter fun p=>Disjoint p.1 p.2).card
    (Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a).card + M.card * 2≤2 * k:=by
  intro L M k
  let R:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  let U:=fun a:Finset Point=>Z.filter fun x=>
    (S x∩C).card=1∧a∈S x∧2≤holes (S x∩E) a
  have sub:R⊆M.biUnion U:=by
    intro x hx
    obtain ⟨xz,one,a,ha,sa,gap⟩:=mem_filter.mp hx
    have bound:2≤holes E a:=gap.trans (card_le_card (filter_subset_filter _ inter_subset_right))
    have am:a∈M:=mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp ha).2,sa⟩,by omega⟩
    exact mem_biUnion.mpr ⟨a,am,mem_filter.mpr ⟨xz,one,(mem_inter.mp ha).1,gap⟩⟩
  have covR:R.card≤∑ a∈M,(U a).card:=(card_le_card sub).trans card_biUnion_le
  have each (a) (am:a∈M):(U a).card + 2≤2 * holes E a:=by
    obtain ⟨al,pos⟩:=mem_filter.mp am
    obtain ⟨ac,sa⟩:=mem_filter.mp al
    exact bonus_multi_carrier gc ne nu el sz out short zx cov info ac sa pos
  have eq:(∑ a∈M,holes E a)=k:=by
    have h:(∑ a∈M,holes E a)=∑ a∈L,holes E a:=by
      exact sum_subset (filter_subset ..) (fun a al n=>by
        by_contra! p
        exact n (mem_filter.mpr ⟨al,by omega⟩))
    rw [h]
    unfold holes k
    rw [card_filter,sum_product]
    simp_rw [card_filter]
  have total:=sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,eq] at total
  exact (Nat.add_le_add_right covR _).trans total
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1500000 in

theorem single_multi (gc:IsGC 7 A)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (k4:(((C.filter fun a=>a.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (te:t∈E) (dt:2≤((C.filter fun a=>a.card=7).filter fun l=>Disjoint t l).card) :
    (Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a).card≤3:=by
  let L:=C.filter fun a=>a.card=7
  let R:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  change R.card≤3
  have zcov (x) (xz:x∈Z):=cov x (zx xz)
  obtain ⟨b,hb,c,hc,bc⟩:=one_lt_card.mp dt
  obtain ⟨bl,db⟩:=mem_filter.mp hb
  obtain ⟨cl',dc⟩:=mem_filter.mp hc
  obtain ⟨bC,sb⟩:=mem_filter.mp bl
  obtain ⟨cC,sc⟩:=mem_filter.mp cl'
  by_cases all:∀ x∈R,t∈S x
  · have sub:R⊆(b∩Z)∪(c∩Z):=by
      intro x hx
      obtain ⟨xz,one,a,ha,_,_⟩:=mem_filter.mp hx
      obtain ⟨ax,ac⟩:=mem_inter.mp ha
      by_cases ab:a=b
      · subst a
        have xc:=solo_on_partner (zcov x xz) bC ax one cC (cl c cC) sc bc (all x hx) dc.symm
        exact mem_union_right _ (mem_inter.mpr ⟨xc,xz⟩)
      have xb:=solo_on_partner (zcov x xz) ac ax one bC (cl b bC) sb ab (all x hx) db.symm
      exact mem_union_left _ (mem_inter.mpr ⟨xb,xz⟩)
    have hi:=(card_le_card sub).trans (card_union_le ..)
    have:=rare b bC sb
    have:=rare c cC sc
    omega
  push Not at all
  obtain ⟨x,hx,tx⟩:=all
  obtain ⟨_,_,a,ha,sa,hi⟩:=mem_filter.mp hx
  have ac:=(mem_inter.mp ha).2
  have al:a∈L:=mem_filter.mpr ⟨ac,sa⟩
  let F:=(S x∩E).filter fun l=>Disjoint a l
  have fe:F⊆E:=(filter_subset ..).trans inter_subset_right
  have tf:t∉F:=fun h=>tx (mem_inter.mp (mem_filter.mp h).1).1
  obtain ⟨nf,closed⟩:=single_matrix k4 te dt al fe tf hi (fun _ h=>(mem_filter.mp h).2)
  obtain ⟨p,hp,sp,ap,pd⟩:∃ p∈C,p.card=7∧a≠p∧Disjoint p t:=by
    by_cases ab:a=b
    · exact ⟨c,cC,sc,ab.symm ▸ bc,dc.symm⟩
    exact ⟨b,bC,sb,ab,db.symm⟩
  let V:=Z.filter fun y=>(S y∩C).card=1∧a∈S y∧F⊆S y
  have lim:V.card≤2:=solo_pair_count gc ne nu el sz out short zx cov ac sa fe nf
  have sub:R⊆V∪(p∩Z):=by
    intro y hy
    obtain ⟨yz,one,l,hl,sl,dl⟩:=mem_filter.mp hy
    have ll:l∈L:=mem_filter.mpr ⟨(mem_inter.mp hl).2,sl⟩
    let D:=(S y∩E).filter fun u=>Disjoint l u
    have de:D⊆E:=(filter_subset ..).trans inter_subset_right
    have dy:D⊆S y:=(filter_subset ..).trans inter_subset_left
    obtain ⟨la,fs⟩:=closed l ll D de dl (fun _ h=>(mem_filter.mp h).2)
    have ay:a∈S y:=la ▸ (mem_inter.mp hl).1
    by_cases ty:t∈S y
    · have yp:=solo_on_partner (zcov y yz) ac ay one hp (cl p hp) sp ap ty pd
      exact mem_union_right _ (mem_inter.mpr ⟨yp,yz⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨yz,one,ay,(fs (fun h=>ty (dy h))).trans dy⟩)
  have hi':=(card_le_card sub).trans (card_union_le ..)
  have:=rare p hp sp
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1200000 in

theorem single_bonus (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (w2:(∑ x∈Z,∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l)≤2)
    (k4:(((C.filter fun a=>a.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card≤4)
    (te:t∈E) (dt:2≤((C.filter fun a=>a.card=7).filter fun l=>Disjoint t l).card) :
    (∑ x∈Z.filter (fun x=>(S x∩C).card≤1),(4 - (S x∩E).card))≤7:=by
  let R:=Z.filter fun x=>(S x∩C).card≤1
  let U:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  let V:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  have zcov (x) (xz:x∈Z):=cov x (zx xz)
  have low:U.card≤(E.biUnion id).card - 19:=
    gap_twenty gc cap ne nu el sz out short cl rare zx zcov
  have high:V.card≤3:=single_multi gc ne nu el sz out short cl rare zx cov k4 te dt
  have cover:=geo_solo_sub gc cap ne nu el sz out short zx zcov w2
  have per (x) (hx:x∈R):4 - (S x∩E).card≤
      (if x∈U then 1 else 0) + 2 * (if x∈V then 1 else 0):=by
    obtain ⟨bad,one⟩:=mem_filter.mp (cover hx)
    obtain ⟨xz,l,le,lx,a,ha,sa,dj⟩:=mem_filter.mp bad
    have m:1≤holes (S x∩E) a:=card_pos.mpr
      ⟨l,mem_filter.mpr ⟨mem_inter.mpr ⟨lx,le⟩,dj⟩⟩
    obtain ⟨ax,ac⟩:=mem_inter.mp ha
    have h:=(exterior_count gc ne sz out short (zx xz) (zcov x xz) ac sa ax one).1
    have bound:holes (S x∩E) a≤(S x∩E).card:=card_le_card (filter_subset ..)
    by_cases gap:holes (S x∩E) a=1
    · have xu:x∈U:=mem_filter.mpr ⟨xz,one,a,ha,sa,gap⟩
      rw [if_pos xu]
      omega
    have xv:x∈V:=mem_filter.mpr ⟨xz,one,a,ha,sa,by omega⟩
    rw [if_pos xv]
    omega
  have total:=sum_le_sum per
  rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter,
    filter_mem_eq_inter,filter_mem_eq_inter] at total
  have hu:(R∩U).card≤U.card:=card_le_card inter_subset_right
  have hv:(R∩V).card≤V.card:=card_le_card inter_subset_right
  change (∑ x∈R,(4 - (S x∩E).card))≤7
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem bonus_live (ne:E.card=4)
    (k4:((L ×ˢ E).filter fun p=>Disjoint p.1 p.2).card=4)
    (unit:∀ t∈E,(L.filter fun a=>Disjoint t a).card≤1) :
    ∀ t∈E,∃ a∈L,Disjoint a t:=by
  have sum:(∑ t∈E,(L.filter fun a=>Disjoint t a).card)=4:=by
    rw [← k4]
    rw [card_filter,sum_product,sum_comm]
    refine sum_congr rfl fun t _=>?_
    rw [show (L.filter fun a=>Disjoint t a)=(L.filter fun a=>Disjoint a t)
      from filter_congr fun _ _=>disjoint_comm,card_filter]
  intro t te
  have pos:0 < (L.filter fun a=>Disjoint t a).card:=by
    by_contra! zero
    have u:=sum_lt_sum unit ⟨t,te,by omega⟩
    rw [sum,sum_const,smul_eq_mul,ne] at u
    omega
  obtain ⟨a,ha⟩:=card_pos.mp pos
  obtain ⟨al,d⟩:=mem_filter.mp ha
  exact ⟨a,al,d.symm⟩
set_option maxHeartbeats 1200000 in

theorem bonus_two_forced (gc:IsGC 7 A)
    (ne:E.card=4)
    (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (xa:x∈A) (cx:IsCover A x B) (one:(B∩C).card=1)
    (ha:a∈B∩C) (sa:a.card=7) (gap:holes (B∩E) a=1) :
    let L:=C.filter fun a=>a.card=7
    (∀ t∈E,∃ l∈L,Disjoint l t)→
    3≤(L.filter fun a=>1≤holes E a).card:=by
  intro L live
  let M:=L.filter fun a=>1≤holes E a
  have mark (l) (ll:l∈L) (t) (te:t∈E) (d:Disjoint l t):l∈M:=
    mem_filter.mpr ⟨ll,card_pos.mpr ⟨t,mem_filter.mpr ⟨te,d⟩⟩⟩
  obtain ⟨ax,ac⟩:=mem_inter.mp ha
  have al:a∈L:=mem_filter.mpr ⟨ac,sa⟩
  have am:a∈M:=by
    obtain ⟨t,h⟩:=card_pos.mp (show 0 < ((B∩E).filter fun t=>Disjoint a t).card from gap.ge)
    exact mark a al t (mem_inter.mp (mem_filter.mp h).1).2 (mem_filter.mp h).2
  by_contra! small
  change M.card < 3 at small
  have other:(M.erase a).card≤1:=by rw [card_erase_of_mem am]; omega
  let F:=(B∩E).filter fun t=>¬ Disjoint a t
  have nf:2≤F.card:=by
    have val:=card_filter_add_card_filter_not (s:=B∩E) (fun t=>Disjoint a t)
    have low:=(exterior_count gc ne sz out short xa cx ac sa ax one).1
    unfold holes at gap low
    unfold F
    omega
  have choice (t) (tf:t∈F):∃ l∈M.erase a,Disjoint l t:=by
    obtain ⟨m,n⟩:=mem_filter.mp tf
    have te:=(mem_inter.mp m).2
    obtain ⟨l,ll,dj⟩:=live t te
    exact ⟨l,mem_erase.mpr ⟨fun e=>n (e ▸ dj),mark l ll t te dj⟩,dj⟩
  obtain ⟨t,tf⟩:=card_pos.mp (show 0 < F.card by omega)
  obtain ⟨b,bm,_⟩:=choice t tf
  obtain ⟨ba,mb⟩:=mem_erase.mp bm
  obtain ⟨bc,sb⟩:=mem_filter.mp (mem_filter.mp mb).1
  have hit (r) (rf:r∈F):Disjoint b r:=by
    obtain ⟨l,lm,dj⟩:=choice r rf
    rw [card_le_one.mp other b bm l lm]
    exact dj
  have bx:=solo_forced_seven cx (cl b bc) sb ((filter_subset ..).trans inter_subset_left) nf hit
  exact ba (card_le_one.mp one.le b (mem_inter.mpr ⟨bx,bc⟩) a ha)
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1500000 in

theorem bonus_twentyone (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈A,IsCover A x (S x))
    (info:∀ t∈E,∀ a∈C,a.card=7→Disjoint a t→
      (Z.filter fun x=>t∈S x).card≤4∧
      (4≤(Z.filter fun x=>t∈S x).card→∃ x∈Z,t∈S x∧x∈a))
    (inc:(Z.filter fun x=>(S x∩C).card≤1)⊆
      ((Z.filter (FourBad E C S)).filter fun x=>(S x∩C).card=1)) :
    let L:=C.filter fun a=>a.card=7
    ((L ×ˢ E).filter fun p=>Disjoint p.1 p.2).card=4→
    2≤(L.filter fun a=>1≤holes E a).card→
    (∀ t∈E,(L.filter fun l=>Disjoint t l).card≤1)→
    (∑ x∈Z.filter (fun x=>(S x∩C).card≤1),(4 - (S x∩E).card))≤8:=by
  intro L k4 many unit
  let R:=Z.filter fun x=>(S x∩C).card≤1
  let U:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  let V:=Z.filter fun x=>(S x∩C).card=1∧
    ∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  have zcov (x) (xz:x∈Z):=cov x (zx xz)
  have live:=bonus_live ne k4 unit
  have each (x) (xr:x∈R) :
      4 - (S x∩E).card≤(if x∈V then 1 else 0) + 2*(if x∈U then 1 else 0):=by
    obtain ⟨q,one⟩:=mem_filter.mp (inc xr)
    obtain ⟨xz,t,te,tx,a,ha,sa,d⟩:=mem_filter.mp q
    have pos:1≤holes (S x∩E) a:=card_pos.mpr
      ⟨t,mem_filter.mpr ⟨mem_inter.mpr ⟨tx,te⟩,d⟩⟩
    by_cases gap:holes (S x∩E) a=1
    · have xv:x∈V:=mem_filter.mpr ⟨xz,one,a,ha,sa,gap⟩
      have low:=(exterior_count gc ne sz out short (zx xz) (zcov x xz)
        (mem_inter.mp ha).2 sa (mem_inter.mp ha).1 one).1
      rw [if_pos xv]
      omega
    have xu:x∈U:=mem_filter.mpr ⟨xz,one,a,ha,sa,by omega⟩
    have low:holes (S x∩E) a≤(S x∩E).card:=card_le_card (filter_subset ..)
    rw [if_pos xu]
    omega
  have v:V.card≤2:=
    gap_user_count gc cap ne nu el sz out short cl rare zx zcov
  have u:U.card + (L.filter fun a=>1≤holes E a).card * 2≤2 * 4:=by
    rw [← k4]
    exact bonus_multi_total gc ne (le_trans nu (by decide)) el sz out short zx cov info
  have charge:0 < V.card→3≤(L.filter fun a=>1≤holes E a).card:=by
    intro pos
    obtain ⟨x,hx⟩:=card_pos.mp pos
    obtain ⟨xz,one,a,ha,sa,gap⟩:=mem_filter.mp hx
    exact bonus_two_forced gc ne sz out short cl (zx xz) (zcov x xz) one ha sa gap live
  have cost:=sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,filter_mem_eq_inter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul,mul_one] at cost
  have ub:(R∩U).card≤U.card:=card_le_card inter_subset_right
  have vb:(R∩V).card≤V.card:=card_le_card inter_subset_right
  change (∑ x∈R,(4 - (S x∩E).card))≤8
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}

theorem geo_many_double (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
     (cov:∀ x∈Z,IsCover A x (S x))
    (M:Finset (Finset Point)) (small:M.card≤2)
    (all:∀ a∈C,a.card=7→∀ t∈E,Disjoint a t→t∈M)
    (big:3≤(((C.filter fun l=>l.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card) :
    (Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a).card≤1:=by
  let L:=C.filter fun l=>l.card=7
  let T:=(L ×ˢ E).filter fun p=>Disjoint p.1 p.2
  let R:=Z.filter fun x=>(S x∩C).card=1∧
      ∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  have hit (x) (hx:x∈R):x∈Z∧(S x∩C).card=1∧M⊆S x∧2≤M.card∧
      ∃ a∈S x∩C,a.card=7∧∀ t∈M,Disjoint a t:=by
    obtain ⟨xz,one,a,ha,sa,k⟩:=mem_filter.mp hx
    let F:=(S x∩E).filter fun t=>Disjoint a t
    have sub:F⊆M:=fun t ht=>all a (mem_inter.mp ha).2 sa t
      (mem_inter.mp (mem_filter.mp ht).1).2 (mem_filter.mp ht).2
    have eq:=eq_of_subset_of_card_le sub (small.trans k)
    rw [← eq]
    exact ⟨xz,one,fun _ ht=>(mem_inter.mp (mem_filter.mp ht).1).1,k,a,ha,sa,
      fun _ ht=>(mem_filter.mp ht).2⟩
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xz,one,mx,nm,a,ha,sa,miss⟩:=hit x hx
  obtain ⟨yz,two,my,_,_⟩:=hit y hy
  obtain ⟨ax,ac⟩:=mem_inter.mp ha
  have ay:=solo_forced_seven (cov y yz) (cl a ac) sa my nm miss
  have n:¬ T⊆({a}:Finset (Finset Point)) ×ˢ M:=by
    intro h
    have:=card_le_card h
    rw [card_product,card_singleton] at this
    change 3≤T.card at big
    omega
  obtain ⟨⟨b,t⟩,ht,nt⟩:=not_subset.mp n
  obtain ⟨ble,d⟩:=mem_filter.mp ht
  obtain ⟨bl,te⟩:=mem_product.mp ble
  obtain ⟨bc,sb⟩:=mem_filter.mp bl
  have tm:=all b bc sb t te d
  have ab:a≠b:=fun e=>nt (mem_product.mpr ⟨mem_singleton.mpr e.symm,tm⟩)
  have bx:=solo_on_partner (cov x xz) ac ax one bc (cl b bc) sb ab (mx tm) d
  have by':=solo_on_partner (cov y yz) ac ay two bc (cl b bc) sb ab (my tm) d
  exact card_le_one.mp (rare b bc sb) x (mem_inter.mpr ⟨bx,xz⟩) y (mem_inter.mpr ⟨by',yz⟩)
set_option maxHeartbeats 1500000 in

theorem geo_bonus (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤20)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x))
    (M:Finset (Finset Point)) (small:M.card≤2)
    (all:∀ a∈C,a.card=7→∀ t∈E,Disjoint a t→t∈M)
    (big:3≤(((C.filter fun l=>l.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card)
    (w0:(∑ x∈Z,∑ l∈S x∩C.filter (fun l=>l.card≠7),holes E l)≤2) :
    (∑ x∈Z.filter (fun x=>(S x∩C).card≤1),(4 - (S x∩E).card))≤3:=by
  let R:=fun x=>(S x∩C).card=1∧∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  let T:=fun x=>(S x∩C).card=1∧∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  have r:(Z.filter R).card≤1:=(gap_twenty gc cap ne nu el sz out short cl rare zx cov).trans (by omega)
  have t:(Z.filter T).card≤1:=geo_many_double cl rare cov M small all big
  have sub:=geo_solo_sub gc cap ne nu el sz out short zx cov w0
  rw [sum_filter]
  calc
    _≤∑ x∈Z,((if R x then 1 else 0) + (if T x then 2 else 0)):=by
      apply sum_le_sum
      intro x xz
      by_cases few:(S x∩C).card≤1
      · rw [if_pos few]
        obtain ⟨hx,one⟩:=mem_filter.mp (sub (mem_filter.mpr ⟨xz,few⟩))
        obtain ⟨_,b,be,bx,a,ha,sa,d⟩:=mem_filter.mp hx
        have pos:0 < holes (S x∩E) a:=card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨bx,be⟩,d⟩⟩
        obtain ⟨ax,ac⟩:=mem_inter.mp ha
        by_cases h:holes (S x∩E) a=1
        · have k:R x:=⟨one,a,ha,sa,h⟩
          rw [if_pos k]
          have:=(twenty_partial gc ne nu el sz out short (zx xz) (cov x xz) ac sa ax one h).2.1
          omega
        have k:T x:=⟨one,a,ha,sa,by omega⟩
        rw [if_pos k]
        have:holes (S x∩E) a≤(S x∩E).card:=card_filter_le _ _
        omega
      rw [if_neg few]
      exact Nat.zero_le _
    _≤3:=by
      rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right 1 r) (Nat.mul_le_mul_right 2 t)
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t r:Finset Point} {x y p:Point}
    {G:Finset (Finset (Finset Point))} {B C E F D L J M:Finset (Finset Point)}
    {S:Point→Finset (Finset Point)}
set_option maxHeartbeats 1500000 in

theorem double_bonus (gc:IsGC 7 A) (cap:Capped A 7)
    (ne:E.card=4) (nu:(E.biUnion id).card≤21)
    (el:∀ t∈E,IsLine A t) (sz:∀ t∈E,t.card=6)
    (out:∀ t∈E,t∉C)
    (short:∀ l,IsLine A l→l∉C→l∉E→l.card≤4)
    (cl:∀ l∈C,IsLine A l)
    (rare:∀ l∈C,l.card=7→(l∩Z).card≤1)
    (zx:Z⊆A) (cov:∀ x∈Z,IsCover A x (S x))
    (M:Finset (Finset Point)) (small:M.card≤2)
    (all:∀ a∈C,a.card=7→∀ t∈E,Disjoint a t→t∈M)
    (big:3≤(((C.filter fun l=>l.card=7) ×ˢ E).filter fun p=>Disjoint p.1 p.2).card)
    (inc:(Z.filter fun x=>(S x∩C).card≤1)⊆
      ((Z.filter (FourBad E C S)).filter fun x=>(S x∩C).card=1)) :
    (∑ x∈Z.filter (fun x=>(S x∩C).card≤1),(4 - (S x∩E).card))≤4:=by
  let R:=fun x=>(S x∩C).card=1∧∃ a∈S x∩C,a.card=7∧holes (S x∩E) a=1
  let T:=fun x=>(S x∩C).card=1∧∃ a∈S x∩C,a.card=7∧2≤holes (S x∩E) a
  have r:(Z.filter R).card≤2:=gap_user_count gc cap ne nu el sz out short cl rare zx cov
  have t:(Z.filter T).card≤1:=geo_many_double cl rare cov M small all big
  rw [sum_filter]
  calc
    _≤∑ x∈Z,((if R x then 1 else 0) + (if T x then 2 else 0)):=by
      apply sum_le_sum
      intro x xz
      by_cases few:(S x∩C).card≤1
      · rw [if_pos few]
        obtain ⟨hx,one⟩:=mem_filter.mp (inc (mem_filter.mpr ⟨xz,few⟩))
        obtain ⟨_,b,be,bx,a,ha,sa,d⟩:=mem_filter.mp hx
        have pos:0 < holes (S x∩E) a:=card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨bx,be⟩,d⟩⟩
        obtain ⟨ax,ac⟩:=mem_inter.mp ha
        by_cases h:holes (S x∩E) a=1
        · have k:R x:=⟨one,a,ha,sa,h⟩
          rw [if_pos k]
          have:=(exterior_count gc ne sz out short (zx xz) (cov x xz) ac sa ax one).1
          omega
        have k:T x:=⟨one,a,ha,sa,by omega⟩
        rw [if_pos k]
        have:holes (S x∩E) a≤(S x∩E).card:=card_filter_le _ _
        omega
      rw [if_neg few]
      exact Nat.zero_le _
    _≤4:=by
      rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right 1 r) (Nat.mul_le_mul_right 2 t)
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end


open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
set_option maxHeartbeats 10000000 in

theorem OMA.solution:OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2:=by
  intro X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e geometry ne empty nu k u20 k4 prep a al
  let P:=Finset (ℝ × ℝ)
  let B:=E 6
  change 20≤(B.biUnion id).card at u20
  have gg:∀ R∈G,(∀ l∈R,IsLine X l)∧R.card=5∧(R.biUnion id).card=30:=
    fun R hr=>(fam R).mp hr
  have dis:=fun R hr Q hq hne=>(sep R hr Q hq hne).1
  have apart:=fun R hr Q hq hne=>(sep R hr Q hq hne).2
  have el (t) (ht:t∈B):IsLine X t:=(mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht:t∈B):t.card=6:=(mem_filter.mp (mem_sdiff.mp ht).1).2
  have nb:B.card=4:=ne
  have rare (l) (hl:l∈G.biUnion id) (sev:l.card=7):(l∩Z).card≤1:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp hl
    have geq:G.filter (fun Q=>l∉Q)=G.erase R:=by
      ext Q
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨hq,n⟩=>⟨fun e=>n (e.symm ▸ lr),hq⟩,
        fun ⟨n,hq⟩=>⟨hq,fun lq=>disjoint_left.mp (dis Q hq R hr n) lq lr⟩⟩
    have ub:=lim l ((gg R hr).1 l lr)
    rw [geq,card_erase_of_mem hr,g,sev] at ub
    omega
  have cc:Capped X 7:=fun u p=>cap _ ⟨u,p,rfl⟩
  have short (l) (hl:IsLine X l) (hg:l∉G.biUnion id) (he:l∉B):l.card≤4:=by
    have mem (k) (eq:l.card=k):l∈E k:=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hl.sub,hl⟩,eq⟩,hg⟩
    have n7:l.card≠7:=fun eq=>hg (mem_filter.mp (all l hl eq)).1
    have n6:l.card≠6:=fun eq=>he (mem 6 eq)
    have n5:l.card≠5:=fun eq=>by
      have:=card_pos.mpr ⟨l,mem 5 eq⟩
      omega
    have:=cap l hl
    omega
  have covers (x):∃ V,x∈X→IsCover X x V:=by
    by_cases hx:x∈X
    · obtain ⟨V,hv⟩:=obtain_cover gc hx
      exact ⟨V,fun _=>hv⟩
    exact ⟨∅,fun k=>absurd k hx⟩
  choose V cov using covers
  have nu':(B.biUnion id).card≤21:=le_trans nu (by decide)
  by_contra! multi
  change 2≤holes B a at multi
  change ((L ×ˢ B).filter fun p=>Disjoint p.1 p.2).card=4 at k4
  have force (R) (hr:R∈G) (x) (hx:x∈M R):R⊆V x:=by
    obtain ⟨s,l,c⟩:=cov x (mem_sdiff.mp hx).1
    exact (small R hr).2.2.2 x hx (V x) s l c
  have sub:Z⊆X:=sdiff_subset
  have core (R) (hr:R∈G):Z⊆R.biUnion id:=by
    intro x hx
    by_contra n
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨sub hx,n⟩⟩)
  have dense (R) (hr:R∈G):DenseFamily X R:=
    ⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  let C:=G.biUnion id
  have out (t) (te:t∈B):t∉C:=(mem_sdiff.mp te).2
  have zcov (x) (xz:x∈Z):=cov x (sub xz)
  have cl (l) (lc:l∈C):IsLine X l:=by
    obtain ⟨R,hr,lr⟩:=mem_biUnion.mp lc
    exact (gg R hr).1 l lr
  have info (t) (te:t∈B) (a) (ac:a∈C) (sa:a.card=7) (da:Disjoint a t) :
      (Z.filter fun x=>t∈V x).card≤4∧
      (4≤(Z.filter fun x=>t∈V x).card→∃ x∈Z,t∈V x∧x∈a):=by
    obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
    have tr:t∉R:=fun z=>out t te (mem_biUnion.mpr ⟨R,hr,z⟩)
    have k:=disjoint_external gc cc cov low flat g gg sep force (fun Q hq=>(small Q hq).2.1)
      (fun l hl c=>(mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) (rare a (mem_biUnion.mpr ⟨R,hr,ar⟩) sa) tr (el t te) da
    have m:Z.filter (fun x=>t∈V x)⊆users X V t∩Z:=by
      intro x hx
      obtain ⟨xz,xt⟩:=mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
    refine ⟨(card_le_card m).trans k.1,?_⟩
    intro high
    have n:=(k.2 (high.trans (card_le_card m))).1
    obtain ⟨x,hx⟩:=card_pos.mp (show 0 < (users X V t∩Z∩a).card by omega)
    obtain ⟨u,xa⟩:=mem_inter.mp hx
    obtain ⟨ux,xz⟩:=mem_inter.mp u
    exact ⟨x,xz,(mem_filter.mp ux).2,xa⟩
  have active (x) (xz:x∈Z):=w13_active gc cc flat low cov sub g gg dis apart force core
    (fun Q hq=>(small Q hq).2.1) per xz
  have sparse (a) (al:a∈L) (b) (bl:b∈L) (d:Disjoint a b):=
    w13_pair_sparse gc cc flat cov sub dense priv apart force core (fun Q hq=>(small Q hq).2.1)
      rare a (mem_filter.mp al).1 (mem_filter.mp al).2 b (mem_filter.mp bl).1 (mem_filter.mp bl).2 d
  have use (t) (te:t∈B):=w13_six_core gc cc low cov sub cl rare (el t te) (sz t te)
  let J:=B.filter fun t=>∃ a∈C,a.card=7∧Disjoint a t
  have row (t) (te:t∈B):(C.filter fun l=>Disjoint t l).card + (t∩Z).card≤2:=
    union_miss g dense sep core (el t te) (sz t te) (out t te)
  let I:=B.filter fun t=>2≤(L.filter fun a=>Disjoint a t).card
  have seven (a) (al:a∈L):IsLine X a∧a.card=7∧a∉B∧(a∩Z).card≤1:=by
    obtain ⟨ac,sa⟩:=mem_filter.mp al
    exact ⟨cl a ac,sa,fun h=>out a h ac,rare a ac sa⟩
  have whole:J.card + I.card=4:=(partition_four row).trans k4
  have limI:I.card≤2:=by
    have subI:I⊆J:=by
      intro t ht
      obtain ⟨te,h⟩:=mem_filter.mp ht
      obtain ⟨l,hl⟩:=card_pos.mp (Nat.zero_lt_of_lt h)
      obtain ⟨ll,dj⟩:=mem_filter.mp hl
      obtain ⟨lc,sl⟩:=mem_filter.mp ll
      exact mem_filter.mpr ⟨te,l,lc,sl,dj⟩
    have:=card_le_card subI
    omega
  let F:=fun t:P=>(Z.filter fun x=>t∈V x∧(V x∩C).card=2∧
    (V x∩B).card=1∧∀ a∈L,Disjoint t a→a∈V x).card
  have perF (t) (ht:t∈I):F t≤2:=by
    obtain ⟨te,two⟩:=mem_filter.mp ht
    obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.mp two
    obtain ⟨al,da⟩:=mem_filter.mp ha
    obtain ⟨bl,db'⟩:=mem_filter.mp hb
    by_cases dj:Disjoint a b
    · refine le_trans (card_le_card ?_) (sparse a al b bl dj)
      intro x hx
      obtain ⟨xz,_,_,_,h⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨xz,h a al da.symm⟩
    have bound:=two_carrier_rank gc cc sz out short sub cov (mem_filter.mp al).1
      (mem_filter.mp al).2 (mem_filter.mp bl).1 (mem_filter.mp bl).2 ab dj te
    refine le_trans (card_le_card ?_) bound
    intro x hx
    obtain ⟨xz,tx,cx,ex,h⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨xz,cx,ex,h a al da.symm,h b bl db'.symm,tx⟩
  have fee:=sum_le_sum perF
  rw [sum_const,smul_eq_mul] at fee
  obtain ⟨many,hlim,inc0⟩:=prep a al multi V cov
  have inc:(Z.filter fun x=>(V x∩C).card≤1)⊆
      ((Z.filter (FourBad B C V)).filter fun x=>(V x∩C).card=1):=by
    intro x hx
    obtain ⟨h,o⟩:=mem_filter.mp (inc0 hx)
    obtain ⟨xz,dx⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xz,dx⟩,o⟩
  let H:=∑ x∈Z,∑ l∈V x∩C.filter (fun l=>l.card≠7),holes B l
  have w2:H≤2:=hlim.1.trans (by decide)
  have spent:=weighted_general gc cc nb nu' inc sz out short sub zcov active sparse zs I
    (fun t te hi=>mem_filter.mpr ⟨te,by rw [show (L.filter fun a=>Disjoint a t)=L.filter fun a=>Disjoint t a from filter_congr fun _ _=>disjoint_comm]; exact hi⟩) row
  have high:(∑ x∈Z,(V x∩L).card)≤∑ x∈Z,(V x∩C).card:=
    sum_le_sum fun _ _=>card_le_card (inter_subset_inter Subset.rfl (filter_subset ..))
  have spare:=grid_sparse_budget X gc cap flat low G g gg priv dis apart pair V cov force per zs lim few geometry.2
  have extra (nI:1≤I.card) :
      2*((∑ x∈Z,(V x∩C).card) + (L.filter fun l=>(Z.filter fun x=>l∈V x).card≤2).card)≤32 + 3*L.card∧
      (∑ x∈Z,(V x∩L).card)≤L.card*4:=by
    obtain ⟨t0,h0⟩:=card_pos.mp nI
    obtain ⟨te0,dd⟩:=mem_filter.mp h0
    have double:2≤(L.filter fun l=>Disjoint t0 l).card:=by
      rw [show L.filter (fun l=>Disjoint t0 l)=L.filter (fun l=>Disjoint l t0) from filter_congr fun _ _=>disjoint_comm]
      exact dd
    have noFull:¬ ∃ b∈C,b.card=5∧(b∩Z).card=5:=by
      rintro ⟨b,bc,sb,bfive⟩
      have bz:b⊆Z:=inter_eq_left.mp
        (eq_of_subset_of_card_le (show b∩Z⊆b from inter_subset_left) (sb.trans bfive.symm).le)
      have r:=row t0 te0
      have sub':=filter_subset_filter (fun l=>Disjoint t0 l) (show L⊆C from filter_subset _ _)
      by_cases dj:Disjoint t0 b
      · have inc:=card_lt_card (show (L.filter fun l=>Disjoint t0 l) ⊂
            C.filter fun l=>Disjoint t0 l from ⟨sub',fun n=>by
              have eq:=(mem_filter.mp (mem_filter.mp (n (mem_filter.mpr ⟨bc,dj⟩))).1).2
              omega⟩)
        exact (Nat.not_lt_of_ge r) (lt_of_le_of_lt double (lt_of_lt_of_le inc (Nat.le_add_right ..)))
      obtain ⟨p,hp⟩:=not_disjoint_iff_nonempty_inter.mp dj
      have z:0 < (t0∩Z).card:=card_pos.mpr
        ⟨p,mem_inter.mpr ⟨(mem_inter.mp hp).1,bz (mem_inter.mp hp).2⟩⟩
      exact (Nat.not_lt_of_ge r) (lt_of_le_of_lt (double.trans (card_le_card sub')) (Nat.lt_add_of_pos_right z))
    have db:=(grid_sparse_full X gc cap flat low G g gg priv dis apart pair V cov force per zs lim few geometry.2).resolve_right noFull
    have freq (a) (al:a∈L):(Z.filter fun x=>a∈V x).card≤4:=by
      obtain ⟨ac,sa⟩:=mem_filter.mp al
      obtain ⟨R,hr,ar⟩:=mem_biUnion.mp ac
      by_contra! high
      have inc:M R∪(Z.filter fun x=>a∈V x)⊆users X V a:=
        union_subset (fun x hx=>mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force R hr x hx ar⟩)
          (fun x hx=>mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      have lo:=card_le_card inc
      have ms:(M R).card=6:=(small R hr).1.1
      rw [card_union_of_disjoint (disjoint_left.mpr (fun x hx hz=>
        (mem_sdiff.mp hx).2 (core R hr (mem_filter.mp hz).1))),ms] at lo
      obtain ⟨b,hb,sb,eq,_⟩:=pencil_exception gc cc cov low flat (gg R hr).1 (gg R hr).2.1
        ms (force R hr) (per R hr) ar sa (by omega)
      have szb:5≤(b∩Z).card:=by
        refine le_trans (show 5≤(Z.filter fun x=>a∈V x).card from high) (card_le_card ?_)
        intro x hx
        obtain ⟨xz,ax⟩:=mem_filter.mp hx
        have xu:x∈users X V a:=mem_filter.mpr ⟨sub xz,ax⟩
        rw [eq] at xu
        obtain ⟨c,hc,xc⟩:=mem_biUnion.mp (core R hr xz)
        have same:c=b:=by
          by_contra n
          exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
        subst c
        exact mem_inter.mpr ⟨xc,xz⟩
      have br:=mem_of_mem_erase hb
      have min:=card_le_card (show b∩Z⊆b from inter_subset_left)
      have z:=lim b ((gg R hr).1 b br)
      have hi:3≤(G.filter fun Q=>b∉Q).card:=by
        have h:G.erase R⊆G.filter fun Q=>b∉Q:=by
          intro Q hq
          obtain ⟨n,m⟩:=mem_erase.mp hq
          exact mem_filter.mpr ⟨m,fun v=>disjoint_left.mp (dis Q m R hr n) v br⟩
        simpa [card_erase_of_mem hr,g] using card_le_card h
      have five:b.card=5:=by
        by_contra n
        rw [show b.card=6 by omega] at z
        omega
      exact noFull ⟨b,mem_biUnion.mpr ⟨R,hr,br⟩,five,by omega⟩
    refine ⟨db.2,?_⟩
    rw [solo_swap]
    have u:=sum_le_sum freq
    rw [sum_const,smul_eq_mul] at u
    exact u
  have allJ (l) (lc:l∈C) (sl:l.card=7) (t) (te:t∈B) (dj:Disjoint l t) :
      t∈J:=mem_filter.mpr ⟨te,l,lc,sl,dj⟩
  have st:=strict_four nb cl rare zcov info (mem_filter.mp al).1 (mem_filter.mp al).2 multi
  have res:=general_arithmetic _ _ _ _ _ _ _ _ _ _ spent spare high hlim.1 extra fee limI few whole
    (st 7 (by decide) (fun t te=>(use t te).1)) (fun n=>st 6 (by decide) (fun t te=>(use t te).2 n))
  let R:=∑ x∈Z.filter (fun x=>(V x∩C).card≤1),(4 - (V x∩B).card)
  change I.card=0∧9≤R∨I.card=1∧8≤R∧(H=0→9≤R)∨I.card=2∧4≤R∧(H=0→5≤R) at res
  rcases res with ⟨zero,bad⟩|⟨one,bad,h9⟩|⟨two,bad,h5⟩
  · have unit (t) (ht:t∈B):(L.filter fun l=>Disjoint t l).card≤1:=by
      rw [show L.filter (fun l=>Disjoint t l)=L.filter (fun l=>Disjoint l t) from filter_congr fun _ _=>disjoint_comm]
      by_contra! big
      have pos:0 < I.card:=card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,big⟩⟩
      omega
    have h:R≤8:=bonus_twentyone gc cc nb nu' el sz out short cl rare sub cov info inc k4 many unit
    omega
  · obtain ⟨t,ht⟩:=card_pos.mp (show 0 < I.card by omega)
    obtain ⟨te,dt⟩:=mem_filter.mp ht
    have dd:2≤(L.filter fun l=>Disjoint t l).card:=by
      rw [show L.filter (fun l=>Disjoint t l)=L.filter (fun l=>Disjoint l t) from filter_congr fun _ _=>disjoint_comm]
      exact dt
    by_cases sm:(B.biUnion id).card≤20
    · exact Nat.not_le_of_lt bad (single_bonus gc cc nb sm el sz out short cl rare sub cov w2 k4.le te dd)
    exact Nat.not_le_of_lt (h9 (hlim.2 sm)) (single_bonus21 gc cc nb nu' el sz out short cl rare sub cov hlim.1 k4.le te dd)
  · have big:3≤((L ×ˢ B).filter fun p=>Disjoint p.1 p.2).card:=le_trans (by decide:3≤4) k4.ge
    by_cases sm:(B.biUnion id).card≤20
    · exact Nat.not_le_of_lt bad (geo_bonus gc cc nb sm el sz out short cl rare sub zcov J (by omega) allJ big w2)
    exact Nat.not_le_of_lt (h5 (hlim.2 sm)) (double_bonus gc cc nb nu' el sz out short cl rare sub zcov J (by omega) allJ big inc)
